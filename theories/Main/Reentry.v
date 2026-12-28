(** * Re-entries into the machine during conversion ([vm.ml])

    [Vconv.conv_val] re-enters the interpreter while it compares two
    values (Lambda/Conv.v, "Re-entries into the machine"):
    - [Vm.apply_whd] / [Vm.decompose_vfun2] apply a closure (or an
      accumulator) to fresh variables ([Vm.apply_varray], vm.ml:57-67; the
      same code as [Vm.apply_arguments], vm.ml:46-54);
    - [Vm.type_of_switch] runs the return-type code of a stuck match in its
      saved environment (vm.ml:109-113);
    - [Vm.branch_of_switch] runs the code of a stuck match on a constructor
      applied to fresh variables ([Vm.apply_switch], vm.ml:115-122).

    This file models the machine state each of them starts the interpreter
    in, as an L2 state (Machine.v) built from L2 values, and relates the
    resulting runs to L1 ([apply_reentry]) and to L3 runs of the C loop
    ([apply_reentry_l3]).

    ** The code fragments of vm.ml

    vm.ml pushes return frames to code fragments allocated outside the
    compiled program: [stop = popstop_code 0], a lone STOP, and
    [popstop_code n], [POP n; STOP] ([rocq_pushpop], rocq_fix_code.c:79-99).
    L2 and L3 have a single code space (the list of words [c]), so these
    fragments are positions of [c] holding those instructions ([stop_at],
    [popstop_at]): the same deviation as for the static [accumulate] code
    ([Caccumulate] in L2, [prog_acc] in L3, Main/Slice.v). They are
    hypotheses on the code, proved for compiled programs in
    Main/Popstop.v.

    ** The states

    [rocq_push_ra] (rocq_interp.c:2050-2058) pushes the frame
    [ra; Val_unit; Val_long(0)] ([ra_frame]); [rocq_push_arguments] and
    [rocq_push_vstack] (rocq_interp.c:2066-2088) push the words of an array,
    the first one on top; [interprete code accu env extra]
    (Vmsymtable.vm_interp, rocq_interp.c:288, 329-331) starts the loop with
    those registers. The stack below is whatever the OCaml side left on the
    VM stack ([rest], arbitrary); the store [σ] of the L2 state is the
    one of the cofixpoint cells the heap holds (the last argument of the
    three states). The capacity checks ([CHECK_STACK] in
    [rocq_push_vstack], the [max_stack_size] argument) have no abstract
    effect, as in Machine.v.

    - [apply_state stop vf args rest] ([apply_varray vf args],
      [apply_arguments vf args] for [n = #|args| > 0]): [push_ra stop],
      push the arguments, [interprete (fun_code vf) (fun_val vf)
      (fun_env vf) (n - 1)]. It is Compile/Sim.v's [entry vf vf args]
      above the STOP frame ([apply_state_entry]).
    - [type_state typ stk env rest] ([type_of_switch sw]): push
      [sw_stk], [interprete sw_type_code crazy_val sw_env 0]
      ([crazy_val = Val_int 0], vmvalues.ml:33). No frame: the return-type
      code ends with [POP sz; STOP] (vmbytegen.ml:718).
    - [branch_state stop popstop sw tc stk env arg rest]
      ([apply_switch sw arg]): if the switch is in tail position
      ([sw_annot.tailcall], [tc]) [push_ra stop] then push [sw_stk];
      otherwise push [sw_stk] then [push_ra (popstop_code #|sw_stk|)]; then
      [interprete sw_code arg sw_env 0].
    The fields [sw_type_code], [sw_code], [sw_annot], [sw_stk], [sw_env] of
    the [vswitch] record (vmvalues.ml:195-201) are the fields of the zipper
    block MAKESWITCHBLOCK builds ([switch_accu], Machine.v); [vswitch_of]
    reads them. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Repr Require Model ModelCofix ModelInt63.
From VMC.Refine Require Repr.
From VMC.Refine Require Sim SimFull.
From VMC.Main Require Import Slice VrelMono.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** The code fragments and the states *)

(** [stop = popstop_code 0] (vm.ml:29): a code fragment holding STOP. *)
Definition stop_at (c : code) (p : Z) : Prop :=
  exists q, decode c (Cpos p) = Some (Istop, q).

(** [popstop_code n] (vm.ml:18-27, [rocq_pushpop], rocq_fix_code.c:79-99):
    STOP for [n = 0], [POP n; STOP] otherwise. *)
Definition popstop_at (c : code) (n : nat) (p : Z) : Prop :=
  match n with
  | 0 => stop_at c p
  | _ => exists q r, decode c (Cpos p) = Some (Ipop n, q) /\ decode c (Cpos q) = Some (Istop, r)
  end.

(** [Val_unit] and [crazy_val] (vmvalues.ml:33: [val_of_obj (Obj.repr 0)])
    are the word [Val_int 0]. *)
Definition val_unit : value := Vint 0.
Definition crazy_val : value := Vint 0.

(** The frame [rocq_push_ra ra] pushes (rocq_interp.c:2050-2058). *)
Definition ra_frame (ra : Z) : stack := frame (Cpos ra) val_unit 0.

(** [Vmvalues.fun_code]: [Code_val] of a closure (a pointer inside a block
    of mutually recursive closures included); an accumulator is a closure
    whose code is [accumulate]. *)
Definition fun_code_of (vf : value) : codeptr :=
  if code_val vf is Some cp then cp else Caccumulate.

(** [Vm.apply_varray vf args] / [Vm.apply_arguments vf args]
    (vm.ml:46-67), [args <> []]. *)
Definition apply_state (stop : Z) (vf : value) (args : list value) (rest : stack) (σ : store)
    : state :=
  mkState (fun_code_of vf) (map SVal args ++ ra_frame stop ++ rest) vf vf (#|args| - 1) σ.

(** [Vmvalues.vswitch] (vmvalues.ml:195-201), as stored in the zipper of a
    switch accumulator ([switch_accu], Machine.v). *)
Record vswitch := mk_vswitch {
  sw_type_code : codeptr;
  sw_code : codeptr;
  sw_annot : value;
  sw_stk : list value;
  sw_env : value }.

Definition vswitch_of (z : value) : option vswitch :=
  match z with
  | Vblock _ [Vcode tc; Vcode cp; an; Vblock _ stk; e] => Some (mk_vswitch tc cp an stk e)
  | _ => None
  end.

(** [Vm.type_of_switch sw] (vm.ml:109-113). *)
Definition type_state (sw : vswitch) (rest : stack) (σ : store) : state :=
  mkState (sw_type_code sw) (map SVal (sw_stk sw) ++ rest) crazy_val (sw_env sw) 0 σ.

(** [Vm.apply_switch sw arg] (vm.ml:115-122); [tc] is
    [sw.sw_annot.tailcall] ([is_tailrec_switch]); [popstop n] is the
    position of [popstop_code n]. *)
Definition branch_state (stop : Z) (popstop : nat -> Z) (sw : vswitch) (tc : bool)
    (arg : value) (rest : stack) (σ : store) : state :=
  if tc then
    mkState (sw_code sw) (map SVal (sw_stk sw) ++ ra_frame stop ++ rest) arg (sw_env sw) 0 σ
  else
    mkState (sw_code sw) (ra_frame (popstop #|sw_stk sw|) ++ map SVal (sw_stk sw) ++ rest)
      arg (sw_env sw) 0 σ.

(** ** L2 runs that halt are safe, and refine to L3 *)

Lemma halt_safe c gd s0 s' :
  star c gd s0 s' -> step_rel c gd s' (Halt s') -> VMC.Refine.Sim.safe c gd s0.
Proof.
move=> Hs Hh s1 Hs1; have H := star_halt_det _ _ _ _ _ Hs1 Hs Hh.
inversion H; subst; [by exists (Halt s')|by eexists; eassumption].
Qed.

Section L3.
Variables (acc_pc : Z) (fw : nat -> Model.word).

(** An L3 run from a state representing an L2 state [s0] that halts in
    [s']: if the L3 run reaches [final] with result [r], then the final
    state represents [s'] for some location map, and [r] represents the
    accumulator of [s']. This is the argument of [Slice.slice_gen] for a
    run that starts anywhere. *)
Lemma l3_of_l2_halt ld vstep prog gd s0 s' m σ0 σ1 r :
  runs_refine acc_pc fw ld vstep prog gd ->
  star prog gd s0 s' -> step_rel prog gd s' (Halt s') -> VMC.Refine.Sim.accu_ok prog gd s0 ->
  Repr.repr_state acc_pc fw m σ0 s0 -> ld m (Model.st_heap σ0) ->
  relations.rtc (vstep prog) σ0 σ1 ->
  Model.final prog σ1 r ->
  exists m', Repr.repr_state acc_pc fw m' σ1 s' /\ ld m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) (st_accu s') r.
Proof.
move=> Href Hs Hh Hacc Hload Hld Hrun Hfin.
have [s3 [m' [Hs3 [Hh3 [Hr3 [Hld3 Hv3]]]]]] :=
  Href _ _ _ _ _ Hload Hld Hrun Hfin (halt_safe _ _ _ _ Hs Hh) Hacc.
have E := star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ Hs3 Hs Hh) Hh3.
by subst s3; exists m'.
Qed.

(** The same for the L3 machine with cofixpoints and primitive integers [vm_step_pi], from a
    state whose heap loads the global data at [gdp] (hence for
    [vm_step_full]: [ModelCofix.rtc_vm_step_full_co]); [vm_step_pi] is
    the machine of the C loop's postcondition. *)
Lemma l3_co_of_l2_halt (prog : code) gd gdp s0 s' m σ0 σ1 r :
  prog_acc acc_pc prog -> prog_int32 prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  star prog gd s0 s' -> step_rel prog gd s' (Halt s') -> VMC.Refine.Sim.accu_ok prog gd s0 ->
  Repr.repr_state acc_pc fw m σ0 s0 -> repr_gd acc_pc fw gd gdp m (Model.st_heap σ0) ->
  relations.rtc (ModelInt63.vm_step_pi prog acc_pc gdp) σ0 σ1 -> Model.final prog σ1 r ->
  exists m', Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw gd gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) (st_accu s') r.
Proof.
move=> Hacc H32 Htc Hs Hh Hok Hload Hgd Hrun Hfin.
exact: (l3_of_l2_halt _ _ _ _ _ _ _ _ _ _ (vm_step_pi_runs_refine acc_pc fw prog gd gdp Hacc H32 Htc)
  Hs Hh Hok Hload Hgd Hrun Hfin).
Qed.

End L3.

(** ** Applying a closure: [apply_varray] / [apply_arguments] *)

Lemma apply_ok_ne {G} f vs v : apply_ok G f vs v -> vs <> [].
Proof. by case=> // ρ n b vs1 vs2 v1 v' Hne _ _ _ _ E; apply: Hne; case: vs1 E. Qed.

Section Apply.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The function slots the values may hold ([Sim.vr_slot]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
(** The world of the store the run starts with, and the linking
    hypothesis on the global data slots of the constants
    ([const_slotsW]). *)
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation apply_sl := (apply_sl G).

Lemma apply_state_entry stop vf args rest σ :
  apply_state stop vf args rest σ = entry vf vf (args ++ []) (ra_frame stop ++ rest) σ.
Proof. by rw app_nil_r. Qed.

(** L1 → L2: if [f] applied to [vs] gives [v] in L1 without inspecting a
    slot ([apply_sl]; [apply_ok] when there is none: the block arities of
    matches agree, see Compile/Sim.v), then the machine started by
    [apply_varray wf ws] on L2 values related to [f] and [vs] in the
    world [W], with a store [σ] that satisfies the invariant of [W],
    reaches STOP (the frame pushed by [push_ra stop]) with an accumulator
    related to [v] in a world [W'] that extends [W], and a store that
    satisfies the invariant of [W']. *)
Theorem apply_reentry_sl f vs v wf ws stop rest σ :
  apply_sl sl f vs v -> vrel W f wf -> Forall2 (vrel W) vs ws -> store_inv W σ ->
  stop_at c stop ->
  exists W' s', wle W W' /\ star c gd (apply_state stop wf ws rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrel W' v (st_accu s') /\ store_inv W' (st_store s').
Proof.
move=> Happ Hf Hvs Hσ [q Hq].
have Hok := (proj2 (proj2 (eval_sl_ok G sl))) _ _ _ Happ.
have Hne := apply_ok_ne _ _ _ Hok.
have Hwne : ws ++ [] <> [].
  rw app_nil_r => E; subst ws; apply: Hne; apply/length_zero_iff_nil.
  exact: Forall2_length Hvs.
have [s Hn] := norm_entry ge c gd lpos ak sl G W f wf wf (ws ++ []) (Cpos stop) val_unit 0 rest σ Hf
  (apply_ok_fun _ _ _ _ Hok) Hwne Hσ.
have [W' [w [s' [HW [Hs [Hvw Hd]]]]]] :=
  (proj1 (proj2 (proj2 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)))) _ _ _ Happ W (wle_refl W) wf ws []
  (Cpos stop) val_unit 0 rest wf σ s (or_introl Hf) Hvs (fun H => False_ind _ (H erefl)) Hσ Hn.
case: Hd => Es' Hσ'.
exists W', s'; split => //.
split; first by rw apply_state_entry; exact: star_trans (norm_star _ _ _ _ Hn) Hs.
by rw Es'; split; first by apply: SR_stop; exact: Hq.
Qed.

(** The run is a run of the simulation ([Dyn.gstar]). *)
Lemma apply_reentry_gs f vs v wf ws stop rest σ :
  apply_sl sl f vs v -> vrel W f wf -> Forall2 (vrel W) vs ws -> store_inv W σ ->
  stop_at c stop ->
  exists s', Dyn.gstar (off:=0) c gd (apply_state stop wf ws rest σ) s' /\ step_rel c gd s' (Halt s').
Proof.
move=> Happ Hf Hvs Hσ [q Hq].
have Hok := (proj2 (proj2 (eval_sl_ok G sl))) _ _ _ Happ.
have Hne := apply_ok_ne _ _ _ Hok.
have Hwne : ws ++ [] <> [].
  rw app_nil_r => E; subst ws; apply: Hne; apply/length_zero_iff_nil.
  exact: Forall2_length Hvs.
have [s Hn] := norm_entry ge c gd lpos ak sl G W f wf wf (ws ++ []) (Cpos stop) val_unit 0 rest σ Hf
  (apply_ok_fun _ _ _ _ Hok) Hwne Hσ.
have [W' [w [s' [HW [Hs [Hvw Hd]]]]]] :=
  (proj1 (proj2 (proj2 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)))) _ _ _ Happ W (wle_refl W) wf ws []
  (Cpos stop) val_unit 0 rest wf σ s (or_introl Hf) Hvs (fun H => False_ind _ (H erefl)) Hσ Hn.
case: Hd => Es' _.
exists s'; split.
  rw apply_state_entry.
  exact: Dyn.gstar_trans (norm_gstar (off:=0) ge c gd lpos ak sl W _ _ _ _ _ _ _ Hf Hn) Hs.
by rw Es'; apply: SR_stop; exact: Hq.
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]
    ([Slice.compile_program_accu_ok]). *)
Lemma apply_reentry_accu_ok f vs v wf ws stop rest σ :
  apply_sl sl f vs v -> vrel W f wf -> Forall2 (vrel W) vs ws -> store_inv W σ ->
  stop_at c stop ->
  VMC.Refine.Sim.accu_ok c gd (apply_state stop wf ws rest σ).
Proof.
move=> Happ Hf Hvs Hσ Hstop.
have [s' [Hs Hh]] := apply_reentry_gs f vs v wf ws stop rest σ Happ Hf Hvs Hσ Hstop.
exact: accu_ok_of_halt Hs Hh.
Qed.

End Apply.

Theorem apply_reentry ge c gd lpos ak G {UB : ctable_univs_bounded G} {GG : ge_global ge} W f vs v wf ws stop rest σ :
  const_slotsW ge c gd lpos ak noslot G W ->
  apply_ok G f vs v -> vrelW ge c gd lpos ak noslot W f wf ->
  Forall2 (vrelW ge c gd lpos ak noslot W) vs ws ->
  store_invW ge c gd lpos ak noslot G W σ -> stop_at c stop ->
  exists W' s', wle W W' /\ star c gd (apply_state stop wf ws rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak noslot W' v (st_accu s') /\
    store_invW ge c gd lpos ak noslot G W' (st_store s').
Proof.
move=> Hcs /((proj2 (proj2 (eval_ok_sl G))) _ _ _) Happ.
exact: (apply_reentry_sl (UB := UB) (GG := GG) ge c gd lpos ak noslot G W Hcs f vs v wf ws stop rest σ Happ).
Qed.

(** ** Applying a closure, at L3 *)

Section ApplyL3.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).

(** L1 → L3: the closure and its arguments come from (runs of) the
    program compiled from [lam] ([vrelW] on its code, global data and
    label positions, in the world of the snapshot [X]); the L3 state [σ0]
    represents the state [apply_varray] starts the interpreter in, with
    the store of [X] ([Hload]), and its heap satisfies the invariant of
    [X] ([Hsnap]: the cells, the global data); if the loop returns [r]
    ([Hrun], [Hfinal]), then [r] represents, in a snapshot [X'] of the
    final heap whose world extends the one of [X], an L2 value related to
    the L1 result [v]. *)
Theorem apply_reentry_sl_l3 sl lam gdp X f vs v wf ws stop rest σ0 σ1 r
    (P := compile_program ge lam)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp sl X (Model.st_heap σ0))
    (Happ : apply_sl G sl f vs v)
    (Hf : vrelP (sn_W X) f wf) (Hvs : Forall2 (vrelP (sn_W X)) vs ws)
    (Hstop : stop_at (pg_code P) stop)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0 (apply_state stop wf ws rest (sn_sto X)))
    (Hrun : relations.rtc (ModelInt63.vm_step_pi (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp sl X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ G
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  apply_reentry_sl (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs f vs v wf ws stop rest (sn_sto X) Happ Hf Hvs Hsto
    Hstop.
have Hok := apply_reentry_accu_ok (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs f vs v wf ws stop rest (sn_sto X)
  Happ Hf Hvs Hsto Hstop.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hprog_acc Hprog_int32
  (compile_program_tailcall ge Hgdc lam) Hs Hh Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hsnap) Hrun Hfinal.
exists (mk_snap W' (st_store s') m'), (st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw G lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

Theorem apply_reentry_l3 lam gdp X f vs v wf ws stop rest σ0 σ1 r
    (P := compile_program ge lam)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp noslot X (Model.st_heap σ0))
    (Happ : apply_ok G f vs v)
    (Hf : vrelP (sn_W X) f wf) (Hvs : Forall2 (vrelP (sn_W X)) vs ws)
    (Hstop : stop_at (pg_code P) stop)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0 (apply_state stop wf ws rest (sn_sto X)))
    (Hrun : relations.rtc (ModelInt63.vm_step_pi (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp noslot X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
exact: (apply_reentry_sl_l3 noslot lam gdp X f vs v wf ws stop rest σ0 σ1 r Hsnap
  ((proj2 (proj2 (eval_ok_sl G))) _ _ _ Happ) Hf Hvs Hstop Hprog_acc Hprog_int32 Hload Hrun
  Hfinal).
Qed.

End ApplyL3.

End PrimTable.
