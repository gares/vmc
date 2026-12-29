(** * Re-entries into a block of fixpoints: the types ([Vm.reduce_fix])

    [Vconv.conv_fix] (vconv.ml:204-212) compares two blocks of fixpoints
    with [Vm.reduce_fix] (vm.ml:89-97), which runs the code of the type of
    each function: [interprete c crazy_val et 0], where [c] is the code
    pointer of the type in the type vector of the block (the last field
    of the block, [fix_types]) and [et = fix_env fb] the last function of
    the block ([rocq_last_fix], rocq_values.c:73-75), whose environment
    holds the free variables of the block. The types are compiled in
    [comp_env_fix_type] (free variables only, vmbytegen.ml:212-221) and end
    with STOP ([Kstop], vmbytegen.ml:651-656).

    [fixtype_reentry]: L1 → L2, if the type of the function [j] evaluates
    to [v] in the environment [ρ] of the block (inspecting no slot,
    [eval_sl]), the machine started by
    [reduce_fix] reaches STOP with an accumulator related to [v];
    [fixtype_reentry_l3]: the same for the runs of the C loop, as
    [ReentrySwitch.type_reentry_l3].

    The bodies ([mk_fix_body], vmvalues.ml:558-569) are closures over a
    copy of the block whose code pointers are [MAKEACCU] fragments: their
    runs are [Reentry.apply_reentry_sl] on [Sim.vr_fix_body]
    ([ConvM.fix_body_vrel]). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Main Require Import Slice VrelMono Reentry.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

Module L := VMC.Lambda.Eval.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.


(** [Vm.reduce_fix]'s run of the type code [tc] in the environment [et]
    (vm.ml:93-95): accumulator [crazy_val], no extra argument, the stack
    [rest] below (empty when [Vconv] calls it). *)
Definition fixtype_state (tc : codeptr) (et : value) (rest : stack) (σ : store) : state :=
  mkState tc rest crazy_val et 0 σ.

Section Fix.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The function slots the values may hold ([Sim.vr_slot]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants, the world of the store the
    runs start with, and the linking hypothesis in that world. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl W).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation star := (star c gd).
#[local] Abbreviation eval_sl := (eval_sl G).

Lemma wf_fix_type md n i defs j d :
  wf_lamM md n (Lfix i defs) -> nth_error defs j = Some d -> wf_lamM md n (lf_type d).
Proof.
move=> /= /andP [/andP [_ /forallb_forall H] _] Hd.
by have /andP [Ht _] := H _ (nth_error_In _ _ Hd).
Qed.

(** L1 → L2 for the type of the function [j] of a block of fixpoints
    whose free variables [ρ] are represented by [fvs] (the data of
    [vr_fix], [vr_fix_partial], [vr_fix_grab], [ar_fix]). *)
(** The run is a run of the simulation ([Dyn.gstar]). *)
Lemma fixtype_reentry_gs md ρ defs i lbls tcs FVT fvs j d tc v rest σ :
  fix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl sl ρ (lf_type d) v ->
  store_inv W σ ->
  exists W' s', wle W W' /\
    Dyn.gstar (off:=0) c gd (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> [Hlen [[Hj1 _] [_ Htys]]] Hmo Hwf HFV Huf Hd Htc Hev Hσ.
have [tl [st1 [tcode [st2 [mx [Htl [Ok1 [[Hpre Hfuns] [Ec Hpl]]]]]]]]] := Htys _ _ Hd.
rw Htc in Htl; case: Htl => ->.
set R := mkRegs rest crazy_val (fixv lpos lbls fvs tcs (#|defs| - 1)) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Hn : 0 < #|lbls|.
{ rw Hlen. have : j < #|defs| by apply/nth_error_Some; rw Hd. lia. }
have Henv : env_relW (off:=0) ge c gd lpos ak sl W ρ comp_env_fix_type 0 FVT R.
{ split; first by rw /=; lia.
  split; first by move=> ? /= /Nat.nlt_0_r.
  split; first by move=> j0 /= /Nat.nlt_0_r.
  split.
    move=> q j0 Hq; split; first exact: Hj1 Hq.
    have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
    exists v0, w0; split; first by rw /=.
    split=> //. rw /R; cbn [r_env]; rw -Hlen (fixv_field_env lpos ak sl) // nth_error_app1 //.
    exact: nth_error_Some_length Hw0.
  split => // q /Huf [ι [Ei Hw0]]; exists ι; split => //.
  rw /R; cbn [r_env offset comp_env_fix_type]; rw -Hlen (fixv_field_env lpos ak sl) // nth_error_app1 //.
  exact: nth_error_Some_length Hw0. }
have := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W (wle_refl W) md comp_env_fix_type 0
  [Kstop] tcode st1 st2 FVT 0 s1 R Hmo
  (wf_fix_type _ _ _ _ _ _ Hwf Hd) Ec Ok1 Hpre Hfuns cenv_ok_fix_type Hm1 Henv Hσ ltac:(rw /=; lia)
  (tail_ret_none [Kstop] 0 erefl).
rw /PostW /= => -[W' [w [s' [HW [Hs' [Hvw [Hσ' Hm']]]]]]].
have [q [Es [Hd' _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm' erefl erefl erefl.
exists W', s'; split => //.
split; first exact: Dyn.gstar_trans Hs1 Hs'.
by rw Es; split; first by apply: SR_stop; exact: Hd'.
Qed.

Theorem fixtype_reentry md ρ defs i lbls tcs FVT fvs j d tc v rest σ :
  fix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl sl ρ (lf_type d) v ->
  store_inv W σ ->
  exists W' s', wle W W' /\
    star (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> H1 H2 H3 H4 H5 H6 H7 H8 H9.
have [W' [s' [HW [Hs H]]]] := fixtype_reentry_gs md ρ defs i lbls tcs FVT fvs j d tc v rest σ H1 H2 H3 H4 H5 H6 H7 H8 H9.
by exists W', s'; split => //; split; first exact: Dyn.gstar_star Hs.
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]
    ([Slice.compile_program_accu_ok]). *)
Lemma fixtype_reentry_accu_ok md ρ defs i lbls tcs FVT fvs j d tc v rest σ :
  fix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl sl ρ (lf_type d) v ->
  store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest σ).
Proof.
move=> H1 H2 H3 H4 H5 H6 H7 H8 H9.
have [W' [s' [_ [Hs [Hh _]]]]] := fixtype_reentry_gs md ρ defs i lbls tcs FVT fvs j d tc v rest σ
  H1 H2 H3 H4 H5 H6 H7 H8 H9.
exact: accu_ok_of_halt Hs Hh.
Qed.

(** ** The types of a block of cofixpoints ([Vm.reduce_cofix])

    [Vm.reduce_cofix] runs the type of the cofixpoint [j] in the
    environment of the closure of a body of the block ([Sim.cofix_clos]:
    the accumulators of the block, cells of the store, then the free
    variables and the type vector). *)

Lemma wf_cofix_type md n i defs j ty bd :
  wf_lamM md n (Lcofix i defs) -> nth_error defs j = Some (ty, bd) -> wf_lamM md n ty.
Proof.
move=> /= /andP [_ /forallb_forall H] Hd.
by have /andP [Ht _] := H _ (nth_error_In _ _ Hd).
Qed.

(** The run is a run of the simulation ([Dyn.gstar]). *)
Lemma cofixtype_reentry_gs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs j = Some tc -> eval_sl sl ρ ty v ->
  store_inv W σ ->
  exists W' s', wle W W' /\
    Dyn.gstar (off:=0) c gd (fixtype_state tc (cofix_clos lpos #|defs| l0 fvs tcs lb) rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> [Hlen [Hj1 [_ Htys]]] Hmo Hwf HFV Huf Hd Htc Hev Hσ.
have [tl [st1 [tcode [st2 [mx [Htl [Ok1 [[Hpre Hfuns] [Ec Hpl]]]]]]]]] := Htys _ _ _ Hd.
rw Htc in Htl; case: Htl => ->.
set R := mkRegs rest crazy_val (cofix_clos lpos #|defs| l0 fvs tcs lb) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Henv : env_relW (off:=0) ge c gd lpos ak sl W ρ (comp_env_cofix_type #|defs|) 0 FVT R.
{ split; first by rw /=; lia.
  split; first by move=> ? /= /Nat.nlt_0_r.
  split; first by move=> j0 /= /Nat.nlt_0_r.
  split.
    move=> q j0 Hq; split; first exact: Hj1 Hq.
    have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
    exists v0, w0; split; first by rw /=.
    split=> //. rw /R /cofix_clos; cbn [r_env field offset comp_env_cofix_type Nat.add].
    have E : #|map Vref (seq l0 #|defs|)| = #|defs| by rw length_map length_seq.
    rw nth_error_app2 E; try lia.
    rw (_ : #|defs| + q - #|defs| = q); try lia.
    by rw nth_error_app1 //; exact: nth_error_Some_length Hw0.
  split => // q /Huf [ι [Ei Hw0]]; exists ι; split => //.
  rw /R /cofix_clos; cbn [r_env field offset comp_env_cofix_type Nat.add].
  have E : #|map Vref (seq l0 #|defs|)| = #|defs| by rw length_map length_seq.
  rw nth_error_app2 E; try lia.
  rw (_ : #|defs| + q - #|defs| = q); try lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length Hw0. }
have := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W (wle_refl W) md
  (comp_env_cofix_type #|defs|) 0 [Kstop] tcode st1 st2 FVT 0 s1 R Hmo
  (wf_cofix_type _ _ _ _ _ _ _ Hwf Hd) Ec Ok1 Hpre Hfuns (cenv_ok_cofix_type _) Hm1 Henv Hσ
  ltac:(rw /=; lia) (tail_ret_none [Kstop] 0 erefl).
rw /PostW /= => -[W' [w [s' [HW [Hs' [Hvw [Hσ' Hm']]]]]]].
have [q [Es [Hd' _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm' erefl erefl erefl.
exists W', s'; split => //.
split; first exact: Dyn.gstar_trans Hs1 Hs'.
by rw Es; split; first by apply: SR_stop; exact: Hd'.
Qed.

Theorem cofixtype_reentry md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs j = Some tc -> eval_sl sl ρ ty v ->
  store_inv W σ ->
  exists W' s', wle W W' /\
    star (fixtype_state tc (cofix_clos lpos #|defs| l0 fvs tcs lb) rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> H1 H2 H3 H4 H5 H6 H7 H8 H9.
have [W' [s' [HW [Hs H]]]] := cofixtype_reentry_gs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ H1 H2 H3 H4 H5 H6 H7 H8 H9.
by exists W', s'; split => //; split; first exact: Dyn.gstar_star Hs.
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]
    ([Slice.compile_program_accu_ok]). *)
Lemma cofixtype_reentry_accu_ok md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs j = Some tc -> eval_sl sl ρ ty v ->
  store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (fixtype_state tc (cofix_clos lpos #|defs| l0 fvs tcs lb) rest σ).
Proof.
move=> H1 H2 H3 H4 H5 H6 H7 H8 H9.
have [W' [s' [_ [Hs [Hh _]]]]] := cofixtype_reentry_gs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v
  rest σ H1 H2 H3 H4 H5 H6 H7 H8 H9.
exact: accu_ok_of_halt Hs Hh.
Qed.

End Fix.

(** ** The C runs *)

Section L3.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).

(** L1 → L3 for the types of a block of fixpoints: every run of the
    loop from a state representing [fixtype_state], with the store of the
    snapshot [X] in which the block is read, that reaches STOP returns a
    word representing, in a snapshot of the final heap, an L2 value
    related to the type. *)
Theorem fixtype_reentry_l3 sl lam gdp X md ρ defs i lbls tcs FVT fvs j d tc v rest σ0 σ1 r
    (P := compile_program ge lam)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp sl X (Model.st_heap σ0))
    (Hfc : fix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT)
    (Hmo : mode_ok md ρ) (Hwf : wf_lamM md #|ρ| (Lfix i defs))
    (HFV : forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP (sn_W X) v w)
    (Huf : univ_fv ge ρ FVT fvs)
    (Hd : nth_error defs j = Some d) (Htc : nth_error tcs j = Some tc)
    (Hev : eval_sl G sl ρ (lf_type d) v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0
               (fixtype_state tc (fixv (prog_lpos ge lam) lbls fvs tcs (#|defs| - 1)) rest
                  (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp sl X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ G
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  fixtype_reentry (UB := UB) ge _ _ _ ak sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs j d tc v rest (sn_sto X)
    Hfc Hmo Hwf HFV Huf Hd Htc Hev Hsto.
have Hok := fixtype_reentry_accu_ok (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs j d tc v
  rest (sn_sto X) Hfc Hmo Hwf HFV Huf Hd Htc Hev Hsto.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hprog_acc Hprog_int32
  (compile_program_tailcall ge Hgdc lam) Hs Hh Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hsnap) Hrun Hfinal.
exists (mk_snap W' (st_store s') m'), (st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw G lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

(** L1 → L3 for the types of a block of cofixpoints, as
    [fixtype_reentry_l3]: the environment is the closure of a body of the
    block. *)
Theorem cofixtype_reentry_l3 sl lam gdp X md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ0 σ1 r
    (P := compile_program ge lam)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp sl X (Model.st_heap σ0))
    (Hfc : cofix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT)
    (Hmo : mode_ok md ρ) (Hwf : wf_lamM md #|ρ| (Lcofix i defs))
    (HFV : forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP (sn_W X) v w)
    (Huf : univ_fv ge ρ FVT fvs)
    (Hd : nth_error defs j = Some (ty, bd)) (Htc : nth_error tcs j = Some tc)
    (Hev : eval_sl G sl ρ ty v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0
               (fixtype_state tc (cofix_clos (prog_lpos ge lam) #|defs| l0 fvs tcs lb) rest
                  (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp sl X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ G
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  cofixtype_reentry (UB := UB) ge _ _ _ ak sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc v rest
    (sn_sto X) Hfc Hmo Hwf HFV Huf Hd Htc Hev Hsto.
have Hok := cofixtype_reentry_accu_ok (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs l0 lb
  j ty bd tc v rest (sn_sto X) Hfc Hmo Hwf HFV Huf Hd Htc Hev Hsto.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hprog_acc Hprog_int32
  (compile_program_tailcall ge Hgdc lam) Hs Hh Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hsnap) Hrun Hfinal.
exists (mk_snap W' (st_store s') m'), (st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw G lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

End L3.

End PrimTable.
