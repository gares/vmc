(** * The conversion test with its re-entries backed by machine runs

    [Conv.conv_val] (the L1 model of [Vconv.conv_val]) has three kinds of
    re-entry premises: [apply] (in [cw_eta] and [cf_fun]: [Vm.apply_whd],
    [Vm.decompose_vfun2]), [eval] of the return-type code ([cs_switch]:
    [Vm.type_of_switch]) and [run_switch] ([cb_cons]:
    [Vm.branch_of_switch]). [conv_val_with A E B] is the same relation with
    those premises replaced by [A], [E] and [B]; [conv_val] is
    [conv_val_with apply eval run_switch] ([conv_with_conv]).

    [conv_val_m] instantiates them with an L1 run that the VM can carry
    out ([apply_ok], [eval_ok], [run_switch_ok]: the block arities agree)
    together with the fact that every C run of the corresponding re-entry
    returns a word reading as that result ([machine_apply],
    [machine_type], [machine_branch]): for any program the values come
    from (compiled from some [lam], related by [vrel]/[arel]), any L3 state
    representing the state vm.ml starts the interpreter in
    ([apply_state], [type_state], [branch_state], Main/Reentry.v), with
    the global data loaded, any run of [vm_step_full] to a final state
    returns a word that represents an L2 value related to the L1 result.

    - [conv_m_conv]: [conv_val_m] implies [conv_val] (so
      [vm_conv_sound_m], the main theorem with [conv_val_m] as the
      comparison, follows from [Main.vm_conv_sound]);
    - [conv_ok_m]: a comparison whose re-entries are [_ok] runs
      ([conv_val_ok]) is a [conv_val_m] comparison: every re-entry is
      backed by machine runs ([apply_reentry_l3], [type_reentry_l3],
      [branch_reentry_l3]).

    What [conv_val_m] does not model: the comparison of two fixpoints
    ([Conv.conv_fix], rules [cw_fix] and [cs_fix]) has no counterpart in
    [conv_val_with], so [conv_val_m] never compares fixpoints (it is a
    sub-relation of [conv_val], which is all [conv_m_conv] needs): its
    re-entries are not backed by machine runs yet, since the bodies
    [Vm.reduce_fix] builds ([mk_fix_body]) are closures over a copy of the
    block whose code pointers are [MAKEACCU] fragments (the functions as
    fresh variables), an instruction L2 does not model (PLAN.md, strong
    reduction), and the type codes run in the block's environment, a
    re-entry state not modelled in Reentry.v. The re-entry of eta on a
    fixpoint ([apply_whd] on [Vfix]) is [apply_state] as for closures
    (9.3.1's [fix_self] is the fixpoint itself, Sim.v's [entry]). Also,
    the comparison itself is still the
    L1 relation on L1 values (part 1 of the gap, PLAN.md: an L3 model of
    [vconv.ml] on words refining it), and the machine states of the
    re-entries are related to the values compared only through
    [repr_state] (the L3 loading of [apply_state] etc. from the words the
    previous runs returned is a hypothesis of [machine_*]). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From VMC.Spec Require Import ConvEta.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Main Require Import Slice Reentry ReentrySwitch Main.
From VMC.Lambda Require Import Syntax Translate Optimize Eval Conv VmInv.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Conversion with abstract re-entries *)

Section With.
Context {cf : checker_flags} (Σ : global_env_ext).
Variables (A : value -> list value -> value -> Prop) (E : env -> lambda -> value -> Prop)
  (B : env -> lam_branches -> value -> value -> Prop).

Inductive conv_val_with : nat -> value -> value -> Prop :=
| cvw_whd k v1 v2 :
    conv_whd_with k v1 v2 -> conv_val_with k v1 v2

with conv_whd_with : nat -> value -> value -> Prop :=
| cww_prod k vd1 vc1 vd2 vc2 :
    conv_val_with k vd1 vd2 -> conv_fun_with k vc1 vc2 ->
    conv_whd_with k (Vblock 0 [vd1; vc1]) (Vblock 0 [vd2; vc2])
| cww_fun k ρ1 n1 b1 ρ2 n2 b2 :
    conv_fun_with k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2) ->
    conv_whd_with k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)
| cww_const k tag :
    conv_whd_with k (Vint tag) (Vint tag)
| cww_block k tag vs1 vs2 :
    0 < tag -> conv_args_with k vs1 vs2 ->
    conv_whd_with k (Vblock tag vs1) (Vblock tag vs2)
| cww_accu k a1 args1 a2 args2 h1 stk1 h2 stk2 :
    whd_accu a1 args1 [] = (h1, stk1) -> whd_accu a2 args2 [] = (h2, stk2) ->
    conv_atom_with k h1 stk1 h2 stk2 ->
    conv_whd_with k (Vaccu a1 args1) (Vaccu a2 args2)
| cww_eta k v1 v2 w1 w2 :
    xorb (is_clos v1) (is_clos v2) ->
    A v1 [fresh_var k] w1 -> A v2 [fresh_var k] w2 ->
    conv_val_with (S k) w1 w2 ->
    conv_whd_with k v1 v2

with conv_fun_with : nat -> value -> value -> Prop :=
| cfw_fun k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
    A (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
    A (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
    conv_val_with (k + Nat.min n1 n2) w1 w2 ->
    conv_fun_with k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)

with conv_atom_with : nat -> atom -> list zipper -> atom -> list zipper -> Prop :=
| caw_ind k ind stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack_with k stk1 stk2 ->
    conv_atom_with k (Aind ind) stk1 (Aind ind) stk2
| caw_rel k l stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack_with k stk1 stk2 ->
    conv_atom_with k (Arel l) stk1 (Arel l) stk2
| caw_sort k s1 s2 stk1 stk2 :
    compare_sort Σ Conv s1 s2 ->
    conv_atom_with k (Asort s1) stk1 (Asort s2) stk2

with conv_stack_with : nat -> list zipper -> list zipper -> Prop :=
| csw_nil k : conv_stack_with k [] []
| csw_app k args1 stk1 args2 stk2 :
    conv_args_with k args1 args2 -> conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zapp args1 :: stk1) (Zapp args2 :: stk2)
| csw_switch k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 :
    rtbl Σ ci1 = rtbl Σ ci2 ->
    E ρ1 pt1 vt1 -> E ρ2 pt2 vt2 -> conv_val_with k vt1 vt2 ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 (rtbl Σ ci1) ->
    conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zswitch ci1 ρ1 pt1 brs1 :: stk1) (Zswitch ci2 ρ2 pt2 brs2 :: stk2)

with conv_branches_with : nat -> env -> lam_branches -> env -> lam_branches ->
                          list (nat * nat) -> Prop :=
| cbw_nil k ρ1 brs1 ρ2 brs2 : conv_branches_with k ρ1 brs1 ρ2 brs2 []
| cbw_cons k ρ1 brs1 ρ2 brs2 tag a rt w1 w2 :
    B ρ1 brs1 (branch_arg k tag a) w1 ->
    B ρ2 brs2 (branch_arg k tag a) w2 ->
    conv_val_with (k + a) w1 w2 ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 rt ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 ((tag, a) :: rt)

with conv_args_with : nat -> list value -> list value -> Prop :=
| cargsw_nil k : conv_args_with k [] []
| cargsw_cons k v1 v2 vs1 vs2 :
    conv_val_with k v1 v2 -> conv_args_with k vs1 vs2 ->
    conv_args_with k (v1 :: vs1) (v2 :: vs2).

Scheme conv_val_with_mut := Induction for conv_val_with Sort Prop
  with conv_whd_with_mut := Induction for conv_whd_with Sort Prop
  with conv_fun_with_mut := Induction for conv_fun_with Sort Prop
  with conv_atom_with_mut := Induction for conv_atom_with Sort Prop
  with conv_stack_with_mut := Induction for conv_stack_with Sort Prop
  with conv_branches_with_mut := Induction for conv_branches_with Sort Prop
  with conv_args_with_mut := Induction for conv_args_with Sort Prop.

End With.

Section Mono.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Weakening the re-entry premises. *)
Lemma conv_with_mono A E B A' E' B' k v1 v2 :
  (forall f vs v, A f vs v -> A' f vs v) -> (forall ρ t v, E ρ t v -> E' ρ t v) ->
  (forall ρ brs a v, B ρ brs a v -> B' ρ brs a v) ->
  conv_val_with Σ A E B k v1 v2 -> conv_val_with Σ A' E' B' k v1 v2.
Proof.
move=> HA HE HB.
apply: (conv_val_with_mut Σ A E B (fun k v1 v2 _ => conv_val_with Σ A' E' B' k v1 v2)
  (fun k v1 v2 _ => conv_whd_with Σ A' E' B' k v1 v2)
  (fun k v1 v2 _ => conv_fun_with Σ A' E' B' k v1 v2)
  (fun k h1 s1 h2 s2 _ => conv_atom_with Σ A' E' B' k h1 s1 h2 s2)
  (fun k s1 s2 _ => conv_stack_with Σ A' E' B' k s1 s2)
  (fun k ρ1 b1 ρ2 b2 rt _ => conv_branches_with Σ A' E' B' k ρ1 b1 ρ2 b2 rt)
  (fun k vs1 vs2 _ => conv_args_with Σ A' E' B' k vs1 vs2)).
all: by intros; econstructor; eauto.
Qed.

(** [conv_val] is [conv_val_with apply eval run_switch]. *)
Lemma conv_with_conv k v1 v2 :
  conv_val_with Σ apply eval run_switch k v1 v2 -> conv_val Σ k v1 v2.
Proof.
apply: (conv_val_with_mut Σ apply eval run_switch (fun k v1 v2 _ => conv_val Σ k v1 v2)
  (fun k v1 v2 _ => conv_whd Σ k v1 v2) (fun k v1 v2 _ => conv_fun Σ k v1 v2)
  (fun k h1 s1 h2 s2 _ => conv_atom Σ k h1 s1 h2 s2) (fun k s1 s2 _ => conv_stack Σ k s1 s2)
  (fun k ρ1 b1 ρ2 b2 rt _ => conv_branches Σ k ρ1 b1 ρ2 b2 rt)
  (fun k vs1 vs2 _ => conv_args Σ k vs1 vs2)).
all: by intros; econstructor; eauto.
Qed.

End Mono.

(** ** Re-entries backed by machine runs *)

Section Machine.
Variable (ge : glob_env).

(** Every C run of [apply_varray wf ws] ([apply_state]), for L2 values
    related to [f] and [vs] in any compiled program, returns a word that
    reads as [v]. *)
Definition machine_apply (f : value) (vs : list value) (v : value) : Prop :=
  forall ak acc_pc fw lam gdp wf ws stop rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := Sim.vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot in
    vrelP f wf -> Forall2 vrelP vs ws -> stop_at (pg_code P) stop ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw σ0 (apply_state stop wf ws rest) ->
    repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0) ->
    relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    exists w, Repr.repr_val acc_pc fw (Model.st_heap σ1) w r /\ vrelP v w.

(** Every C run of [type_of_switch] on a switch accumulator of a match
    with environment [ρ] and return-type code [pt] returns a word that
    reads as [v]. *)
Definition machine_type (ρ : env) (pt : lambda) (v : value) : Prop :=
  forall acc ci brs ak acc_pc fw lam gdp wacc z sw rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := Sim.vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot in
    Sim.arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (Aswitch acc ci ρ pt brs)
      (Values.Vblock Values.atom_switch_tag [wacc; z]) ->
    vswitch_of z = Some sw ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw σ0 (type_state sw rest) ->
    repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0) ->
    relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    exists w, Repr.repr_val acc_pc fw (Model.st_heap σ1) w r /\ vrelP v w.

(** Every C run of [apply_switch] on a switch accumulator of a match with
    environment [ρ] and branches [brs], with an argument related to [a],
    returns a word that reads as [v]. *)
Definition machine_branch (ρ : env) (brs : lam_branches) (a v : value) : Prop :=
  forall acc ci pt ak acc_pc fw lam gdp wacc z sw tc stop popstop warg rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := Sim.vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot in
    Sim.arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (Aswitch acc ci ρ pt brs)
      (Values.Vblock Values.atom_switch_tag [wacc; z]) ->
    vswitch_of z = Some sw -> Machine.is_tailrec_switch (sw_annot sw) = Some tc ->
    stop_at (pg_code P) stop -> popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|) ->
    vrelP a warg ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw σ0 (branch_state stop popstop sw tc warg rest) ->
    repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0) ->
    relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    exists w, Repr.repr_val acc_pc fw (Model.st_heap σ1) w r /\ vrelP v w.

Lemma machine_apply_of_ok f vs v : apply_ok f vs v -> machine_apply f vs v.
Proof.
move=> Happ ak acc_pc fw lam gdp wf ws stop rest σ0 σ1 r P vrelP Hf Hvs Hstop Hacc H32 Hload Hgd
  Hrun Hfin.
exact: apply_reentry_l3 Happ Hf Hvs Hstop Hacc H32 Hload Hgd Hrun Hfin.
Qed.

Lemma machine_type_of_ok ρ pt v : eval_ok ρ pt v -> machine_type ρ pt v.
Proof.
move=> Hev acc ci brs ak acc_pc fw lam gdp wacc z sw rest σ0 σ1 r P vrelP Har Hz Hacc H32 Hload
  Hgd Hrun Hfin.
exact: type_reentry_l3 Har Hz Hev Hacc H32 Hload Hgd Hrun Hfin.
Qed.

Lemma machine_branch_of_ok ρ brs a v : run_switch_ok ρ brs a v -> machine_branch ρ brs a v.
Proof.
move=> Hrs acc ci pt ak acc_pc fw lam gdp wacc z sw tc stop popstop warg rest σ0 σ1 r P vrelP
  Har Hz Htc Hstop Hpop Ha Hacc H32 Hload Hgd Hrun Hfin.
exact: branch_reentry_l3 Har Hz Htc Hstop Hpop Hrs Ha Hacc H32 Hload Hgd Hrun Hfin.
Qed.

Lemma run_switch_of_ok ρ brs a v : run_switch_ok ρ brs a v -> run_switch ρ brs a v.
Proof.
case=> [tag b w Hb He|tag vs ids b w Ht Hb _ He].
- exact: rs_int Hb (eval_ok_eval.1 _ _ _ He).
- exact: rs_block Ht Hb (eval_ok_eval.1 _ _ _ He).
Qed.

Context {cf : checker_flags} (Σ : global_env_ext).

(** The comparison whose re-entries the VM can carry out ([_ok]). *)
Definition conv_val_ok : nat -> value -> value -> Prop :=
  conv_val_with Σ apply_ok eval_ok run_switch_ok.

(** The comparison whose re-entries are backed by C runs. *)
Definition conv_val_m : nat -> value -> value -> Prop :=
  conv_val_with Σ (fun f vs v => apply_ok f vs v /\ machine_apply f vs v)
    (fun ρ t v => eval_ok ρ t v /\ machine_type ρ t v)
    (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ρ brs a v).

Theorem conv_m_conv k v1 v2 : conv_val_m k v1 v2 -> conv_val Σ k v1 v2.
Proof.
move=> H; apply: conv_with_conv; apply: (conv_with_mono _ _ _ _ _ _ _ _ _ _ _ _ _ H).
- by move=> f vs v [/(eval_ok_eval.2.2)].
- by move=> ρ t v [/(eval_ok_eval.1)].
- by move=> ρ brs a v [/run_switch_of_ok].
Qed.

Theorem conv_ok_m k v1 v2 : conv_val_ok k v1 v2 -> conv_val_m k v1 v2.
Proof.
apply: conv_with_mono.
- by move=> f vs v H; split; last exact: machine_apply_of_ok.
- by move=> ρ t v H; split; last exact: machine_type_of_ok.
- by move=> ρ brs a v H; split; last exact: machine_branch_of_ok.
Qed.

End Machine.

(** ** The main theorem with the comparison's re-entries as C runs

    [Main.vm_conv_sound] with [Hconv] stated on [conv_val_m]. *)
Section VMConvM.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Variable (ge : glob_env).
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound_m Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2, eval (rel_env #|Γ|) l1 v1 -> eval (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val_m ge Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound Σ wfΣ ge R HR Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hprog_acc1 Hprog_acc2
  Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 He1 He2 Hr1 Hr2 => conv_m_conv ge Σ _ _ _ (Hconv v1 v2 He1 He2 Hr1 Hr2))).
Qed.

End VMConvM.

(** [vm_conv_sound_m] for two terms with convertible types ([VmInv.R_vm],
    as [Main.vm_conv_sound_typed]). *)
Section VMConvMTyped.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Variable (ge : glob_env).
Context (Hmono : mono_inds Σ) (Heta : eta_meta Σ).

Theorem vm_conv_sound_m_typed Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (Htrans1 : vm_lambda_of_term Σ t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2, eval (rel_env #|Γ|) l1 v1 -> eval (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val_m ge Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound_m Σ wfΣ ge (R_vm Σ) (R_vm_vm_inv Σ wfΣ Hmono Heta) Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  (R_vm_same_type Σ Γ t1 t2 T1 T2 Hty1 Hty2 HT) Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End VMConvMTyped.
