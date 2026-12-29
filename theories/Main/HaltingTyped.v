(** * The halting theorems without the L1 progress hypothesis

    The [_halting] theorems of Halting.v assume L1 progress
    ([Hsafe : ~ wrong ρ lam]). For the code the VM runs
    ([vm_lambda_of_term]) of a well-typed term it follows from typing
    (Compile/Progress.v): [vm_not_wrong] in the environment of the free
    variables of the context ([rel_env #|Γ|]), [vm_not_wrong_nil] in the
    empty environment, [not_wrong_typed] in an environment denoting a
    substitution (with the scoping [codeok] and the fixpoint invariant
    [fixok] of its values as hypotheses). The theorems below are the
    [_halting] theorems with [Hsafe] derived:
    - [slice_theorem_co_halting_typed], [slice_theorem_full_halting_typed]
      (the runs of [vm_step_full]), [slice_closed_co_halting_typed];
    - [vm_conv_sound_halting_typed], [vm_conv_sound_closed_halting_typed],
      [vm_conv_sound_m_halting_typed]: each compared term is well typed in a
      context of the length of [Γ] ([vm_inv]'s [inv_wt]); as the originals,
      they take a conversion problem [pb] and conclude [pbηp pb]. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICReduction
  PCUICTyping.
From VMC.Spec Require Import ConvEta CumulEta.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack Progress.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect
  ConvLift Conv Ctable CtableSound.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Refine Require Sim SimSwitch.
From VMC.Main Require Import Slice Main ConvM Halting.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** The slice theorem *)

Section SliceHaltingTyped.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).
Let Hcc := ccode_soundness Σ wfΣ.
Let Halias := ccode_alias_ok Σ wfΣ.
Let Hccons := ccode_consts Σ wfΣ HPT.

(** [slice_theorem_co_halting] without [Hsafe1]: the values of [ρ] have
    scoped code ([Hcode]) and no over-applied fixpoint ([Hfix]). *)
Theorem slice_theorem_co_halting_typed gdp t σ T lam ρ sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hcode : forallb codeok ρ)
    (Hfix : forallb (fixok (ccode Σ)) ρ)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) ρ lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
pose proof (not_wrong_typed Σ wfΣ HPT Hcc Hccons Hmk Γ ρ lam t σ T (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans)
  Hsubst (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Htyped) (wf_lam_closedL _ _ Hwf_lam) (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Htrans) Hcode Hfix) as Hsafe1.
exact: (slice_theorem_co_halting Σ wfΣ Γ Hmk HPT ge ak acc_pc fw Hgdc gdp t σ T lam ρ sp a envv x W sto m σ0
  σ1 r Htrans Hsubst Htyped Hwf_lam Hsafe1 Hfv Hcs Hsto Hprog_acc Hprog_int32 Hload Hgd Hrun Hfinal).
Qed.

(** The same for the runs of [vm_step_full] that never reach the adoption
    of a literal ([Hadopt]). *)
Theorem slice_theorem_full_halting_typed gdp t σ T lam ρ sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hcode : forallb codeok ρ)
    (Hfix : forallb (fixok (ccode Σ)) ρ)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hadopt : VMC.Refine.Sim.adopt_free (pg_code P) (Model.vm_step_full (pg_code P) acc_pc gdp) σ0)
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) ρ lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
pose proof (not_wrong_typed Σ wfΣ HPT Hcc Hccons Hmk Γ ρ lam t σ T (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans)
  Hsubst (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Htyped) (wf_lam_closedL _ _ Hwf_lam) (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Htrans) Hcode Hfix) as Hsafe1.
exact: (slice_theorem_full_halting Σ wfΣ Γ Hmk HPT ge ak acc_pc fw Hgdc gdp t σ T lam ρ sp a envv x W sto m σ0
  σ1 r Htrans Hsubst Htyped Hwf_lam Hsafe1 Hfv Hcs Hsto Hprog_acc Hprog_int32 Hload Hgd Hadopt Hrun Hfinal).
Qed.

(** [slice_closed_co_halting] without [Hsafe1]. *)
Corollary slice_closed_co_halting_typed gdp t T lam sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) [] lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
pose proof (vm_not_wrong_nil Σ wfΣ HPT Hcc Hccons Halias Hmk Γ t T lam Htrans Htyped
  (wf_lam_closedL _ _ Hwf_lam) (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Htrans)) as Hsafe1.
exact: (slice_closed_co_halting Σ wfΣ Γ Hmk HPT ge ak acc_pc fw Hgdc gdp t T lam sp a envv x W sto m σ0
  σ1 r Htrans Htyped Hwf_lam Hsafe1 Hprog_acc Hprog_int32 Hcs Hsto Hload Hgd Hrun Hfinal).
Qed.

End SliceHaltingTyped.

(** ** The main theorems *)

Section VMConvHaltingTyped.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Hypotheses (Hgdc1 : const_gd_ok ge1) (Hgdc2 : const_gd_ok ge2).
Let Hcc := ccode_soundness Σ wfΣ.
Let Halias := ccode_alias_ok Σ wfΣ.
Let Hccons := ccode_consts Σ wfΣ HPT.
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

(** Each side of a comparison does not go wrong. *)
Lemma vm_inv_not_wrong Γ t1 t2 l1 l2 :
  R Γ t1 t2 -> vm_lambda_of_term Σ (ccode Σ) t1 = Some l1 -> vm_lambda_of_term Σ (ccode Σ) t2 = Some l2 ->
  ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l1 /\ ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l2.
Proof.
move=> HR12 Ht1 Ht2.
have [[Γ1 [Hlb1 [T1 HT1]]] [Γ2 [Hlb2 [T2 HT2]]]] := inv_wt _ _ HR _ _ _ HR12.
split.
- rw -(ctx_lb_length _ _ Hlb1).
  exact: (vm_not_wrong_x Σ wfΣ HPT Hcc Hccons Halias Hmk Γ1 _ _ _ Ht1 HT1 (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Ht1)).
- rw -(ctx_lb_length _ _ Hlb2).
  exact: (vm_not_wrong_x Σ wfΣ HPT Hcc Hccons Halias Hmk Γ2 _ _ _ Ht2 HT2 (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Ht2)).
Qed.

(** [vm_conv_sound_halting] without [Hsafe1] and [Hsafe2]. *)
Theorem vm_conv_sound_halting_typed pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
have [Hsafe1 Hsafe2] := vm_inv_not_wrong _ _ _ _ _ HR12 Htrans1 Htrans2.
exact: (vm_conv_sound_halting Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hsafe1 Hsafe2 Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2
  Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

(** [vm_conv_sound_closed_halting] without [Hsafe1] and [Hsafe2]. *)
Corollary vm_conv_sound_closed_halting_typed pb t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R [] t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam 0 l1) (Hwf2 : wf_lam 0 l2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2, eval (ccode Σ) [] l1 v1 -> eval (ccode Σ) [] l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val Σ pb 0 v1 v2) :
  ∥ pbηp pb Σ [] t1 t2 ∥.
Proof.
have [Hsafe1 Hsafe2] := vm_inv_not_wrong _ _ _ _ _ HR12 Htrans1 Htrans2.
exact: (vm_conv_sound_closed_halting Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hsafe1 Hsafe2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2
  Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

(** [vm_conv_sound_m_halting] without [Hsafe1] and [Hsafe2]. *)
Theorem vm_conv_sound_m_halting_typed pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val_m ge1 Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
have [Hsafe1 Hsafe2] := vm_inv_not_wrong _ _ _ _ _ HR12 Htrans1 Htrans2.
exact: (vm_conv_sound_m_halting Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hsafe1 Hsafe2 Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2
  Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End VMConvHaltingTyped.

End PrimTable.
