(** * Subject reduction for the extended system (first part)

    [sr_red1x]: a step of the extended reduction ([RewRules.red1x])
    preserves the extended typing ([RewTyping.typing_x]); [sr_redx] for
    [redx]; [rew_sr_of_residue] builds the record [RewMeta.rew_sr]. This
    is MetaRocq's [PCUICSR.sr_red1] for [red1x]. The cases not proved yet
    are explicit hypotheses ([sr_residue]: one per case), so that the
    file has no [Admitted] and the residue is exact.

    ** Structure of the proof

    [red1x] is a MetaRocq step ([red1]), a rule step at the head, or a
    step under a [PCUICPosition] stack. The proof is by induction on the
    reduction, with the typing inverted at each node (the inversions of
    RewTypingInv.v, instantiated with the declarative [cumulSpecx]), as
    MetaRocq's proof inverts the typing at each case:
    - a MetaRocq step: induction on [red1] ([red1_ind_all]); the head
      cases ([sr_beta], [sr_zeta], [sr_rel], [sr_delta]) and the
      congruences;
    - a rule step: the type preservation of the rules
      ([RewTyping.rew_rules_typed]);
    - a step under a stack: one congruence per stack frame
      ([sr_fill_hole], [sr_zipc]), the same congruences as for [red1]
      (the list positions are [OnOne2] instances).
    A congruence takes the step and the property of the step
    ([SRstep]: the reduction, for the conversion of the types and of the
    contexts, and [SRs], subject reduction for it). The binder cases use
    context conversion (RewMetaCtxConv.v), hence the guard hypothesis
    [guard_context_cumulativity_x]. The type of the reduct is converted
    back by the declarative [cumulSpecx] (transitivity is a rule, under
    scoping premises); a substitution of a convertible argument
    ([convx_subst10]) is a beta-expansion on both sides.

    ** What is assumed

    - [MB : rew_meta R]: [rm_ok] and [rm_guard], through the lemmas of
      RewMetaProved.v: [rmb_validity], [rmb_cumul_ws] (in the
      beta case, through [rmb_cumul_ws_typed], to use the injectivity of
      products [rmb_Prod_Prod_inv]), and the guard axiom [rg_guard_inst]
      (substitution, [rmb_substitution1]);
    - [rew_rules_typed R]: the rule case;
    - [guard_context_cumulativity_x] (RewMetaCtxConv.v);
    - [sr_residue Σ]: the cases not proved (below). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosedTyp PCUICOnOne.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaValidity RewMetaProved
  RewMetaCtxConv.

Set Default Goal Selector "!".

(** ** The statement and the cases left *)

Section Defs.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

(** Subject reduction for one pair of terms. *)
Definition SRs Γ t u : Type := forall T, Σ ;;; Γ |-x t : T -> Σ ;;; Γ |-x u : T.

(** A step with its subject reduction. *)
Definition SRstep Γ t u : Type := ((Σ ;;; Γ |- t ⇝x u) × SRs Γ t u)%type.

(** Head reductions of MetaRocq that are not proved: they need
    PCUICInductiveInversion / PCUICInductives / PCUICSpine material
    (the typing of the branches and of the constructor arguments) and
    the unfolding lemmas of fixpoints (MetaRocq's [sr_red1] cases
    "iota", "fix", "cofix", "proj"). *)
Definition sr_iota_hyp := forall Γ ci c u args p brs br,
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  SRs Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
    (iota_red ci.(ci_npar) p args br).

Definition sr_fix_hyp := forall Γ mfix idx args narg fn,
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args = true ->
  SRs Γ (mkApps (tFix mfix idx) args) (mkApps fn args).

Definition sr_cofix_case_hyp := forall Γ ci p mfix idx args narg fn brs,
  unfold_cofix mfix idx = Some (narg, fn) ->
  SRs Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) (tCase ci p (mkApps fn args) brs).

Definition sr_cofix_proj_hyp := forall Γ p mfix idx args narg fn,
  unfold_cofix mfix idx = Some (narg, fn) ->
  SRs Γ (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args)).

Definition sr_proj_hyp := forall Γ p args u arg,
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  SRs Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg.

(** Congruences that are not proved: a step changes the type of the
    term or the context of other subterms in a way that needs the
    inductive or fixpoint material above (case parameters and return
    type: the predicate context and the branch types; fixpoint types:
    the fixpoint context, [wf_fixpoint] and the guard; arrays: the
    primitive type), or the substitution of a convertible term in the
    type of a projection. *)
Definition sr_case_params_hyp := forall Γ ci p params' c brs,
  OnOne2 (SRstep Γ) p.(pparams) params' ->
  SRs Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).

Definition sr_case_return_hyp := forall Γ ci p preturn' c brs,
  SRstep (Γ ,,, inst_case_predicate_context p) p.(preturn) preturn' ->
  SRs Γ (tCase ci p c brs) (tCase ci (set_preturn p preturn') c brs).

Definition sr_case_brs_hyp := forall Γ ci p c brs brs',
  OnOne2 (fun br br' =>
    on_Trel_eq (SRstep (Γ ,,, inst_case_branch_context p br)) bbody bcontext br br') brs brs' ->
  SRs Γ (tCase ci p c brs) (tCase ci p c brs').

Definition sr_proj_red_hyp := forall Γ p c c',
  SRstep Γ c c' -> SRs Γ (tProj p c) (tProj p c').

Definition sr_fix_ty_hyp := forall Γ mfix0 mfix1 idx,
  OnOne2 (on_Trel_eq (SRstep Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  SRs Γ (tFix mfix0 idx) (tFix mfix1 idx).

Definition sr_fix_body_hyp := forall Γ mfix0 mfix1 idx,
  OnOne2 (on_Trel_eq (SRstep (Γ ,,, fix_context mfix0)) dbody
    (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1 ->
  SRs Γ (tFix mfix0 idx) (tFix mfix1 idx).

Definition sr_cofix_ty_hyp := forall Γ mfix0 mfix1 idx,
  OnOne2 (on_Trel_eq (SRstep Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  SRs Γ (tCoFix mfix0 idx) (tCoFix mfix1 idx).

Definition sr_cofix_body_hyp := forall Γ mfix0 mfix1 idx,
  OnOne2 (on_Trel_eq (SRstep (Γ ,,, fix_context mfix0)) dbody
    (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1 ->
  SRs Γ (tCoFix mfix0 idx) (tCoFix mfix1 idx).

Definition sr_array_val_hyp := forall Γ (arr : array_model term) value,
  OnOne2 (SRstep Γ) arr.(array_value) value ->
  SRs Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_value arr value))).

Definition sr_array_def_hyp := forall Γ (arr : array_model term) def,
  SRstep Γ arr.(array_default) def ->
  SRs Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_default arr def))).

Definition sr_array_type_hyp := forall Γ (arr : array_model term) ty,
  SRstep Γ arr.(array_type) ty ->
  SRs Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_type arr ty))).

(** The residue, one field per case. *)
Record sr_residue : Type := {
  srr_iota : sr_iota_hyp;
  srr_fix : sr_fix_hyp;
  srr_cofix_case : sr_cofix_case_hyp;
  srr_cofix_proj : sr_cofix_proj_hyp;
  srr_proj : sr_proj_hyp;
  srr_case_params : sr_case_params_hyp;
  srr_case_return : sr_case_return_hyp;
  srr_case_brs : sr_case_brs_hyp;
  srr_proj_red : sr_proj_red_hyp;
  srr_fix_ty : sr_fix_ty_hyp;
  srr_fix_body : sr_fix_body_hyp;
  srr_cofix_ty : sr_cofix_ty_hyp;
  srr_cofix_body : sr_cofix_body_hyp;
  srr_array_val : sr_array_val_hyp;
  srr_array_def : sr_array_def_hyp;
  srr_array_type : sr_array_type_hyp }.

End Defs.

(** ** The proved cases *)

Section SR.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

(** *** Inversions with the declarative cumulativity *)

Definition Rcx Γ X T : Type := Σ ;;; Γ ⊢ X ≤x[Cumul] T.

Lemma Rcx_refl Γ t T : Σ ;;; Γ |-x t : T -> Rcx Γ T T.
Proof. by move=> _; exact: cumulx_Refl. Qed.

Lemma Rcx_step Γ t A B s X : cumulx Σ Γ A B -> Rcx Γ X A ->
  Σ ;;; Γ |-x t : A -> Σ ;;; Γ |-x B : tSort s -> Rcx Γ X B.
Proof.
  move=> hAB hXA ht _.
  have [hΓ _ hA] := typing_x_closed Σ _ _ _ HE ht.
  exact: (cumulx_Trans _ _ _ _ A _ hΓ hA hXA hAB).
Qed.

Lemma tyx_closed {Γ t T} : Σ ;;; Γ |-x t : T ->
  [× is_closed_context Γ, is_open_term Γ t & is_open_term Γ T].
Proof. exact: (@typing_x_closed R cf Σ wfΣ Γ t T HE). Qed.

(** A typed term has the types its type is smaller than. *)
Lemma retype {Γ t T u X} : Σ ;;; Γ |-x t : T -> Σ ;;; Γ |-x u : X ->
  Σ ;;; Γ ⊢ X ≤x[Cumul] T -> Σ ;;; Γ |-x u : T.
Proof.
  move=> ht hu hc; have [_ [s [hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE ht.
  exact: (@typeg_Cumul _ cumulx Σ Γ u X T s hu hs hc).
Qed.

Lemma open_prod Γ na A B : is_open_term Γ A -> is_open_term (Γ ,, vass na A) B ->
  is_open_term Γ (tProd na A B).
Proof. by move=> hA hB; rw /= hA /= -(is_open_term_snoc Γ (vass na A)). Qed.

Lemma open_letin Γ na b B A : is_open_term Γ b -> is_open_term Γ B ->
  is_open_term (Γ ,, vdef na b B) A -> is_open_term Γ (tLetIn na b B A).
Proof. by move=> hb hB hA; rw /= hb hB /= -(is_open_term_snoc Γ (vdef na b B)). Qed.

Lemma red1x_conv {Γ t u} : Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ ⊢ t ≤x[Conv] u.
Proof. exact: red1x_convx. Qed.

Lemma red1x_conv_sym {pb Γ t u} : Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ ⊢ u ≤x[pb] t.
Proof. by move=> r; apply: cumulx_Sym; exact: red1x_conv. Qed.

Lemma red1x_cumul {pb Γ t u} : Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ ⊢ t ≤x[pb] u.
Proof. by move=> r; apply: convx_pb; exact: red1x_conv. Qed.

(** A substitution of convertible arguments, by beta-expansion. *)
Lemma convx_subst10 {pb Γ na A B a a'} :
  is_closed_context Γ -> is_open_term Γ (tProd na A B) -> is_open_term Γ a ->
  is_open_term Γ a' -> Σ ;;; Γ ⊢ a ≤x[Conv] a' -> Σ ;;; Γ ⊢ B {0 := a} ≤x[pb] B {0 := a'}.
Proof.
  move=> hΓ /= /andP[hA hB] ha ha' haa.
  apply: (cumulx_Trans _ _ _ _ (tApp (tLambda na A B) a) _ hΓ).
  - by rw /= hA hB ha.
  - by apply: cumulx_Sym; exact: cumulx_beta.
  - apply: (cumulx_Trans _ _ _ _ (tApp (tLambda na A B) a') _ hΓ).
    + by rw /= hA hB ha'.
    + by apply: cumulx_App; [exact: cumulx_Refl|exact: haa].
    + exact: cumulx_beta.
Qed.

Lemma ctx_vass_cumul Γ na A A' : Σ ;;; Γ ⊢ A' ≤x[Cumul] A ->
  cumul_ctx_x Cumul Σ (Γ ,, vass na A') (Γ ,, vass na A).
Proof. by move=> h; constructor; [exact: cumul_ctx_x_refl|constructor; [reflexivity|exact: h]]. Qed.

Lemma ctx_vdef_cumul Γ na b b' B B' : Σ ;;; Γ ⊢ b' ≤x[Conv] b -> Σ ;;; Γ ⊢ B' ≤x[Cumul] B ->
  cumul_ctx_x Cumul Σ (Γ ,, vdef na b' B') (Γ ,, vdef na b B).
Proof.
  by move=> h1 h2; constructor; [exact: cumul_ctx_x_refl|constructor; [reflexivity|exact: h1|exact: h2]].
Qed.

Let ctx_cumul := context_cumulativity_x HR HG Σ (wfΣ := wfΣ).

(** *** Congruences *)

Lemma sr_app_l Γ f f' a : SRs Σ Γ f f' -> SRs Σ Γ (tApp f a) (tApp f' a).
Proof.
  move=> ih T h.
  have [na [A [B [hf [ha hc]]]]] := inversion_App cumulx Σ Rcx Rcx_refl Rcx_step h.
  exact: retype h (@type_App'_x R cf MB Σ wfΣ HE _ _ _ _ _ _ (ih _ hf) ha) hc.
Qed.

Lemma sr_app_r Γ f a a' : SRstep Σ Γ a a' -> SRs Σ Γ (tApp f a) (tApp f a').
Proof.
  move=> [r ih] T h.
  have [na [A [B [hf [ha hc]]]]] := inversion_App cumulx Σ Rcx Rcx_refl Rcx_step h.
  have ha' := ih _ ha.
  have hA := @type_App'_x R cf MB Σ wfΣ HE _ _ _ _ _ _ hf ha.
  apply: (retype h (@type_App'_x R cf MB Σ wfΣ HE _ _ _ _ _ _ hf ha')).
  have [hΓ _ hP] := tyx_closed hf.
  have [_ _ hBa] := tyx_closed hA.
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hBa _ hc).
  apply: convx_subst10 hΓ hP _ _ _.
  - by have [] := tyx_closed ha'.
  - by have [] := tyx_closed ha.
  - by apply: cumulx_Sym; exact: red1x_conv r.
Qed.

Lemma sr_prod_l Γ na A A' B : SRstep Σ Γ A A' -> SRs Σ Γ (tProd na A B) (tProd na A' B).
Proof.
  move=> [r ih] T h.
  have [s1 [s2 [hA [hB hc]]]] := inversion_Prod cumulx Σ Rcx Rcx_refl Rcx_step h.
  have hA' : lift_typing typing_x Σ Γ (j_vass_s na A' s1).
  { apply: (lift_sorting_it_impl_gen hA); [exact: tt|exact: ih]. }
  apply: (retype h _ hc).
  apply: (@typeg_Prod _ cumulx Σ Γ na A' B s1 s2 hA').
  apply: (ctx_cumul _ _ _ _ hB).
  - exact: (localenv_cons_abs (@typing_x_wf_local R cf Σ wfΣ _ _ _ HE h) (lift_sorting_forget_univ hA')).
  - by apply: ctx_vass_cumul; exact: red1x_conv_sym r.
Qed.

Lemma sr_prod_r Γ na A B B' : SRs Σ (Γ ,, vass na A) B B' -> SRs Σ Γ (tProd na A B) (tProd na A B').
Proof.
  move=> ih T h.
  have [s1 [s2 [hA [hB hc]]]] := inversion_Prod cumulx Σ Rcx Rcx_refl Rcx_step h.
  exact: retype h (@typeg_Prod _ cumulx Σ Γ na A B' s1 s2 hA (ih _ hB)) hc.
Qed.

Lemma sr_lambda_ty Γ na A A' t : SRstep Σ Γ A A' -> SRs Σ Γ (tLambda na A t) (tLambda na A' t).
Proof.
  move=> [r ih] T h.
  have [B [hA [ht hc]]] := inversion_Lambda cumulx Σ Rcx Rcx_refl Rcx_step h.
  have hA' : lift_typing typing_x Σ Γ (j_vass na A').
  { apply: (lift_sorting_it_impl_gen hA); [exact: tt|exact: ih]. }
  have wf' : wf_local_x Σ (Γ ,, vass na A').
  { exact: (localenv_cons_abs (@typing_x_wf_local R cf Σ wfΣ _ _ _ HE h) hA'). }
  have ht' := ctx_cumul _ _ _ _ ht wf' (ctx_vass_cumul _ _ _ _ (red1x_conv_sym r)).
  apply: (retype h (@typeg_Lambda _ cumulx Σ Γ na A' t B hA' ht')).
  have [hΓ _ _] := tyx_closed h.
  have hAo : is_open_term Γ A.
  { have [_ [s [hs _]]] := hA; by have [] := tyx_closed hs. }
  have hBo : is_open_term (Γ ,, vass na A) B by have [] := tyx_closed ht.
  apply: (cumulx_Trans _ _ _ _ (tProd na A B) _ hΓ (open_prod _ _ _ _ hAo hBo) _ hc).
  apply: cumulx_Prod; [reflexivity|exact: red1x_conv_sym r|exact: cumulx_Refl].
Qed.

Lemma sr_lambda_bd Γ na A t t' : SRs Σ (Γ ,, vass na A) t t' -> SRs Σ Γ (tLambda na A t) (tLambda na A t').
Proof.
  move=> ih T h.
  have [B [hA [ht hc]]] := inversion_Lambda cumulx Σ Rcx Rcx_refl Rcx_step h.
  exact: retype h (@typeg_Lambda _ cumulx Σ Γ na A t' B hA (ih _ ht)) hc.
Qed.

Lemma sr_letin_body Γ na b B t t' : SRs Σ (Γ ,, vdef na b B) t t' ->
  SRs Σ Γ (tLetIn na b B t) (tLetIn na b B t').
Proof.
  move=> ih T h.
  have [A [hb [ht hc]]] := inversion_LetIn cumulx Σ Rcx Rcx_refl Rcx_step h.
  exact: retype h (@typeg_LetIn _ cumulx Σ Γ na b B t' A hb (ih _ ht)) hc.
Qed.

Lemma letin_type_open Γ na b B t A : lift_typing typing_x Σ Γ (j_vdef na b B) ->
  Σ ;;; Γ ,, vdef na b B |-x t : A -> is_open_term Γ (tLetIn na b B A).
Proof.
  move=> hb ht.
  have [hbB [s [hs _]]] := hb.
  apply: open_letin.
  - by have [] := tyx_closed hbB.
  - by have [] := tyx_closed hs.
  - by have [] := tyx_closed ht.
Qed.

Lemma sr_letin_def Γ na b b' B t : SRstep Σ Γ b b' -> SRs Σ Γ (tLetIn na b B t) (tLetIn na b' B t).
Proof.
  move=> [r ih] T h.
  have [A [hb [ht hc]]] := inversion_LetIn cumulx Σ Rcx Rcx_refl Rcx_step h.
  have hb' : lift_typing typing_x Σ Γ (j_vdef na b' B).
  { apply: (lift_sorting_it_impl_gen hb); [exact: ih|exact: id]. }
  have wf' : wf_local_x Σ (Γ ,, vdef na b' B).
  { exact: (localenv_cons_def (@typing_x_wf_local R cf Σ wfΣ _ _ _ HE h) hb'). }
  have ht' := ctx_cumul _ _ _ _ ht wf'
    (ctx_vdef_cumul _ _ _ _ _ _ (red1x_conv_sym r) (cumulx_Refl _ _ _ _)).
  apply: (retype h (@typeg_LetIn _ cumulx Σ Γ na b' B t A hb' ht')).
  have [hΓ _ _] := tyx_closed h.
  apply: (cumulx_Trans _ _ _ _ (tLetIn na b B A) _ hΓ (letin_type_open _ _ _ _ _ _ hb ht) _ hc).
  apply: cumulx_LetIn; [reflexivity|exact: red1x_conv_sym r|exact: cumulx_Refl|exact: cumulx_Refl].
Qed.

Lemma sr_letin_ty Γ na b B B' t : SRstep Σ Γ B B' -> SRs Σ Γ (tLetIn na b B t) (tLetIn na b B' t).
Proof.
  move=> [r ih] T h.
  have [A [hb [ht hc]]] := inversion_LetIn cumulx Σ Rcx Rcx_refl Rcx_step h.
  have [_ [s [hBs _]]] := hb.
  have hB's := ih _ hBs.
  have hb' : lift_typing typing_x Σ Γ (j_vdef na b B').
  { apply: (lift_sorting_it_impl_gen hb) => /=; last exact: ih.
    move=> hbB; exact: (@typeg_Cumul _ cumulx Σ Γ b B B' s hbB hB's (red1x_cumul r)). }
  have wf' : wf_local_x Σ (Γ ,, vdef na b B').
  { exact: (localenv_cons_def (@typing_x_wf_local R cf Σ wfΣ _ _ _ HE h) hb'). }
  have ht' := ctx_cumul _ _ _ _ ht wf'
    (ctx_vdef_cumul _ _ _ _ _ _ (cumulx_Refl _ _ _ _) (red1x_conv_sym r)).
  apply: (retype h (@typeg_LetIn _ cumulx Σ Γ na b B' t A hb' ht')).
  have [hΓ _ _] := tyx_closed h.
  apply: (cumulx_Trans _ _ _ _ (tLetIn na b B A) _ hΓ (letin_type_open _ _ _ _ _ _ hb ht) _ hc).
  apply: cumulx_LetIn; [reflexivity|exact: cumulx_Refl|exact: red1x_conv_sym r|exact: cumulx_Refl].
Qed.

Lemma sr_case_discr Γ ci p c c' brs : SRstep Σ Γ c c' -> SRs Σ Γ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  move=> [r ih] T h.
  have [mdecl [idecl [isdecl [indices [data hc]]]]] :=
    inversion_Case cumulx Σ Rcx Rcx_refl Rcx_step h.
  destruct data.
  have hsc : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci p ps mdecl idecl
      indices (case_predicate_context ci.(ci_ind) mdecl idecl p) by constructor.
  have hbrs : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci p ps mdecl idecl
      (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) brs
    by constructor.
  have hty1 := @typeg_Case _ cumulx Σ Γ ci p c' brs indices ps mdecl idecl isdecl pret_ty
    (ih _ scrut_ty) hsc hbrs.
  apply: (retype h hty1).
  have [hΓ _ _] := tyx_closed h.
  have hto := @typeg_Case _ cumulx Σ Γ ci p c brs indices ps mdecl idecl isdecl pret_ty
    scrut_ty hsc hbrs.
  have [_ _ hto'] := tyx_closed hto.
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hto' _ hc).
  rw !mkApps_app /=.
  apply: cumulx_App; [exact: cumulx_Refl|exact: red1x_conv_sym r].
Qed.

Lemma sr_evar Γ ev l l' : SRs Σ Γ (tEvar ev l) (tEvar ev l').
Proof. by move=> T h; case: (inversion_Evar cumulx Σ h). Qed.

(** *** Head reductions *)

Lemma sr_beta Γ na A b a : SRs Σ Γ (tApp (tLambda na A b) a) (b {0 := a}).
Proof.
  move=> T h.
  have [na' [A' [B' [hl [ha hc]]]]] := inversion_App cumulx Σ Rcx Rcx_refl Rcx_step h.
  have [B [hA [hb hc2]]] := inversion_Lambda cumulx Σ Rcx Rcx_refl Rcx_step hl.
  have [_ [sP [hPs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hl.
  have hlam : Σ ;;; Γ |-x tLambda na A b : tProd na A B := @typeg_Lambda _ cumulx Σ Γ na A b B hA hb.
  have ws := rmb_cumul_ws_typed MB Σ (wfΣ := wfΣ) Γ Cumul _ _ _ sP HE hlam hPs hc2.
  have [_ hAA' hBB'] := rmb_Prod_Prod_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HE ws.
  have [_ [sA [hAs _]]] := hA.
  have haA : Σ ;;; Γ |-x a : A.
  { apply: (@typeg_Cumul _ cumulx Σ Γ a A' A sA ha hAs).
    by apply: cumulx_Sym; exact: (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HE hAA'). }
  have hsub := rmb_substitution1 MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE haA hb.
  have hBa := rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HE
    (rmb_substitution_ws_cumul_vass MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ HE ha hBB').
  have happ := @type_App'_x R cf MB Σ wfΣ HE _ _ _ _ _ _ hl ha.
  have [_ [sB [hBs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE happ.
  exact: retype h (@typeg_Cumul _ cumulx Σ Γ _ _ _ sB hsub hBs hBa) hc.
Qed.

Lemma sr_zeta Γ na b B t : SRs Σ Γ (tLetIn na b B t) (t {0 := b}).
Proof.
  move=> T h.
  have [A [hb [ht hc]]] := inversion_LetIn cumulx Σ Rcx Rcx_refl Rcx_step h.
  have hs := substitution_let_x HR (rm_guard MB) Σ (wfΣ := wfΣ) HE ht.
  apply: (retype h hs).
  have [hΓ _ _] := tyx_closed h.
  apply: (cumulx_Trans _ _ _ _ (tLetIn na b B A) _ hΓ (letin_type_open _ _ _ _ _ _ hb ht) _ hc).
  by apply: cumulx_Sym; exact: cumulx_zeta.
Qed.

Lemma sr_rel Γ i body : option_map decl_body (nth_error Γ i) = Some (Some body) ->
  SRs Σ Γ (tRel i) (lift0 (S i) body).
Proof.
  move=> hb T h.
  have [decl [wfΓ [hn hc]]] := inversion_Rel cumulx Σ Rcx Rcx_refl Rcx_step h.
  have hj := All_local_env_nth_error wfΓ hn.
  have hi : S i <= #|Γ| by have := nth_error_Some_length hn; lia.
  move: hb hj hc; rw hn /=; case: decl {hn} => na [b|] ty //= [->] [hbt _] hc.
  exact: (retype h (typing_x_weaken_nth HR Σ (wfΣ := wfΣ) Γ i _ _ wfΓ hi hbt) hc).
Qed.

Lemma sr_delta Γ c decl body u : declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  SRs Σ Γ (tConst c u) body@[u].
Proof.
  move=> hd hb T h.
  have [decl' [wfΓ [hd' [hcons hc]]]] := inversion_Const cumulx Σ Rcx Rcx_refl Rcx_step h.
  have e := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hd').
  subst decl'.
  have := on_declared_constant wfΣ hd; rw /on_constant_decl hb => -[/= hbody _].
  have h0 := typing_subst_instance_decl Σ [] body (cst_type decl) c (ConstantDecl decl) u wfΣ
    (declared_constant_to_gen (wfΣ := wfΣ) hd) hbody hcons.
  exact: (retype h (closed_typing_x HR Σ (wfΣ := wfΣ) HE Γ _ _ wfΓ h0) hc).
Qed.

(** *** The residue, as hypotheses *)

Context (HS : sr_residue Σ).

(** *** One stack frame *)

Lemma sr_fill_hole Γ se t u :
  SRstep Σ (Γ ,,, stack_entry_context se) t u -> SRs Σ Γ (fill_hole t se) (fill_hole u se).
Proof.
  case: se => /=.
  - by move=> v [_ ih]; exact: sr_app_l.
  - by move=> v h; exact: sr_app_r.
  - by move=> mfix idx args h; exact: sr_app_r.
  - move=> [[mfix1 [na b ra|na ty ra]] mfix2] idx h; rw /fill_mfix_hole /=.
    + eapply (srr_fix_ty Σ HS Γ (mfix1 ++ {| dname := na; dtype := t; dbody := b; rarg := ra |} :: mfix2)
        (mfix1 ++ {| dname := na; dtype := u; dbody := b; rarg := ra |} :: mfix2) idx).
      by apply: OnOne2_app; constructor; split.
    + eapply (srr_fix_body Σ HS Γ (mfix1 ++ {| dname := na; dtype := ty; dbody := t; rarg := ra |} :: mfix2)
        (mfix1 ++ {| dname := na; dtype := ty; dbody := u; rarg := ra |} :: mfix2) idx).
      apply: OnOne2_app; constructor; split => //=.
      move: h; rw /mfix_hole_context.
      by rw fix_context_fix_context_alt map_app.
  - by move=> mfix idx args h; exact: sr_app_r.
  - move=> [[mfix1 [na b ra|na ty ra]] mfix2] idx h; rw /fill_mfix_hole /=.
    + eapply (srr_cofix_ty Σ HS Γ (mfix1 ++ {| dname := na; dtype := t; dbody := b; rarg := ra |} :: mfix2)
        (mfix1 ++ {| dname := na; dtype := u; dbody := b; rarg := ra |} :: mfix2) idx).
      by apply: OnOne2_app; constructor; split.
    + eapply (srr_cofix_body Σ HS Γ (mfix1 ++ {| dname := na; dtype := ty; dbody := t; rarg := ra |} :: mfix2)
        (mfix1 ++ {| dname := na; dtype := ty; dbody := u; rarg := ra |} :: mfix2) idx).
      apply: OnOne2_app; constructor; split => //=.
      move: h; rw /mfix_hole_context.
      by rw fix_context_fix_context_alt map_app.
  - move=> ci [params1 params2 ui pctx pret|pars ui pctx] c brs /= h.
    + eapply (srr_case_params Σ HS Γ ci {| pparams := params1 ++ t :: params2; puinst := ui;
        pcontext := pctx; preturn := pret |} (params1 ++ u :: params2)).
      by apply: OnOne2_app; constructor.
    + exact: (srr_case_return Σ HS Γ ci {| pparams := pars; puinst := ui; pcontext := pctx;
        preturn := t |} u c brs h).
  - by move=> ci p brs h; exact: sr_case_discr.
  - move=> ci p c [[brs1 [bctx]] brs2] /= h.
    eapply (srr_case_brs Σ HS); apply: OnOne2_app; constructor; split => //.
  - by move=> p h; exact: (srr_proj_red Σ HS).
  - by move=> na B h; exact: sr_prod_l.
  - by move=> na A [_ ih]; exact: sr_prod_r.
  - by move=> na b h; exact: sr_lambda_ty.
  - by move=> na A [_ ih]; exact: sr_lambda_bd.
  - by move=> na B b' h; exact: sr_letin_def.
  - by move=> na b b' h; exact: sr_letin_ty.
  - by move=> na b B [_ ih]; exact: sr_letin_body.
  - move=> l v def h.
    exact: (srr_array_type Σ HS Γ {| array_universe := l; array_value := v; array_default := def;
      array_type := t |} u h).
  - move=> l v ty h.
    exact: (srr_array_def Σ HS Γ {| array_universe := l; array_value := v; array_default := t;
      array_type := ty |} u h).
  - move=> l bef aft def ty h.
    eapply (srr_array_val Σ HS Γ {| array_universe := l; array_value := bef ++ t :: aft;
      array_default := def; array_type := ty |} (bef ++ u :: aft)).
    by apply: OnOne2_app; constructor.
Qed.

(** *** A stack *)

Lemma sr_zipc Γ π t u :
  SRstep Σ (Γ ,,, stack_context π) t u -> SRstep Σ Γ (zipc t π) (zipc u π).
Proof.
  elim: π t u => [|se π ih] t u //= h.
  move: h; rw /stack_context /= -/(stack_context π) app_context_assoc => h.
  apply: ih; split.
  - apply: (red1x_ctx _ _ [se]).
    by rw /stack_context /= app_nil_r; exact: h.1.
  - exact: sr_fill_hole h.
Qed.

(** *** MetaRocq's steps *)

Lemma sr_red1 Γ t u : red1 Σ Γ t u -> SRs Σ Γ t u.
Proof.
  move=> h; induction h using red1_ind_all.
  - exact: sr_beta.
  - exact: sr_zeta.
  - by eapply sr_rel; eassumption.
  - by eapply (srr_iota Σ HS); eassumption.
  - by eapply (srr_fix Σ HS); eassumption.
  - by eapply (srr_cofix_case Σ HS); eassumption.
  - by eapply (srr_cofix_proj Σ HS); eassumption.
  - by eapply sr_delta; eassumption.
  - by eapply (srr_proj Σ HS); eassumption.
  - by apply: sr_lambda_ty; split => //; exact: red1x_red1.
  - exact: sr_lambda_bd.
  - by apply: sr_letin_def; split => //; exact: red1x_red1.
  - by apply: sr_letin_ty; split => //; exact: red1x_red1.
  - exact: sr_letin_body.
  - eapply (srr_case_params Σ HS).
    eapply (OnOne2_impl X); intros x y [r ih]; split => //; exact: red1x_red1.
  - by eapply (srr_case_return Σ HS); split => //; exact: red1x_red1.
  - by apply: sr_case_discr; split => //; exact: red1x_red1.
  - eapply (srr_case_brs Σ HS).
    eapply (OnOne2_impl X); intros x y [[r ih] e]; split => //; split => //; exact: red1x_red1.
  - by eapply (srr_proj_red Σ HS); split => //; exact: red1x_red1.
  - exact: sr_app_l.
  - by apply: sr_app_r; split => //; exact: red1x_red1.
  - by apply: sr_prod_l; split => //; exact: red1x_red1.
  - exact: sr_prod_r.
  - exact: sr_evar.
  - eapply (srr_fix_ty Σ HS).
    eapply (OnOne2_impl X); intros x y [[r ih] e]; split => //; split => //; exact: red1x_red1.
  - eapply (srr_fix_body Σ HS).
    eapply (OnOne2_impl X); intros x y [[r ih] e]; split => //; split => //; exact: red1x_red1.
  - eapply (srr_cofix_ty Σ HS).
    eapply (OnOne2_impl X); intros x y [[r ih] e]; split => //; split => //; exact: red1x_red1.
  - eapply (srr_cofix_body Σ HS).
    eapply (OnOne2_impl X); intros x y [[r ih] e]; split => //; split => //; exact: red1x_red1.
  - eapply (srr_array_val Σ HS).
    eapply (OnOne2_impl X); intros x y [r ih]; split => //; exact: red1x_red1.
  - by eapply (srr_array_def Σ HS); split => //; exact: red1x_red1.
  - by eapply (srr_array_type Σ HS); split => //; exact: red1x_red1.
Qed.

(** *** Subject reduction ([PCUICSR.sr_red1], [subject_reduction]) *)

Theorem sr_red1x Γ t u : Σ ;;; Γ |- t ⇝x u -> SRs Σ Γ t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u h ih].
  - exact: sr_red1 h.
  - by move=> T ht; exact: HTy Σ Γ t u T wfΣ HE h ht.
  - exact: (sr_zipc Γ π t u (h, ih)).2.
Qed.

Theorem sr_redx Γ t u T : Σ ;;; Γ |-x t : T -> Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ |-x u : T.
Proof.
  move=> ht h; elim: h T ht => [x y r|x|x y z _ ih1 _ ih2] T ht //.
  - exact: sr_red1x r T ht.
  - exact: ih2 _ (ih1 _ ht).
Qed.

End SR.

(** The record [RewMeta.rew_sr], from the residue. *)
Theorem rew_sr_of_residue `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R)
    (HTy : rew_rules_typed R) (HG : guard_context_cumulativity_x)
    (HS : forall (Σ : global_env_ext), wf Σ -> rew_env Σ -> sr_residue Σ) :
  rew_sr R.
Proof.
  constructor => Σ wfΣ Γ t u T HE ht h.
  exact: (sr_redx MB HTy HG Σ HE (HS Σ wfΣ HE) Γ t u T ht h).
Qed.
