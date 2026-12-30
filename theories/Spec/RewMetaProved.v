(** * The metatheory of the extended system

    MetaRocq's lemmas restated for PCUIC extended with rewrite rules
    ([RewTyping.typing_x], [RewRules.redx], [RewRules.ws_cumul_pb_x]),
    under the names of the fields of a former hypothesis record
    ([rmb_*]), proved from the files that replay or derive them:
    - scoping: [RewTypingInd.typing_x_wf_local],
      [RewTypingClosed.typing_x_closed];
    - weakening: RewMetaRenameTyp.v, RewMetaWeak.v; substitution:
      RewMetaSubstTyp.v (it needs the guard axioms [RewMeta.rew_guard]);
    - the passage from the declarative to the reduction-based extended
      conversion: RewMetaCumulWs.v ([rmb_cumul_ws]; it needs the rule
      condition [rr_erase]);
    - validity: RewMetaValidity.v, with its [tCase] and [tProj] cases in
      RewMetaValidityCase.v and RewMetaValidityProj.v;
    - reduction and conversion without typing: RewMetaCumul.v (a
      [ws_cumul_pb_x] is a [cumulSpecx]), RewMetaRed.v (common
      reducts, transitivity, inversions of [redx], context irrelevance),
      RewMetaRename.v, RewMetaSubst.v (renaming and substitution of
      [redx] and [ws_cumul_pb_x]), RewMetaInj.v (injectivity and
      discrimination of type heads);
    - typing inversions: RewMetaInv.v; spines: RewMetaSpine.v; the
      inductive type and parameters of a constructor's type:
      RewMetaInd.v.

    Each lemma takes [MB : RewMeta.rew_meta R], used or not: the rule
    conditions [rew_rules_ok R] ([rm_ok]; proved for the integer rules,
    [RewPrim.prim_rules_ok]) and the guard axioms ([rm_guard]). The
    consumers pass it as they passed the former record, and their
    interface does not depend on how each fact is proved.

    Three statements differ from the former fields, which were false
    (RewMeta.v): [rmb_ws_trans] has [noevar] premises on the context and
    the middle term ([rmb_ws_trans_typed]: through the type of a typed
    term), [rmb_prim_type_ind] assumes that no rule rewrites the symbol
    at any instance and arguments, and [rmb_cumul_ws] has [noevar]
    premises on the context and both sides.

    The file ends with the corollaries the development uses (formerly in
    RewMeta.v): [ws_x_pres_let_bodies], the scoping of typed terms,
    [type_App'_x], [type_reduction_x], and the type preservation of the
    integer rules, [prim_rules_typed]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICRedTypeIrrelevance.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewMetaCumul RewMetaValidity PrimRed RewRules RewTyping RewTypingInd RewTypingClosed RewPrim RewMeta
     RewMetaRed RewMetaInj RewMetaRename RewMetaSubst RewMetaRenameTyp RewMetaWeak RewMetaSubstTyp
     RewMetaInv RewMetaSpine RewMetaCumulWs RewMetaValidityProj RewMetaInd.
Import ListNotations.

Set Default Goal Selector "!".

Section Proved.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma rmb_ws_cumul (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ t u -> Σ ;;; Γ ⊢ t ≤x[pb] u.
Proof. by move=> _; exact: ws_x_cumulSpecx. Qed.

Lemma rmb_cumul_ws (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
    noevar_ctx Γ -> noevar t -> noevar u ->
    Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u.
Proof. exact: (rmb_cumul_ws_proof (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_validity_case (MB : rew_meta R) : validity_case_hyp.
Proof. exact: (rmb_validity_case_x (rmb_cumul_ws MB) (rm_ok MB) (rm_guard MB)). Qed.

Lemma rmb_validity_proj (MB : rew_meta R) : validity_proj_hyp.
Proof. exact: (rmb_validity_proj_x (rmb_cumul_ws MB) (rm_ok MB) (rm_guard MB)). Qed.

Lemma rmb_validity (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
    rew_env Σ -> Σ ;;; Γ |-x t : T -> isType_x Σ Γ T.
Proof.
exact: (validity_x (rm_ok MB) (rm_guard MB) (rmb_validity_case MB) (rmb_validity_proj MB)
  Σ (wfΣ := wfΣ)).
Qed.

Lemma rmb_Construct_Ind_ind_eq (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ i k u args
    ind u' args' :
  rew_env Σ -> Σ ;;; Γ |-x mkApps (tConstruct i k u) args : mkApps (tInd ind u') args' ->
  i = ind.
Proof.
exact: (Construct_Ind_ind_eq_x (rmb_cumul_ws MB)
  (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)).
Qed.

Lemma rmb_Construct_Ind_params (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ i k u args
    ind u' args' mdecl idecl cdecl :
  rew_env Σ -> Σ ;;; Γ |-x mkApps (tConstruct i k u) args : mkApps (tInd ind u') args' ->
  declared_constructor Σ.1 (i, k) mdecl idecl cdecl ->
  All2 (ws_cumul_pb_x Conv Σ Γ) (firstn mdecl.(ind_npars) args) (firstn mdecl.(ind_npars) args').
Proof.
exact: (Construct_Ind_params_x (rmb_cumul_ws MB)
  (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)).
Qed.

Lemma rmb_typing_wf_local (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
    rew_env Σ -> Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ.
Proof. exact: (typing_x_wf_local Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_typing_closed (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
    rew_env Σ -> Σ ;;; Γ |-x t : T ->
    [× is_closed_context Γ, is_open_term Γ t & is_open_term Γ T].
Proof. exact: (typing_x_closed Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_weakening (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' t T :
    rew_env Σ -> wf_local_x Σ (Γ ,,, Γ') -> Σ ;;; Γ |-x t : T ->
    Σ ;;; Γ ,,, Γ' |-x lift0 #|Γ'| t : lift0 #|Γ'| T.
Proof. exact: (weakening_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_weakening_typing (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' Γ'' t T :
    rew_env Σ -> wf_local_x Σ (Γ ,,, Γ'') -> Σ ;;; Γ ,,, Γ' |-x t : T ->
    Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |-x lift #|Γ''| #|Γ'| t : lift #|Γ''| #|Γ'| T.
Proof. exact: (weakening_typing_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_substitution1 (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A u t T :
    rew_env Σ -> Σ ;;; Γ |-x u : A -> Σ ;;; Γ ,, vass na A |-x t : T ->
    Σ ;;; Γ |-x t {0 := u} : T {0 := u}.
Proof. exact: (rmb_substitution1_x (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_ws_red (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ t u ->
    ∑ v v', [× Σ ;;; Γ |- t ⇝x* v, Σ ;;; Γ |- u ⇝x* v' &
      compare_term Σ (global_ext_constraints Σ) pb v v'].
Proof. exact: (ws_x_red Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_red_ws_cumul (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝x* u ->
    ws_cumul_pb_x pb Σ Γ t u.
Proof. exact: (red_ws_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

(** Transitivity: corrected, with [noevar] premises (RewMetaRed.v,
    [ws_x_trans]: false with existential variables); a typed term, its
    type and its context have none ([RewMetaInv.typing_x_noevar]). *)
Lemma rmb_ws_trans (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ pb t u v :
  rew_env Σ -> noevar_ctx Γ -> noevar u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof. exact: (ws_x_trans_noevar (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

(** The same through the type [u] of a typed term. *)
Lemma rmb_ws_trans_typed (MB : rew_meta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ pb t u v x :
  rew_env Σ -> Σ ;;; Γ |-x x : u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof. exact: (ws_x_trans_typed (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_weakening_ws_cumul (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Γ' Γ'' M N :
    rew_env Σ -> ws_cumul_pb_x pb Σ (Γ ,,, Γ') M N -> is_closed_context (Γ ,,, Γ'') ->
    ws_cumul_pb_x pb Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
      (lift #|Γ''| #|Γ'| M) (lift #|Γ''| #|Γ'| N).
Proof. exact: (rmb_weakening_ws_cumul_proof (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_substitution_ws_cumul_vass (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ na A B B' a :
    rew_env Σ -> Σ ;;; Γ |-x a : A -> ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B' ->
    ws_cumul_pb_x pb Σ Γ (B {0 := a}) (B' {0 := a}).
Proof. exact: (rmb_substitution_ws_cumul_vass_proof (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_invert_redx_prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A B T :
    rew_env Σ -> Σ ;;; Γ |- tProd na A B ⇝x* T ->
    ∑ A' B', [× T = tProd na A' B', Σ ;;; Γ |- A ⇝x* A' & Σ ;;; Γ ,, vass na A |- B ⇝x* B'].
Proof. exact: (invert_redx_prod (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_invert_redx_mkApps_tInd (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u args T :
    rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x* T ->
    ∑ args', (T = mkApps (tInd ind u) args') × All2 (redx Σ Γ) args args'.
Proof. exact: (invert_redx_mkApps_tInd (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_invert_redx_sort (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ s T :
    rew_env Σ -> Σ ;;; Γ |- tSort s ⇝x* T -> T = tSort s.
Proof. exact: (invert_redx_sort (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Prod_l_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) T ->
    ∑ na' A' B', [× Σ ;;; Γ |- T ⇝x* tProd na' A' B', eq_binder_annot na na',
      ws_cumul_pb_x Conv Σ Γ A A' & ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B'].
Proof. exact: (Prod_l_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Prod_Prod_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na na' A A' B B' :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (tProd na' A' B') ->
    [× eq_binder_annot na na', ws_cumul_pb_x Conv Σ Γ A A' &
      ws_cumul_pb_x pb Σ (Γ ,, vass na' A') B B'].
Proof. exact: (Prod_Prod_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Ind_l_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb ind u args T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) T ->
    ∑ u' args', [× Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') args',
      cumul_Ind_univ Σ pb ind #|args| u u' &
      All2 (ws_cumul_pb_x Conv Σ Γ) args args'].
Proof. exact: (Ind_l_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Prod_r_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ T (tProd na A B) ->
    ∑ na' A' B', [× Σ ;;; Γ |- T ⇝x* tProd na' A' B', eq_binder_annot na na',
      ws_cumul_pb_x Conv Σ Γ A' A & ws_cumul_pb_x pb Σ (Γ ,, vass na A) B' B].
Proof. exact: (Prod_r_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Ind_r_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb ind u args T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ T (mkApps (tInd ind u) args) ->
    ∑ u' args', [× Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') args',
      cumul_Ind_univ Σ pb ind #|args| u' u &
      All2 (ws_cumul_pb_x Conv Σ Γ) args' args].
Proof. exact: (Ind_r_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_Sort_l_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) T ->
    ∑ s', (Σ ;;; Γ |- T ⇝x* tSort s') × compare_sort Σ pb s s'.
Proof. exact: (Sort_l_inv_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_prod_ind (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (mkApps (tInd ind u) args) -> False.
Proof. exact: (prod_ind_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_ind_prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) (tProd na A B) -> False.
Proof. exact: (ind_prod_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_sort_prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s na A B :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) (tProd na A B) -> False.
Proof. exact: (sort_prod_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_sort_ind (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) (mkApps (tInd ind u) args) -> False.
Proof. exact: (sort_ind_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

(** A primitive type is not convertible to an applied inductive type:
    corrected, the premise is on the symbol at any instance and arguments
    (RewMetaInj.v: the former premise on [prim_type p cst] alone is too
    weak for arrays). *)
Lemma rmb_prim_type_ind (MB : rew_meta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ pb cst cdecl p ind u args :
  rew_env Σ -> declared_constant Σ cst cdecl -> primitive_invariants (prim_val_tag p) cdecl ->
  (forall ui args' u', rew_step Σ (mkApps (tConst cst ui) args') u' -> False) ->
  ws_cumul_pb_x pb Σ Γ (prim_type p cst) (mkApps (tInd ind u) args) -> False.
Proof. exact: (prim_type_ind_x (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_App (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u T :
    rew_env Σ -> Σ ;;; Γ |-x tApp t u : T ->
    ∑ na A B, [× Σ ;;; Γ |-x t : tProd na A B, Σ ;;; Γ |-x u : A &
      ws_cumul_pb_x Cumul Σ Γ (B {0 := u}) T].
Proof. exact: (inversion_App_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Lambda (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A t T :
    rew_env Σ -> Σ ;;; Γ |-x tLambda na A t : T ->
    ∑ B, [× lift_typing typing_x Σ Γ (j_vass na A), Σ ;;; Γ ,, vass na A |-x t : B &
      ws_cumul_pb_x Cumul Σ Γ (tProd na A B) T].
Proof. exact: (inversion_Lambda_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Const (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ c u T :
    rew_env Σ -> Σ ;;; Γ |-x tConst c u : T ->
    ∑ decl, [× wf_local_x Σ Γ, declared_constant Σ c decl,
      consistent_instance_ext Σ decl.(cst_universes) u &
      ws_cumul_pb_x Cumul Σ Γ (subst_instance u (cst_type decl)) T].
Proof. exact: (inversion_Const_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Rel (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ n T :
    rew_env Σ -> Σ ;;; Γ |-x tRel n : T ->
    ∑ decl, [× wf_local_x Σ Γ, nth_error Γ n = Some decl &
      ws_cumul_pb_x Cumul Σ Γ (lift0 (S n) (decl_type decl)) T].
Proof. exact: (inversion_Rel_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Sort (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ s T :
    rew_env Σ -> Σ ;;; Γ |-x tSort s : T ->
    [× wf_local_x Σ Γ, wf_sort Σ s & ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.super s)) T].
Proof. exact: (inversion_Sort_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A B T :
    rew_env Σ -> Σ ;;; Γ |-x tProd na A B : T ->
    ∑ s1 s2, [× lift_typing typing_x Σ Γ (j_vass_s na A s1),
      Σ ;;; Γ ,, vass na A |-x B : tSort s2 &
      ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.sort_of_product s1 s2)) T].
Proof. exact: (inversion_Prod_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Ind (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u T :
    rew_env Σ -> Σ ;;; Γ |-x tInd ind u : T ->
    ∑ mdecl idecl, [× wf_local_x Σ Γ, declared_inductive Σ ind mdecl idecl,
      consistent_instance_ext Σ (ind_universes mdecl) u &
      ws_cumul_pb_x Cumul Σ Γ (subst_instance u idecl.(ind_type)) T].
Proof. exact: (inversion_Ind_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Construct (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind i u T :
    rew_env Σ -> Σ ;;; Γ |-x tConstruct ind i u : T ->
    ∑ mdecl idecl cdecl, [× wf_local_x Σ Γ,
      declared_constructor Σ.1 (ind, i) mdecl idecl cdecl,
      consistent_instance_ext Σ (ind_universes mdecl) u &
      ws_cumul_pb_x Cumul Σ Γ (type_of_constructor mdecl cdecl (ind, i) u) T].
Proof. exact: (inversion_Construct_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Case (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ci p c brs T :
    rew_env Σ -> Σ ;;; Γ |-x tCase ci p c brs : T ->
    ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
      case_inversion_data_x Σ Γ ci p c brs mdecl idecl indices ×
      ws_cumul_pb_x Cumul Σ Γ (mkApps ptm (indices ++ [c])) T.
Proof. exact: (inversion_Case_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Proj (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ p c T :
    rew_env Σ -> Σ ;;; Γ |-x tProj p c : T ->
    ∑ u mdecl idecl cdecl pdecl args,
      [× declared_projection Σ p mdecl idecl cdecl pdecl,
        Σ ;;; Γ |-x c : mkApps (tInd p.(proj_ind) u) args,
        #|args| = ind_npars mdecl &
        ws_cumul_pb_x Cumul Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) T].
Proof. exact: (inversion_Proj_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Fix (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix n T :
    rew_env Σ -> Σ ;;; Γ |-x tFix mfix n : T ->
    ∑ decl, [× fix_guard Σ Γ mfix, nth_error mfix n = Some decl,
      All (on_def_type (lift_typing1 (typing_x Σ)) Γ) mfix,
      All (on_def_body (lift_typing1 (typing_x Σ)) (fix_context mfix) Γ) mfix,
      wf_fixpoint Σ mfix & ws_cumul_pb_x Cumul Σ Γ (dtype decl) T].
Proof. exact: (inversion_Fix_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_CoFix (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix n T :
    rew_env Σ -> Σ ;;; Γ |-x tCoFix mfix n : T ->
    ∑ decl, [× cofix_guard Σ Γ mfix, nth_error mfix n = Some decl,
      All (on_def_type (lift_typing1 (typing_x Σ)) Γ) mfix,
      All (on_def_body (lift_typing1 (typing_x Σ)) (fix_context mfix) Γ) mfix,
      wf_cofixpoint Σ mfix & ws_cumul_pb_x Cumul Σ Γ (dtype decl) T].
Proof. exact: (inversion_CoFix_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_Prim (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ p T :
    rew_env Σ -> Σ ;;; Γ |-x tPrim p : T ->
    ∑ prim_ty cdecl, [× wf_local_x Σ Γ,
      primitive_constant Σ (prim_val_tag p) = Some prim_ty,
      declared_constant Σ prim_ty cdecl,
      primitive_invariants (prim_val_tag p) cdecl,
      primitive_typing_hyps (typing_x Σ) Σ Γ p &
      ws_cumul_pb_x Cumul Σ Γ (prim_type p prim_ty) T].
Proof. exact: (inversion_Prim_xm (rm_ok MB) (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_inversion_mkApps (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ f args T :
    rew_env Σ -> Σ ;;; Γ |-x mkApps f args : T ->
    ∑ A, (Σ ;;; Γ |-x f : A) × typing_spine_x Σ Γ A args T.
Proof. exact: (inversion_mkApps_xm (rmb_cumul_ws MB) (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_typing_spine_strengthen (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ T args U T' :
    rew_env Σ -> typing_spine_x Σ Γ T args U -> isType_x Σ Γ T' ->
    ws_cumul_pb_x Cumul Σ Γ T' T -> typing_spine_x Σ Γ T' args U.
Proof. exact: (typing_spine_strengthen_xm (rm_ok MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_typing_spine_inv (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ T args args' T' :
    rew_env Σ -> #|args| = context_assumptions Δ ->
    typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) (args ++ args') T' ->
    ∑ args_sub, typing_spine_x Σ Γ (subst0 args_sub T) args' T'.
Proof. exact: (typing_spine_inv_xm (rmb_cumul_ws MB) (fun Σ wfΣ => rmb_ws_cumul MB Σ (wfΣ := wfΣ)) (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_wf_fixpoint_spine (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix idx decl args ty :
    rew_env Σ -> wf_fixpoint Σ.1 mfix -> nth_error mfix idx = Some decl ->
    isType_x Σ Γ (dtype decl) -> typing_spine_x Σ Γ (dtype decl) args ty ->
    match nth_error args decl.(rarg) with
    | Some arg => ∑ ind u indargs,
        (Σ ;;; Γ |-x arg : mkApps (tInd ind u) indargs) ×
        check_recursivity_kind (lookup_env Σ) (inductive_mind ind) Finite
    | None => ∑ na dom codom, ws_cumul_pb_x Cumul Σ Γ (tProd na dom codom) ty
    end.
Proof. exact: (wf_fixpoint_spine_xm (rmb_cumul_ws MB) (fun Σ wfΣ => rmb_ws_cumul MB Σ (wfΣ := wfΣ)) (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_wf_cofixpoint_spine (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u mfix idx d args args' :
    rew_env Σ -> wf_cofixpoint Σ mfix -> nth_error mfix idx = Some d ->
    isType_x Σ Γ (dtype d) -> typing_spine_x Σ Γ (dtype d) args (mkApps (tInd ind u) args') ->
    check_recursivity_kind (lookup_env Σ) (inductive_mind ind) CoFinite.
Proof. exact: (wf_cofixpoint_spine_xm (rmb_cumul_ws MB) (fun Σ wfΣ => rmb_ws_cumul MB Σ (wfΣ := wfΣ)) (fun Σ wfΣ => rmb_validity MB Σ (wfΣ := wfΣ)) (rm_ok MB) (rm_guard MB) Σ (wfΣ := wfΣ)). Qed.

Lemma rmb_context_pres_let_bodies_redx (MB : rew_meta R) (Σ : global_env_ext) Γ Γ' t u :
    All2_fold (fun _ _ => pres_let_bodies) Γ Γ' ->
    Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ' |- t ⇝x* u.
Proof. exact: (context_pres_let_bodies_redx Σ). Qed.

(** ** Corollaries *)

(** [rmb_cumul_ws] between the type of a typed term and a typed type
    (the [noevar] premises from typing). *)
Lemma rmb_cumul_ws_typed (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u x s :
  rew_env Σ -> Σ ;;; Γ |-x x : t -> Σ ;;; Γ |-x u : tSort s ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u.
Proof. exact: (cumul_ws_typed (rmb_cumul_ws MB) Σ (wfΣ := wfΣ)). Qed.

(** The [noevar] premises of [rmb_ws_trans], from typing
    ([RewMetaInv.typing_x_noevar]). *)
Lemma typing_x_noevar_ctx (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  Σ ;;; Γ |-x t : T -> noevar_ctx Γ.
Proof. by case/(typing_x_noevar Σ). Qed.

Lemma typing_x_noevar_term (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  Σ ;;; Γ |-x t : T -> noevar t.
Proof. by case/(typing_x_noevar Σ). Qed.

Lemma typing_x_noevar_type (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  Σ ;;; Γ |-x t : T -> noevar T.
Proof. by case/(typing_x_noevar Σ). Qed.

(** As [PCUICRedTypeIrrelevance]'s [ws_cumul_pb_pres_let_bodies], for
    [ws_cumul_pb_x] at [Conv]: conversion only depends on the let-bodies
    of the context ([context_pres_let_bodies_redx]). *)
Lemma ws_x_pres_let_bodies {MB : rew_meta R} (Σ : global_env_ext)
    {wfΣ : wf Σ} (HE : rew_env Σ) Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> is_closed_context Γ' ->
  ws_cumul_pb_x Conv Σ Γ t u -> ws_cumul_pb_x Conv Σ Γ' t u.
Proof.
move=> Hp HΓ'.
have Hl := All2_fold_length Hp.
have Ho : forall x, is_open_term Γ x -> is_open_term Γ' x by move=> x; rw Hl.
have Hr : forall x y, Σ ;;; Γ |- x ⇝x y -> Σ ;;; Γ' |- x ⇝x* y.
{ by move=> x y r; apply: (context_pres_let_bodies_redx Σ _ _ _ _ Hp); exact: rt_step. }
elim=> {t u} [t u _ ht hu hc|t u v _ ht hu hv r _ IH|t u v _ ht hu hv _ IH r].
- by apply: wsx_compare => //; apply: Ho.
- exact: (redx_ws_cumul_pb_x_left (rm_ok MB) Σ (wfΣ := wfΣ) _ _ _ _ _ (Hr _ _ r) (Ho _ ht) IH).
- exact: (redx_ws_cumul_pb_x_right (rm_ok MB) Σ (wfΣ := wfΣ) _ _ _ _ _ (Hr _ _ r) (Ho _ hu) IH).
Qed.

Section Derived.
Context {MB : rew_meta R} (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

(** As [PCUICClosedTyp]'s [wf_local_closed_context] after [typing_wf_local]. *)
Lemma typing_x_closed_context Γ t T : Σ ;;; Γ |-x t : T -> is_closed_context Γ.
Proof using MB wfΣ HE. by move=> h; case: (rmb_typing_closed MB Σ _ _ _ HE h). Qed.

(** As [PCUICClosedTyp.subject_is_open_term]. *)
Lemma typing_x_open_term Γ t T : Σ ;;; Γ |-x t : T -> is_open_term Γ t.
Proof using MB wfΣ HE. by move=> h; case: (rmb_typing_closed MB Σ _ _ _ HE h). Qed.

(** As [PCUICClosedTyp.type_is_open_term]. *)
Lemma typing_x_open_type Γ t T : Σ ;;; Γ |-x t : T -> is_open_term Γ T.
Proof using MB wfΣ HE. by move=> h; case: (rmb_typing_closed MB Σ _ _ _ HE h). Qed.

(** As [PCUICValidity.type_App']. *)
Lemma type_App'_x Γ t na A B u :
  Σ ;;; Γ |-x t : tProd na A B -> Σ ;;; Γ |-x u : A -> Σ ;;; Γ |-x tApp t u : B {0 := u}.
Proof.
  move=> Ht Hu; have [_ [s [Hs _]]] := rmb_validity MB Σ _ _ _ HE Ht.
  exact: (@typeg_App _ cumulx Σ Γ t na A B s u Hs Ht Hu).
Qed.

End Derived.

End Proved.

(** As [PCUICSR.type_reduction]: a term has the reducts of its type as
    types. *)
Lemma type_reduction_x `{R : rew_rules} {cf : checker_flags}
    {MB : rew_meta R} {SR : rew_sr R} (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T U :
  rew_env Σ -> Σ ;;; Γ |-x t : T -> Σ ;;; Γ |- T ⇝x* U -> Σ ;;; Γ |-x t : U.
Proof.
move=> HE ht hr.
have [_ [s [hs _]]] := rmb_validity MB Σ _ _ _ HE ht.
have [hΓ _ hT] := rmb_typing_closed MB Σ _ _ _ HE ht.
apply: (@typeg_Cumul _ cumulx Σ Γ t T U s ht).
- exact: rsr_subject_reduction SR Σ wfΣ _ _ _ _ HE hs hr.
- exact: (rmb_ws_cumul MB Σ _ _ _ _ HE (rmb_red_ws_cumul MB Σ _ _ _ _ HE hΓ hT hr)).
Qed.

(** Type preservation of the integer rules: [PrimRed.prim_step_typing]'s
    argument with the extended inversion and spine lemmas. *)
(** Type preservation of the rules on arrays, for the extended typing:
    [PrimRed.arr_step_typing]'s argument with the extended inversion and
    spine lemmas. *)
Lemma arr_rules_typed `{PT : prim_table} {cf : checker_flags} (MB : rew_meta prim_rules)
    (Σ : global_env_ext) Γ t u T : wf Σ.1 -> prim_table_wf Σ.1 ->
  arr_step t u -> Σ ;;; Γ |-x t : T -> Σ ;;; Γ |-x u : T.
Proof.
move=> wfΣ HT [kn op v A0 args r hop hev] ht.
have [T0 [hc hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HT ht.
have [cb [hwf hd hcons hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HT hc.
case ek: (primitive_constant Σ primInt) => [kint|]; last first.
{ exfalso; have [kint [cb' [hk _]]] := ptw_arr_op _ HT _ _ hop; by rw ek in hk. }
(* the type of the operation, up to the names of its binders *)
have [hb eT] : cst_body cb = None /\
  cst_type cb = arr_op_type_n (prod_name 0 (cst_type cb)) (prod_name 1 (cst_type cb))
    (prod_name 2 (cst_type cb)) (prod_name 3 (cst_type cb)) kint pt_array arr_univ op.
{ have [kint' [cb' [hk [hd' [hb [hu [hty]]]]]]] := ptw_arr_op _ HT _ _ hop.
  rw ek in hk; case: hk => ?; subst kint'.
  have ecb := PCUICGlobalEnv.declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hd'); subst cb'.
  by split => //; exact: arr_op_type_upto. }
have hhas : pt_has_arr_op by exists kn, op.
have [hpa hpa'] := ptw_array _ HT hhas.
have [cba [hda hia]] := declared_constant_sig Σ (wfΣ := wfΣ) pt_array _ hpa'.
have [_ hci] := ptw_arr_int _ HT kint hhas ek.
have [cbi [hdi hii]] := declared_constant_sig Σ (wfΣ := wfΣ) kint _ hci.
have hcT : Σ ;;; Γ |-x tConst kn [v] : (cst_type cb)@[[v]] :=
  @typeg_Const _ cumulx Σ Γ kn [v] cb hwf hd hcons.
have hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HT hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HT hcT) hcum.
pose spine_prod := @typing_spine_prod_inv_x _ _ (rmb_cumul_ws MB) (rmb_ws_cumul MB) (rm_ok MB)
  (rm_guard MB) Σ wfΣ HT.
move: hsp'; rw eT arr_op_type_n_inst.
set n0 := prod_name 0 _; set n1 := prod_name 1 _; set n2 := prod_name 2 _; set n3 := prod_name 3 _.
rw /arr_op_type_n => /spine_prod [hA0 hsp0].
clear hpa' hci hc hsp hcum hcT ht eT hb.
have hwv := VMC.Spec.RewMetaWfUniv.typing_x_wf_sort Σ (wfΣ := wfΣ) _ _ _ hA0.
(* [array@{w} ty ≤ array@{v} A0] gives [ty = A0]: no rule rewrites [array] *)
have hn : forall ui' args' u',
  @rew_step prim_rules Σ (mkApps (tConst pt_array ui') args') u' -> False.
{ move=> ui' args' u'.
  exact: (prim_type_no_rule Σ (wfΣ := wfΣ) HT pt_array cba primArray ui' args' u' hda hia). }
have hnb := primitive_invariants_no_body Σ (wfΣ := wfΣ) _ _ _ hda hia.
have hinj : forall w ty, ws_cumul_pb_x Cumul Σ Γ (arr_type_term pt_array w ty)
  (arr_type_term pt_array v A0) -> ws_cumul_pb_x Conv Σ Γ ty A0.
{ move=> w ty h.
  have [hΓ ho1 ho2] := ws_x_open _ _ _ _ h.
  have [w1 [w2 [r1 r2 hcmp]]] := ws_x_red (R := prim_rules) Σ (wfΣ := wfΣ) Γ Cumul _ _ HT h.
  have [l1 [? hl1]] := invert_redx_axiom (rm_ok MB) Σ Γ pt_array [w] [ty] w1 HT hnb hn r1.
  have [l2 [? hl2]] := invert_redx_axiom (rm_ok MB) Σ Γ pt_array [v] [A0] w2 HT hnb hn r2.
  subst w1 w2.
  case: l1 hl1 r1 hcmp => [|y [|? ?]] hl1 r1 hcmp; try by exfalso; inversion hl1; subst;
    match goal with H : All2 _ _ _ |- _ => inversion H end.
  case: l2 hl2 r2 hcmp => [|y0 [|? ?]] hl2 r2 hcmp; try by exfalso; inversion hl2; subst;
    match goal with H : All2 _ _ _ |- _ => inversion H end.
  have rty : Σ ;;; Γ |- ty ⇝x* y by inversion hl1.
  have rA0 : Σ ;;; Γ |- A0 ⇝x* y0 by inversion hl2.
  have hc : compare_term Σ (global_ext_constraints Σ) Conv y y0 by inversion hcmp.
  move: ho1 ho2; rw /arr_type_term /= => ho1 ho2.
  exact: (red_compare_ws_x (rm_ok MB) Σ (wfΣ := wfΣ) Γ Conv ty A0 _ _ hΓ ho1 ho2 rty rA0 hc). }
have hretype : forall x X s, Σ ;;; Γ |-x x : X -> Σ ;;; Γ |-x A0 : tSort s ->
  ws_cumul_pb_x Cumul Σ Γ X A0 -> Σ ;;; Γ |-x x : A0.
{ move=> x X s hx hs hc.
  exact: (@typeg_Cumul _ cumulx Σ Γ x X A0 s hx hs (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HT hc)). }
(* an array literal of type [array@{v} A0] has elements of type [A0] *)
have hlit : forall a l d, term_arr a = Some (l, d) -> Σ ;;; Γ |-x a : arr_type_term pt_array v A0 ->
  (Σ ;;; Γ |-x d : A0) × All (fun x => Σ ;;; Γ |-x x : A0) l.
{ move=> a l d; case: a => // -[tag m]; case: m => //= ar; case: ifP => // _ [<- <-] ha.
  have [pty [cdecl [_ hpt hdp hinv hhyps hcum']]] :=
    rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HT ha.
  change (primitive_constant Σ primArray = Some pty) in hpt.
  rw hpa in hpt; case: hpt => ?; subst pty.
  inversion hhyps; subst.
  change (prim_type _ _) with (arr_type_term pt_array (array_universe ar) (array_type ar)) in hcum'.
  have hconv := ws_x_conv_cumul _ _ _ _ (hinj _ _ hcum').
  split; first exact: hretype _ _ _ hdef hA0 hconv.
  exact: All_impl hvalue (fun x hx => hretype _ _ _ hx hA0 hconv). }
clear hinj hretype hn hnb.
have hmk : forall l d, Σ ;;; Γ |-x d : A0 -> All (fun x => Σ ;;; Γ |-x x : A0) l ->
  Σ ;;; Γ |-x arr_lit v A0 d l : arr_type_term pt_array v A0.
{ move=> l d hd0 hl.
  have := @typeg_Prim _ cumulx Σ Γ (primArray; primArrayModel {| array_universe := v;
    array_type := A0; array_default := d; array_value := l |}) pt_array cba hwf hpa hda hia.
  by apply; constructor. }
have hint : forall i, Σ ;;; Γ |-x tInt i : tConst kint [].
{ move=> i; have := @typeg_Prim _ cumulx Σ Γ (primInt; primIntModel i) kint cbi hwf ek hdi hii.
  by apply; constructor. }
have hfin : forall x X, Σ ;;; Γ |-x x : X -> typing_spine_x Σ Γ X [] T -> Σ ;;; Γ |-x x : T.
{ move=> x X hx hs.
  have [hTT hRT] : isType_x Σ Γ T × ws_cumul_pb_x Cumul Σ Γ X T by inversion hs.
  have [_ [s [hs' _]]] := hTT.
  exact: (@typeg_Cumul _ cumulx Σ Γ _ X T s hx hs'
    (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HT hRT)). }
have hti : forall a i, term_int a = Some i -> a = tInt i.
{ by case=> // -[tag m]; case: m => //= i0 i [<-]. }
move: hsp0; case: op hop hev => hop; case: args => [|a [|b [|c [|? ?]]]] //= hev.
all: rw /subst1 /= ?lift0_id.
- case E: (term_int a) hev => [n|] // [<-]; rw (hti _ _ E) => /spine_prod [_].
  rw /subst1 /= simpl_subst_k // (simpl_subst_rec A0 [tInt n] 1 1 0) //=; try lia.
  move/spine_prod => [hb0]; rw /subst1 /= simpl_subst_k // => hs.
  apply: (hfin _ _ _ hs); apply: (hmk _ _ hb0); rw /ArrOps.arr_make.
  elim: (ArrOps.trunc_size n) => [|k ih] /=; first exact: All_nil.
  by constructor.
- case Ea: (term_arr a) hev => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-] /=.
  move/spine_prod => [ha0]; rw /subst1 /= (simpl_subst_rec A0 [a] 1 1 0) //=; try lia.
  move/spine_prod => [_]; rw /subst1 /= simpl_subst_k // => hs.
  have [hd0 hl] := hlit _ _ _ Ea ha0.
  apply: (hfin _ _ _ hs); rw /ArrOps.arr_get.
  by elim: hl (ArrOps.int_nat i) => [|x l0 hx _ ih] [|k] //=.
- case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
  move/spine_prod => [ha0]; rw /subst1 /= simpl_subst_k // => hs.
  have [hd0 hl] := hlit _ _ _ Ea ha0; exact (hfin _ _ hd0 hs).
- case Ea: (term_arr a) hev => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-] /=.
  move/spine_prod => [ha0]; rw /subst1 /= (simpl_subst_rec A0 [a] 1 1 0) //; try lia.
  rw (simpl_subst_rec A0 [a] 2 2 0) //; try lia.
  move/spine_prod => [_]; rw /subst1 /= simpl_subst_k //.
  rw (simpl_subst_rec A0 [b] 1 1 0) //=; try lia.
  move/spine_prod => [hc0]; rw /subst1 /= simpl_subst_k // => hs.
  have [hd0 hl] := hlit _ _ _ Ea ha0.
  apply: (hfin _ _ _ hs); apply: (hmk _ _ hd0); rw /ArrOps.arr_set.
  by elim: hl (ArrOps.int_nat i) => [|x l0 hx hl0 ih] [|k] /=; constructor.
- case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
  move/spine_prod => [ha0]; rw /subst1 /= simpl_subst_k // => hs.
  have [hd0 hl] := hlit _ _ _ Ea ha0; exact (hfin _ _ (hmk _ _ hd0 hl) hs).
- case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
  move/spine_prod => [ha0] hs; exact (hfin _ _ (hint _) hs).
Qed.

Lemma prim_rules_typed `{PT : prim_table} {cf : checker_flags} :
  rew_meta prim_rules -> rew_rules_typed prim_rules.
Proof.
move=> MB Σ Γ t u T wfΣ HT [kn op xs r hop hev|t0 u0 h] ht; last exact: arr_rules_typed MB Σ Γ _ _ _ wfΣ HT h ht.
have hlen := PrimOps.prim_op_eval_arity _ _ _ hev.
have hkind := PrimOps.prim_op_eval_kind _ _ _ hev.
have [A0 [hc hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HT ht.
have [cb [hwf hd hcons hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HT hc.
(* the integer type: [primitive_constant] computes it *)
case ek: (primitive_constant Σ primInt) => [kint|]; last first.
{ exfalso; have [kint [cb' [hk _]]] := ptw_op _ HT _ _ hop; by rw ek in hk. }
have hty : cst_type cb = prim_op_type kint op.
{ have [kint' [cb' [hk [hd' [_ [_ hty]]]]]] := ptw_op _ HT _ _ hop.
  rw ek in hk; case: hk => ?; subst kint'.
  by rw (PCUICGlobalEnv.declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hd')). }
have hcT : Σ ;;; Γ |-x tConst kn [] : (cst_type cb)@[[]] :=
  @typeg_Const _ cumulx Σ Γ kn [] cb hwf hd hcons.
have hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HT hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HT hcT) hcum.
set Rk := prim_kind_type kint (PrimOps.prim_res_kind_of op) in hkind *.
have hRk : closedn 0 Rk by rw /Rk; case: (PrimOps.prim_res_kind_of op).
(* the type of the constant is [int -> .. -> int -> Rk], one [int] per
   argument (one, two or three) *)
set na := {| binder_name := nAnon; binder_relevance := rel_of_Type |}.
pose Δ := map (fun _ => vass na (tConst kint [])) xs.
have Eop : (cst_type cb)@[[]] = it_mkProd_or_LetIn Δ Rk.
{ rw hty /prim_op_type -hlen /Δ /tImpl /Rk; move: hev.
  case: (xs) => [|? [|? [|? [|? ?]]]] //= _; case: (PrimOps.prim_res_kind_of op) => //. }
rw Eop -(app_nil_r (map _ xs)) in hsp'.
have hca : #|map (fun i => tInt i) xs| = context_assumptions Δ.
{ rw /Δ length_map; elim: (xs) => //= ? ? ->. by []. }
have [sub hsp0] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ Δ Rk _ [] T HT hca hsp'.
rw PCUICClosed.subst_closedn // in hsp0.
have [hTT hRT] : isType_x Σ Γ T × ws_cumul_pb_x Cumul Σ Γ Rk T by inversion hsp0.
(* the result, typed in the empty context ([PrimRed.prim_res_typing]) and
   weakened to [Γ] *)
have hres : Σ ;;; Γ |-x prim_res_term r : Rk.
{ have h0 := typing_typing_x (R := @prim_rules PT) Σ (wfΣ := wfΣ) [] _ _
    (prim_res_typing (PT := PT) Σ (wfΣ := wfΣ) HT [] kint r _ localenv_nil ek
       (ex_intro _ kn (ex_intro _ op (conj hop erefl))) hkind).
  have := rmb_weakening MB Σ (wfΣ := wfΣ) [] Γ _ _ HT _ h0.
  rw app_context_nil_l => /(_ hwf).
  rw !lift_closed //; case: (r) => [i|[]|[]|[]|[]] //. }
have [_ [s [hs _]]] := hTT.
exact: (@typeg_Cumul _ cumulx Σ Γ _ Rk T s hres hs
  (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HT hRT)).
Qed.
