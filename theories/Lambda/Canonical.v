(** * Canonical forms of typed terms

    Facts on the shape of the types of well-typed heads, used to rule out
    the cases where the VM finds a closure, a product, a sort or a
    constructor block where another kind of value is expected.

    - Constructors ([ctor_full_type_ind], [ctor_over_typed_false]): the
      typing spine of a constructor application is that of an
      [it_mkProd_or_LetIn] over [ind_npars + cstr_arity] assumptions ending
      in an applied inductive type ([ctor_spine], as in
      [ClosProd.ctor_partial_type_prod]): with exactly that many arguments
      the type reduces to an applied inductive type, with more the
      inductive type would be cumulative below a product.
    - Products, sorts and inductive types applied to too many arguments
      ([prod_app_typed_false], [sort_app_typed_false],
      [ind_over_typed_false]): their type is (or ends in) a sort, which is
      not cumulative below a product.
    - Fixpoints ([fix_partial_type_prod], [fix_rarg_ind],
      [fix_full_rarg_ind]): from [PCUICClassification.wf_fixpoint_spine],
      applied to the typing spine of the declared type [dtype d]
      ([fix_spine]).

    The terms are typed in PCUIC extended with rewrite rules
    ([RewTyping.typing_x], for any rule set [R]: the primitive operations
    for the VM), with its metatheory [RewMeta.rew_meta] ([MB]) and
    the conditions of the rules on [Σ] ([HE : rew_env Σ]); the facts are
    MetaRocq's proofs replayed on the lemmas of RewMetaProved.v. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICWellScopedCumulativity PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICArities PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICClassification.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaProved.
From VMC.Lambda Require Import Translate ClosProd.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".

Section CanonicalForms.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context {MB : rew_meta R} (HE : rew_env Σ).

Lemma typing_spine_cons_prod Γ ty a l T :
  typing_spine_x Σ Γ ty (a :: l) T -> ∑ na A B, ws_cumul_pb_x Cumul Σ Γ ty (tProd na A B).
Proof. by move=> h; inversion h; do 3 eexists; eassumption. Qed.

Lemma typing_spine_over_prod Γ Δ C args T :
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ C) args T ->
  context_assumptions Δ < #|args| ->
  ∑ sub na A B, ws_cumul_pb_x Cumul Σ Γ (subst0 sub C) (tProd na A B).
Proof.
move=> hsp Hlt.
rw -(firstn_skipn (context_assumptions Δ) args) in hsp.
have Hl : #|firstn (context_assumptions Δ) args| = context_assumptions Δ.
{ by rw length_firstn; lia. }
have [sub hsp'] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hl hsp.
move: hsp'; case E: (skipn _ args) => [|a rest] hsp'.
- by move: (f_equal (@length _) E); rw length_skipn /=; lia.
- have [na [A [B Hc]]] := typing_spine_cons_prod _ _ _ _ _ hsp'.
  by exists sub, na, A, B.
Qed.

Lemma ctor_spine Γ ind c u args mib oib cdecl tag T :
  ctor_info Σ ind c mib oib cdecl tag ->
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) args : T ->
  ∑ Δ X, typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) X)) args T ×
    (context_assumptions Δ = ind_npars mib + cstr_arity cdecl)%nat.
Proof.
move=> [Hl _] Ht.
have Hd := declared_constructor_from_gen
  (lookup_constructor_declared_gen (id := (ind, c)) Hl).
have [A [HC hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE Ht.
have [mdecl' [idecl' [cdecl' [wfΓ declc' cu cum]]]] :=
  rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE HC.
have [? [? ?]] := declared_constructor_inj
  (@declared_constructor_to_gen _ _ _ _ _ _ _ _ wfΣ Hd)
  (@declared_constructor_to_gen _ _ _ _ _ _ _ _ wfΣ declc').
subst mdecl' idecl' cdecl'.
have {}hsp := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE
    (@typeg_Construct _ cumulx Σ _ _ _ _ _ _ _ wfΓ declc' cu)) cum.
have [[onmind _] [? [_ onc]]] := on_declared_constructor Hd.
rw /type_of_constructor onc.(cstr_eq) -it_mkProd_or_LetIn_app
  PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn in hsp.
have Hlt : inductive_ind ind < #|ind_bodies mib| by exact: (nth_error_Some_length Hd.1.2).
have E : #|(cstr_args cdecl ++ ind_params mib)@[u]| + 0 = #|cstr_args cdecl| + #|ind_params mib| by len.
rw E /cstr_concl /cstr_concl_head /=
  (PCUICSubstitution.subst_cstr_concl_head ind u mib (cstr_args cdecl) (cstr_indices cdecl) Hlt) in hsp.
eexists _, _; split; first exact: hsp.
by len; rw (cstr_args_length onc) (onNpars onmind) Nat.add_comm.
Qed.

Lemma typing_spine_nil_cumul Γ ty T :
  typing_spine_x Σ Γ ty [] T -> ws_cumul_pb_x Cumul Σ Γ ty T.
Proof. by move=> h; inversion h. Qed.

Lemma ctor_full_type_ind Γ ind c u args mib oib cdecl tag T :
  ctor_info Σ ind c mib oib cdecl tag ->
  #|args| = ind_npars mib + cstr_arity cdecl ->
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) args : T ->
  exists u' iargs, ∥ Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') iargs ∥.
Proof.
move=> Hc Hlen Ht.
have [Δ [X [hsp HΔ]]] := ctor_spine _ _ _ _ _ _ _ _ _ _ Hc Ht.
have Hl : #|args| = context_assumptions Δ by rw HΔ.
rw -(app_nil_r args) in hsp.
have [sub /typing_spine_nil_cumul] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hl hsp.
rw subst_mkApps /= => Hcum.
have [u' [l' [Hr _ _]]] := rmb_Ind_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hcum.
by exists u', l'; constructor.
Qed.

Lemma ctor_over_typed_false Γ ind c u args mib oib cdecl tag T :
  ctor_info Σ ind c mib oib cdecl tag ->
  ind_npars mib + cstr_arity cdecl < #|args| ->
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) args : T -> False.
Proof.
move=> Hc Hlen Ht.
have [Δ [X [hsp HΔ]]] := ctor_spine _ _ _ _ _ _ _ _ _ _ Hc Ht.
have [sub [na [A [B]]]] := typing_spine_over_prod _ _ _ _ _ hsp ltac:(by rw HΔ).
by rw subst_mkApps /=; move/(rmb_ind_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HE).
Qed.

Lemma prod_app_typed_false Γ na A B a ts T :
  Σ ;;; Γ |-x mkApps (tProd na A B) (a :: ts) : T -> False.
Proof.
move=> Ht.
have [A0 [HP hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE Ht.
have [s1 [s2 [_ _ Hs]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE HP.
have [na' [A' [B' Hc]]] := typing_spine_cons_prod _ _ _ _ _ hsp.
exact: (rmb_sort_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE
  (rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE HP Hs Hc)).
Qed.

Lemma sort_app_typed_false Γ s a ts T :
  Σ ;;; Γ |-x mkApps (tSort s) (a :: ts) : T -> False.
Proof.
move=> Ht.
have [A0 [HP hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE Ht.
have [_ _ Hs] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HE HP.
have [na' [A' [B' Hc]]] := typing_spine_cons_prod _ _ _ _ _ hsp.
exact: (rmb_sort_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE
  (rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE HP Hs Hc)).
Qed.

Lemma ind_over_typed_false Γ ind u args mib oib T :
  declared_inductive Σ ind mib oib ->
  ind_npars mib + context_assumptions (ind_indices oib) < #|args| ->
  Σ ;;; Γ |-x mkApps (tInd ind u) args : T -> False.
Proof.
move=> Hd Hlen Ht.
have [A0 [HI hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE Ht.
have [mdecl' [idecl' [wfΓ decli' cu cum]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HE HI.
have [? ?] := declared_inductive_inj
  (@declared_inductive_to_gen _ _ _ _ _ _ _ wfΣ Hd)
  (@declared_inductive_to_gen _ _ _ _ _ _ _ wfΣ decli').
subst mdecl' idecl'.
have {}hsp := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE
    (@typeg_Ind _ cumulx Σ _ _ _ _ _ wfΓ decli' cu)) cum.
have [onmind onind] := on_declared_inductive Hd.
rw onind.(ind_arity_eq) -it_mkProd_or_LetIn_app
  PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn in hsp.
have [sub [na [A [B]]]] := typing_spine_over_prod _ _ _ _ _ hsp
  ltac:(by len; rw (onNpars onmind); lia).
by rw /=; apply: (rmb_sort_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE).
Qed.

(** Fixpoints: the typing spine of the declared type of the body. *)
Lemma fix_spine Γ mfix i d ts T :
  nth_error mfix i = Some d ->
  Σ ;;; Γ |-x mkApps (tFix mfix i) ts : T ->
  wf_fixpoint Σ mfix × isType_x Σ Γ (dtype d) × typing_spine_x Σ Γ (dtype d) ts T.
Proof.
move=> Hn Ht.
have [A [HF hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE Ht.
have [decl [Hg Hn' Hty Hbo Hwf Hc]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HE HF.
move: Hn'; rw Hn => -[E]; subst decl.
have HF' : Σ ;;; Γ |-x tFix mfix i : dtype d.
{ apply: (@typeg_Fix _ cumulx) => //.
  exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE HF). }
have HT := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE HF'.
split => //; split => //.
exact: (rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE hsp HT Hc).
Qed.

Lemma fix_partial_type_prod Γ mfix i d ts T :
  nth_error mfix i = Some d -> #|ts| <= rarg d ->
  Σ ;;; Γ |-x mkApps (tFix mfix i) ts : T ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
move=> Hn Hle Ht.
have [Hwf [HT hsp]] := fix_spine _ _ _ _ _ _ Hn Ht.
have := rmb_wf_fixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hwf Hn HT hsp.
rw (proj2 (nth_error_None _ _) Hle) => -[na [A [B Hc]]].
have [na' [A' [B' [Hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hc.
by exists na', A', B'; constructor.
Qed.

Lemma fix_rarg_ind Γ mfix i d ts T a :
  nth_error mfix i = Some d -> nth_error ts (rarg d) = Some a ->
  Σ ;;; Γ |-x mkApps (tFix mfix i) ts : T ->
  ∑ ind u iargs, (Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs) ×
    check_recursivity_kind (lookup_env Σ) (inductive_mind ind) Finite.
Proof.
move=> Hn Ha Ht.
have [Hwf [HT hsp]] := fix_spine _ _ _ _ _ _ Hn Ht.
by have := rmb_wf_fixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hwf Hn HT hsp; rw Ha.
Qed.

Lemma fix_full_rarg_ind Γ mfix i d ts T :
  nth_error mfix i = Some d -> rarg d < #|ts| ->
  Σ ;;; Γ |-x mkApps (tFix mfix i) ts : T ->
  ∑ a ind u iargs, (nth_error ts (rarg d) = Some a) ×
    (Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs).
Proof.
move=> Hn Hlt Ht.
case Ha: (nth_error ts (rarg d)) => [a|]; last by move/nth_error_None: Ha; lia.
have [ind [u [iargs [Hty _]]]] := fix_rarg_ind _ _ _ _ _ _ _ Hn Ha Ht.
by exists a, ind, u, iargs.
Qed.

End CanonicalForms.
