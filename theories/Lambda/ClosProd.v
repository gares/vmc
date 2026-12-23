(** * Types of closures reduce to products

    A well-typed abstraction, and a well-typed partial application of a
    constructor (fewer arguments than parameters plus arity), both have a
    type that reduces to a product: these are the terms the VM represents
    as closures.

    - [lambda_type_prod]: [inversion_Lambda] gives [tProd na A B ≤ T], and a
      type cumulative-above a product reduces to a product
      ([ws_cumul_pb_Prod_l_inv]).
    - [typing_spine_partial_prod]: a typing spine of [it_mkProd_or_LetIn Δ C]
      with fewer arguments than the assumptions of [Δ] ends in a type that
      reduces to a product: [Δ] splits around the first assumption left
      ([context_split_assum]), and [typing_spine_inv] instantiates the outer
      part.
    - [ctor_partial_type_prod]: the type of a constructor is an
      [it_mkProd_or_LetIn] over its parameters and arguments, with
      [ind_npars + cstr_arity] assumptions (as in [VmEtaCtor.ctor_type_ind]).

    The terms are typed in PCUIC extended with rewrite rules
    ([RewTyping.typing_x]), with the metatheory [RewMeta.rew_meta]
    ([MB], used through the lemmas of RewMetaProved.v); reduction is the extended one ([⇝x*]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICWellScopedCumulativity PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICArities PCUICGlobalEnv PCUICWeakeningEnvTyp.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaProved.
From VMC.Lambda Require Import Translate.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".

Section ClosureTypes.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context {MB : rew_meta R} (HE : rew_env Σ).

Lemma lambda_type_prod Γ na A b T :
  Σ ;;; Γ |-x tLambda na A b : T ->
  exists na' A' B', ∥ Σ ;;; Γ |- T ⇝x* tProd na' A' B' ∥.
Proof.
move=> /(rmb_inversion_Lambda MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE) [B [_ _ Hc]].
have [na' [A' [B' [Hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hc.
by exists na', A', B'; constructor.
Qed.

(** A context with more than [n] assumptions splits around an assumption
    preceded (on the outside) by exactly [n] assumptions. *)
Lemma context_split_assum n (Δ : context) :
  n < context_assumptions Δ ->
  ∑ Δin na A Δout,
    (Δ = Δin ++ vass na A :: Δout) × (context_assumptions Δout = n).
Proof.
elim: Δ => [|d Δ IH] /=; first lia.
case: (lt_dec n (context_assumptions Δ)) => Hn.
- move=> _; have [Δin [na [A [Δout [-> Hout]]]]] := IH Hn.
  by exists (d :: Δin), na, A, Δout.
- case: d => [na [b|] A] /=; first lia.
  by move=> H; exists [], na, A, Δ; split => //; lia.
Qed.

Lemma typing_spine_partial_prod Γ Δ C args T :
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ C) args T ->
  #|args| < context_assumptions Δ ->
  ∑ na A B, Σ ;;; Γ |- T ⇝x* tProd na A B.
Proof.
move=> hsp Hlt.
have [Δin [na [A [Δout [E Hout]]]]] := context_split_assum _ _ Hlt.
move: hsp; rw E it_mkProd_or_LetIn_app /= -(app_nil_r args) => hsp.
have [sub hsp'] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE (esym Hout) hsp.
move: hsp'; rw /= => hsp'.
have Hc : ws_cumul_pb_x Cumul Σ Γ (tProd na (subst0 sub A)
  (subst sub 1 (it_mkProd_or_LetIn Δin C))) T by inversion hsp'.
have [na' [A' [B' [Hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hc.
by exists na', A', B'.
Qed.

Lemma ctor_partial_type_prod Γ ind c u args mib oib cdecl tag T :
  ctor_info Σ ind c mib oib cdecl tag ->
  #|args| < ind_npars mib + cstr_arity cdecl ->
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) args : T ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
move=> [Hl _] Hlen Ht.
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
have [na [A' [B Hr]]] := typing_spine_partial_prod _ _ _ _ _ hsp
  ltac:(by len; rw (cstr_args_length onc) (onNpars onmind); lia).
by exists na, A', B; constructor.
Qed.

End ClosureTypes.
