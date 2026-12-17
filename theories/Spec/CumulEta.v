(** * Declarative cumulativity with lambda-eta

    [cumulSpecη Σ Γ t u] ([Σ ;;; Γ |- t ≤η u]) is the transitive closure of
    conversion with eta, [convSpecη] ([ConvEta.v]), and MetaRocq's
    declarative cumulativity, [cumulSpec] ([PCUICCumulativitySpec],
    [cumulSpec0 Σ Γ Cumul]).  Transitivity has the well-scopedness
    conditions of [cumul_Trans] and [convη_trans].

    [pbη pb] is [=η] for [Conv] and [≤η] for [Cumul]: the target relation
    of the soundness theorem of the VM's test, which the kernel runs with
    a conversion problem [pb] (CONV or CUMUL, [vconv.ml]).

    The eta rule and the congruence under arbitrary contexts stay on the
    conversion side: cumulativity only crosses the positions where
    [cumulSpec] does (the codomains of products, [pbη_Prod]), which are
    also the only positions where the VM propagates CUMUL. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion PCUICPosition PCUICClosedTyp.
From VMC.Spec Require Import ConvEta.

Set Default Goal Selector "!".

Inductive cumulSpecη {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| cumulη_conv t u :
    Σ ;;; Γ |- t =η u ->
    cumulSpecη Σ Γ t u
| cumulη_spec t u :
    Σ ;;; Γ |- t <=s u ->
    cumulSpecη Σ Γ t u
| cumulη_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    cumulSpecη Σ Γ t u ->
    cumulSpecη Σ Γ u v ->
    cumulSpecη Σ Γ t v.

Notation " Σ ;;; Γ |- t ≤η u " := (@cumulSpecη _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

(** The relation of a conversion problem: [=η] or [≤η]. *)
Definition pbη {cf : checker_flags} (pb : conv_pb) (Σ : global_env_ext)
    (Γ : context) (t u : term) : Type :=
  match pb with
  | Conv => Σ ;;; Γ |- t =η u
  | Cumul => Σ ;;; Γ |- t ≤η u
  end.

Section CumulSpecEta.
Context {cf : checker_flags} (Σ : global_env_ext).
Implicit Types (Γ : context) (t u v : term) (pb : conv_pb).

Lemma convSpecη_cumulSpecη Γ t u : Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- t ≤η u.
Proof. exact: cumulη_conv. Qed.

Lemma cumulSpec_cumulSpecη Γ t u : Σ ;;; Γ |- t <=s u -> Σ ;;; Γ |- t ≤η u.
Proof. exact: cumulη_spec. Qed.

Lemma cumulSpecη_refl Γ t : Σ ;;; Γ |- t ≤η t.
Proof. by apply: cumulη_conv; exact: convSpecη_refl. Qed.

Lemma cumulSpecη_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  Σ ;;; Γ |- t ≤η u -> Σ ;;; Γ |- u ≤η v -> Σ ;;; Γ |- t ≤η v.
Proof. exact: cumulη_trans. Qed.

(** ** The relation of a conversion problem *)

Lemma convSpecη_pbη pb Γ t u : Σ ;;; Γ |- t =η u -> pbη pb Σ Γ t u.
Proof. by case: pb => //=; exact: cumulη_conv. Qed.

Lemma pbη_cumulSpecη pb Γ t u : pbη pb Σ Γ t u -> Σ ;;; Γ |- t ≤η u.
Proof. by case: pb => //=; exact: cumulη_conv. Qed.

Lemma pbη_refl pb Γ t : pbη pb Σ Γ t t.
Proof. by apply: convSpecη_pbη; exact: convSpecη_refl. Qed.

Lemma pbη_trans pb Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  pbη pb Σ Γ t u -> pbη pb Σ Γ u v -> pbη pb Σ Γ t v.
Proof. by case: pb => /=; [exact: convη_trans | exact: cumulη_trans]. Qed.

(** Sorts: PCUIC's comparison of sorts for the problem [pb]
    ([cumul_Sort]). *)
Lemma pbη_Sort pb Γ s s' : compare_sort Σ pb s s' -> pbη pb Σ Γ (tSort s) (tSort s').
Proof.
  case: pb => /= h.
  - by apply: convη_spec; apply: cumul_Sort.
  - by apply: cumulη_spec; apply: cumul_Sort.
Qed.

(** ** Products: cumulativity crosses the codomain *)

Lemma cumulSpecη_Prod_r Γ na A B B' :
  Σ ;;; Γ ,, vass na A |- B ≤η B' -> Σ ;;; Γ |- tProd na A B ≤η tProd na A B'.
Proof.
  move=> h; move E : (Γ ,, vass na A) h => Δ h.
  elim: h E => {B B'} [B B' h|B B' h|B C B' hΔ hC _ ih1 _ ih2] E; subst Δ.
  - by apply: cumulη_conv; exact: convSpecη_Prod_r.
  - by apply: cumulη_spec; apply: cumul_Prod => //; apply: cumul_Refl.
  - have [hΓ hA] := on_free_vars_ctx_snoc_impl hΔ.
    move: hA; rw /on_free_vars_decl /test_decl /= => hA.
    apply: (cumulη_trans _ _ _ (tProd na A C) _ hΓ); [|exact: ih1|exact: ih2].
    by rw /= hA shiftnP_add.
Qed.

Lemma pbη_Prod_r pb Γ na A B B' :
  pbη pb Σ (Γ ,, vass na A) B B' -> pbη pb Σ Γ (tProd na A B) (tProd na A B').
Proof. by case: pb => /=; [exact: convSpecη_Prod_r | exact: cumulSpecη_Prod_r]. Qed.

(** The domains are convertible, the codomains related by [pb], in the
    context of the left-hand side; as [convSpecη_Prod], the steps are
    chained by transitivity, hence the well-scopedness conditions. *)
Lemma pbη_Prod pb Γ na na' A A' B B' :
  is_closed_context Γ ->
  is_open_term Γ (tProd na A B) -> is_open_term Γ (tProd na' A' B') ->
  eq_binder_annot na na' ->
  Σ ;;; Γ |- A =η A' -> pbη pb Σ (Γ ,, vass na A) B B' ->
  pbη pb Σ Γ (tProd na A B) (tProd na' A' B').
Proof.
  move=> hΓ /= /andP[hA hB] /andP[hA' hB'] hna h1 h2.
  apply: (pbη_trans _ _ _ (tProd na A B') _ hΓ).
  { by rw /= hA hB'. }
  { exact: pbη_Prod_r. }
  apply: convSpecη_pbη; apply: convSpecη_Prod => //=.
  - by rw hA hB'.
  - by rw hA' hB'.
  - exact: convSpecη_refl.
Qed.

(** ** Reduction *)

(** Closure under reduction on both sides. *)
Lemma pbη_red_both {wfΣ : wf Σ} pb Γ t u t' u' :
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  red Σ Γ t t' -> red Σ Γ u u' ->
  pbη pb Σ Γ t' u' -> pbη pb Σ Γ t u.
Proof.
  move=> hΓ ht hu rt ru h.
  have ht' : is_open_term Γ t'.
  { by apply: (red_on_free_vars rt ht); rw on_free_vars_ctx_on_ctx_free_vars. }
  have hu' : is_open_term Γ u'.
  { by apply: (red_on_free_vars ru hu); rw on_free_vars_ctx_on_ctx_free_vars. }
  apply: (pbη_trans _ _ _ t' _ hΓ ht').
  { by apply: convSpecη_pbη; exact: red_convSpecη. }
  apply: (pbη_trans _ _ _ u' _ hΓ hu' h).
  by apply: convSpecη_pbη; apply: convSpecη_sym; exact: red_convSpecη.
Qed.

End CumulSpecEta.
