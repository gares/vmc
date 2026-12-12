(** * Declarative conversion with lambda-eta (PLAN.md, workstream A)

    [convSpecη Σ Γ t u] is MetaRocq's declarative conversion [convSpec]
    ([PCUICCumulativitySpec], [cumulSpec0 Σ Γ Conv]) closed under the
    lambda-eta rule

      [tLambda na A (tApp (lift0 1 t) (tRel 0)) ≡ t],

    and under symmetry, transitivity and the congruences for [tApp] and
    [tLambda].  It is the target relation of the soundness theorem of VM
    conversion (PLAN.md, "Main theorem").

    ** Design choices

    - {b Inclusion, not a copy.}  [convSpec] is included as one rule, instead
      of copying the 30 rules of [cumulSpec0].  Its congruence rules do not
      reach under an eta step, so the congruences needed for eta inside a
      term are added explicitly; only [tApp] and [tLambda] are needed for
      milestone M1 (closures, applications, accumulators applied to
      arguments).  Congruences for [tProd], [tCase], [tProj], [tFix] and
      [tCoFix] (needed by [conv_val] on products, [Zswitch], [Zproj] and
      [Zfix] in M2) are deliberately left out for now.
    - {b Untyped eta.}  The eta rule has no typing premise and the domain [A]
      is arbitrary, as in Rocq's kernel, and as in the VM, whose closures do
      not record the domain of a lambda.  With beta this identifies
      [tLambda na A b] and [tLambda na B b] for every [A] and [B]
      (eta-expand one side, then beta-reduce).  Decided with the user: keep
      it untyped, faithful to the VM; the main theorem assumes [t] and [u]
      well-typed, where this domain irrelevance is harmless.
    - {b Congruences (decided with the user).}  The missing congruences will
      be added at the start of M2 as one generic rule for one-hole contexts
      (MetaRocq's [PCUICPosition] stacks), not one rule per constructor.
    - {b Well-scoped transitivity.}  As MetaRocq's [cumul_Trans], the
      transitivity rule requires [is_closed_context Γ] and that the middle
      term be well-scoped in [Γ] ([is_open_term Γ u]); this keeps the
      relation within the well-scoped world of [ws_cumul_pb].  Symmetry and
      the congruences have no side condition, again as in [cumulSpec0].
    - Only conversion ([Conv]) is extended; cumulativity is not needed by
      the VM, which only decides conversion. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion.

Set Default Goal Selector "!".

Inductive convSpecη {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| convη_spec t u :
    Σ ;;; Γ |- t =s u ->
    convSpecη Σ Γ t u
| convη_eta na A t :
    convSpecη Σ Γ (tLambda na A (tApp (lift0 1 t) (tRel 0))) t
| convη_sym t u :
    convSpecη Σ Γ t u ->
    convSpecη Σ Γ u t
| convη_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    convSpecη Σ Γ t u ->
    convSpecη Σ Γ u v ->
    convSpecη Σ Γ t v
| convη_App t t' u u' :
    convSpecη Σ Γ t t' ->
    convSpecη Σ Γ u u' ->
    convSpecη Σ Γ (tApp t u) (tApp t' u')
| convη_Lambda na na' A A' t t' :
    eq_binder_annot na na' ->
    convSpecη Σ Γ A A' ->
    convSpecη Σ (Γ ,, vass na A) t t' ->
    convSpecη Σ Γ (tLambda na A t) (tLambda na' A' t').

Notation " Σ ;;; Γ |- t =η u " := (@convSpecη _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

Section ConvSpecEta.
Context {cf : checker_flags} (Σ : global_env_ext).
Implicit Types (Γ : context) (t u v : term).

Lemma convSpec_convSpecη Γ t u : Σ ;;; Γ |- t =s u -> Σ ;;; Γ |- t =η u.
Proof. exact: convη_spec. Qed.

Lemma convSpecη_refl Γ t : Σ ;;; Γ |- t =η t.
Proof. by apply: convη_spec; apply: cumul_Refl. Qed.

Lemma convSpecη_sym Γ t u : Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- u =η t.
Proof. exact: convη_sym. Qed.

Lemma convSpecη_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- u =η v -> Σ ;;; Γ |- t =η v.
Proof. exact: convη_trans. Qed.

Lemma convSpecη_eta Γ na A t :
  Σ ;;; Γ |- tLambda na A (tApp (lift0 1 t) (tRel 0)) =η t.
Proof. exact: convη_eta. Qed.

Lemma convSpecη_App Γ t t' u u' :
  Σ ;;; Γ |- t =η t' -> Σ ;;; Γ |- u =η u' ->
  Σ ;;; Γ |- tApp t u =η tApp t' u'.
Proof. exact: convη_App. Qed.

Lemma convSpecη_Lambda Γ na na' A A' t t' :
  eq_binder_annot na na' ->
  Σ ;;; Γ |- A =η A' -> Σ ;;; Γ ,, vass na A |- t =η t' ->
  Σ ;;; Γ |- tLambda na A t =η tLambda na' A' t'.
Proof. exact: convη_Lambda. Qed.

(** One-step reduction is included without any side condition. *)
Lemma red1_convSpecη Γ t u : red1 Σ Γ t u -> Σ ;;; Γ |- t =η u.
Proof. by move=> h; apply: convη_spec; apply: red1_cumulSpec. Qed.

(** Multi-step reduction needs the well-scopedness conditions of
    transitivity, and [wf Σ] to know that reducts stay well-scoped
    ([red1_on_free_vars] unfolds constant bodies). *)
Lemma red_convSpecη {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t ->
  red Σ Γ t u -> Σ ;;; Γ |- t =η u.
Proof.
  move=> hΓ ht h; apply: convη_spec; apply: cumulAlgo_cumulSpec.
  exact: red_ws_cumul_pb (into_closed_red h hΓ ht).
Qed.

End ConvSpecEta.
