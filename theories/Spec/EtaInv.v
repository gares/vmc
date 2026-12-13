(** * Inversion of conversion with eta for well-typed types (PLAN.md, M3)

    MetaRocq proves, for its conversion without eta, the inversion lemmas
    that follow from confluence: a type convertible to a product reduces to
    a product with convertible domain and codomain, two convertible
    applied inductive types are the same inductive type with convertible
    arguments, a product is not convertible to an inductive type
    ([PCUICConversion]: [ws_cumul_pb_Prod_l_inv], [ws_cumul_pb_Ind_l_inv],
    [invert_cumul_prod_ind], ...). This file states their analogues for
    [convSpecη] ([ConvEta.v]), which MetaRocq does not provide, as one
    record of hypotheses, [eta_inv]:

    - [ei_relevance]: eta-convertible types have sorts of the same
      relevance;
    - [ei_prod]: of two eta-convertible types, one reduces to a product
      if and only if the other does;
    - [ei_heads]: injectivity and discrimination of type heads up to eta:
      two eta-convertible types that reduce to products have eta-convertible
      domains and codomains; that reduce to applied inductive types, the
      same inductive type and eta-convertible arguments; a product is not
      eta-convertible to an applied inductive type.

    Each side is a type ([T : tSort s]) in its own context, [Γ] and [Γ2],
    which differ only in the types of assumptions, up to eta ([ctx_eta]):
    this is how the two sides of a VM comparison are typed (VmInv.v).

    ** Why they hold, and why they are not proved here

    All three are corollaries of one standard fact, Church–Rosser for
    beta(iota, delta, zeta, ...)+eta, which fails on Church-style terms
    with untyped eta ([fun x : A => (fun y : B => y) x] reduces to
    [fun y : B => y] by eta and to [fun x : A => x] by beta; Nederpelt
    1973), but holds on domain-erased terms (pure lambda calculus with the
    other reductions; Barendregt 1984 for beta-eta), together with
    eta postponement (a beta-eta reduction sequence can be reordered into
    beta steps followed by eta steps; Takahashi 1995, "Parallel reductions
    in lambda-calculus"). For two well-typed eta-convertible types: their
    erasures beta-reduce to two terms with a common eta-reduct; the beta
    steps lift to the typed terms (erasure commutes with substitution);
    an eta-reduct of a product (an applied inductive type) is a product
    (an applied inductive type) with eta-reduced parts, and its
    eta-expansions are products or abstractions, the latter excluded by
    typing (an abstraction is not a type, and its eta-redex body would
    apply a product or an inductive type). For typed Church-style
    calculi Church-Rosser for well-typed terms is obtained by Salvesen
    ("The Church-Rosser property for pure type systems with beta-eta
    reduction", 1991) and Geuvers (PhD thesis "Logics and type systems",
    1993; Geuvers and Werner, LICS 1994) for normalizing PTSs, through
    subject reduction for eta. With cumulativity, subject reduction for eta
    fails ([fun x : Type@{i} => f x] with [f : Type@{j} -> C], [i < j]),
    so the domain-erased route is the one that applies to PCUIC; the
    relevance statement additionally needs the relevance of the sort of a
    type to be invariant under these steps (beta steps by subject
    reduction; eta steps since the relevance of a type is that of the
    codomain of its products, of its inductive type, or of the sort at the
    end of the type of its head variable, none of which an eta step
    changes). A proof in Rocq means redoing
    MetaRocq's confluence development ([PCUICParallelReduction],
    [PCUICConfluence], several thousand lines) for erased terms with eta,
    plus the eta-postponement and lifting arguments: out of the scope of
    the VM proof.

    Each hypothesis is phrased on types with an eta-convertibility in the
    context [Γ] of the left-hand side, the form in which the VM
    invariant uses it. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICRedTypeIrrelevance.
From VMC.Spec Require Import ConvEta.

Set Default Goal Selector "!".

Section EtaInv.
Context {cf : checker_flags} (Σ : global_env_ext).

(** ** Contexts up to eta

    [ctx_eta Γ Γ']: same length, same let-bodies, eta-convertible types
    (each in the prefix of [Γ] before it). *)

Definition ctx_eta_decl (Δ Δ' : context) (d d' : context_decl) : Type :=
  (decl_body d = decl_body d') × (Σ ;;; Δ |- decl_type d =η decl_type d').

Definition ctx_eta (Γ Γ' : context) : Prop := ∥ All2_fold ctx_eta_decl Γ Γ' ∥.

Lemma ctx_eta_refl Γ : ctx_eta Γ Γ.
Proof.
  constructor; elim: Γ => [|d Γ IH]; constructor => //.
  by split => //; exact: convSpecη_refl.
Qed.

Lemma ctx_eta_cons Γ Γ' d d' :
  ctx_eta Γ Γ' -> decl_body d = decl_body d' -> Σ ;;; Γ |- decl_type d =η decl_type d' ->
  ctx_eta (Γ ,, d) (Γ' ,, d').
Proof. by move=> [H] Eb Ht; constructor; constructor. Qed.

Lemma ctx_eta_pres Γ Γ' : ctx_eta Γ Γ' -> ∥ All2_fold (fun _ _ => pres_let_bodies) Γ Γ' ∥.
Proof.
  move=> [H]; constructor; elim: H => [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies Eb; case: (decl_body d').
Qed.

Lemma ctx_eta_length Γ Γ' : ctx_eta Γ Γ' -> #|Γ'| = #|Γ|.
Proof. by move=> [H]; rw (All2_fold_length H). Qed.

(** ** Type heads *)

(** The heads that the inversion lemmas are about. *)
Inductive type_head : term -> Prop :=
| th_prod na A B : type_head (tProd na A B)
| th_ind i u args : type_head (mkApps (tInd i u) args).

(** Two type heads related up to eta: the same constructor with
    eta-convertible parts (the codomains in the context extended with the
    left-hand domain). Universe instances are not related (the
    inductive types of the VM's fragment are monomorphic). *)
Inductive eta_heads (Γ : context) : term -> term -> Prop :=
| eh_prod na1 A1 B1 na2 A2 B2 :
    ∥ Σ ;;; Γ |- A1 =η A2 ∥ -> ∥ Σ ;;; Γ ,, vass na1 A1 |- B1 =η B2 ∥ ->
    eta_heads Γ (tProd na1 A1 B1) (tProd na2 A2 B2)
| eh_ind i u1 u2 args1 args2 :
    Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =η a2 ∥) args1 args2 ->
    eta_heads Γ (mkApps (tInd i u1) args1) (mkApps (tInd i u2) args2).

(** ** The hypotheses *)

Record eta_inv : Prop := {
  (** eta-convertible types have sorts of the same relevance *)
  ei_relevance Γ Γ2 A1 A2 s1 s2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- A1 : tSort s1 -> Σ ;;; Γ2 |- A2 : tSort s2 ->
    Σ ;;; Γ |- A1 =η A2 -> relevance_of_sort s1 = relevance_of_sort s2;
  (** of two eta-convertible types, one reduces to a product if and only
      if the other does *)
  ei_prod Γ Γ2 T1 T2 s1 s2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- T1 : tSort s1 -> Σ ;;; Γ2 |- T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =η T2 ->
    (exists na1 A1 B1, ∥ red Σ Γ T1 (tProd na1 A1 B1) ∥) <->
    (exists na2 A2 B2, ∥ red Σ Γ2 T2 (tProd na2 A2 B2) ∥);
  (** injectivity and discrimination of products and applied inductive
      types up to eta *)
  ei_heads Γ Γ2 T1 T2 s1 s2 h1 h2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- T1 : tSort s1 -> Σ ;;; Γ2 |- T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =η T2 -> red Σ Γ T1 h1 -> red Σ Γ2 T2 h2 ->
    type_head h1 -> type_head h2 -> eta_heads Γ h1 h2 }.

End EtaInv.
