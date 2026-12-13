(** * The "same type" instance of [vm_inv] (PLAN.md, M3)

    [Conv.v] proves the conversion test sound for every relation [R]
    satisfying [vm_inv Σ R]; the intended instance is "well typed with
    convertible types, or both types", the situations in which Rocq's
    kernel runs the VM. This file defines that instance, [R_vm], and
    establishes what MetaRocq's (eta-free) metatheory gives about it.

    ** [R_vm]

    [R_vm Γ t1 t2]: [t1] has a type [T1] in [Γ], [t2] has a type [T2] in a
    context [Γ2] that is [Γ] up to eta-conversion of the types of its
    declarations ([ctx_eta]: same length, same let-bodies), and either
    [T1 =η T2] in [Γ], or [T1] and [T2] are sorts (both sides are types).

    - {b Types up to eta, not up to [convSpec].} With plain conversion the
      relation is not an invariant of the test: in
      [Γ = g : Type -> Type, P : (Type -> Type) -> Type,
           x : forall y, P y -> nat, z1 : P (fun T => g T), z2 : P g]
      the terms [x (fun T => g T) z1] and [x g z2] both have type [nat];
      the test compares the arguments [fun T => g T] and [g] (eta on the
      fly) and then [z1] and [z2], whose types [P (fun T => g T)] and [P g]
      are convertible only with eta. [inv_frame] demands [R Γ z1 z2].
    - {b The right-hand side has its own context.} Under a binder the test
      compares the two bodies without comparing the domains: after
      [inv_eta] or [inv_prod] the right-hand side lives under its own domain,
      which is only eta-convertible to the left one, so it is typed in its
      own context [Γ2]. The left-hand side stays in [Γ], the context in
      which [vm_inv] states the comparison.
    - {b Sorts.} The domains of two products of the same type are types of
      possibly different sorts: hence the second disjunct.

    ** What is proved here

    - [R_vm_same_type], [R_vm_types]: the kernel's calls are in [R_vm].
    - [R_vm_scope], [R_vm_wt], [R_vm_red]: the fields [inv_scope],
      [inv_wt], [inv_red] (MetaRocq: [subject_is_open_term],
      [wf_local_closed_context], [subject_reduction],
      [context_pres_let_bodies_red]).
    - [R_vm_prod_dom], [R_vm_prod_cod]: the two [R] parts of [inv_prod]
      ([inversion_Prod]); the codomain part uses its premise
      [conv_sq Γ A1 A2] only to extend [ctx_eta], no context conversion.
    - [vm_inv_same_type_false]: {b [vm_inv] holds for no relation containing
      the same-type pairs}, whatever [Σ]: [inv_prod] gives
      [eq_binder_annot na1 na2] before the domains are known convertible,
      and [P -> P] (irrelevant binder, [P : SProp]) and [Prop -> P]
      (relevant binder) both have type [SProp]. Hence [vm_conv_sound]
      cannot be instantiated with [R_vm] as [vm_inv] stands.
    - [vm_inv'] (below): [vm_inv] with the two corrections it needs (the
      binder annotation of a product, and the branches of a match, are
      only related once the domains, resp. the return types, are known
      convertible, which is the order in which the VM and [Conv.v]'s proof
      compare them); [R_vm_prod'] proves its [inv_prod] field from the
      eta-metatheory fact [eta_relevance].

    ** What needs the metatheory of conversion with eta (out of scope)

    - [eta_relevance]: eta-convertible types have sorts of the same
      relevance.
    - [inv_eta]: a type eta-convertible to a product reduces to a product
      whose domain and codomain are eta-convertible to the given ones
      (injectivity and shape preservation of products up to eta), plus the
      eta-free fact that the type of a closure reduces to a product.
    - [inv_ctor]: injectivity of inductive types up to eta (same inductive,
      eta-convertible parameters); also [u1 = u2] is false for
      universe-polymorphic inductives (the types of [@nil@{u} A] and
      [@nil@{v} A] are convertible when [u = v] holds in [Σ], without
      [u] and [v] being the same instance), so it needs [Σ]'s inductives to
      be monomorphic (then [consistent_instance_ext] forces [u = []]), or
      [vm_inv] must compare instances as [cumul_Construct] does.
    - [inv_frame]: uniqueness of types up to eta for neutral terms (an
      atom applied to frames): [c1 =η c2] must give eta-convertible
      domains (for [F_app]) and the same inductive with eta-convertible
      parameters (for [F_case]); [puinst] as for [u1 = u2]. Uniqueness up
      to eta fails for arbitrary terms under cumulativity
      ([fun x : Type@{i} => f x] and [f : Type@{j} -> C] have types with
      different domains), so the neutrality of the compared terms matters.
      For [F_case], [frame_rel] relates the branches before the return
      types are known convertible, which is false for [R_vm] (see
      [vm_inv']).

    None of these has an eta-free proof: each says that eta-convertible
    terms share a head shape, which needs confluence of beta-eta, and
    untyped eta on Church-style terms is not confluent
    ([fun x : A => (fun y : B => y) x] reduces to [fun y : B => y] and
    [fun x : A => x]); a proof would go through domain-erased terms. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion PCUICConversion PCUICSR.
From VMC.Spec Require Import ConvEta.
From VMC.Lambda Require Import Translate Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".

Section RVm.
Context {cf : checker_flags} (Σ : global_env_ext).

(** ** Contexts up to eta *)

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

Lemma ctx_eta_lb Γ Γ' : ctx_eta Γ Γ' -> ctx_lb Γ' Γ.
Proof.
  move=> [H]; constructor; elim: H => [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies -Eb; case: (decl_body d).
Qed.

Lemma ctx_eta_length Γ Γ' : ctx_eta Γ Γ' -> #|Γ'| = #|Γ|.
Proof. by move=> [H]; rw (All2_fold_length H). Qed.

(** ** The relation *)

Definition R_vm (Γ : context) (t1 t2 : term) : Prop :=
  exists Γ2 T1 T2,
    ctx_eta Γ Γ2 /\ ∥ Σ ;;; Γ |- t1 : T1 ∥ /\ ∥ Σ ;;; Γ2 |- t2 : T2 ∥ /\
    (conv_sq Σ Γ T1 T2 \/ exists s1 s2, T1 = tSort s1 /\ T2 = tSort s2).

(** The kernel's calls: two terms of convertible types, or two types. *)
Lemma R_vm_same_type Γ t1 t2 T1 T2 :
  Σ ;;; Γ |- t1 : T1 -> Σ ;;; Γ |- t2 : T2 -> Σ ;;; Γ |- T1 =s T2 -> R_vm Γ t1 t2.
Proof.
  move=> H1 H2 HT; exists Γ, T1, T2; split; first exact: ctx_eta_refl.
  by split; [|split]; [constructor..|left; constructor; exact: convSpec_convSpecη].
Qed.

Lemma R_vm_types Γ t1 t2 s1 s2 :
  Σ ;;; Γ |- t1 : tSort s1 -> Σ ;;; Γ |- t2 : tSort s2 -> R_vm Γ t1 t2.
Proof.
  move=> H1 H2; exists Γ, (tSort s1), (tSort s2); split; first exact: ctx_eta_refl.
  by split; [|split]; [constructor..|right; exists s1, s2].
Qed.

(** ** The fields provable without eta metatheory *)

Section Fields.
Context (wfΣ : wf Σ).

Lemma R_vm_scope Γ t1 t2 :
  R_vm Γ t1 t2 -> is_closed_context Γ /\ is_open_term Γ t1 /\ is_open_term Γ t2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]].
  split; first exact: (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1)).
  split; first exact: (subject_is_open_term (wfΣ := wfΣ) H1).
  have := subject_is_open_term (wfΣ := wfΣ) H2.
  by rw (ctx_eta_length _ _ Hc).
Qed.

Lemma R_vm_wt Γ t1 t2 : R_vm Γ t1 t2 -> wt_in Σ Γ t1 /\ wt_in Σ Γ t2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]]; split.
  - by exists Γ; split; [exact: ctx_eta_lb (ctx_eta_refl Γ) | exact: iswelltyped H1].
  - by exists Γ2; split; [exact: ctx_eta_lb Hc | exact: iswelltyped H2].
Qed.

Lemma R_vm_red Γ t1 t2 t1' t2' :
  R_vm Γ t1 t2 -> ∥ red Σ Γ t1 t1' ∥ -> ∥ red Σ Γ t2 t2' ∥ -> R_vm Γ t1' t2'.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] [r1] [r2].
  have [Hp] := ctx_eta_pres _ _ Hc.
  exists Γ2, T1, T2; split => //; split; last split => //.
  - by constructor; exact: subject_reduction wfΣ H1 r1.
  - by constructor; apply: subject_reduction wfΣ H2 _; exact: context_pres_let_bodies_red Hp r2.
Qed.

(** Typing of a product: its domain with the binder's relevance, its
    codomain. *)
Lemma typing_Prod_inv Γ na A B T :
  Σ ;;; Γ |- tProd na A B : T ->
  ∑ s1 s2, Σ ;;; Γ |- A : tSort s1 × relevance_of_sort s1 = binder_relevance na ×
           Σ ;;; Γ ,, vass na A |- B : tSort s2.
Proof.
  move=> /(inversion_Prod Σ wfΣ) [s1 [s2 [[_ [s [HA [Es Hr]]]] [HB _]]]] /=.
  rw /= in Es Hr; subst s.
  by exists s1, s2.
Qed.

Lemma R_vm_prod_dom Γ na1 A1 B1 na2 A2 B2 :
  R_vm Γ (tProd na1 A1 B1) (tProd na2 A2 B2) -> R_vm Γ A1 A2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]].
  have [s1 [_ [HA1 _]]] := typing_Prod_inv _ _ _ _ _ H1.
  have [s2 [_ [HA2 _]]] := typing_Prod_inv _ _ _ _ _ H2.
  exists Γ2, (tSort s1), (tSort s2); split => //.
  by split; [|split]; [constructor..|right; exists s1, s2].
Qed.

Lemma R_vm_prod_cod Γ na1 A1 B1 na2 A2 B2 :
  R_vm Γ (tProd na1 A1 B1) (tProd na2 A2 B2) -> conv_sq Σ Γ A1 A2 ->
  R_vm (Γ ,, vass na1 A1) B1 B2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] [HA].
  have [_ [s1 [_ [_ HB1]]]] := typing_Prod_inv _ _ _ _ _ H1.
  have [_ [s2 [_ [_ HB2]]]] := typing_Prod_inv _ _ _ _ _ H2.
  exists (Γ2 ,, vass na2 A2), (tSort s1), (tSort s2); split; first exact: ctx_eta_cons.
  by split; [|split]; [constructor..|right; exists s1, s2].
Qed.

(** The eta-metatheory fact the binder annotations need. *)
Definition eta_relevance : Prop :=
  forall Γ Γ2 A1 A2 s1 s2,
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- A1 : tSort s1 -> Σ ;;; Γ2 |- A2 : tSort s2 ->
    conv_sq Σ Γ A1 A2 -> relevance_of_sort s1 = relevance_of_sort s2.

Lemma R_vm_prod_annot Γ na1 A1 B1 na2 A2 B2 :
  eta_relevance ->
  R_vm Γ (tProd na1 A1 B1) (tProd na2 A2 B2) -> conv_sq Σ Γ A1 A2 ->
  eq_binder_annot na1 na2.
Proof.
  move=> Hrel [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] HA.
  have [s1 [_ [HA1 [Hr1 _]]]] := typing_Prod_inv _ _ _ _ _ H1.
  have [s2 [_ [HA2 [Hr2 _]]]] := typing_Prod_inv _ _ _ _ _ H2.
  by rw /eq_binder_annot -Hr1 -Hr2; exact: Hrel Hc HA1 HA2 HA.
Qed.

End Fields.

(** ** [vm_inv] holds for no relation containing the same-type pairs *)

Section Counterexample.

Let P := tRel 0.
Let Γ0 := [vass (mkBindAnn nAnon Relevant) (tSort sSProp)].
(** [P -> P], the binder irrelevant, and [Prop -> P], the binder relevant *)
Let t1 := tProd (mkBindAnn nAnon Irrelevant) P (tRel 1).
Let t2 := tProd (mkBindAnn nAnon Relevant) (tSort sProp) (tRel 1).

Lemma wf_Γ0 : wf_local Σ Γ0.
Proof.
  apply: localenv_cons_abs; first exact: localenv_nil.
  split => //; exists (Sort.super sSProp); split => //.
  by apply: type_Sort => //; exact: localenv_nil.
Qed.

Lemma ty_rel1 na A : wf_local Σ (Γ0 ,, vass na A) -> Σ ;;; Γ0 ,, vass na A |- tRel 1 : tSort sSProp.
Proof. by move=> Hw; have := @type_Rel cf Σ _ 1 _ Hw erefl. Qed.

Lemma ty_t1 : Σ ;;; Γ0 |- t1 : tSort sSProp.
Proof.
  have HP : Σ ;;; Γ0 |- P : tSort sSProp by have := @type_Rel cf Σ Γ0 0 _ wf_Γ0 erefl.
  have Hw : wf_local Σ (Γ0 ,, vass (mkBindAnn nAnon Irrelevant) P).
  { apply: localenv_cons_abs; first exact: wf_Γ0.
    by split => //; exists sSProp. }
  have := @type_Prod cf Σ Γ0 (mkBindAnn nAnon Irrelevant) P (tRel 1) sSProp sSProp.
  apply; last exact: ty_rel1.
  by split => //; exists sSProp.
Qed.

Lemma ty_t2 : Σ ;;; Γ0 |- t2 : tSort sSProp.
Proof.
  have HS : Σ ;;; Γ0 |- tSort sProp : tSort (Sort.super sProp).
  { by apply: type_Sort; [exact: wf_Γ0|]. }
  have Hw : wf_local Σ (Γ0 ,, vass (mkBindAnn nAnon Relevant) (tSort sProp)).
  { apply: localenv_cons_abs; first exact: wf_Γ0.
    by split => //; exists (Sort.super sProp). }
  have := @type_Prod cf Σ Γ0 (mkBindAnn nAnon Relevant) (tSort sProp) (tRel 1) (Sort.super sProp) sSProp.
  apply; last exact: ty_rel1.
  by split => //; exists (Sort.super sProp).
Qed.

Theorem vm_inv_same_type_false (R : context -> term -> term -> Prop) :
  (forall Γ t1 t2 T, Σ ;;; Γ |- t1 : T -> Σ ;;; Γ |- t2 : T -> R Γ t1 t2) ->
  ~ vm_inv Σ R.
Proof.
  move=> HR Hinv.
  have [Hna _] := inv_prod _ _ Hinv Γ0 _ _ _ _ _ _ (HR _ _ _ _ ty_t1 ty_t2).
  by move: Hna; rw /eq_binder_annot.
Qed.

End Counterexample.

Corollary R_vm_not_vm_inv : ~ vm_inv Σ R_vm.
Proof.
  apply: vm_inv_same_type_false => Γ t1 t2 T H1 H2.
  apply: (R_vm_same_type _ _ _ T T H1 H2); exact: cumul_Refl.
Qed.

(** ** The corrected invariant

    [vm_inv] with two changes, each following the order in which the VM
    (and [Conv.v]'s proof) compares the parts:
    - [inv_prod']: the binder annotations are only required equal once
      the domains are known convertible (as the codomains);
    - [frame_rel']: the branches of two matches are only related once their
      return types are known convertible ([conv_stack] compares the return
      types first). For "same type" the unconditional version is false: in
      [Γ = y : Y, f : Y -> bool, z : if f y then nat else bool],
      [match f y return (fun b => if b then nat else bool) with true => 0 | false => false]
      and [match f y return (fun _ => if f y then nat else bool) with _ => z]
      have the same type, but their [true] branches [0 : nat] and [z] do not.
    Applying them to [Conv.v] is local: in [prod_sound] (the line
    [have [Hna [HRA HRB]] := inv_prod ...]) take [Hna] from [HRB HcA]; in
    [case_sound] apply the branch part of [inv_frame] to [Hret], which is
    proved before the branches. *)

Definition frame_rel' (R : context -> term -> term -> Prop) (Γ : context) (f1 f2 : frame) : Prop :=
  match f1, f2 with
  | F_app a1, F_app a2 => R Γ a1 a2
  | F_case ci1 p1 brs1, F_case ci2 p2 brs2 =>
    ci1 = ci2 /\ puinst p1 = puinst p2 /\
    Forall2 (conv_sq Σ Γ) (pparams p1) (pparams p2) /\
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ /\
    R (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
    (conv_sq Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
     Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
               R (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2)
  | _, _ => False
  end.

Record vm_inv' (R : context -> term -> term -> Prop) : Prop := {
  inv'_scope Γ t1 t2 :
    R Γ t1 t2 -> is_closed_context Γ /\ is_open_term Γ t1 /\ is_open_term Γ t2;
  inv'_wt Γ t1 t2 : R Γ t1 t2 -> wt_in Σ Γ t1 /\ wt_in Σ Γ t2;
  inv'_red Γ t1 t2 t1' t2' :
    R Γ t1 t2 -> ∥ red Σ Γ t1 t1' ∥ -> ∥ red Σ Γ t2 t2' ∥ -> R Γ t1' t2';
  inv'_eta Γ t1 t2 :
    R Γ t1 t2 -> clos_term Σ t1 \/ clos_term Σ t2 ->
    exists na A, R (Γ ,, vass na A) (tApp (lift0 1 t1) (tRel 0)) (tApp (lift0 1 t2) (tRel 0));
  inv'_prod Γ na1 A1 B1 na2 A2 B2 :
    R Γ (tProd na1 A1 B1) (tProd na2 A2 B2) ->
    R Γ A1 A2 /\ (conv_sq Σ Γ A1 A2 -> eq_binder_annot na1 na2 /\ R (Γ ,, vass na1 A1) B1 B2);
  inv'_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
    R Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
    ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
    #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
    cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
    i1 = i2 /\ c1 = c2 /\ u1 = u2 /\ Forall2 (conv_sq Σ Γ) pars1 pars2;
  inv'_frame Γ c1 c2 f1 f2 o1 o2 :
    R Γ (zip c1 (f1 :: o1)) (zip c2 (f2 :: o2)) -> #|o1| = #|o2| ->
    conv_sq Σ Γ c1 c2 -> frame_rel' R Γ f1 f2 }.

(** The corrected record is weaker than the original. *)
Lemma vm_inv_vm_inv' R : vm_inv Σ R -> vm_inv' R.
Proof.
  move=> H; split; try by apply H.
  - move=> Γ na1 A1 B1 na2 A2 B2 /(inv_prod _ _ H) [Hna [HA HB]].
    by split => // /HB.
  - move=> Γ c1 c2 f1 f2 o1 o2 HR12 Ho Hc.
    have := inv_frame _ _ H _ _ _ _ _ _ _ HR12 Ho Hc.
    case: f1 {HR12} => [a1|ci1 p1 brs1]; case: f2 => [a2|ci2 p2 brs2] //=.
    by move=> [-> [-> [Hp [Hc' [Hret Hbrs]]]]].
Qed.

(** The [inv'_prod] field for [R_vm], from [eta_relevance]. *)
Lemma R_vm_prod' (wfΣ : wf Σ) : eta_relevance ->
  forall Γ na1 A1 B1 na2 A2 B2,
    R_vm Γ (tProd na1 A1 B1) (tProd na2 A2 B2) ->
    R_vm Γ A1 A2 /\ (conv_sq Σ Γ A1 A2 -> eq_binder_annot na1 na2 /\ R_vm (Γ ,, vass na1 A1) B1 B2).
Proof.
  move=> Hrel Γ na1 A1 B1 na2 A2 B2 HR; split; first exact: R_vm_prod_dom HR.
  move=> HA; split; first exact: R_vm_prod_annot HR HA.
  exact: R_vm_prod_cod HR HA.
Qed.

End RVm.
