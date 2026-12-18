(** * The "same type" instance of [vm_inv]

    [Conv.v] proves the conversion test sound for every relation [R]
    satisfying [vm_inv Σ R]; the intended instance is "well typed with
    convertible types, or both types", the situations in which Rocq's
    kernel runs the VM. This file defines that instance, [R_vm], and proves
    [vm_inv Σ R_vm] ([R_vm_vm_inv]) from MetaRocq's metatheory, assuming
    that the inductive types are monomorphic ([mono_inds]) and the facts
    that need the metatheory of conversion with eta ([eta_meta]).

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
      are convertible only with eta.
    - {b The right-hand side has its own context.} Under a binder the test
      compares the two bodies without comparing the domains: after
      [inv_eta] or [inv_prod] the right-hand side lives under its own domain,
      only eta-convertible to the left one, and MetaRocq's typing has no
      eta; so it is typed in its own context [Γ2].
    - {b Sorts.} The domains of two products of the same type are types of
      possibly different sorts: hence the second disjunct.

    ** The corrections to [vm_inv]

    As first stated, [vm_inv] held for no relation containing the same-type
    pairs; its fields were weakened in Conv.v, each to the order in which
    the VM compares the parts:
    - [inv_prod] gave [eq_binder_annot] before the domains are compared:
      [P -> P] ([P : SProp], irrelevant binder) and [Prop -> P] (relevant
      binder) both have type [SProp] ([same_type_annot_false], for every
      [Σ]); now under [conv_sq Γ A1 A2].
    - [frame_rel] related the branches of two matches unconditionally: in
      [Γ = y : Y, f : Y -> bool, z : if f y then nat else bool],
      [match f y return (fun b => if b then nat else bool) with true => 0 | false => false]
      and [match f y return (fun _ => if f y then nat else bool) with _ => z]
      have the same type but their [true] branches [0 : nat] and [z] do
      not; now under the convertibility of the return types.
    - [inv_frame] applied to any terms [c1 =η c2]: [(fun x : nat => 0) 0]
      and [(fun x : bool => 0) true] have type [nat], the heads are
      convertible by eta, the arguments have types [nat] and [bool]; now
      only for terms with the same rigid head (a variable, sort, constant, inductive
      type or constructor) under pairwise convertible frames
      ([Conv.spine_conv]), which is what the VM has checked when it
      decomposes two stacks. Rigid heads under convertible terms do not
      suffice (the first version): [match true with true => fun x : nat => 0 | ..]
      and the same with [bool] are convertible (iota, eta), and so are
      [f true] and [f false] for a let-bound
      [f := fun (b : bool) (y : if b then nat else bool) => 0]
      (delta, beta, eta); applied to [0] and [true] they have type [nat].
    - [frame_rel] required the same [case_info] before the return types are
      compared: with [z : sEmpty] (an empty inductive type in [SProp]) and
      [x : bool], [match (match x return sEmpty with _ => z) return nat with end]
      and [match (match x return bool with _ => true) return nat with _ => 0]
      have type [nat], the inner matches have return types in [SProp] and
      [Set], hence different [ci_relevance] (fixed by typing,
      [isSortRel]); now under the convertibility of the return types.

    ** What is proved, and from what

    - [R_vm_same_type], [R_vm_types]: the kernel's calls are in [R_vm].
    - [inv_scope], [inv_wt], [inv_red] ([R_vm_scope], [R_vm_wt],
      [R_vm_red]): [subject_is_open_term], [wf_local_closed_context],
      [subject_reduction], [context_pres_let_bodies_red].
    - [inv_prod]: [inversion_Prod]; the codomain part uses [conv_sq Γ A1 A2]
      only to extend [ctx_eta] (no context conversion, which would not
      exist for eta); the binder annotations from [em_relevance].
    - [inv_eta] ([R_vm_eta]): [validity], [weakening], [type_App'] from
      [em_fun].
    - [inv_ctor] ([R_vm_ctor]): the inductive type and the parameters from
      [em_ctor]; the constructor by injectivity of tags ([ctor_tag_inj]);
      the universe instances are [[]] ([inversion_mkApps],
      [inversion_Construct], [mono_inds]).
    - [inv_frame] ([R_vm_frame]): from [em_frame_app], [em_frame_case]; the
      universe instance of a match is [[]] ([inversion_Case], [mono_inds]).
      Frames of different kinds are never compared (the VM's
      [compare_stack]): [frame_rel] is trivial on them, and [em_frame_app],
      [em_frame_case] are stated on two frames of the same kind.
    - [inv_prod_cod] ([R_vm_cod_not_clos]): the codomain of a product is a
      type ([inversion_Prod]), so are its reducts (subject reduction), and
      a term denoted by a closure has a product type
      ([clos_term_type_prod]), which is not a sort. No eta metatheory.
    - [inv_cofix] ([R_vm_cofix], cofixpoints): as [inv_fix] below, by
      [inversion_CoFix]; that eta-convertible types of cofixpoints of the
      fragment have the same number of products is [em_prod_arity]; the
      eta-expansions of the bodies along their types, which the VM
      compares, have the types of the bodies ([eta_prod_typing]:
      [validity], [weakening], [type_App'], [type_Lambda]).
    - [inv_fix] ([R_vm_fix], fixpoints): [inversion_Fix] on both sides:
      the types of the functions are types (the "both types" case of
      [R_vm]); once they are eta-convertible, the relevances of the
      binders agree ([em_relevance], each type being typed at the
      relevance of its binder, [isTypeRel]) and the bodies are typed in
      the contexts of the functions at the lifted types; these contexts
      are eta-convertible ([ctx_eta_fix], weakening of [=η],
      [convSpecη_lift0]). No new hypothesis.

    ** The eta facts ([eta_meta])

    Each says that eta-convertible well-typed terms share a head shape or a
    type: they need confluence of beta-eta, which fails for untyped eta on
    Church-style terms ([fun x : A => (fun y : B => y) x] reduces to
    [fun y : B => y] and to [fun x : A => x]); a proof would go through
    domain-erased terms. Uniqueness of types up to eta also needs the
    rigidity of the terms: under cumulativity [fun x : Type@{i} => f x] and
    [f : Type@{j} -> C] have types with different domains.

    VmEta.v derives [eta_meta] ([VmEta.eta_meta_of_inv]) from three
    standard inversion properties of eta-conversion ([EtaInv.eta_inv]),
    plus [VmEta.clos_prod] (closures denote functions) and
    [VmEta.case_bodies_meta] (typing of match bodies, no new eta
    metatheory).

    ** Closures denote functions

    [em_fun] (and [inv_eta]) apply when one side is denoted by a closure
    ([clos_term]). A closure denotes only a function ([Otr.lam_like]:
    an abstraction or a constructor missing arguments, up to reduction),
    so a well-typed term denoted by a closure has a product type
    ([clos_term_type_prod], [VmEta.clos_prod_of_wf]). (Before this restriction, the closure of
    code [Lapp (Lrel 1) [Lrel 0]] denoted the variable [tRel 0], so
    [em_fun] would have given a product type to [x : SProp]: [eta_meta]
    and [vm_inv Σ R_vm] were false for every [Σ].) [vm_inv Σ R_vm] now
    follows from [wf Σ], [mono_inds Σ] and [eta_inv Σ]
    ([VmEtaCase.R_vm_vm_inv_of_inv]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion PCUICConversion PCUICSR
  PCUICValidity PCUICWeakeningTyp.
From VMC.Spec Require Import ConvEta ConvEtaWeak EtaInv.
From VMC.Lambda Require Import Syntax Otr Translate Denote Conv ClosProd.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".

Section RVm.
Context {cf : checker_flags} (Σ : global_env_ext).

(** ** Contexts up to eta ([EtaInv.ctx_eta]) *)

Local Abbreviation ctx_eta := (ctx_eta Σ).
Local Abbreviation ctx_eta_refl := (ctx_eta_refl Σ).
Local Abbreviation ctx_eta_cons := (ctx_eta_cons Σ).
Local Abbreviation ctx_eta_pres := (ctx_eta_pres Σ).
Local Abbreviation ctx_eta_length := (ctx_eta_length Σ).

Lemma ctx_eta_lb Γ Γ' : ctx_eta Γ Γ' -> ctx_lb Γ' Γ.
Proof.
  move=> [H]; constructor; elim: H => [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies -Eb; case: (decl_body d).
Qed.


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

(** *** [inv_prod_cod]: the codomain of a product is not a function *)

(** A well-typed function of at least one argument has a type that reduces
    to a product. *)
Lemma lam_like_type_prod Γ n t T :
  lam_like Σ (S n) t -> Σ ;;; Γ |- t : T -> exists na A B, ∥ red Σ Γ T (tProd na A B) ∥.
Proof.
  move=> /lam_like_shape [[na [A [b Hs]]]|[ind [c [u [args [mib [oib [cdecl [tag [Hs [Hi Hlt]]]]]]]]]]] HT.
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    exact: lambda_type_prod wfΣ _ _ _ _ _ (subject_reduction _ _ _ _ _ wfΣ HT Hr).
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    exact: ctor_partial_type_prod wfΣ _ _ _ _ _ _ _ _ _ _ Hi Hlt
      (subject_reduction _ _ _ _ _ wfΣ HT Hr).
Qed.

(** A well-typed term denoted by a closure has a type that reduces to a
    product. *)
Lemma clos_term_type_prod Γ t T :
  clos_term Σ t -> Σ ;;; Γ |- t : T -> exists na A B, ∥ red Σ Γ T (tProd na A B) ∥.
Proof.
  move=> [ρ [n [b Hd]]] HT.
  inversion Hd as [? σ t0 ? ? _ Hn HL _| | | | | | ]; subst.
  case: n Hn HL Hd => [|n] Hn HL Hd; first lia.
  exact: lam_like_type_prod _ _ _ _ (lam_like_subst _ _ _ _ _ HL) HT.
Qed.

Lemma red_sort Γ s t : red Σ Γ (tSort s) t -> t = tSort s.
Proof.
  move=> H; move Es: (tSort s) H => u H.
  elim: H Es => [x y Hxy Ex|x Ex|x y z _ IH1 _ IH2 Ex] //.
  - subst x; inversion Hxy.
    by destruct args using rev_ind; [discriminate|rw mkApps_app in H; discriminate].
  - by move: (IH1 Ex) => Ey; subst y; apply: IH2.
Qed.

(** The codomain of a product is a type, and so are its reducts: none is
    denoted by a closure. By typing alone (inversion, subject reduction). *)
Lemma R_vm_cod_not_clos Γ na1 A1 B1 t2 c1 :
  R_vm Γ (tProd na1 A1 B1) t2 -> ∥ red Σ (Γ ,, vass na1 A1) B1 c1 ∥ -> ~ clos_term Σ c1.
Proof.
  move=> [Γ2 [T1 [T2 [_ [[H1] _]]]]] [Hr] Hc.
  have [s1 [s2 [_ [HB _]]]] := inversion_Prod Σ wfΣ H1.
  have Hc1 := subject_reduction _ _ _ _ _ wfΣ HB Hr.
  have [na [A [B [Hp]]]] := clos_term_type_prod _ _ _ Hc Hc1.
  by move: (red_sort _ _ _ Hp).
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

(** The original [inv_prod] (binder annotations equal before the domains are
    compared) holds for no relation containing the same-type pairs. *)
Theorem same_type_annot_false (R : context -> term -> term -> Prop) :
  (forall Γ t1 t2 T, Σ ;;; Γ |- t1 : T -> Σ ;;; Γ |- t2 : T -> R Γ t1 t2) ->
  ~ (forall Γ na1 A1 B1 na2 A2 B2,
       R Γ (tProd na1 A1 B1) (tProd na2 A2 B2) -> eq_binder_annot na1 na2).
Proof. by move=> HR H; move: (H Γ0 _ _ _ _ _ _ (HR _ _ _ _ ty_t1 ty_t2)); rw /eq_binder_annot. Qed.

End Counterexample.

(** ** The remaining fields, from eta metatheory *)

(** The inductive types of [Σ] are monomorphic. The L1 fragment only
    translates inductive types without universe instance ([tInd ind []]);
    the VM ignores instances, and [inv_ctor] and [frame_rel] ask for equal
    instances, which fails for universe-polymorphic inductive types
    ([@nil@{u} A] and [@nil@{v} A] have convertible types when [u = v]
    holds in [Σ]). Deviation: universe-polymorphic inductive types are not
    supported. *)
Definition mono_inds : Prop :=
  forall ind mdecl idecl, declared_inductive Σ.1 ind mdecl idecl -> ind_universes mdecl = Monomorphic_ctx.

Definition types_rel (Γ : context) (T1 T2 : term) : Prop :=
  conv_sq Σ Γ T1 T2 \/ exists s1 s2, T1 = tSort s1 /\ T2 = tSort s2.

(** The facts about [R_vm] that need the metatheory of conversion with eta
    (confluence of beta-eta up to domains, hence: eta-convertible
    well-typed terms have the same head shape, injectivity of products
    and inductive types up to eta, uniqueness of types up to eta for rigid
    terms). MetaRocq has no such metatheory; they are hypotheses, one per
    use, derived in VmEta.v from [EtaInv.eta_inv] and two non-eta facts.
    [em_fun] relies on closures denoting functions ([VmEta.clos_prod]). *)
Record eta_meta : Prop := {
  (** eta-convertible types have sorts of the same relevance *)
  em_relevance Γ Γ2 A1 A2 s1 s2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- A1 : tSort s1 -> Σ ;;; Γ2 |- A2 : tSort s2 ->
    conv_sq Σ Γ A1 A2 -> relevance_of_sort s1 = relevance_of_sort s2;
  (** a closure has a product type, and a term whose type is related to it
      has an eta-convertible product type (shape and injectivity of products
      up to eta; that the type of a closure, a lambda or a partially applied
      constructor, reduces to a product is eta-free) *)
  em_fun Γ Γ2 t1 t2 T1 T2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- t1 : T1 -> Σ ;;; Γ2 |- t2 : T2 -> types_rel Γ T1 T2 ->
    clos_term Σ t1 \/ clos_term Σ t2 ->
    exists na1 A1 B1 na2 A2 B2,
      ∥ Σ ;;; Γ |- t1 : tProd na1 A1 B1 ∥ /\ ∥ Σ ;;; Γ2 |- t2 : tProd na2 A2 B2 ∥ /\
      conv_sq Σ Γ A1 A2 /\ conv_sq Σ (Γ ,, vass na1 A1) B1 B2;
  (** two full applications of constructors with related types are
      constructors of the same inductive type with eta-convertible
      parameters (injectivity of inductive types up to eta) *)
  em_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
    R_vm Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
    ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
    #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
    cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
    i1 = i2 /\ Forall2 (conv_sq Σ Γ) pars1 pars2;
  (** below an application, eta-convertible rigid terms have
      eta-convertible domains (uniqueness of types up to eta for rigid
      terms); the frames of both sides have the same kind (the VM's
      [compare_stack]) *)
  em_frame_app Γ c1 c2 a1 a2 o1 o2 :
    R_vm Γ (zip c1 (F_app a1 :: o1)) (zip c2 (F_app a2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 -> R_vm Γ a1 a2;
  (** below a match, eta-convertible rigid scrutinees have the same
      inductive type with eta-convertible parameters, so the annotations,
      binder contexts and (eta-convertible instantiated contexts) return
      types are comparable, and the branches once the return types are
      convertible *)
  em_frame_case Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2 :
    R_vm Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 ->
    Forall2 (conv_sq Σ Γ) (pparams p1) (pparams p2) /\
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ /\
    (is_assumption_context (pcontext p1) ->
     forallb (fun br => is_assumption_context (bcontext br)) brs1 ->
     R_vm (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
     (conv_sq Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
      ci1 = ci2 /\
      Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
                R_vm (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2));
  (** below a projection, eta-convertible rigid arguments have the same
      record type, so two projections of the same index are the same *)
  em_frame_proj Γ c1 c2 p1 p2 o1 o2 :
    R_vm Γ (zip c1 (F_proj p1 :: o1)) (zip c2 (F_proj p2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 -> proj_arg p1 = proj_arg p2 -> p1 = p2;
  (** eta-convertible types that are sequences of products ending in an
      applied inductive type have the same number of products (injectivity
      of products and discrimination of products and inductive types up to
      eta): the types of two compared cofixpoints of the fragment, whose
      [rarg] is this number ([Translate.cofix_rarg_ok]) *)
  em_prod_arity Γ Γ2 T1 T2 s1 s2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |- T1 : tSort s1 -> Σ ;;; Γ2 |- T2 : tSort s2 ->
    conv_sq Σ Γ T1 T2 -> prod_ind T1 -> prod_ind T2 -> prod_arity T1 = prod_arity T2 }.

Section Discharge.
Context (wfΣ : wf Σ) (Hmono : mono_inds) (Heta : eta_meta).

(** [inv_eta] *)
Lemma R_vm_eta Γ t1 t2 :
  R_vm Γ t1 t2 -> clos_term Σ t1 \/ clos_term Σ t2 ->
  exists na A, R_vm (Γ ,, vass na A) (tApp (lift0 1 t1) (tRel 0)) (tApp (lift0 1 t2) (tRel 0)).
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] Hcl.
  have [na1 [A1 [B1 [na2 [A2 [B2 [[Hp1] [[Hp2] [[HA] HB]]]]]]]]] :=
    em_fun Heta _ _ _ _ _ _ Hc H1 H2 HT Hcl.
  (* the extended contexts are well formed *)
  have wf_ext : forall Δ t na A B, Σ ;;; Δ |- t : tProd na A B -> wf_local Σ (Δ ,, vass na A).
  { move=> Δ t na A B Ht.
    have [_ [s [Hs _]]] := validity (wfΣ := wfΣ) Ht.
    have [s1 [_ [HA' [Hr _]]]] := typing_Prod_inv wfΣ _ _ _ _ _ Hs.
    apply: localenv_cons_abs; first exact: typing_wf_local Ht.
    by split => //; exists s1. }
  have app_ty : forall Δ t na A B, Σ ;;; Δ |- t : tProd na A B ->
      Σ ;;; Δ ,, vass na A |- tApp (lift0 1 t) (tRel 0) : B.
  { move=> Δ t na A B Ht.
    have Hw := wf_ext _ _ _ _ _ Ht.
    have Hl := weakening Σ Δ [vass na A] t _ wfΣ Hw Ht; rw /= in Hl.
    have Hx : Σ ;;; Δ ,, vass na A |- tRel 0 : lift0 1 A by exact: (@type_Rel cf Σ _ 0 _ Hw erefl).
    have := type_App' (wfΣ := wfΣ) Hl Hx.
    by rw /subst1 subst_rel0_lift_id. }
  exists na1, A1, (Γ2 ,, vass na2 A2), B1, B2.
  split; first exact: ctx_eta_cons.
  split; first by constructor; exact: app_ty.
  by split; [constructor; exact: app_ty | left].
Qed.

(** Monomorphic instances *)
Lemma mono_instance mdecl ind idecl u :
  declared_inductive Σ.1 ind mdecl idecl -> consistent_instance_ext Σ (ind_universes mdecl) u -> u = [].
Proof.
  move=> /Hmono E; rw E /consistent_instance_ext /consistent_instance.
  by case: u.
Qed.

Lemma ctor_instance Δ i c u args T : Σ ;;; Δ |- mkApps (tConstruct i c u) args : T -> u = [].
Proof.
  move=> /(inversion_mkApps (wfΣ := wfΣ)) [A [HC _]].
  have [mdecl [idecl [cdecl [_ [Hd [Hu _]]]]]] := inversion_Construct Σ wfΣ HC.
  exact: mono_instance Hd.1 Hu.
Qed.

(** Constructors with the same tag and the same kind (constant or not)
    are the same. *)
Lemma ctor_tag_inj ars c1 c2 :
  c1 < #|ars| -> c2 < #|ars| -> (nth c1 ars 0 =? 0) = (nth c2 ars 0 =? 0) ->
  ctor_tag ars c1 = ctor_tag ars c2 -> c1 = c2.
Proof.
  elim: ars c1 c2 => [|a ars IH] c1 c2 /=; first lia.
  case: c1 => [|c1]; case: c2 => [|c2] //= Hl1 Hl2.
  - rw ctor_tag_cons_S /ctor_tag /= => <-.
    by case: (a =? 0) => /=; lia.
  - rw ctor_tag_cons_S /ctor_tag /= => ->.
    by case: (a =? 0) => /=; lia.
  - rw !ctor_tag_cons_S => Ek; rw Ek => Et.
    congr S; apply: IH; [lia | lia | exact: Ek |].
    by case: (nth c2 ars 0 =? 0) Et; case: (a =? 0) => /=; lia.
Qed.

(** [inv_ctor] *)
Lemma R_vm_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  R_vm Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
  i1 = i2 /\ c1 = c2 /\ u1 = u2 /\ Forall2 (conv_sq Σ Γ) pars1 pars2.
Proof.
  move=> HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
  have [Ei Hpars] := em_ctor Heta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
  subst i2; split => //.
  have [Γ2 [T1 [T2 [_ [[H1] [[H2] _]]]]]] := HR.
  rw (ctor_instance _ _ _ _ _ _ H1) (ctor_instance _ _ _ _ _ _ H2).
  split => //.
  have [Eo1 [En1 Et1]] := ctor_info_inductive Σ _ _ _ _ _ _ Hi1.
  have [Eo2 [En2 Et2]] := ctor_info_inductive Σ _ _ _ _ _ _ Hi2.
  rw Eo1 in Eo2; case: Eo2 => ? ?; subst mib2 oib2.
  apply: (ctor_tag_inj (map cstr_arity (ind_ctors oib1))).
  - by rw length_map; apply: nth_error_Some_length En1.
  - by rw length_map; apply: nth_error_Some_length En2.
  - by rw (nth_map_arity _ _ _ En1) (nth_map_arity _ _ _ En2) Ha1 Ha2 Hts.
  - by rw -Et1 -Et2.
Qed.

(** The subterm in the hole of a stack of frames is well typed. *)
Lemma typing_zip_inner Δ t st T : Σ ;;; Δ |- zip t st : T -> ∑ T', Σ ;;; Δ |- t : T'.
Proof.
  elim: st t T => [|f st IH] t T /=; first by move=> H; exists T.
  move=> /IH [T' H]; case: f H => [a|ci p brs|f ts|p] /= H.
  - by have [na [A [B [Ht _]]]] := inversion_App Σ wfΣ H; exists (tProd na A B).
  - have [mdecl [idecl [_ [indices [[ps ? ? _ _ _ _ _ _ _ _ Hc] _]]]]] := inversion_Case Σ wfΣ H.
    by eexists; exact: Hc.
  - move: H; rw mkApps_app => /= H.
    by have [na [A [B [_ [Ht _]]]]] := inversion_App Σ wfΣ H; exists A.
  - have [u [mdecl [idecl [cdecl [pdecl [args [_ [Hc _]]]]]]]] := inversion_Proj Σ wfΣ H.
    by eexists; exact: Hc.
Qed.

Lemma case_instance Δ ci p c brs st T :
  Σ ;;; Δ |- zip (tCase ci p c brs) st : T -> puinst p = [].
Proof.
  move=> /typing_zip_inner [T' H].
  have [mdecl [idecl [Hd [indices [[ps ? ? _ Hu] _]]]]] := inversion_Case Σ wfΣ H.
  by move=> *; exact: mono_instance Hd Hu.
Qed.

(** [inv_frame] *)
Lemma R_vm_frame Γ c1 c2 f1 f2 o1 o2 :
  R_vm Γ (zip c1 (f1 :: o1)) (zip c2 (f2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 -> frame_rel Σ R_vm Γ f1 f2.
Proof.
  move=> HR Ho Hr Hc.
  case: f1 HR => [a1|ci1 p1 brs1|f1 ts1|p1] HR; case: f2 HR => [a2|ci2 p2 brs2|f2 ts2|p2] HR //=.
  - exact: em_frame_app Heta _ _ _ _ _ _ _ HR Ho Hr Hc.
  - have [Hpars [Hpctx Hbod]] := em_frame_case Heta _ _ _ _ _ _ _ _ _ _ _ HR Ho Hr Hc.
    split => //.
    have [Γ2 [T1 [T2 [_ [[H1] [[H2] _]]]]]] := HR.
    by rw (case_instance _ _ _ _ _ _ _ H1) (case_instance _ _ _ _ _ _ _ H2).
  - exact: em_frame_proj Heta _ _ _ _ _ _ _ HR Ho Hr Hc.
Qed.

(** ** [inv_fix] *)

Local Abbreviation fdecl := (fun (i : nat) (d : def term) => vass (dname d) (lift i 0 (dtype d))).

Lemma app_context_snoc_rev (Γ Δ : context) (x : context_decl) (l : context) :
  Γ ,,, Δ ,,, (List.rev l ++ [x]) = Γ ,,, (x :: Δ) ,,, List.rev l.
Proof. by rw /app_context -!app_assoc. Qed.

(** The contexts of the bodies of two blocks whose types are
    eta-convertible are eta-convertible. *)
Lemma ctx_eta_fix_gen Γ Γ2 m1 m2 :
  forall Δ1 Δ2, ctx_eta (Γ ,,, Δ1) (Γ2 ,,, Δ2) ->
  is_closed_context (Γ ,,, Δ1 ,,, List.rev (mapi_rec fdecl m1 #|Δ1|)) ->
  Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                        conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
  ctx_eta (Γ ,,, Δ1 ,,, List.rev (mapi_rec fdecl m1 #|Δ1|)) (Γ2 ,,, Δ2 ,,, List.rev (mapi_rec fdecl m2 #|Δ1|)).
Proof.
  elim: m1 m2 => [|d1 m1 IH] [|d2 m2] Δ1 Δ2 Hc Hcl H; inversion H as [|? ? ? ? [Ho1 [Ho2 [Hcv]]] H']; subst.
  { exact: Hc. }
  have E : forall d m k, List.rev (mapi_rec fdecl (d :: m) k) = List.rev (mapi_rec fdecl m (S k)) ++ [fdecl k d]
    by [].
  move: Hcl; rw E app_context_snoc_rev => Hcl; rw !E !app_context_snoc_rev.
  have H1 : is_closed_context ((Γ ,,, Δ1) ,, fdecl #|Δ1| d1)
    by move: Hcl; rw on_free_vars_ctx_app => /andP [].
  have [HΓΔ _] := on_free_vars_ctx_snoc_impl H1.
  apply: (IH m2 (fdecl #|Δ1| d1 :: Δ1) (fdecl #|Δ1| d2 :: Δ2)) => //.
  apply: ctx_eta_cons => //=.
  exact: (convSpecη_lift0 Σ Γ Δ1 _ _ HΓΔ Ho1 Ho2 Hcv).
Qed.

Lemma ctx_eta_fix Γ Γ2 m1 m2 :
  ctx_eta Γ Γ2 -> is_closed_context (Γ ,,, fix_context m1) ->
  Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                        conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
  ctx_eta (Γ ,,, fix_context m1) (Γ2 ,,, fix_context m2).
Proof. move=> Hc Hcl H; exact: (ctx_eta_fix_gen Γ Γ2 m1 m2 [] [] Hc Hcl H). Qed.

(** [inv_fix]: the types of the functions of a block are types, its
    bodies are typed in the context of the functions at the types of the
    functions; the relevance of the binders from [em_relevance]. *)
Lemma R_vm_fix Γ m1 m2 i1 i2 ts1 ts2 o1 o2 :
  R_vm Γ (zip (tFix m1 i1) (map F_app ts1 ++ o1)) (zip (tFix m2 i2) (map F_app ts2 ++ o2)) ->
  fix_rel Σ R_vm Γ m1 m2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] Hlen.
  have [U1 HF1] := typing_zip_inner _ _ _ _ H1.
  have [U2 HF2] := typing_zip_inner _ _ _ _ H2.
  have [d1 [_ [_ [Hty1 [Hbd1 _]]]]] := inversion_Fix Σ wfΣ HF1.
  have [d2 [_ [_ [Hty2 [Hbd2 _]]]]] := inversion_Fix Σ wfΣ HF2.
  have Hlc := ctx_eta_length _ _ Hc.
  have typ1 : forall j x, nth_error m1 j = Some x ->
      ∑ s, (Σ ;;; Γ |- dtype x : tSort s) × relevance_of_sort s = binder_relevance (dname x).
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty1 Ex) => /= -[_ [s [Hs [_ Hr]]]].
    by exists s; split. }
  have typ2 : forall j x, nth_error m2 j = Some x ->
      ∑ s, (Σ ;;; Γ2 |- dtype x : tSort s) × relevance_of_sort s = binder_relevance (dname x).
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty2 Ex) => /= -[_ [s [Hs [_ Hr]]]].
    by exists s; split. }
  split.
  { apply: Forall2_of_nth => // j x y Ex Ey.
    have [s1 [Hs1 _]] := typ1 _ _ Ex.
    have [s2 [Hs2 _]] := typ2 _ _ Ey.
    exists Γ2, (tSort s1), (tSort s2); split => //.
    by split; [|split]; [constructor..|right; exists s1, s2]. }
  move=> Htypes.
  have Hopen : Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                           conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2.
  { apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy.
    have [s1 [Hs1 _]] := typ1 _ _ Ex.
    have [s2 [Hs2 _]] := typ2 _ _ Ey.
    split; first exact: (subject_is_open_term (wfΣ := wfΣ) Hs1).
    split => //; have := subject_is_open_term (wfΣ := wfΣ) Hs2; by rw Hlc. }
  apply: Forall2_of_nth => // j x y Ex Ey.
  have [s1 [Hs1 Hr1]] := typ1 _ _ Ex.
  have [s2 [Hs2 Hr2]] := typ2 _ _ Ey.
  have [Hcv] := Forall2_at _ _ _ _ _ _ Htypes Ex Ey.
  split.
  { rw /eq_binder_annot -Hr1 -Hr2.
    exact: em_relevance Heta _ _ _ _ _ _ Hc Hs1 Hs2 (sq Hcv). }
  have := All_nth_error _ _ _ _ _ Hbd1 Ex => /= -[Hb1 _].
  have := All_nth_error _ _ _ _ _ Hbd2 Ey => /= -[Hb2 _].
  have Hcl := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local Hb1).
  have [Ho1 [Ho2 _]] := Forall2_at _ _ _ _ _ _ Hopen Ex Ey.
  exists (Γ2 ,,, fix_context m2), (lift0 #|fix_context m1| (dtype x)), (lift0 #|fix_context m2| (dtype y)).
  split; first exact: ctx_eta_fix.
  split; first by constructor.
  split; first by constructor.
  left; rw !fix_context_length -Hlen -(fix_context_length m1).
  constructor; exact: (convSpecη_lift0 Σ Γ (fix_context m1) _ _ Hcl Ho1 Ho2 Hcv).
Qed.

(** The eta-expansion of a term along its type ([Translate.eta_prod]) has
    that type. *)
Lemma eta_prod_typing T : forall Γ t, Σ ;;; Γ |- t : T -> Σ ;;; Γ |- eta_prod T t : T.
Proof.
  elim: T; try (by move=> *; rw eta_prod_0).
  move=> na A _ B IHB Γ t Ht; rw eta_prod_S.
  have [_ [s [Hs _]]] := validity (wfΣ := wfΣ) Ht.
  have [s1 [_ [HA' [Hr _]]]] := typing_Prod_inv wfΣ _ _ _ _ _ Hs.
  have Hj : lift_typing typing Σ Γ (j_vass na A) by split => //; exists s1.
  have Hw : wf_local Σ (Γ ,, vass na A)
    by apply: localenv_cons_abs; [exact: typing_wf_local Ht | exact: Hj].
  have Hl := weakening Σ Γ [vass na A] t _ wfΣ Hw Ht; rw /= in Hl.
  have Hx : Σ ;;; Γ ,, vass na A |- tRel 0 : lift0 1 A by exact: (@type_Rel cf Σ _ 0 _ Hw erefl).
  have Happ := type_App' (wfΣ := wfΣ) Hl Hx.
  rw /subst1 subst_rel0_lift_id in Happ.
  exact: type_Lambda Hj (IHB _ _ Happ).
Qed.

(** [inv_cofix]: as [R_vm_fix], by [inversion_CoFix]; the numbers of
    products of the types by [em_prod_arity]; the eta-expansions of the
    bodies have the types of the bodies ([eta_prod_typing]). *)
Lemma R_vm_cofix Γ m1 m2 i1 i2 ts1 ts2 :
  R_vm Γ (mkApps (tCoFix m1 i1) ts1) (mkApps (tCoFix m2 i2) ts2) ->
  fix_rel Σ R_vm Γ m1 m2 /\
  (Forall2 (fun d1 d2 => conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
   Forall2 (fun d1 d2 => prod_ind (dtype d1) -> prod_ind (dtype d2) ->
              prod_arity (dtype d1) = prod_arity (dtype d2)) m1 m2) /\
  (#|m1| = #|m2| -> Forall2 (fun d1 d2 => conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
   cofix_eta_rel R_vm Γ m1 m2).
Proof.
  rw -(zip_apps _ ts1) -(zip_apps _ ts2).
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]].
  have [U1 HF1] := typing_zip_inner _ _ _ _ H1.
  have [U2 HF2] := typing_zip_inner _ _ _ _ H2.
  have [d1 [_ [_ [Hty1 [Hbd1 _]]]]] := inversion_CoFix Σ wfΣ HF1.
  have [d2 [_ [_ [Hty2 [Hbd2 _]]]]] := inversion_CoFix Σ wfΣ HF2.
  have Hlc := ctx_eta_length _ _ Hc.
  have typ1 : forall j x, nth_error m1 j = Some x ->
      ∑ s, (Σ ;;; Γ |- dtype x : tSort s) × relevance_of_sort s = binder_relevance (dname x).
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty1 Ex) => /= -[_ [s [Hs [_ Hr]]]].
    by exists s; split. }
  have typ2 : forall j x, nth_error m2 j = Some x ->
      ∑ s, (Σ ;;; Γ2 |- dtype x : tSort s) × relevance_of_sort s = binder_relevance (dname x).
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty2 Ex) => /= -[_ [s [Hs [_ Hr]]]].
    by exists s; split. }
  (* the bodies: typed at the types of the cofixpoints, in the contexts
     of the cofixpoints *)
  have Hbodies : #|m1| = #|m2| ->
      Forall2 (fun d1 d2 => conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
      Forall2 (fun x y => [/\ ctx_eta (Γ ,,, fix_context m1) (Γ2 ,,, fix_context m2),
          ∥ Σ ;;; Γ ,,, fix_context m1 |- dbody x : lift0 #|m1| (dtype x) ∥,
          ∥ Σ ;;; Γ2 ,,, fix_context m2 |- dbody y : lift0 #|m2| (dtype y) ∥ &
          conv_sq Σ (Γ ,,, fix_context m1) (lift0 #|m1| (dtype x)) (lift0 #|m2| (dtype y))]) m1 m2.
  { move=> Hlen Htypes.
    have Hopen : Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                             conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2.
    { apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy.
      have [s1 [Hs1 _]] := typ1 _ _ Ex.
      have [s2 [Hs2 _]] := typ2 _ _ Ey.
      split; first exact: (subject_is_open_term (wfΣ := wfΣ) Hs1).
      split => //; have := subject_is_open_term (wfΣ := wfΣ) Hs2; by rw Hlc. }
    apply: Forall2_of_nth => // j x y Ex Ey.
    have [Hcv] := Forall2_at _ _ _ _ _ _ Htypes Ex Ey.
    have := All_nth_error _ _ _ _ _ Hbd1 Ex => /= -[Hb1 _].
    have := All_nth_error _ _ _ _ _ Hbd2 Ey => /= -[Hb2 _].
    have Hcl := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local Hb1).
    have [Ho1 [Ho2 _]] := Forall2_at _ _ _ _ _ _ Hopen Ex Ey.
    rw !fix_context_length in Hb1 Hb2.
    split; [exact: ctx_eta_fix | by constructor | by constructor |].
    rw -Hlen -(fix_context_length m1).
    constructor; exact: (convSpecη_lift0 Σ Γ (fix_context m1) _ _ Hcl Ho1 Ho2 Hcv). }
  split; [|split].
  - move=> Hlen; split.
    { apply: Forall2_of_nth => // j x y Ex Ey.
      have [s1 [Hs1 _]] := typ1 _ _ Ex.
      have [s2 [Hs2 _]] := typ2 _ _ Ey.
      exists Γ2, (tSort s1), (tSort s2); split => //.
      by split; [|split]; [constructor..|right; exists s1, s2]. }
    move=> Htypes.
    apply: Forall2_of_nth => // j x y Ex Ey.
    have [s1 [Hs1 Hr1]] := typ1 _ _ Ex.
    have [s2 [Hs2 Hr2]] := typ2 _ _ Ey.
    have [Hcv] := Forall2_at _ _ _ _ _ _ Htypes Ex Ey.
    split.
    { rw /eq_binder_annot -Hr1 -Hr2.
      exact: em_relevance Heta _ _ _ _ _ _ Hc Hs1 Hs2 (sq Hcv). }
    have [Hce Hb1 Hb2 Hcvl] := Forall2_at _ _ _ _ _ _ (Hbodies Hlen Htypes) Ex Ey.
    exists (Γ2 ,,, fix_context m2), (lift0 #|m1| (dtype x)), (lift0 #|m2| (dtype y)).
    by split => //; split => //; split => //; left.
  - move=> Htypes; apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy Hp1 Hp2.
    have [s1 [Hs1 _]] := typ1 _ _ Ex.
    have [s2 [Hs2 _]] := typ2 _ _ Ey.
    exact: em_prod_arity Heta _ _ _ _ _ _ Hc Hs1 Hs2 Hxy Hp1 Hp2.
  - move=> Hlen Htypes.
    apply: (Forall2_impl (Hbodies Hlen Htypes)) => x y [Hce [Hb1] [Hb2] Hcvl].
    exists (Γ2 ,,, fix_context m2), (lift0 #|m1| (dtype x)), (lift0 #|m2| (dtype y)).
    split => //; split; first by constructor; exact: eta_prod_typing.
    by split; [constructor; exact: eta_prod_typing | left].
Qed.

(** [R_vm] satisfies [vm_inv]. *)
Theorem R_vm_vm_inv : vm_inv Σ R_vm.
Proof.
  split.
  - exact: (R_vm_scope wfΣ).
  - exact: R_vm_wt.
  - exact: (R_vm_red wfΣ).
  - exact: R_vm_eta.
  - move=> Γ na1 A1 B1 na2 A2 B2 HR; split; first exact: R_vm_prod_dom wfΣ _ _ _ _ _ _ _ HR.
    move=> HA; split; last exact: R_vm_prod_cod wfΣ _ _ _ _ _ _ _ HR HA.
    exact: R_vm_prod_annot wfΣ _ _ _ _ _ _ _ (em_relevance Heta) HR HA.
  - exact: (R_vm_cod_not_clos wfΣ).
  - exact: R_vm_ctor.
  - exact: R_vm_frame.
  - exact: R_vm_fix.
  - exact: R_vm_cofix.
Qed.

End Discharge.

End RVm.
