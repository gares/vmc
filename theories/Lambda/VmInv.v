(** * The "same type" instance of [vm_inv]

    [Conv.v] proves the conversion test sound for every relation [R]
    satisfying [vm_inv Σ R]; the intended instance is "well typed with
    convertible types, or both types", the situations in which Rocq's
    kernel runs the VM. This file defines that instance, [R_vm], and proves
    [vm_inv Σ R_vm] ([R_vm_vm_inv]) from MetaRocq's metatheory and the
    facts that need the metatheory of conversion with eta ([eta_meta]).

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
      [Σ]); then under [conv_sq Γ A1 A2], where it needed the relevances
      of the sorts of eta-convertible types to agree, a fact that does
      not follow from confluence up to the erasure of domains. Now
      [inv_prod] gives no annotation: the target relation [=η] ignores
      relevance annotations, as Rocq's kernel does (Spec/ConvEta.v).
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
      [isSortRel]); now only the inductive type and the number of
      parameters, under the convertibility of the return types (the
      relevance is not compared: [=η] ignores it).

    ** What is proved, and from what

    - [R_vm_same_type], [R_vm_types]: the kernel's calls are in [R_vm].
    - [inv_scope], [inv_wt], [inv_red] ([R_vm_scope], [R_vm_wt],
      [R_vm_red]): [subject_is_open_term], [wf_local_closed_context],
      [subject_reduction], [context_pres_let_bodies_red].
    - [inv_prod]: [inversion_Prod]; the codomain part uses [conv_sq Γ A1 A2]
      only to extend [ctx_eta] (no context conversion, which would not
      exist for eta).
    - [inv_eta] ([R_vm_eta]): [validity], [weakening], [type_App'] from
      [em_fun].
    - [inv_ctor] ([R_vm_ctor]): the inductive type and the parameters from
      [em_ctor], with universe instances equal in the constraints; the
      constructor by injectivity of tags ([ctor_tag_inj]).
    - [inv_frame] ([R_vm_frame]): from [em_frame_app], [em_frame_case].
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
      [R_vm]); once they are eta-convertible, the bodies are typed in
      the contexts of the functions at the lifted types; these contexts
      are eta-convertible ([ctx_eta_fix], weakening of [=ηp],
      [convSpecηp_lift0]: rule steps have closed sides). No new hypothesis.
    - [inv_int_ctor] ([R_vm_int_ctor]): the type of a literal reduces to
      [int] ([int_type_red]: [int] is an axiom, irreducible), the type of
      an application of a constructor to a product or an applied
      inductive type ([ctor_app_type_head]); [int] is not a sort, and is
      not eta-convertible to such a head: [em_int_head], a field of
      [eta_meta] (the discrimination of type heads of
      [EtaInvPrim.eip_heads], [int] being an applied primitive type,
      [VmEta.em_int_head_of_inv]).

    - [inv_array] ([R_vm_array]): the type of a literal reduces to
      [array] at the literal's universe and a reduct of its type parameter
      ([arr_type_red]: [array] is an axiom that no rule rewrites); two
      such types that are eta-convertible have equal universes and
      eta-convertible parameters: [em_arr_head], a field of [eta_meta]
      ([VmEta.em_arr_head_of_inv], from [EtaInvPrim.eip_heads]).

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
    follows from [wf Σ], [noncumul_inds Σ] and [eta_inv Σ]
    ([VmEtaCase.R_vm_vm_inv_of_inv]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion PCUICConversion PCUICSR
  PCUICValidity PCUICWeakeningTyp PCUICPosition PCUICWellScopedCumulativity
  PCUICGlobalEnv PCUICSpine PCUICInductiveInversion PCUICArities PCUICWeakeningEnvTyp.
From VMC.Spec Require Import ConvEta ConvEtaWeak EtaInv RewRules RewTyping RewPrim RewMeta RewMetaProved EtaInvPrim.
From VMC.Lambda Require Import Syntax Otr Translate Denote Conv ClosProd.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".
From VMC.Spec Require Import PrimOps ArrOps PrimRed.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section RVm.
Context {cf : checker_flags} (Σ : global_env_ext).

(** ** Contexts up to eta and the primitive rules ([EtaInvPrim.ctx_etap]) *)

Local Abbreviation ctx_eta := (ctx_etap Σ).
Local Abbreviation ctx_eta_refl := (ctx_etap_refl Σ).
Local Abbreviation ctx_eta_cons := (ctx_etap_cons Σ).
Local Abbreviation ctx_eta_pres := (ctx_etap_pres Σ).
Local Abbreviation ctx_eta_length := (ctx_etap_length Σ).

Lemma ctx_eta_lb Γ Γ' : ctx_eta Γ Γ' -> ctx_lb Γ' Γ.
Proof.
  move=> [H]; constructor; elim: H => [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies -Eb; case: (decl_body d).
Qed.


(** ** The relation *)

Definition R_vm (Γ : context) (t1 t2 : term) : Prop :=
  exists Γ2 T1 T2,
    ctx_eta Γ Γ2 /\ ∥ Σ ;;; Γ |-x t1 : T1 ∥ /\ ∥ Σ ;;; Γ2 |-x t2 : T2 ∥ /\
    (conv_sq Σ Γ T1 T2 \/ exists s1 s2, T1 = tSort s1 /\ T2 = tSort s2).

(** The kernel's calls: two terms of convertible types, or two types
    (typed by MetaRocq, lifted to the extended typing,
    [RewTyping.typing_typing_x]). *)
Lemma R_vm_same_type {wfΣ : wf Σ} Γ t1 t2 T1 T2 :
  Σ ;;; Γ |- t1 : T1 -> Σ ;;; Γ |- t2 : T2 -> Σ ;;; Γ |- T1 =s T2 -> R_vm Γ t1 t2.
Proof.
  move=> H1 H2 HT; exists Γ, T1, T2; split; first exact: ctx_eta_refl.
  split; [|split]; [constructor; exact: typing_typing_x..|].
  by left; constructor; apply: convηp_eta; exact: convSpec_convSpecη.
Qed.

Lemma R_vm_types {wfΣ : wf Σ} Γ t1 t2 s1 s2 :
  Σ ;;; Γ |- t1 : tSort s1 -> Σ ;;; Γ |- t2 : tSort s2 -> R_vm Γ t1 t2.
Proof.
  move=> H1 H2; exists Γ, (tSort s1), (tSort s2); split; first exact: ctx_eta_refl.
  split; [|split]; [constructor; exact: typing_typing_x..|].
  by right; exists s1, s2.
Qed.

(** A product or an applied inductive type: the type heads
    ([EtaInv.type_head]) that are not primitive types. *)
Inductive pi_head : term -> Prop :=
| pih_prod na A B : pi_head (tProd na A B)
| pih_ind i u args : pi_head (mkApps (tInd i u) args).

Lemma pi_head_type_head h : pi_head h -> type_head Σ h.
Proof. by case=> *; constructor. Qed.

(** ** The fields provable without eta metatheory *)

Section Fields.
Context (wfΣ : wf Σ).
(** The table of primitive operations is well formed, and the metatheory
    of PCUIC extended with its rules: extended reduction preserves the
    extended typing ([RewMeta.redp_typing_x]). *)
Context (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

Lemma R_vm_scope Γ t1 t2 :
  R_vm Γ t1 t2 -> is_closed_context Γ /\ is_open_term Γ t1 /\ is_open_term Γ t2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]].
  split; first exact: (typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ H1).
  split; first exact: (typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ H1).
  have := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ H2.
  by rw (ctx_eta_length _ _ Hc).
Qed.

Lemma R_vm_wt Γ t1 t2 : R_vm Γ t1 t2 -> wt_in Σ Γ t1 /\ wt_in Σ Γ t2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]]; split.
  - by exists Γ; split; [exact: ctx_eta_lb (ctx_eta_refl Γ) | exact: iswelltyped_x H1].
  - by exists Γ2; split; [exact: ctx_eta_lb Hc | exact: iswelltyped_x H2].
Qed.

Lemma R_vm_red Γ t1 t2 t1' t2' :
  R_vm Γ t1 t2 -> ∥ redp Σ Γ t1 t1' ∥ -> ∥ redp Σ Γ t2 t2' ∥ -> R_vm Γ t1' t2'.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] [r1] [r2].
  have [Hp] := ctx_eta_pres _ _ Hc.
  exists Γ2, T1, T2; split => //; split; last split => //.
  - by constructor; exact: (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ r1 H1).
  - constructor; apply: (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ _ H2).
    exact: redp_pres_let_bodies Σ _ _ _ _ Hp r2.
Qed.

(** Typing of a product: its domain with the binder's relevance, its
    codomain. *)
Lemma typing_Prod_inv Γ na A B T :
  Σ ;;; Γ |-x tProd na A B : T ->
  ∑ s1 s2, Σ ;;; Γ |-x A : tSort s1 × relevance_of_sort s1 = binder_relevance na ×
           Σ ;;; Γ ,, vass na A |-x B : tSort s2.
Proof.
  move=> /(rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT) [s1 [s2 [[_ [s [HA [Es Hr]]]] HB _]]] /=.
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
  exists (Γ2 ,, vass na2 A2), (tSort s1), (tSort s2); split.
  - exact: (ctx_eta_cons _ _ (vass na1 A1) (vass na2 A2) Hc erefl HA).
  - by split; [|split]; [constructor..|right; exists s1, s2].
Qed.

(** *** Types of primitive constants, literals and constructors *)

(** Uniqueness of constant declarations. *)
Lemma declared_constant_uniq kn cb cb' :
  declared_constant Σ kn cb -> declared_constant Σ kn cb' -> cb = cb'.
Proof.
  move=> h h'.
  exact: declared_constant_inj (declared_constant_to_gen (wfΣ := wfΣ) h) (declared_constant_to_gen (wfΣ := wfΣ) h').
Qed.

(** A spine of fewer arguments than products ends in a product. *)
Lemma spine_iter_prod Γ na I Rk args m T :
  closed I -> closed Rk ->
  typing_spine_x Σ Γ (Nat.iter (#|args| + S m) (tProd na I) Rk) args T ->
  exists na A B, ∥ ws_cumul_pb_x Cumul Σ Γ (tProd na A B) T ∥.
Proof.
move=> hI hRk.
have hcl n : closedn 0 (Nat.iter n (tProd na I) Rk).
{ elim: n => //= n ih. rw hI /=. apply: closed_upwards ih _; lia. }
elim: args T => [|a args IH] T /= hsp.
{ by inversion hsp; subst; do 3 eexists; constructor; eassumption. }
have [sub hsp1] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ [vass na I]
  (Nat.iter (#|args| + S m) (tProd na I) Rk) [a] args T HPT erefl hsp.
move: hsp1; rw PCUICClosed.subst_closedn; first by apply: closed_upwards (hcl _) _; lia.
exact: IH.
Qed.

(** [nprods n t]: [t] starts with [n] products. *)
Fixpoint nprods (n : nat) (t : term) : bool :=
  match n, t with
  | 0, _ => true
  | S n, tProd _ _ B => nprods n B
  | _, _ => false
  end.

Lemma nprods_upto_names n t u : upto_names' t u -> nprods n u -> nprods n t.
Proof.
elim: n t u => [|n IH] t u //= h.
case: u h => // na A B h /= hB.
move E: (tProd na A B) h => u h; case: h E => // na' na'' A' A'' B' B'' _ _ hB' [_ _ EB]; subst B''.
exact: IH hB' hB.
Qed.

Lemma nprods_subst_instance n ui t : nprods n t -> nprods n t@[ui].
Proof. by elim: n t => [|n IH] [] //= *; exact: IH. Qed.

Lemma nprods_split n t : nprods n t ->
  exists Δ C, t = it_mkProd_or_LetIn Δ C /\ context_assumptions Δ = n.
Proof.
elim: n t => [|n IH] t /=; first by move=> _; exists [], t.
case: t => // na A B /IH [Δ [C [-> HΔ]]].
exists (Δ ++ [vass na A]), C; split; first by rw it_mkProd_or_LetIn_app.
by rw context_assumptions_app HΔ /=; lia.
Qed.

Lemma nprods_arr_op_type kint karr op : nprods (S (arr_nargs op)) (arr_op_type kint karr op).
Proof. by case: op. Qed.

(** A partial application of an operation on arrays has a type that
    reduces to a product: its type is [arr_op_type] up to the names
    ([ptw_arr_op]), with [S (arr_nargs op)] products. *)
Lemma arr_partial_type_prod Γ kn op ui args T :
  pt_arr_op kn = Some op -> #|args| < S (arr_nargs op) ->
  Σ ;;; Γ |-x mkApps (tConst kn ui) args : T ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
  move=> Hop Hlt Ht.
  have [kint [cb [_ [Hd [_ [_ [Ety]]]]]]] := ptw_arr_op _ HPT _ _ Hop.
  have [A [HC hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
  have [decl [wfΓ Hd' Hu Hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HC.
  have {}hsp := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT hsp
    (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT (@typeg_Const _ cumulx Σ _ _ _ _ wfΓ Hd' Hu)) Hcum.
  have Ed := declared_constant_uniq _ _ _ Hd Hd'; subst decl.
  have Hn := nprods_subst_instance _ ui _
    (nprods_upto_names _ _ _ Ety (nprods_arr_op_type kint pt_array op)).
  have [Δ [C [EΔ HΔ]]] := nprods_split _ _ Hn.
  rw EΔ in hsp.
  have [na [A' [B' Hr]]] := typing_spine_partial_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ hsp ltac:(lia).
  by exists na, A', B'; constructor.
Qed.

(** A partial application of a primitive operation has a type that
    reduces to a product: its type is [prim_op_type] ([ptw_op]),
    [int -> .. -> int -> R] with [prim_arity op] arguments. *)

Lemma prim_partial_type_prod Γ kn op args T :
  pt_op kn = Some op -> #|args| < prim_arity op ->
  Σ ;;; Γ |-x mkApps (tConst kn []) args : T ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
  move=> Hop Hlt Ht.
  have [kint [cb [_ [Hd [_ [_ Ety]]]]]] := ptw_op _ HPT _ _ Hop.
  have [A [HC hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
  have [decl [wfΓ Hd' Hu Hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HC.
  have {}hsp := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT hsp
    (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT (@typeg_Const _ cumulx Σ _ _ _ _ wfΓ Hd' Hu)) Hcum.
  have Ed := declared_constant_uniq _ _ _ Hd Hd'; subst decl.
  set Rk := prim_kind_type kint (prim_res_kind_of op).
  have hRk : closed Rk by rw /Rk; case: (prim_res_kind_of op).
  set na := mkBindAnn nAnon rel_of_Type.
  (* the type: [prim_arity op] products on [int] *)
  have Ety' : (cst_type cb)@[[]] = Nat.iter (prim_arity op) (tProd na (tConst kint [])) Rk.
  { by rw Ety /prim_op_type /tImpl /Rk; case: (op). }
  rw Ety' (_ : prim_arity op = #|args| + S (prim_arity op - S #|args|)) in hsp; first lia.
  (* the spine of fewer arguments ends in a product *)
  have [na1 [A' [B' [Hcp]]]] := spine_iter_prod _ _ (tConst kint []) _ _ _ _ is_true_true hRk hsp.
  have [na' [A'' [B'' [Hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hcp.
  by exists na', A'', B''; constructor.
Qed.

(** A constant without body has no extended reduction step. *)
Lemma red1x_axiom Γ kn cb u :
  declared_constant Σ kn cb -> cst_body cb = None ->
  @red1x prim_rules Σ Γ (tConst kn []) u -> False.
Proof.
  move=> hd hb; move E: (tConst kn []) => s h.
  elim: h E => {Γ s u} [Γ s u h|Γ s u h|Γ π s u h ih] E.
  - subst s; apply: (red1_const_lits _ _ _ _ [] _ _ hd hb _ h).
    by move=> cb' hd'; exact: declared_constant_uniq _ _ _ hd' hd.
  - subst s; move: h => /=; move E: (tConst kn []) => s h.
    case: h E => [kn' op xs r _ hev|t' u' h] E.
    + by case: xs hev E => [|x xs] //= _ E; have := f_equal isApp E; rw isApp_mkApps.
    + by case: h E => kn' op u0 A args r _ _ E; have := f_equal isApp E; rw /= isApp_mkApps.
  - case: (zipc_lits _ _ _ _ [] (esym E)) => [[eπ|[ys0 [_ hl0]]]|[i es]].
    + by subst π; exact: ih E.
    + by move: hl0; rw /=; lia.
    + by subst s; case: (red1x_tInt _ _ _ _ h).
Qed.

Lemma redx_axiom Γ kn cb v :
  declared_constant Σ kn cb -> cst_body cb = None ->
  @redx prim_rules Σ Γ (tConst kn []) v -> v = tConst kn [].
Proof.
  move=> hd hb; move E: (tConst kn []) => s h.
  elim: h E => [x y h|x|x y z _ ih1 _ ih2] E.
  - by subst x; case: (red1x_axiom _ _ _ _ hd hb h).
  - by [].
  - by subst x; rw (ih1 erefl) in ih2; exact: ih2.
Qed.

(** A type above a constant without body reduces to it. *)
Lemma axiom_cumul_red Γ kn cb T :
  declared_constant Σ kn cb -> cst_body cb = None ->
  ws_cumul_pb_x Cumul Σ Γ (tConst kn []) T -> Σ ;;; Γ |- T ⇝x* tConst kn [].
Proof.
  move=> hd hb /(rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [v [v' [r r' Hcmp]]].
  rw (redx_axiom _ _ _ _ hd hb r) in Hcmp.
  move: r'; inversion Hcmp; subst => r'.
  clear Hcmp; move: H2 r'; case: u' => [|a l] // H; exfalso; rw /cmp_universe_instance /= in H; inversion H.
Qed.

(** The type of a literal reduces to [int]. *)
Lemma int_type_red Γ i T :
  Σ ;;; Γ |-x tInt i : T ->
  ∑ kint, (primitive_constant Σ primInt = Some kint) × (Σ ;;; Γ |- T ⇝x* tConst kint []).
Proof.
  move=> /(rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT) [kint [cdecl [_ Hpc Hd [_ Hb _] _ Hc]]].
  exists kint; split => //.
  exact: axiom_cumul_red Hd Hb Hc.
Qed.

(** The type of an array literal reduces to an applied [array] at an
    equal universe, and a type parameter related to the literal's one by
    reduction and [compare_term]. *)
Lemma arr_type_red Γ u ty d l T :
  Σ ;;; Γ |-x arr_lit u ty d l : T ->
  ∑ karr u' ty'' ty', [× primitive_constant Σ primArray = Some karr,
    Σ ;;; Γ |- T ⇝x* tApp (tConst karr [u']) ty', compare_universe Σ Conv u u',
    Σ ;;; Γ |- ty ⇝x* ty'' &
    compare_term Σ Σ Conv ty'' ty'] ×
  [× Σ ;;; Γ |-x ty : tSort (sType u), Σ ;;; Γ |-x d : ty & All (fun x => Σ ;;; Γ |-x x : ty) l].
Proof.
  move=> /(rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT) [karr [cdecl [wfΓ Hpc Hd Hinv Hhyps Hc]]].
  inversion Hhyps as [| | |a wfl hty hdef hvalue]; subst.
  move: Hpc Hinv Hc hty hdef hvalue => /= Hpc Hinv Hc hty hdef hvalue; clear Hhyps wfl.
  have [v [v' [r r' Hcmp]]] := rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc.
  have r1 : Σ ;;; Γ |- mkApps (tConst karr [u]) [ty] ⇝x* v by exact: r.
  have Hnb : RewCommute.no_body Σ karr.
  { by move=> cb hcb; rw -(declared_constant_uniq _ _ _ Hd hcb); case: Hinv. }
  have [args' [Ev Ha]] := RewMetaRed.invert_redx_axiom prim_rules_ok Σ Γ karr [u] [ty] v HPT Hnb
    (fun ui' args' u' h => prim_type_no_rule Σ HPT karr cdecl primArray ui' args' u' Hd Hinv h) r1.
  inversion Ha as [|? ty'' ? ? Hr Hnil]; subst; inversion Hnil; subst.
  have [u0 [l0 [[h1 h2] Ev']]] := eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ Hcmp.
  have [ui' [Eu0 Hui]] := eq_napp_const_l _ _ _ _ _ _ _ _ h1.
  subst u0 v'.
  inversion h2 as [|? ty' ? ? Hty' Hnil']; subst; inversion Hnil'; subst.
  have Hl := Forall2_length Hui.
  case: ui' r' Hcmp h1 Hui Hl => [|u' [|? ?]] //= r' Hcmp h1 Hui Hl.
  have Hu' : compare_universe Σ Conv u u' by inversion Hui.
  by exists karr, u', ty'', ty'; split; split.
Qed.

(** The type of an application of a constructor reduces to a product
    (partial application) or to an applied inductive type (full
    application; an over-application is ill typed). As
    [ClosProd.ctor_partial_type_prod] and [VmEtaCtor.ctor_type_ind]. *)
Lemma ctor_app_type_head Γ ind c u args T :
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) args : T ->
  ∑ h, (Σ ;;; Γ |- T ⇝x* h) × pi_head h.
Proof.
  move=> Ht.
  have [A [HC hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
  have [mdecl [idecl [cdecl [wfΓ Hd cu cum]]]] :=
    rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT HC.
  have {}hsp := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT hsp
    (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT
      (@typeg_Construct _ cumulx Σ _ _ _ _ _ _ _ wfΓ Hd cu)) cum.
  have [[onmind _] [? [_ onc]]] := on_declared_constructor Hd.
  rw /type_of_constructor onc.(cstr_eq) -it_mkProd_or_LetIn_app
    PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn in hsp.
  have Hlt : inductive_ind ind < #|ind_bodies mdecl| by exact: (nth_error_Some_length Hd.1.2).
  have E : #|(cstr_args cdecl ++ ind_params mdecl)@[u]| + 0 = #|cstr_args cdecl| + #|ind_params mdecl| by len.
  rw E /cstr_concl /cstr_concl_head /=
    (PCUICSubstitution.subst_cstr_concl_head ind u mdecl (cstr_args cdecl) (cstr_indices cdecl) Hlt) in hsp.
  set Δ := subst_context _ 0 _ in hsp.
  case: (lt_dec #|args| (context_assumptions Δ)) => Hn.
  - have [na [A' [B Hr]]] := typing_spine_partial_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ hsp Hn.
    by exists (tProd na A' B); split => //; constructor.
  - rw -(firstn_skipn (context_assumptions Δ) args) in hsp.
    have Hca : #|firstn (context_assumptions Δ) args| = context_assumptions Δ
      by rw length_firstn; lia.
    have [sub hsp'] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hca hsp.
    move: hsp'; rw subst_mkApps /=; set X := map _ _ => hsp'.
    case: (skipn _ args) hsp' => [|a l] hsp'; inversion hsp'; subst.
    + have [u' [l' [Hr _ _]]] := rmb_Ind_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT X2.
      by exists (mkApps (tInd ind u') l'); split => //; constructor.
    + by case: (rmb_ind_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT X2).
Qed.

(** *** [inv_prod_cod]: the codomain of a product is not a function *)

(** A well-typed function of at least one argument has a type that reduces
    to a product. *)
Lemma lam_like_type_prod Γ n t T :
  lam_like Σ (S n) t -> Σ ;;; Γ |-x t : T -> exists na A B, ∥ Σ ;;; Γ |- T ⇝p* tProd na A B ∥.
Proof.
  move=> /lam_like_shape [[na [A [b Hs]]]|[[ind [c [u [args [mib [oib [cdecl [tag [Hs [Hi Hlt]]]]]]]]]]|
    [[kn [op [args [Hs [Hop Hlt]]]]]|[kn [op [ui [args [Hs [Hop Hlt]]]]]]]]] HT.
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    have [na' [A' [B' [Hr']]]] := lambda_type_prod Σ wfΣ (prim_env HPT) _ _ _ _ _
      (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ (red_redp _ _ _ _ Hr) HT).
    by exists na', A', B'; constructor; exact: redx_redp.
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    have [na' [A' [B' [Hr']]]] := ctor_partial_type_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ _ _ _ _ _ Hi Hlt
      (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ (red_redp _ _ _ _ Hr) HT).
    by exists na', A', B'; constructor; exact: redx_redp.
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    have [na' [A' [B' [Hr']]]] := prim_partial_type_prod _ _ _ _ _ Hop Hlt
      (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ (red_redp _ _ _ _ Hr) HT).
    by exists na', A', B'; constructor; exact: redx_redp.
  - have [Hr] := sred_red Σ Γ [] _ _ Hs; rw !subst_empty in Hr.
    have [na' [A' [B' [Hr']]]] := arr_partial_type_prod _ _ _ _ _ _ Hop Hlt
      (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ (red_redp _ _ _ _ Hr) HT).
    by exists na', A', B'; constructor; exact: redx_redp.
Qed.

(** A well-typed term denoted by a closure has a type that reduces to a
    product. *)
Lemma clos_term_type_prod Γ t T :
  clos_term Σ t -> Σ ;;; Γ |-x t : T -> exists na A B, ∥ Σ ;;; Γ |- T ⇝p* tProd na A B ∥.
Proof.
  move=> [ρ [n [b Hd]]] HT.
  inversion Hd as [? σ t0 ? ? _ Hn HL _| | | | | | | |? u σ1 σ t0 ? ? _ _ Hn HL _| | | | | | |]; subst.
  all: case: n Hn HL Hd => [|n] Hn HL Hd; first lia.
  - exact: lam_like_type_prod _ _ _ _ (lam_like_subst _ _ _ _ _ HL) HT.
  - exact: lam_like_type_prod _ _ _ _ (lam_like_subst _ _ _ _ _ (lam_like_subst_instance _ _ _ _ HL)) HT.
Qed.

(** As [PCUICConversion.invert_red_sort], for [⇝p*]
    ([RewMetaProved.rmb_invert_redx_sort]). *)
Lemma red_sort Γ s t : Σ ;;; Γ |- tSort s ⇝p* t -> t = tSort s.
Proof. by move=> /redp_redx H; exact: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT H). Qed.

(** The codomain of a product is a type, and so are its reducts: none is
    denoted by a closure. By typing alone (inversion, subject reduction). *)
Lemma R_vm_cod_not_clos Γ na1 A1 B1 t2 c1 :
  R_vm Γ (tProd na1 A1 B1) t2 -> ∥ redp Σ (Γ ,, vass na1 A1) B1 c1 ∥ -> ~ clos_term Σ c1.
Proof.
  move=> [Γ2 [T1 [T2 [_ [[H1] _]]]]] [Hr] Hc.
  have [s1 [s2 [_ HB _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H1.
  have Hc1 := redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ Hr HB.
  have [na [A [B [Hp]]]] := clos_term_type_prod _ _ _ Hc Hc1.
  by move: (red_sort _ _ _ Hp).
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

(** No inductive type of [Σ] is cumulative. The VM compares neither the
    instances of constructors nor those of matches, and compares those of
    two inductive types for equality ([Vconv.convert_inductives]); typing
    relates the instances of constructors and matches of related types
    only when the inductive types are non-cumulative ([inv_ctor],
    [frame_rel], through [em_ctor] and [em_frame_case]). On cumulative
    inductive types Rocq's VM is not faithful to the kernel. Deviation:
    cumulative inductive types are not supported. *)
Definition noncumul_inds : Prop :=
  forall ind mdecl idecl, declared_inductive Σ.1 ind mdecl idecl -> ind_variance mdecl = None.

(** The variance of a non-cumulative inductive type is [AllEqual]. *)
Lemma cumul_Ind_univ_noncumul (Hnc : noncumul_inds) pb i n u u' :
  cumul_Ind_univ Σ pb i n u u' -> cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
rw /cumul_Ind_univ /cmp_global_instance_gen /global_variance_gen.
case E: lookup_inductive_gen => [[mdecl idecl]|] //.
have Hd : declared_inductive Σ.1 i mdecl idecl
  by exact: declared_inductive_from_gen (lookup_inductive_declared_gen E).
rw (Hnc _ _ _ Hd).
by case: destArity => [[? ?]|] //; case: (_ <=? _).
Qed.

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
  (** a closure has a product type, and a term whose type is related to it
      has an eta-convertible product type (shape and injectivity of products
      up to eta; that the type of a closure, a lambda or a partially applied
      constructor, reduces to a product is eta-free) *)
  em_fun Γ Γ2 t1 t2 T1 T2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |-x t1 : T1 -> Σ ;;; Γ2 |-x t2 : T2 -> types_rel Γ T1 T2 ->
    clos_term Σ t1 \/ clos_term Σ t2 ->
    exists na1 A1 B1 na2 A2 B2,
      ∥ Σ ;;; Γ |-x t1 : tProd na1 A1 B1 ∥ /\ ∥ Σ ;;; Γ2 |-x t2 : tProd na2 A2 B2 ∥ /\
      conv_sq Σ Γ A1 A2 /\ conv_sq Σ (Γ ,, vass na1 A1) B1 B2;
  (** two full applications of constructors with related types are
      constructors of the same inductive type with universe instances equal
      in the constraints and eta-convertible parameters (injectivity of
      inductive types up to eta, non-cumulativity) *)
  em_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
    R_vm Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
    ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
    #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
    cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
    i1 = i2 /\ cmp_universe_instance (compare_universe Σ Conv) u1 u2 /\
    Forall2 (conv_sq Σ Γ) pars1 pars2;
  (** below an application, eta-convertible rigid terms have
      eta-convertible domains (uniqueness of types up to eta for rigid
      terms); the frames of both sides have the same kind (the VM's
      [compare_stack]) *)
  em_frame_app Γ c1 c2 a1 a2 o1 o2 :
    R_vm Γ (zip c1 (F_app a1 :: o1)) (zip c2 (F_app a2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 -> R_vm Γ a1 a2;
  (** below a match, eta-convertible rigid scrutinees have the same
      inductive type with eta-convertible parameters, so the universe
      instances are equal in the constraints (non-cumulativity), the annotations,
      binder contexts and (eta-convertible instantiated contexts) return
      types are comparable, and the branches once the return types are
      convertible *)
  em_frame_case Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2 :
    R_vm Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 ->
    cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2) /\
    Forall2 (conv_sq Σ Γ) (pparams p1) (pparams p2) /\
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ /\
    (is_assumption_context (pcontext p1) ->
     forallb (fun br => is_assumption_context (bcontext br)) brs1 ->
     R_vm (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
     (conv_sq Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
      ci_ind ci2 = ci_ind ci1 /\ ci_npar ci2 = ci_npar ci1 /\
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
    ctx_eta Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    conv_sq Σ Γ T1 T2 -> prod_ind T1 -> prod_ind T2 -> prod_arity T1 = prod_arity T2;
  (** the primitive type [int] is not eta-convertible to a product or an
      applied inductive type (discrimination of type heads up to eta, a
      primitive type being a type head as an inductive type is): the types
      of a literal and of an application of a constructor *)
  em_int_head Γ Γ2 T1 T2 s1 s2 h1 h2 kint :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* h1 -> Σ ;;; Γ2 |- T2 ⇝p* h2 ->
    primitive_constant Σ primInt = Some kint ->
    (h1 = tConst kint [] /\ pi_head h2) \/ (pi_head h1 /\ h2 = tConst kint []) -> False;
  (** two eta-convertible types that reduce to [array] applied to a type
      have equal universes in the constraints and eta-convertible type
      parameters (injectivity of type heads up to eta, [array] being a
      primitive type, compared as a non-cumulative constant): the types of
      two array literals *)
  em_arr_head Γ Γ2 T1 T2 s1 s2 karr u1 u2 A1 A2 :
    ctx_eta Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* tApp (tConst karr [u1]) A1 ->
    Σ ;;; Γ2 |- T2 ⇝p* tApp (tConst karr [u2]) A2 ->
    primitive_constant Σ primArray = Some karr ->
    compare_universe Σ Conv u1 u2 /\ conv_sq Σ Γ A1 A2 }.

Section Discharge.
Context (wfΣ : wf Σ) (Heta : eta_meta).
Context (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

(** [inv_eta] *)
Lemma R_vm_eta Γ t1 t2 :
  R_vm Γ t1 t2 -> clos_term Σ t1 \/ clos_term Σ t2 ->
  exists na A, R_vm (Γ ,, vass na A) (tApp (lift0 1 t1) (tRel 0)) (tApp (lift0 1 t2) (tRel 0)).
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] Hcl.
  have [na1 [A1 [B1 [na2 [A2 [B2 [[Hp1] [[Hp2] [[HA] HB]]]]]]]]] :=
    em_fun Heta _ _ _ _ _ _ Hc H1 H2 HT Hcl.
  (* the extended contexts are well formed *)
  have wf_ext : forall Δ t na A B, Σ ;;; Δ |-x t : tProd na A B -> wf_local_x Σ (Δ ,, vass na A).
  { move=> Δ t na A B Ht.
    have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
    have [s1 [_ [HA' [Hr _]]]] := typing_Prod_inv wfΣ HPT _ _ _ _ _ Hs.
    apply: localenv_cons_abs; first exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht).
    by split => //; exists s1. }
  have app_ty : forall Δ t na A B, Σ ;;; Δ |-x t : tProd na A B ->
      Σ ;;; Δ ,, vass na A |-x tApp (lift0 1 t) (tRel 0) : B.
  { move=> Δ t na A B Ht.
    have Hw := wf_ext _ _ _ _ _ Ht.
    have Hl := rmb_weakening MB Σ (wfΣ := wfΣ) Δ [vass na A] t _ HPT Hw Ht; rw /= in Hl.
    have Hx : Σ ;;; Δ ,, vass na A |-x tRel 0 : lift0 1 A
      by exact: (@typeg_Rel _ cumulx Σ _ 0 _ Hw erefl).
    have := type_App'_x (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ _ _ _ Hl Hx.
    by rw /subst1 subst_rel0_lift_id. }
  exists na1, A1, (Γ2 ,, vass na2 A2), B1, B2.
  split; first exact: (ctx_etap_cons Σ _ _ (vass na1 A1) (vass na2 A2) Hc erefl HA).
  split; first by constructor; exact: app_ty.
  by split; [constructor; exact: app_ty | left].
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

(** The primitive type [int] and a product or an applied inductive type
    are not convertible up to eta and the rules ([em_int_head]). *)
Lemma eta_int_head Γ Γ2 T1 T2 s1 s2 h1 h2 kint :
  ctx_eta Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
  Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* h1 -> Σ ;;; Γ2 |- T2 ⇝p* h2 ->
  primitive_constant Σ primInt = Some kint ->
  (h1 = tConst kint [] /\ pi_head h2) \/ (pi_head h1 /\ h2 = tConst kint []) -> False.
Proof. move=> Hc H1 H2 HT Hr1 Hr2 Hk Hh; exact: (em_int_head Heta _ _ _ _ _ _ _ _ _ Hc H1 H2 HT Hr1 Hr2 Hk Hh). Qed.

(** [inv_int_ctor]: an integer literal has a type that reduces to [int]
    ([int_type_red]), an application of a constructor a type that reduces
    to a product or an applied inductive type ([ctor_app_type_head]); they
    are not two sorts, and not eta-convertible ([eta_int_head]). *)
Lemma R_vm_int_ctor Γ i ind c u pars :
  R_vm Γ (tInt i) (mkApps (tConstruct ind c u) pars) \/
  R_vm Γ (mkApps (tConstruct ind c u) pars) (tInt i) -> False.
Proof.
  have sort_ty : forall Δ t T, Σ ;;; Δ |-x t : T -> ∑ s, Σ ;;; Δ |-x T : tSort s.
  { move=> Δ t T Ht; have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
    by exists s. }
  case=> -[Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]].
  - have [kint [Hpc Hr1]] := int_type_red wfΣ HPT _ _ _ H1.
    have [h2 [Hr2 Hh2]] := ctor_app_type_head wfΣ HPT _ _ _ _ _ _ H2.
    case: HT => [[HT]|[s1 [s2 [E1 _]]]].
    + have [s1 Hs1] := sort_ty _ _ _ H1; have [s2 Hs2] := sort_ty _ _ _ H2.
      apply: (eta_int_head _ _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2) Hpc).
      by left.
    + by subst T1; move: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr1).
  - have [h1 [Hr1 Hh1]] := ctor_app_type_head wfΣ HPT _ _ _ _ _ _ H1.
    have [kint [Hpc Hr2]] := int_type_red wfΣ HPT _ _ _ H2.
    case: HT => [[HT]|[s1 [s2 [_ E2]]]].
    + have [s1 Hs1] := sort_ty _ _ _ H1; have [s2 Hs2] := sort_ty _ _ _ H2.
      apply: (eta_int_head _ _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2) Hpc).
      by right.
    + by subst T2; move: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr2).
Qed.

(** [inv_ctor] *)
Lemma R_vm_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  R_vm Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
  i1 = i2 /\ c1 = c2 /\ cmp_universe_instance (compare_universe Σ Conv) u1 u2 /\
  Forall2 (conv_sq Σ Γ) pars1 pars2.
Proof.
  move=> HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
  have [Ei [Hu Hpars]] := em_ctor Heta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
  subst i2; split => //.
  split; last by split.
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
Lemma typing_zip_inner Δ t st T : Σ ;;; Δ |-x zip t st : T -> ∑ T', Σ ;;; Δ |-x t : T'.
Proof.
  elim: st t T => [|f st IH] t T /=; first by move=> H; exists T.
  move=> /IH [T' H]; case: f H => [a|ci p brs|f ts|p] /= H.
  - by have [na [A [B [Ht _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H; exists (tProd na A B).
  - have [mdecl [idecl [_ [indices [[ps ? ? _ _ _ _ _ _ _ _ Hc] _]]]]] :=
      rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H.
    by eexists; exact: Hc.
  - move: H; rw mkApps_app => /= H.
    by have [na [A [B [_ Ht _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H; exists A.
  - have [u [mdecl [idecl [cdecl [pdecl [args [_ Hc _ _]]]]]]] := rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H.
    by eexists; exact: Hc.
Qed.

(** [inv_frame] *)
Lemma R_vm_frame Γ c1 c2 f1 f2 o1 o2 :
  R_vm Γ (zip c1 (f1 :: o1)) (zip c2 (f2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 -> frame_rel Σ R_vm Γ f1 f2.
Proof.
  move=> HR Ho Hr Hc.
  case: f1 HR => [a1|ci1 p1 brs1|f1 ts1|p1] HR; case: f2 HR => [a2|ci2 p2 brs2|f2 ts2|p2] HR //=.
  - exact: em_frame_app Heta _ _ _ _ _ _ _ HR Ho Hr Hc.
  - exact: em_frame_case Heta _ _ _ _ _ _ _ _ _ _ _ HR Ho Hr Hc.
  - exact: em_frame_proj Heta _ _ _ _ _ _ _ HR Ho Hr Hc.
Qed.

(** A rule step commutes with lifting. *)
Lemma prim_step_lift n k t u : prim_step t u -> prim_step (lift n k t) (lift n k u).
Proof.
  case=> [kn op xs r Hop Hr|t0 u0 h]; last first.
  { apply: prim_step_arr.
    have := arr_step_inst (PCUICSigmaCalculus.ren (PCUICSigmaCalculus.lift_renaming n k)) _ _ h.
    by rw (PCUICSigmaCalculus.lift_rename n k t0) (PCUICSigmaCalculus.lift_rename n k u0)
      (PCUICSigmaCalculus.rename_inst _ t0) (PCUICSigmaCalculus.rename_inst _ u0). }
  have -> : lift n k (prim_res_term r) = prim_res_term r by case: r Hr => [i|[]|[]|[]|[]].
  rw lift_mkApps map_map /=.
  have -> : map (fun i => lift n k (tInt i)) xs = map (fun i => tInt i) xs by elim: xs {Hr}.
  exact: prim_step_intro Hop Hr.
Qed.

(** Weakening of extended conversion (as [ConvEtaWeak.convSpecη_weakening]). *)
Lemma convSpecηp_weakening Γ Γ' Δ t u :
  is_closed_context (Γ ,,, Γ') -> is_closed_context (Γ ,,, Δ) ->
  is_open_term (Γ ,,, Δ) t -> is_open_term (Γ ,,, Δ) u ->
  Σ ;;; Γ ,,, Δ |- t =ηp u ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ |- lift #|Γ'| #|Δ| t =ηp lift #|Γ'| #|Δ| u.
Proof using wfΣ.
  move=> hΓ' hΔ ht hu h; move: hΔ ht hu; move eΞ: (Γ ,,, Δ) h => Ξ h.
  elim: h Δ eΞ => {Ξ t u} [Ξ t u hs|Ξ t u hs|Ξ t u _ ih|Ξ t u v hcl hmid _ ih1 _ ih2
                          |Ξ π t u _ ih] Δ eΞ; subst Ξ => hΔ ht hu.
  - by apply: convηp_eta; exact: (convSpecη_weakening Σ).
  - by apply: convηp_prim; exact: prim_step_lift.
  - by apply: convηp_sym; apply: ih.
  - apply: (convηp_trans _ _ _ (lift #|Γ'| #|Δ| u)).
    + exact: is_closed_context_lift.
    + exact: is_open_term_lift.
    + exact: ih1.
    + exact: ih2.
  - have [ht1 ht2 ht3] := on_free_vars_zipc _ _ _ ht.
    have [hu1 _ _] := on_free_vars_zipc _ _ _ hu.
    have hl : #|Δ ,,, stack_context π| = #|stack_context π| + #|Δ| by rw length_app.
    have := ih (Δ ,,, stack_context π).
    rw !app_context_assoc hl => /(_ erefl).
    have eo x : on_free_vars (shiftnP #|stack_context π| (shiftnP #|Γ ,,, Δ| xpred0)) x =
                is_open_term (Γ ,,, Δ ,,, stack_context π) x.
    { by rw (on_free_vars_ext _ _ _ (shiftnP_add _ _ _)) [#|Γ ,,, Δ ,,, _|]length_app. }
    rw -!eo on_free_vars_ctx_app hΔ ht2 ht1 hu1 => /(_ erefl erefl erefl) h.
    rw !lift_zipc; apply: convηp_ctx.
    by move: h; rw lift_context_app Nat.add_0_r ht3 app_context_assoc.
Qed.

(** Weakening of extended conversion (as [ConvEtaWeak.convSpecη_lift0]). *)
Lemma convSpecηp_lift0 Γ Γ' t u :
  is_closed_context (Γ ,,, Γ') -> is_open_term Γ t -> is_open_term Γ u ->
  Σ ;;; Γ |- t =ηp u -> Σ ;;; Γ ,,, Γ' |- lift0 #|Γ'| t =ηp lift0 #|Γ'| u.
Proof using wfΣ.
  move=> hΓ'; have := hΓ'; rw on_free_vars_ctx_app => /andP[hΓ _].
  exact: (convSpecηp_weakening Γ Γ' []).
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
  apply: (ctx_eta_cons _ _ (fdecl #|Δ1| d1) (fdecl #|Δ1| d2) Hc erefl) => /=.
  exact: (convSpecηp_lift0 Γ Δ1 _ _ HΓΔ Ho1 Ho2 Hcv).
Qed.

Lemma ctx_eta_fix Γ Γ2 m1 m2 :
  ctx_eta Γ Γ2 -> is_closed_context (Γ ,,, fix_context m1) ->
  Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                        conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
  ctx_eta (Γ ,,, fix_context m1) (Γ2 ,,, fix_context m2).
Proof. move=> Hc Hcl H; exact: (ctx_eta_fix_gen Γ Γ2 m1 m2 [] [] Hc Hcl H). Qed.

(** [inv_fix]: the types of the functions of a block are types, its
    bodies are typed in the context of the functions at the types of the
    functions. *)
Lemma R_vm_fix Γ m1 m2 i1 i2 ts1 ts2 o1 o2 :
  R_vm Γ (zip (tFix m1 i1) (map F_app ts1 ++ o1)) (zip (tFix m2 i2) (map F_app ts2 ++ o2)) ->
  fix_rel Σ R_vm Γ m1 m2.
Proof.
  move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] Hlen.
  have [U1 HF1] := typing_zip_inner _ _ _ _ H1.
  have [U2 HF2] := typing_zip_inner _ _ _ _ H2.
  have [d1 [_ _ Hty1 Hbd1 _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF1.
  have [d2 [_ _ Hty2 Hbd2 _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF2.
  have Hlc := ctx_eta_length _ _ Hc.
  have typ1 : forall j x, nth_error m1 j = Some x ->
      ∑ s, Σ ;;; Γ |-x dtype x : tSort s.
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty1 Ex) => /= -[_ [s [Hs _]]].
    by exists s. }
  have typ2 : forall j x, nth_error m2 j = Some x ->
      ∑ s, Σ ;;; Γ2 |-x dtype x : tSort s.
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty2 Ex) => /= -[_ [s [Hs _]]].
    by exists s. }
  split.
  { apply: Forall2_of_nth => // j x y Ex Ey.
    have [s1 Hs1] := typ1 _ _ Ex.
    have [s2 Hs2] := typ2 _ _ Ey.
    exists Γ2, (tSort s1), (tSort s2); split => //.
    by split; [|split]; [constructor..|right; exists s1, s2]. }
  move=> Htypes.
  have Hopen : Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                           conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2.
  { apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy.
    have [s1 Hs1] := typ1 _ _ Ex.
    have [s2 Hs2] := typ2 _ _ Ey.
    split; first exact: (typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs1).
    split => //; have := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs2; by rw Hlc. }
  apply: Forall2_of_nth => // j x y Ex Ey.
  have [Hcv] := Forall2_nth_error _ _ _ Htypes Ex Ey.
  have := All_nth_error _ _ _ _ _ Hbd1 Ex => /= -[Hb1 _].
  have := All_nth_error _ _ _ _ _ Hbd2 Ey => /= -[Hb2 _].
  have Hcl := typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hb1.
  have [Ho1 [Ho2 _]] := Forall2_nth_error _ _ _ Hopen Ex Ey.
  exists (Γ2 ,,, fix_context m2), (lift0 #|fix_context m1| (dtype x)), (lift0 #|fix_context m2| (dtype y)).
  split; first exact: ctx_eta_fix.
  split; first by constructor.
  split; first by constructor.
  left; rw !fix_context_length -Hlen -(fix_context_length m1).
  constructor; exact: (convSpecηp_lift0 Γ (fix_context m1) _ _ Hcl Ho1 Ho2 Hcv).
Qed.

(** The eta-expansion of a term along its type ([Translate.eta_prod]) has
    that type. *)
Lemma eta_prod_typing T : forall Γ t, Σ ;;; Γ |-x t : T -> Σ ;;; Γ |-x eta_prod T t : T.
Proof.
  elim: T; try (by move=> *; rw eta_prod_0).
  move=> na A _ B IHB Γ t Ht; rw eta_prod_S.
  have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
  have [s1 [_ [HA' [Hr _]]]] := typing_Prod_inv wfΣ HPT _ _ _ _ _ Hs.
  have Hj : lift_typing typing_x Σ Γ (j_vass na A) by split => //; exists s1.
  have Hw : wf_local_x Σ (Γ ,, vass na A)
    by apply: localenv_cons_abs; [exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht) | exact: Hj].
  have Hl := rmb_weakening MB Σ (wfΣ := wfΣ) Γ [vass na A] t _ HPT Hw Ht; rw /= in Hl.
  have Hx : Σ ;;; Γ ,, vass na A |-x tRel 0 : lift0 1 A
    by exact: (@typeg_Rel _ cumulx Σ _ 0 _ Hw erefl).
  have Happ := type_App'_x (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ _ _ _ Hl Hx.
  rw /subst1 subst_rel0_lift_id in Happ.
  exact: (@typeg_Lambda _ cumulx Σ Γ na A _ B Hj (IHB _ _ Happ)).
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
  have [d1 [_ _ Hty1 Hbd1 _ _]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF1.
  have [d2 [_ _ Hty2 Hbd2 _ _]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF2.
  have Hlc := ctx_eta_length _ _ Hc.
  have typ1 : forall j x, nth_error m1 j = Some x ->
      ∑ s, Σ ;;; Γ |-x dtype x : tSort s.
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty1 Ex) => /= -[_ [s [Hs _]]].
    by exists s. }
  have typ2 : forall j x, nth_error m2 j = Some x ->
      ∑ s, Σ ;;; Γ2 |-x dtype x : tSort s.
  { move=> j x Ex; move: (All_nth_error _ _ _ _ _ Hty2 Ex) => /= -[_ [s [Hs _]]].
    by exists s. }
  (* the bodies: typed at the types of the cofixpoints, in the contexts
     of the cofixpoints *)
  have Hbodies : #|m1| = #|m2| ->
      Forall2 (fun d1 d2 => conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2 ->
      Forall2 (fun x y => [/\ ctx_eta (Γ ,,, fix_context m1) (Γ2 ,,, fix_context m2),
          ∥ Σ ;;; Γ ,,, fix_context m1 |-x dbody x : lift0 #|m1| (dtype x) ∥,
          ∥ Σ ;;; Γ2 ,,, fix_context m2 |-x dbody y : lift0 #|m2| (dtype y) ∥ &
          conv_sq Σ (Γ ,,, fix_context m1) (lift0 #|m1| (dtype x)) (lift0 #|m2| (dtype y))]) m1 m2.
  { move=> Hlen Htypes.
    have Hopen : Forall2 (fun d1 d2 => is_open_term Γ (dtype d1) /\ is_open_term Γ (dtype d2) /\
                             conv_sq Σ Γ (dtype d1) (dtype d2)) m1 m2.
    { apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy.
      have [s1 Hs1] := typ1 _ _ Ex.
      have [s2 Hs2] := typ2 _ _ Ey.
      split; first exact: (typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs1).
      split => //; have := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs2; by rw Hlc. }
    apply: Forall2_of_nth => // j x y Ex Ey.
    have [Hcv] := Forall2_nth_error _ _ _ Htypes Ex Ey.
    have := All_nth_error _ _ _ _ _ Hbd1 Ex => /= -[Hb1 _].
    have := All_nth_error _ _ _ _ _ Hbd2 Ey => /= -[Hb2 _].
    have Hcl := typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hb1.
    have [Ho1 [Ho2 _]] := Forall2_nth_error _ _ _ Hopen Ex Ey.
    rw !fix_context_length in Hb1 Hb2.
    split; [exact: ctx_eta_fix | by constructor | by constructor |].
    rw -Hlen -(fix_context_length m1).
    constructor; exact: (convSpecηp_lift0 Γ (fix_context m1) _ _ Hcl Ho1 Ho2 Hcv). }
  split; [|split].
  - move=> Hlen; split.
    { apply: Forall2_of_nth => // j x y Ex Ey.
      have [s1 Hs1] := typ1 _ _ Ex.
      have [s2 Hs2] := typ2 _ _ Ey.
      exists Γ2, (tSort s1), (tSort s2); split => //.
      by split; [|split]; [constructor..|right; exists s1, s2]. }
    move=> Htypes.
    apply: Forall2_of_nth => // j x y Ex Ey.
    have [Hce Hb1 Hb2 Hcvl] := Forall2_nth_error _ _ _ (Hbodies Hlen Htypes) Ex Ey.
    exists (Γ2 ,,, fix_context m2), (lift0 #|m1| (dtype x)), (lift0 #|m2| (dtype y)).
    by split => //; split => //; split => //; left.
  - move=> Htypes; apply: (Forall2_nth_impl _ _ _ _ Htypes) => j x y Ex Ey Hxy Hp1 Hp2.
    have [s1 Hs1] := typ1 _ _ Ex.
    have [s2 Hs2] := typ2 _ _ Ey.
    exact: em_prod_arity Heta _ _ _ _ _ _ Hc Hs1 Hs2 Hxy Hp1 Hp2.
  - move=> Hlen Htypes.
    apply: (Forall2_impl (Hbodies Hlen Htypes)) => x y [Hce [Hb1] [Hb2] Hcvl].
    exists (Γ2 ,,, fix_context m2), (lift0 #|m1| (dtype x)), (lift0 #|m2| (dtype y)).
    split => //; split; first by constructor; exact: eta_prod_typing.
    by split; [constructor; exact: eta_prod_typing | left].
Qed.

(** [inv_array]: the types of the two literals reduce to [array] at their
    universes and type parameters ([arr_type_red]); they are
    eta-convertible, so these are equal in the constraints and
    eta-convertible ([em_arr_head]); the defaults and the elements have
    the types [ty1] and [ty2]. *)
Lemma R_vm_array Γ u1 ty1 d1 l1 u2 ty2 d2 l2 :
  R_vm Γ (arr_lit u1 ty1 d1 l1) (arr_lit u2 ty2 d2 l2) ->
  compare_universe Σ Conv u1 u2 /\ conv_sq Σ Γ ty1 ty2 /\ R_vm Γ d1 d2 /\
  (#|l1| = #|l2| -> Forall2 (R_vm Γ) l1 l2).
Proof.
  move=> HR; have [HΓ _] := R_vm_scope wfΣ HPT _ _ _ HR.
  move: HR => [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]].
  have [k1 [u1' [ty1'' [ty1' [[Hk1 Hr1 Hu1 Hs1 Ht1] [Hty1 Hd1 Hl1]]]]]] := arr_type_red wfΣ HPT _ _ _ _ _ _ H1.
  have [k2 [u2' [ty2'' [ty2' [[Hk2 Hr2 Hu2 Hs2 Ht2] [Hty2 Hd2 Hl2]]]]]] := arr_type_red wfΣ HPT _ _ _ _ _ _ H2.
  rw Hk1 in Hk2; case: Hk2 => ?; subst k2.
  case: HT => [[HT]|[s1 [s2 [E1 _]]]]; last first.
  { by subst T1; move: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr1). }
  have [_ [s1 [Hs1' _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT H1.
  have [_ [s2 [Hs2' _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT H2.
  have [Hu12 [HA]] := em_arr_head Heta _ _ _ _ _ _ _ _ _ _ _ Hc Hs1' Hs2' HT
    (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2) Hk1.
  have Hu : compare_universe Σ Conv u1 u2.
  { by etransitivity; [exact: Hu1|]; etransitivity; [exact: Hu12|]; symmetry; exact: Hu2. }
  (* the type parameters: [ty1 ⇝ ty1'' ≡ ty1' =ηp ty2' ≡ ty2'' ⇜ ty2] *)
  have Hlen := ctx_eta_length _ _ Hc.
  have opΓ2 t : is_open_term Γ2 t -> is_open_term Γ t by rw Hlen.
  have HΓ2 := typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ H2.
  have oty1 := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hty1.
  have oty2 := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hty2.
  have oT1 := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs1'.
  have oT2 := typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ Hs2'.
  have /andP [_ oA1] := @redp_open _ cf Σ wfΣ Γ _ _ HΓ oT1 (redx_redp _ _ _ _ Hr1).
  have /andP [_ oA2] := @redp_open _ cf Σ wfΣ Γ2 _ _ HΓ2 oT2 (redx_redp _ _ _ _ Hr2).
  have [Hlb] := ctx_eta_lb _ _ Hc.
  have Hs2r := redp_pres_let_bodies Σ _ _ _ _ Hlb (redx_redp _ _ _ _ Hs2).
  have eqc t u : eq_term Σ Σ t u -> Σ ;;; Γ |- t =ηp u.
  { by move=> h; apply: convηp_eta; apply: convη_spec; exact: eq_term_upto_univ_cumulSpec. }
  have Hcty : Σ ;;; Γ |- ty1 =ηp ty2.
  { apply: (@pbηp_redp_both _ _ Σ wfΣ Conv Γ ty1 ty2 ty1'' ty2'' HΓ oty1 (opΓ2 _ oty2)
      (redx_redp _ _ _ _ Hs1) Hs2r).
    apply: (convηp_trans _ _ _ ty1' _ HΓ oA1); first exact: eqc.
    apply: (convηp_trans _ _ _ ty2' _ HΓ (opΓ2 _ oA2) HA).
    by apply: convηp_sym; exact: eqc. }
  clear oA1 oA2 eqc.
  (* the default and the elements have the types [ty1] and [ty2] *)
  split => //; split; first by constructor.
  split; first by exists Γ2, ty1, ty2; split => //; split; [constructor|split; [constructor|left; constructor]].
  move: Hl1 Hl2; clear -Hc Hcty; elim: l1 l2 => [|x1 l1 IH] [|x2 l2] //= Hl1 Hl2 [Hlen].
  inversion Hl1 as [|? ? Hx1 Hl1']; inversion Hl2 as [|? ? Hx2 Hl2']; subst.
  constructor; last exact: IH.
  by exists Γ2, ty1, ty2; split => //; split; [constructor|split; [constructor|left; constructor]].
Qed.

(** [R_vm] satisfies [vm_inv]. *)
Theorem R_vm_vm_inv : vm_inv Σ R_vm.
Proof.
  split.
  - exact: (R_vm_scope wfΣ HPT).
  - exact: R_vm_wt.
  - exact: (R_vm_red wfΣ HPT).
  - exact: R_vm_eta.
  - move=> Γ na1 A1 B1 na2 A2 B2 HR; split; first exact: (R_vm_prod_dom wfΣ HPT _ _ _ _ _ _ _ HR).
    exact: (R_vm_prod_cod wfΣ HPT _ _ _ _ _ _ _ HR).
  - exact: (R_vm_cod_not_clos wfΣ HPT).
  - exact: R_vm_ctor.
  - exact: R_vm_int_ctor.
  - exact: R_vm_array.
  - exact: R_vm_frame.
  - exact: R_vm_fix.
  - exact: R_vm_cofix.
Qed.

End Discharge.

End RVm.

End PrimTable.
