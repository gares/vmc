(** * [eta_meta] from the eta inversion hypotheses

    [VmInv.eta_meta] collects the facts about [R_vm] that need the
    metatheory of conversion with eta. This file derives them from

    - [EtaInvPrim.eta_inv_p Σ]: two standard inversion properties of
      eta-conversion (with the primitive rules, [=ηp]) for well-typed types
      (typing extended with the rules, [typing_x]): product shape, injectivity and discrimination of products and applied
      inductive types, all corollaries of Church–Rosser with eta
      postponement for domain-erased terms (see EtaInv.v); it follows from
      [RewMeta.eta_inv_x] ([EtaInvPrim.eta_inv_x_p]);
    - [clos_prod]: a term denoted by a closure, if well typed, has a type
      that reduces to a product. This is not about eta: it holds because a
      closure denotes only functions ([Otr.lam_like]: abstractions and
      constructors missing arguments, up to reduction), whose types reduce
      to products ([ClosProd.lambda_type_prod],
      [ClosProd.ctor_partial_type_prod]); proved here
      ([clos_prod_of_wf]);
    - [case_bodies_meta]: the part of [em_frame_case] about the return
      types and the branches of two matches (typing of the bodies, in the
      contexts instantiated with eta-convertible parameters); it needs no
      new eta metatheory, only a substitution lemma for eta-conversion
      under binders and the typing of branches; proved in VmEtaCase.v
      ([VmEtaCase.case_bodies_meta_of_inv], assuming [VmInv.noncumul_inds]).

    Proved here or in VmEtaCtor.v and VmEtaSpine.v from [eta_inv] and
    MetaRocq's metatheory: [em_fun] (given [clos_prod]),
    [em_ctor] ([VmEtaCtor.em_ctor_full_of_inv]), [em_frame_app]
    ([VmEtaSpine.em_frame_app_of_inv], through [VmEtaSpine.spine_types]:
    spine-convertible terms have eta-convertible types), and the head part
    of [em_frame_case] ([VmEtaSpine.em_frame_case_head]: same inductive
    type, eta-convertible parameters, binder contexts equal up to names;
    [VmEtaSpine.em_frame_case_inst]: universe instances equal in the
    constraints). [em_frame_proj] ([VmEtaSpine.em_frame_proj_of_inv]: same
    record type, hence the same projection for the same index).
    [em_int_head] and [em_arr_head] ([em_arr_head_of_inv]) from
    [eip_heads] on primitive types. The
    universe instances of constructors, matches and projections need
    non-cumulative inductive types ([VmInv.noncumul_inds]).
    The result is [eta_meta_of_inv]. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICInversion PCUICConversion PCUICSR PCUICValidity.
From VMC.Spec Require Import ConvEta EtaInv RewRules RewTyping RewPrim RewMeta RewMetaProved EtaInvPrim.
From VMC.Lambda Require Import Translate Otr Denote Conv VmInv VmEtaCtor VmEtaSpine ClosProd.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section Derive.
Context {cf : checker_flags} (Σ : global_env_ext).

(** ** The remaining hypotheses *)

(** Closures denote functions. *)
Definition clos_prod : Prop :=
  forall Γ t T, clos_term Σ t -> Σ ;;; Γ |-x t : T ->
    exists na A B, ∥ Σ ;;; Γ |- T ⇝p* tProd na A B ∥.

(** The bodies of two matches below spine-convertible scrutinees: the
    second part of [em_frame_case]. *)
Definition case_bodies_meta : Prop :=
  forall Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2,
    R_vm Σ Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) ->
    #|o1| = #|o2| -> spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 ->
    is_assumption_context (pcontext p1) ->
    forallb (fun br => is_assumption_context (bcontext br)) brs1 ->
    R_vm Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
    (conv_sq Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
     ci_ind ci2 = ci_ind ci1 /\ ci_npar ci2 = ci_npar ci1 /\
     Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
               R_vm Σ (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2).

Context (wfΣ : wf Σ).
(** The table of primitive operations is well formed ([VmInv.lam_like_type_prod]). *)
Context (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

(** ** [clos_prod] *)

(** [VmInv.clos_term_type_prod], from [VmInv.lam_like_type_prod]. *)
Theorem clos_prod_of_wf : clos_prod.
Proof. move=> Γ t T; exact: (clos_term_type_prod Σ wfΣ HPT Γ t T). Qed.

Context (Hinv : eta_inv_p Σ).
(** non-cumulative inductive types, for the universe instances
    ([VmEtaSpine.ind_types_inst]) *)
Context (Hnc : noncumul_inds Σ).

(** ** [em_fun] *)

Lemma type_sort_of Δ T t : Σ ;;; Δ |-x t : T -> exists s, ∥ Σ ;;; Δ |-x T : tSort s ∥.
Proof. by move=> /(rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT) [_ [s [Hs _]]]; exists s. Qed.

(** As [PCUICSR.type_reduction], for [⇝p*] ([RewMeta.type_reduction_x]). *)
Lemma type_redp Δ t T U : Σ ;;; Δ |-x t : T -> Σ ;;; Δ |- T ⇝p* U -> Σ ;;; Δ |-x t : U.
Proof.
  move=> h r; have := @type_reduction_x prim_rules cf MB SR Σ wfΣ Δ t T U HPT h (redp_redx _ _ _ _ r).
  exact.
Qed.

Lemma em_fun_of_inv (Hclos : clos_prod) Γ Γ2 t1 t2 T1 T2 :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x t1 : T1 -> Σ ;;; Γ2 |-x t2 : T2 -> types_rel Σ Γ T1 T2 ->
  clos_term Σ t1 \/ clos_term Σ t2 ->
  exists na1 A1 B1 na2 A2 B2,
    ∥ Σ ;;; Γ |-x t1 : tProd na1 A1 B1 ∥ /\ ∥ Σ ;;; Γ2 |-x t2 : tProd na2 A2 B2 ∥ /\
    conv_sq Σ Γ A1 A2 /\ conv_sq Σ (Γ ,, vass na1 A1) B1 B2.
Proof.
  move=> Hc H1 H2 HT Hcl.
  have Hp : (exists na A B, ∥ Σ ;;; Γ |- T1 ⇝p* tProd na A B ∥) \/
            (exists na A B, ∥ Σ ;;; Γ2 |- T2 ⇝p* tProd na A B ∥).
  { by case: Hcl => [Hc1|Hc2]; [left; exact: Hclos _ _ _ Hc1 H1|right; exact: Hclos _ _ _ Hc2 H2]. }
  case: HT => [[HT]|[s1 [s2 [E1 E2]]]]; last first.
  { subst T1 T2; exfalso.
    by case: Hp => [[na [A [B [/(red_sort Σ wfΣ HPT)]]]]|[na [A [B [/(red_sort Σ wfΣ HPT)]]]]]. }
  have [s1 [Hs1]] := type_sort_of _ _ _ H1.
  have [s2 [Hs2]] := type_sort_of _ _ _ H2.
  have Hiff := eip_prod _ Hinv _ _ _ _ _ _ Hc Hs1 Hs2 HT.
  have [[na1 [A1 [B1 [Hr1]]]] [na2 [A2 [B2 [Hr2]]]]] :
    (exists na A B, ∥ Σ ;;; Γ |- T1 ⇝p* tProd na A B ∥) /\
    (exists na A B, ∥ Σ ;;; Γ2 |- T2 ⇝p* tProd na A B ∥).
  { by case: Hp => H; split => //; [exact: (proj1 Hiff) | exact: (proj2 Hiff)]. }
  have := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT Hr1 Hr2 (th_prod Σ _ _ _) (th_prod Σ _ _ _).
  move=> /eta_heads_prod [na2' [A2' [B2' [[E1 E2 E3] [HA HB]]]]]; subst na2' A2' B2'.
  exists na1, A1, B1, na2, A2, B2; split; last split => //.
  - by constructor; exact: type_redp H1 Hr1.
  - by constructor; exact: type_redp H2 Hr2.
Qed.

(** ** [em_frame_case] *)

Lemma em_frame_case_of_inv (Hcase : case_bodies_meta) Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Σ Γ c1 c2 ->
  cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2) /\
  Forall2 (conv_sq Σ Γ) (pparams p1) (pparams p2) /\
  ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ /\
  (is_assumption_context (pcontext p1) ->
   forallb (fun br => is_assumption_context (bcontext br)) brs1 ->
   R_vm Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
   (conv_sq Σ (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
    ci_ind ci2 = ci_ind ci1 /\ ci_npar ci2 = ci_npar ci1 /\
    Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
              R_vm Σ (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2)).
Proof.
  move=> HR Ho Hs Hc.
  have [_ [_ [Hpars Hpctx]]] :=
    em_frame_case_head Σ wfΣ HPT Hinv Hnc _ _ _ _ _ _ _ _ _ _ _ HR Hs.
  split; first exact: (em_frame_case_inst Σ wfΣ HPT Hinv Hnc _ _ _ _ _ _ _ _ _ _ _ HR Hs).
  split => //; split => //.
  by move=> Ha Hb; exact: Hcase _ _ _ _ _ _ _ _ _ _ _ HR Ho Hs Hc Ha Hb.
Qed.

(** ** [em_prod_arity]

    From [ei_heads]: two eta-convertible types that are products are
    products of eta-convertible codomains, and a product is not
    eta-convertible to an applied inductive type. *)

Lemma prod_ind_head T : prod_ind T -> type_head Σ T.
Proof.
  case: T => //=; try by move=> *; constructor.
  - by move=> f a /(is_ind_app_mkApps (tApp f a)) [i [u [args ->]]]; constructor.
  - by move=> i u _; exact: (th_ind Σ i u []).
Qed.

Lemma em_prod_arity_of_inv Γ Γ2 T1 T2 s1 s2 :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
  conv_sq Σ Γ T1 T2 -> prod_ind T1 -> prod_ind T2 -> prod_arity T1 = prod_arity T2.
Proof.
  move: {2}(prod_arity T1) (Nat.le_refl (prod_arity T1)) => n.
  elim: n Γ Γ2 T1 T2 s1 s2 => [|n IH] Γ Γ2 T1 T2 s1 s2 Hn Hc H1 H2 [Hcv] Hp1 Hp2.
  all: have Hh := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc H1 H2 Hcv (redp_refl _ _ _) (redp_refl _ _ _)
         (prod_ind_head _ Hp1) (prod_ind_head _ Hp2).
  all: inversion Hh as [na1 A1 B1 na2 A2 B2 [HA] HB|i u1 u2 args1 args2 _|k u1 u2 args1 args2 _ _ _];
    subst; try by move: Hp1; rw prod_ind_const.
  - by move: Hn; rw /=; lia.
  - by rw !prod_ind_ind_app //; exact: is_ind_app_mkApps_tInd.
  - have [_ [t1 [_ HB1 _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H1.
    have [_ [t2 [_ HB2 _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H2.
    rw /=; congr S.
    apply: (IH (Γ ,, vass na1 A1) (Γ2 ,, vass na2 A2) B1 B2 t1 t2) => //.
    + by move: Hn; rw /=; lia.
    + exact: ctx_etap_cons.
  - by rw !prod_ind_ind_app //; exact: is_ind_app_mkApps_tInd.
Qed.

(** ** [em_int_head] *)

(** An applied primitive type is not a product or an applied inductive
    type. *)
Lemma const_pi_head k u args : pi_head (mkApps (tConst k u) args) -> False.
Proof.
  move E: (mkApps (tConst k u) args) => h H; case: H E => [na A B|i u' l].
  - by case: args => [|a args] //= E; move: (f_equal isApp E); rw isApp_mkApps.
  - by move/(f_equal decompose_app); rw !decompose_app_mkApps.
Qed.

(** [int] and a product or an applied inductive type: two type heads of
    different kinds ([eip_heads], [int] being an applied primitive type
    without argument). *)
Lemma em_int_head_of_inv Γ Γ2 T1 T2 s1 s2 h1 h2 kint :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
  Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* h1 -> Σ ;;; Γ2 |- T2 ⇝p* h2 ->
  primitive_constant Σ primInt = Some kint ->
  (h1 = tConst kint [] /\ pi_head h2) \/ (pi_head h1 /\ h2 = tConst kint []) -> False.
Proof.
  move=> Hc H1 H2 HT Hr1 Hr2 Hk.
  have Hint : type_head Σ (tConst kint []) by exact: (th_prim Σ kint [] [] (ex_intro _ primInt Hk)).
  case=> [[E1 Hh2]|[Hh1 E2]]; subst.
  - have := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc H1 H2 HT Hr1 Hr2 Hint (pi_head_type_head Σ _ Hh2).
    move=> /(eta_heads_const _ _ _ _ [] _) [u2 [l2 E]]; subst h2.
    exact: const_pi_head Hh2.
  - have := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc H1 H2 HT Hr1 Hr2 (pi_head_type_head Σ _ Hh1) Hint.
    case: Hh1 => [na A B|i u l].
    + by move=> /eta_heads_prod [? [? [? [E _]]]].
    + by move=> /eta_heads_ind [? [? [E _]]]; move: E => /(f_equal decompose_app); rw !decompose_app_mkApps.
Qed.

(** [em_arr_head]: two applied primitive types related by [eip_heads]
    have equal instances in the constraints and eta-convertible
    arguments. *)
Lemma em_arr_head_of_inv Γ Γ2 T1 T2 s1 s2 karr u1 u2 A1 A2 :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
  Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* tApp (tConst karr [u1]) A1 ->
  Σ ;;; Γ2 |- T2 ⇝p* tApp (tConst karr [u2]) A2 ->
  primitive_constant Σ primArray = Some karr ->
  compare_universe Σ Conv u1 u2 /\ ∥ Σ ;;; Γ |- A1 =ηp A2 ∥.
Proof.
  move=> Hc H1 H2 HT Hr1 Hr2 Hk.
  have Ht u A : type_head Σ (mkApps (tConst karr [u]) [A])
    by exact: (th_prim Σ karr [u] [A] (ex_intro _ primArray Hk)).
  have := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc H1 H2 HT Hr1 Hr2 (Ht u1 A1) (Ht u2 A2).
  move E1: (tApp (tConst karr [u1]) A1) => h1; move E2: (tApp (tConst karr [u2]) A2) => h2 H.
  case: H E1 E2 => [? ? ? ? ? ? _ _|? ? ? ? ? _ _|k v1 v2 l1 l2 _ Hu Hl] //.
  - by move/(f_equal decompose_app); rw decompose_app_mkApps.
  - move=> /(f_equal decompose_app) + /(f_equal decompose_app).
    rw (decompose_app_mkApps _ l1) // (decompose_app_mkApps _ l2) //= => -[_ E1 E3] [_ E2 E4].
    by subst v1 v2 l1 l2; inversion Hu; inversion Hl; subst.
Qed.

(** ** [eta_meta] *)

Theorem eta_meta_of_inv : clos_prod -> case_bodies_meta -> eta_meta Σ.
Proof.
  move=> Hclos Hcase; split.
  - exact: em_fun_of_inv.
  - exact: (em_ctor_full_of_inv Σ wfΣ HPT Hinv Hnc).
  - exact: (em_frame_app_of_inv Σ wfΣ HPT Hinv Hnc).
  - exact: em_frame_case_of_inv.
  - exact: (em_frame_proj_of_inv Σ wfΣ HPT Hinv Hnc).
  - exact: em_prod_arity_of_inv.
  - exact: em_int_head_of_inv.
  - exact: em_arr_head_of_inv.
Qed.

End Derive.

End PrimTable.
