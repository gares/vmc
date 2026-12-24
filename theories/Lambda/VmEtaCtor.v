(** * [em_ctor] from [eta_inv_p]

    The field [em_ctor] of [VmInv.eta_meta], proved from the hypotheses
    [EtaInvPrim.eta_inv_p] ([eip_heads]): two full applications of
    constructors related by [R_vm] are constructors of the same inductive
    type with [=ηp]-convertible parameters ([em_ctor_of_inv]). Terms are
    typed in PCUIC extended with the rules of the primitive operations
    ([typing_x]), with the metatheory [RewMeta.rew_meta] ([MB]).

    Each side [mkApps (tConstruct i c u) (pars ++ ts)], fully applied and
    typed by [T], has [T] reducing ([⇝x*]) to an applied inductive type
    [mkApps (tInd i u') args'] with [pars] convertible ([ws_cumul_pb_x])
    to the first [ind_npars] arguments ([ctor_type_ind]: the typing spine
    of the constructor, then [rmb_Construct_Ind_params]). The two types
    are [=ηp]-convertible ([R_vm]'s case of two sorts is impossible: a sort
    does not reduce to an inductive type), so [eip_heads] gives the same
    inductive type and [=ηp]-convertible arguments; the parameters chain
    as [pars1 ≡ firstn args1' =ηp firstn args2' ≡ pars2] ([chain_params],
    with [ws_conv_η]: a [ws_cumul_pb_x] conversion is an [=ηp] one). The
    right-hand side is typed in [Γ2], which has the let-bodies of [Γ]: its
    conversion moves to [Γ] ([RewMeta.ws_x_pres_let_bodies]; MetaRocq's
    version [ws_cumul_pb_pres_let_bodies] is also kept here).

    The universe instances of the two constructors are equal in the
    constraints ([em_ctor_inst_of_inv]): each is equal to that of the
    inductive type its type reduces to ([ctor_type_ind_inst], from
    [noncumul_inds]), and [eip_heads] relates these two
    ([ind_inst_rel]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICWellScopedCumulativity PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICContextConversion PCUICGlobalEnv PCUICWeakeningEnvTyp.
From VMC.Spec Require Import ConvEta EtaInv RewRules RewTyping RewPrim RewMeta RewMetaProved EtaInvPrim.
From VMC.Lambda Require Import Translate Denote Conv VmInv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".
From VMC.Spec Require Import PrimRed.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section EmCtor.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (HPT : prim_table_wf Σ) {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

(** Conversion only depends on the let-bodies of the context. *)
Lemma ws_cumul_pb_pres_let_bodies pb Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> is_closed_context Γ' ->
  Σ ;;; Γ ⊢ t ≤[pb] u -> Σ ;;; Γ' ⊢ t ≤[pb] u.
Proof.
move=> Hp HΓ'.
have Hl := All2_fold_length Hp.
have Ho : forall x, is_open_term Γ x -> is_open_term Γ' x by move=> x; rw Hl.
elim=> {t u}.
- by move=> t u _ /Ho ? /Ho ? ?; apply: ws_cumul_pb_compare.
- move=> t u v _ /Ho ? /Ho ? /Ho ? r _ IH; apply: ws_cumul_pb_red_l IH => //.
  exact: context_pres_let_bodies_red1 Hp r.
- move=> t u v _ /Ho ? /Ho ? /Ho ? _ IH r; apply: ws_cumul_pb_red_r IH _ => //.
  exact: context_pres_let_bodies_red1 Hp r.
Qed.

Local Abbreviation HE := (prim_env HPT).

(** The type of a fully applied constructor reduces to its inductive type,
    with an instance related to that of the constructor by cumulativity. *)
Lemma ctor_type_ind_univ Γ i c u args T mib oib cd :
  Σ ;;; Γ |-x mkApps (tConstruct i c u) args : T ->
  declared_constructor Σ (i, c) mib oib cd ->
  #|args| = ind_npars mib + cstr_arity cd ->
  ∑ u' l' n, Σ ;;; Γ |- T ⇝x* mkApps (tInd i u') l' × cumul_Ind_univ Σ Cumul i n u u'.
Proof.
move=> Ht Hd Hlen.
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
have Hlt : inductive_ind i < #|ind_bodies mib| by exact: (nth_error_Some_length Hd.1.2).
have E : #|(cstr_args cd ++ ind_params mib)@[u]| + 0 = #|cstr_args cd| + #|ind_params mib| by len.
rw E /cstr_concl /cstr_concl_head /=
  (PCUICSubstitution.subst_cstr_concl_head i u mib (cstr_args cd) (cstr_indices cd) Hlt) in hsp.
set Δ := subst_context _ 0 _ in hsp.
have Hca : #|args| = context_assumptions Δ.
{ by rw /Δ; len; rw Hlen (cstr_args_length onc) (onNpars onmind) Nat.add_comm. }
rw -(app_nil_r args) in hsp.
have [sub /spine_nil_inv] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hca hsp.
rw subst_mkApps /= => Hc.
have [u' [l' [Hr Hu _]]] := rmb_Ind_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE Hc.
by exists u', l'; eexists; split; [exact: Hr | exact: Hu].
Qed.

(** The parameters of a fully applied constructor are convertible to the
    first arguments of the inductive type its type reduces to. *)
Lemma ctor_type_ind Γ i c u args T mib oib cd :
  Σ ;;; Γ |-x mkApps (tConstruct i c u) args : T ->
  declared_constructor Σ (i, c) mib oib cd ->
  #|args| = ind_npars mib + cstr_arity cd ->
  ∑ u' l', Σ ;;; Γ |- T ⇝x* mkApps (tInd i u') l' ×
    All2 (ws_cumul_pb_x Conv Σ Γ) (firstn (ind_npars mib) args) (firstn (ind_npars mib) l').
Proof.
move=> Ht Hd Hlen.
have [u' [l' [_ [Hr _]]]] := ctor_type_ind_univ _ _ _ _ _ _ _ _ _ Ht Hd Hlen.
exists u', l'; split => //.
have Ht' := type_reduction_x (MB := MB) (SR := SR) Σ (wfΣ := wfΣ) _ _ _ _ HE Ht Hr.
exact: (rmb_Construct_Ind_params MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ _ _ _ HE Ht' Hd).
Qed.

Lemma ws_conv_η Γ t u : ws_cumul_pb_x Conv Σ Γ t u -> Σ ;;; Γ |- t =ηp u.
Proof.
move=> H; apply: convSpecηx_convSpecηp.
elim: H => {t u} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ IH|t u v hΓ ht hu hv _ IH r].
- apply: convηx_eta; apply: convη_spec; apply: cumulAlgo_cumulSpec.
  exact: ws_cumul_pb_compare.
- exact: (convηx_trans _ _ _ v _ hΓ hv (red1x_convSpecηx _ _ _ _ r) IH).
- exact: (convηx_trans _ _ _ v _ hΓ hv IH (convηx_sym _ _ _ _ (red1x_convSpecηx _ _ _ _ r))).
Qed.

(** Pointwise: [a] ≡ [b] =η [c] ≡ [d]. *)
Lemma chain_params Γ a b c d :
  All2 (ws_cumul_pb_x Conv Σ Γ) a b -> Forall2 (fun x y => ∥ Σ ;;; Γ |- x =ηp y ∥) b c ->
  All2 (ws_cumul_pb_x Conv Σ Γ) d c -> Forall2 (conv_sq Σ Γ) a d.
Proof.
move=> Hab; elim: Hab c d => [|x y a' b' Hxy _ IH] c d.
- by move=> /Forall2_length /esym /length_zero_iff_nil -> /All2_length /length_zero_iff_nil ->.
- case: c => [|z c'] H; first by inversion H.
  have [[Hyz] Hbc] : ∥ Σ ;;; Γ |- y =ηp z ∥ * Forall2 (fun x y => ∥ Σ ;;; Γ |- x =ηp y ∥) b' c'
    by inversion H.
  case: d => [|w d'] H'; first by inversion H'.
  have [Hwz Hdc] : ws_cumul_pb_x Conv Σ Γ w z * All2 (ws_cumul_pb_x Conv Σ Γ) d' c'
    by inversion H'.
  constructor; last exact: IH Hbc Hdc.
  have [HΓ _ Hy] := ws_x_open _ _ _ _ Hxy.
  have [_ _ Hz] := ws_x_open _ _ _ _ Hwz.
  constructor; apply: (convηp_trans _ _ _ y _ HΓ Hy (ws_conv_η _ _ _ Hxy)).
  apply: (convηp_trans _ _ _ z _ HΓ Hz Hyz).
  by apply: convηp_sym; exact: ws_conv_η.
Qed.

Context (Hinv : eta_inv_p Σ).

Lemma em_ctor_of_inv Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  R_vm Σ Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
  i1 = i2 /\ Forall2 (conv_sq Σ Γ) pars1 pars2.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] [Hl1 _] [Hl2 _] Hp1 Hp2 Ha1 Ha2 _.
have Hd1 := declared_constructor_from_gen (lookup_constructor_declared_gen (id := (i1, c1)) Hl1).
have Hd2 := declared_constructor_from_gen (lookup_constructor_declared_gen (id := (i2, c2)) Hl2).
(* each type reduces to an applied inductive type, with the parameters *)
have [u1' [l1' [Hr1 Hq1]]] :=
  ctor_type_ind _ _ _ _ _ _ _ _ _ H1 Hd1 ltac:(by rw length_app Hp1 Ha1).
have [u2' [l2' [Hr2 Hq2]]] :=
  ctor_type_ind _ _ _ _ _ _ _ _ _ H2 Hd2 ltac:(by rw length_app Hp2 Ha2).
rw -Hp1 firstn_app_left // in Hq1.
rw -Hp2 firstn_app_left // in Hq2.
case: HT => [[HT]|[s1 [s2 [E1 _]]]]; last first.
{ (* a sort does not reduce to an applied inductive type *)
  subst T1; move/(rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HE): Hr1.
  by move/(f_equal decompose_app); rw decompose_app_mkApps. }
(* the same inductive type, eta-convertible arguments *)
have [_ [s1 [Hs1 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE H1.
have [_ [s2 [Hs2 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE H2.
have Heh := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT
  (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2) (th_ind Σ _ _ _) (th_ind Σ _ _ _).
have [Ei Hl] : i1 = i2 /\ Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηp a2 ∥) l1' l2'.
{ move: Heh; move E1: (mkApps (tInd i1 u1') l1') => h1.
  move E2: (mkApps (tInd i2 u2') l2') => h2 Heh.
  case: Heh E1 E2 => [? ? ? ? ? ? _ _|i u1'' u2'' a1 a2 _ Ha|? ? ? ? ? _ _].
  - by move/(f_equal decompose_app); rw decompose_app_mkApps.
  - by move=> /mkApps_eq_inj [//|//|[-> _] ->] /mkApps_eq_inj [//|//|[-> _] ->].
  - by move/(f_equal decompose_app); rw !decompose_app_mkApps. }
subst i2; split => //.
have Em : mib2 = mib1.
{ move: (lookup_constructor_inductive _ _ _ _ _ _ Hl1) (lookup_constructor_inductive _ _ _ _ _ _ Hl2).
  by move=> [E1 _] [+ _]; rw E1 => -[]. }
subst mib2.
have Hn : #|pars2| = #|pars1| by rw Hp1 Hp2.
rw Hn in Hq2.
(* the right-hand parameters, from Γ2 to Γ *)
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have HΓ := typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ HE _ _ _ H1.
have Hq2' : All2 (ws_cumul_pb_x Conv Σ Γ) pars2 (firstn #|pars1| l2').
{ eapply All2_impl; first exact: Hq2.
  by move=> x y; exact: (ws_x_pres_let_bodies (wfΣ := wfΣ) Σ HE _ _ _ _ Hlb HΓ). }
exact: chain_params Hq1 (Forall2_firstn _ _ _ _ Hl) Hq2'.
Qed.

Context (Hnc : noncumul_inds Σ).

(** The instance of the inductive type that the type of a fully applied
    constructor reduces to is that of the constructor, up to the
    constraints (the variance of a non-cumulative inductive type is
    [AllEqual]). *)
Lemma ctor_type_ind_inst Γ i c u args T mib oib cd :
  Σ ;;; Γ |-x mkApps (tConstruct i c u) args : T ->
  declared_constructor Σ (i, c) mib oib cd ->
  #|args| = ind_npars mib + cstr_arity cd ->
  ∑ u' l', Σ ;;; Γ |- T ⇝x* mkApps (tInd i u') l' ×
    cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
move=> Ht Hd Hlen.
have [u' [l' [n [Hr Hu]]]] := ctor_type_ind_univ _ _ _ _ _ _ _ _ _ Ht Hd Hlen.
exists u', l'; split => //.
have [[_ [l [Hv _]]]|//] := cmp_global_instance_ind_inv (wfΣ := wfΣ) _ _ _ _ _ _ _ _ _ Hd.1 Hu.
by rw (Hnc _ _ _ Hd.1) in Hv.
Qed.

(** The universe instances of the two constructors: each is equal in the
    constraints to the instance of the inductive type its type reduces to
    (non-cumulativity: the variance is [AllEqual]), and these two are
    related by [eip_heads] ([ind_inst_rel]). *)
Lemma em_ctor_inst_of_inv Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  R_vm Σ Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] HT]]]]]] [Hl1 _] [Hl2 _] Hp1 Hp2 Ha1 Ha2 _.
have Hd1 := declared_constructor_from_gen (lookup_constructor_declared_gen (id := (i1, c1)) Hl1).
have Hd2 := declared_constructor_from_gen (lookup_constructor_declared_gen (id := (i2, c2)) Hl2).
have [u1' [l1' [Hr1 Hu1]]] :=
  ctor_type_ind_inst _ _ _ _ _ _ _ _ _ H1 Hd1 ltac:(by rw length_app Hp1 Ha1).
have [u2' [l2' [Hr2 Hu2]]] :=
  ctor_type_ind_inst _ _ _ _ _ _ _ _ _ H2 Hd2 ltac:(by rw length_app Hp2 Ha2).
case: HT => [[HT]|[s1 [s2 [E1 _]]]]; last first.
{ subst T1; move/(rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HE): Hr1.
  by move/(f_equal decompose_app); rw decompose_app_mkApps. }
have [_ [s1 [Hs1 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE H1.
have [_ [s2 [Hs2 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE H2.
have Heh := eip_heads _ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT
  (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2) (th_ind Σ _ _ _) (th_ind Σ _ _ _).
have [Ei Hu] : i1 = i2 /\ ind_inst_rel Σ i1 u1' u2'.
{ move: Heh; move E1: (mkApps (tInd i1 u1') l1') => h1.
  move E2: (mkApps (tInd i2 u2') l2') => h2 Heh.
  case: Heh E1 E2 => [? ? ? ? ? ? _ _|i u1'' u2'' a1 a2 Hu _|? ? ? ? ? _ _].
  - by move/(f_equal decompose_app); rw decompose_app_mkApps.
  - by move=> /mkApps_eq_inj [//|//|[-> ->] _] /mkApps_eq_inj [//|//|[-> ->] _].
  - by move/(f_equal decompose_app); rw !decompose_app_mkApps. }
subst i2.
have {}Hu := Hu _ _ Hd1.1 (Hnc _ _ _ Hd1.1).
etransitivity; first exact: Hu1.
etransitivity; first exact: Hu.
by symmetry.
Qed.

(** The field [em_ctor] of [eta_meta]. *)
Lemma em_ctor_full_of_inv Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  R_vm Σ Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
  i1 = i2 /\ cmp_universe_instance (compare_universe Σ Conv) u1 u2 /\ Forall2 (conv_sq Σ Γ) pars1 pars2.
Proof.
move=> HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
have [Ei Hpars] := em_ctor_of_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
split => //; split => //.
exact: em_ctor_inst_of_inv HR Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hts.
Qed.

End EmCtor.

(** [em_ctor_full_of_inv] fills the field [em_ctor] of [eta_meta]. *)
Goal forall {cf : checker_flags} (Σ : global_env_ext) {MB : rew_meta prim_rules}
  {SR : rew_sr prim_rules}, wf Σ -> prim_table_wf Σ -> eta_inv_p Σ -> noncumul_inds Σ -> True.
Proof.
move=> cf Σ MB SR wfΣ HPT Hinv Hnc.
by have _ := fun f a c p pa => Build_eta_meta Σ f (em_ctor_full_of_inv Σ wfΣ HPT Hinv Hnc) a c p pa.
Qed.

End PrimTable.
