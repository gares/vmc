(** * [em_ctor] from [eta_inv] (PLAN.md, M3)

    The field [em_ctor] of [VmInv.eta_meta], proved from the hypotheses
    [EtaInv.eta_inv] ([ei_heads]): two full applications of constructors
    related by [R_vm] are constructors of the same inductive type with
    eta-convertible parameters ([em_ctor_of_inv]).

    Each side [mkApps (tConstruct i c u) (pars ++ ts)], fully applied and
    typed by [T], has [T] reducing to an applied inductive type
    [mkApps (tInd i u') args'] with [pars] convertible to the first
    [ind_npars] arguments ([ctor_type_ind]: the typing spine of the
    constructor, then [Construct_Ind_ind_eq]). The two types are
    eta-convertible ([R_vm]'s case of two sorts is impossible: a sort does
    not reduce to an inductive type), so [ei_heads] gives the same
    inductive type and eta-convertible arguments; the parameters chain as
    [pars1 ≡ firstn args1' =η firstn args2' ≡ pars2]. The right-hand side
    is typed in [Γ2], which has the let-bodies of [Γ]: its conversion moves
    to [Γ] ([ws_cumul_pb_pres_let_bodies]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICWellScopedCumulativity PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICContextConversion PCUICGlobalEnv PCUICWeakeningEnvTyp.
From VMC.Spec Require Import ConvEta EtaInv.
From VMC.Lambda Require Import Translate Denote Conv VmInv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".

Section EmCtor.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).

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

(** The type of a fully applied constructor reduces to its inductive type
    applied to arguments that start with (convertible) parameters. *)
Lemma ctor_type_ind Γ i c u args T mib oib cd :
  Σ ;;; Γ |- mkApps (tConstruct i c u) args : T ->
  declared_constructor Σ (i, c) mib oib cd ->
  #|args| = ind_npars mib + cstr_arity cd ->
  ∑ u' l', Σ ;;; Γ ⊢ T ⇝ mkApps (tInd i u') l' ×
    ws_cumul_pb_terms Σ Γ (firstn (ind_npars mib) args) (firstn (ind_npars mib) l').
Proof.
move=> Ht Hd Hlen.
have Hv := validity (wfΣ := wfΣ) Ht.
have [A [s' [HC [_ hsp]]]] := inversion_mkApps_direct (wfΣ := wfΣ) Hv Ht.
have [mdecl' [idecl' [cdecl' [wfΓ [declc' [cu cum]]]]]] := inversion_Construct Σ wfΣ HC.
have [? [? ?]] := declared_constructor_inj
  (@declared_constructor_to_gen _ _ _ _ _ _ _ _ wfΣ Hd)
  (@declared_constructor_to_gen _ _ _ _ _ _ _ _ wfΣ declc').
subst mdecl' idecl' cdecl'.
have {}hsp := typing_spine_strengthen (wfΣ := wfΣ) hsp _
  (validity (wfΣ := wfΣ) (type_Construct _ _ _ _ _ _ _ _ wfΓ declc' cu)) cum.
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
have [sub [_ hsp']] := typing_spine_inv (wfΣ := wfΣ) Hca hsp.
move: hsp'; rw subst_mkApps /=; set X := map _ _ => hsp'.
have Hc : Σ ;;; Γ ⊢ mkApps (tInd i u) X ≤ T by inversion hsp'.
have [u' [l' [Hr _ _]]] := ws_cumul_pb_Ind_l_inv (wfΣ := wfΣ) Hc.
exists u', l'; split => //.
have Ht' := type_reduction_closed (wfΣ := wfΣ) Ht Hr.
have := Construct_Ind_ind_eq wfΣ Ht' Hd.
by case=> [[[[[_ _] _] _] _] [? [? [? [? [_ _ _ _ [? [_ [Hpars _]]]]]]]]].
Qed.

Lemma ws_conv_η Γ t u : Σ ;;; Γ ⊢ t = u -> Σ ;;; Γ |- t =η u.
Proof. by move=> H; apply: convη_spec; exact: cumulAlgo_cumulSpec H. Qed.

(** Pointwise: [a] ≡ [b] =η [c] ≡ [d]. *)
Lemma chain_params Γ a b c d :
  ws_cumul_pb_terms Σ Γ a b -> Forall2 (fun x y => ∥ Σ ;;; Γ |- x =η y ∥) b c ->
  ws_cumul_pb_terms Σ Γ d c -> Forall2 (conv_sq Σ Γ) a d.
Proof.
move=> Hab; elim: Hab c d => [|x y a' b' Hxy _ IH] c d.
- by move=> /Forall2_length /esym /length_zero_iff_nil -> /All2_length /length_zero_iff_nil ->.
- case: c => [|z c'] H; first by inversion H.
  have [[Hyz] Hbc] : ∥ Σ ;;; Γ |- y =η z ∥ * Forall2 (fun x y => ∥ Σ ;;; Γ |- x =η y ∥) b' c'
    by inversion H.
  case: d => [|w d'] H'; first by inversion H'.
  have [Hwz Hdc] : (Σ ;;; Γ ⊢ w = z) * ws_cumul_pb_terms Σ Γ d' c' by inversion H'.
  constructor; last exact: IH Hbc Hdc.
  move: (ws_cumul_pb_is_open_term (wfΣ := wfΣ) Hxy) => /and3P [HΓ _ Hy].
  move: (ws_cumul_pb_is_open_term (wfΣ := wfΣ) Hwz) => /and3P [_ _ Hz].
  constructor; apply: (convSpecη_trans _ _ _ _ _ HΓ Hy (ws_conv_η _ _ _ Hxy)).
  apply: (convSpecη_trans _ _ _ _ _ HΓ Hz Hyz).
  by apply: convSpecη_sym; exact: ws_conv_η.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n l l' :
  Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof.
by elim: n l l' => [|n IH] l l' /=; [constructor|case=> [|x y {}l {}l' Hxy H] /=; constructor; auto].
Qed.

Context (Hinv : eta_inv Σ).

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
  subst T1; move/(invert_red_sort (wfΣ := wfΣ)): Hr1.
  by move/(f_equal decompose_app); rw decompose_app_mkApps. }
(* the same inductive type, eta-convertible arguments *)
have [_ [s1 [Hs1 _]]] := validity (wfΣ := wfΣ) H1.
have [_ [s2 [Hs2 _]]] := validity (wfΣ := wfΣ) H2.
have Heh := ei_heads _ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HT Hr1 Hr2 (th_ind _ _ _) (th_ind _ _ _).
have [Ei Hl] : i1 = i2 /\ Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =η a2 ∥) l1' l2'.
{ move: Heh; move E1: (mkApps (tInd i1 u1') l1') => h1.
  move E2: (mkApps (tInd i2 u2') l2') => h2 Heh.
  case: Heh E1 E2 => [? ? ? ? ? ? _ _|i u1'' u2'' a1 a2 Ha].
  - by move/(f_equal decompose_app); rw decompose_app_mkApps.
  - by move=> /mkApps_eq_inj [//|//|[-> _] ->] /mkApps_eq_inj [//|//|[-> _] ->]. }
subst i2; split => //.
have Em : mib2 = mib1.
{ move: (lookup_constructor_inductive _ _ _ _ _ _ Hl1) (lookup_constructor_inductive _ _ _ _ _ _ Hl2).
  by move=> [E1 _] [+ _]; rw E1 => -[]. }
subst mib2.
have Hn : #|pars2| = #|pars1| by rw Hp1 Hp2.
rw Hn in Hq2.
(* the right-hand parameters, from Γ2 to Γ *)
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1).
have Hq2' : ws_cumul_pb_terms Σ Γ pars2 (firstn #|pars1| l2').
{ eapply All2_impl; first exact: Hq2.
  by move=> x y; exact: ws_cumul_pb_pres_let_bodies Hlb HΓ. }
exact: chain_params Hq1 (Forall2_firstn _ _ _ _ Hl) Hq2'.
Qed.

End EmCtor.

(** [em_ctor_of_inv] fills the field [em_ctor] of [eta_meta]. *)
Goal forall {cf : checker_flags} (Σ : global_env_ext), wf Σ -> eta_inv Σ -> True.
Proof.
move=> cf Σ wfΣ Hinv.
by have _ := fun r f a c => Build_eta_meta Σ r f (em_ctor_of_inv Σ wfΣ Hinv) a c.
Qed.
