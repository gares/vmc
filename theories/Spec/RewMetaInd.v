(** * The inductive type of a constructor's type

    Proofs of [rmb_Construct_Ind_ind_eq] and [rmb_Construct_Ind_params]
    (RewMetaProved.v), as MetaRocq's
    [PCUICInductiveInversion.Construct_Ind_ind_eq] (the parts "same
    inductive" and "parameters match"):
    - [Construct_Ind_ind_eq_x] ([rmb_Construct_Ind_ind_eq]);
    - [Construct_Ind_params_x] ([rmb_Construct_Ind_params]).

    As in MetaRocq: the application is inverted
    ([RewMetaSpine.inversion_mkApps_x]), then the constructor
    ([RewMetaInv.inversion_Construct_xm]); the spine is strengthened to
    the declared type of the constructor, [type_of_constructor], whose
    shape [it_mkProd_or_LetIn (params ,,, cstr_args) (mkApps (tInd i u)
    (to_extended_list_k params #|cstr_args| ++ cstr_indices))] (after
    substitution of [inds]) comes from MetaRocq's [on_declared_constructor]
    ([cstr_eq], [cstr_concl]) and [subst_inds_concl_head]. The spine is
    then followed by [mkApps_ind_typing_spine_x], the counterpart of
    MetaRocq's [mkApps_ind_typing_spine] (without its universe and
    [subslet] parts): it consumes exactly the constructor's arguments (a
    product is not convertible to an applied inductive type and
    conversely, [RewMetaInj.prod_ind_x], [ind_prod_x]), their
    substitution is the [context_subst] of the arguments, and the
    arguments of the conclusions are convertible ([ws_Ind_Ind_x]). The
    parameters are then the first [ind_npars] arguments, by MetaRocq's
    syntactic lemmas on [to_extended_list_k] ([subst_to_extended_list_k],
    [map_subst_app_to_extended_list_k], [onNpars]).

    Premises: the rule conditions [HR] and guard axioms [RG] (for the
    proved facts of RewMetaSpine.v, RewMetaInj.v, RewMetaInv.v), and two
    facts proved elsewhere, as section hypotheses with the statements of
    RewMetaProved.v: [rmb_cumul_ws] and [rmb_validity]. [rmb_ws_cumul]
    is proved ([RewMetaCumul.ws_x_cumulSpecx]). RewMetaProved.v
    instantiates them: [rmb_validity] is [RewMetaValidity.validity_x],
    from [validity_case_hyp] and [validity_proj_hyp], whose proofs do not
    use the two lemmas proved here (no circularity). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICInduction
     PCUICOnFreeVars PCUICReduction PCUICClosed PCUICClosedTyp
     PCUICInductives PCUICContextSubst PCUICContexts PCUICSubstitution PCUICGlobalEnv
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICSpine PCUICUnivSubst.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingClosed RewTypingInv
     RewMeta RewMetaRed RewMetaInj RewMetaInv RewMetaCumul RewMetaSpine.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Section ConstructInd.
Context `{R : rew_rules} {cf : checker_flags}.

(** Facts proved elsewhere (RewMetaProved.v), with their statements. *)
Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
Context (rmb_validity : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T,
  rew_env Σ -> Σ ;;; Γ |-x t : T -> isType_x Σ Γ T).
(** The rule conditions and the guard axioms, for the proved facts. *)
Context (HR : rew_rules_ok R) (RG : rew_guard R).

Let rmb_ws_cumul (Σ : global_env_ext) (wfΣ : wf Σ) Γ pb t u :
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ t u -> Σ ;;; Γ ⊢ t ≤x[pb] u :=
  fun _ => @ws_x_cumulSpecx _ _ Σ Γ pb t u.

Section Fixed.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let spine_letin :=
  @typing_spine_letin_inv_x _ _ rmb_cumul_ws rmb_ws_cumul rmb_validity HR RG Σ wfΣ HE.
Let spine_prod := @typing_spine_prod_inv_x _ _ rmb_cumul_ws rmb_ws_cumul HR RG Σ wfΣ HE.
Let spine_strengthen := @typing_spine_strengthen_x _ _ HR Σ wfΣ HE.
Let inv_mkApps := @inversion_mkApps_x _ _ rmb_cumul_ws rmb_validity HR RG Σ wfΣ HE.

(** ** Conversion between applied inductive types *)

Lemma All2_red_red_compare_ws Γ l l' l1 l2 :
  is_closed_context Γ -> forallb (is_open_term Γ) l -> forallb (is_open_term Γ) l' ->
  All2 (redx Σ Γ) l l1 -> All2 (redx Σ Γ) l' l2 ->
  All2 (compare_term Σ (global_ext_constraints Σ) Conv) l1 l2 ->
  All2 (ws_cumul_pb_x Conv Σ Γ) l l'.
Proof.
  move=> hΓ + + h; elim: h l' l2 => {l l1} [|x y l l1 r _ ih] l' l2 ho ho' h' hc.
  - by inversion hc; subst; inversion h'; constructor.
  - inversion hc as [|? z ? l3 hc1 hc']; subst.
    inversion h' as [|x' ? l'' ? r' h'']; subst.
    move: ho ho' => /= /andP[hx ho] /andP[hx' ho'].
    constructor; last exact: ih h'' hc'.
    exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv x x' y z hΓ hx hx' r r' hc1).
Qed.

Lemma ws_Ind_Ind_x Γ pb ind u args ind' u' args' :
  ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) (mkApps (tInd ind' u') args') ->
  (ind = ind') × All2 (ws_cumul_pb_x Conv Σ Γ) args args'.
Proof.
  move=> h; have [hΓ h1 h2] := ws_open _ _ _ _ _ h.
  have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ HE h.
  have [a1 [? ha1]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v HE hv; subst v.
  have [a2 [? ha2]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind' u' args' v' HE hv';
    subst v'.
  have [u2 [a3 [E _ hc']]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ hc.
  have := f_equal decompose_app E; rw !decompose_app_mkApps // => -[] ? ? ?; subst.
  split => //.
  exact: All2_red_red_compare_ws hΓ (open_mkApps_inv _ _ _ h1) (open_mkApps_inv _ _ _ h2)
    ha1 ha2 hc'.
Qed.

(** ** Spines over an applied inductive type *)

Lemma spine_nil_inv Γ ty T : typing_spine_x Σ Γ ty [] T -> ws_cumul_pb_x Cumul Σ Γ ty T.
Proof. by move=> sp; inversion sp. Qed.

Lemma spine_cons_inv Γ ty a l T : typing_spine_x Σ Γ ty (a :: l) T ->
  ∑ na A B, ws_cumul_pb_x Cumul Σ Γ ty (tProd na A B).
Proof. by move=> sp; inversion sp; do 3 eexists; eassumption. Qed.

(** As [PCUICInductiveInversion.mkApps_ind_typing_spine]. *)
Lemma mkApps_ind_typing_spine_x Γ Γ' ind i inst ind' i' args args' :
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Γ' (mkApps (tInd ind i) args)) inst
    (mkApps (tInd ind' i') args') ->
  ∑ instsubst, [× make_context_subst (List.rev Γ') inst [] = Some instsubst,
    #|inst| = context_assumptions Γ', ind = ind' &
    All2 (ws_cumul_pb_x Conv Σ Γ) (map (subst0 instsubst) args) args'].
Proof.
  elim/ctx_length_rev_ind: Γ' args inst => [|d Γ' IH] args inst /=.
  - case: inst => [|a inst] sp.
    + have [-> hargs] := ws_Ind_Ind_x _ _ _ _ _ _ _ _ (spine_nil_inv _ _ _ sp).
      exists []; split => //.
      by rw (map_ext _ id) ?map_id // => x; rw subst_empty.
    + have [na [A [B c]]] := spine_cons_inv _ _ _ _ _ sp.
      by case: (ind_prod_x HR Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HE c).
  - rw it_mkProd_or_LetIn_app; case: d => [na [b|] ty] /=; rw /mkProd_or_LetIn /=.
    + move/spine_letin; rw /subst1 subst_it_mkProd_or_LetIn subst_mkApps Nat.add_0_r /= => sp.
      have [|isub [Hisub Hinst Hind Hargs]] := IH (subst_context [b] 0 Γ') _ _ _ sp.
      { by rw subst_context_length; lia. }
      have hl : #|Γ'| = #|isub|.
      { apply make_context_subst_spec in Hisub; apply context_subst_length in Hisub.
        by rw List.rev_involutive subst_context_length in Hisub. }
      exists (isub ++ [b]); split => //.
      * apply make_context_subst_spec_inv.
        apply make_context_subst_spec in Hisub.
        rw List.rev_app_distr /= List.rev_involutive.
        rw List.rev_involutive in Hisub.
        apply: (context_subst_subst [vdef na b ty] [] [b] Γ') Hisub.
        rw -{2}(subst_empty 0 b); apply: context_subst_def; constructor.
      * by rw context_assumptions_app /= Hinst context_assumptions_subst; lia.
      * move: Hargs; rw map_map_compose.
        congr (All2 _ _ _); apply map_ext => x /=.
        by rw hl -(subst_app_simpl isub [b] 0).
    + case: inst => [|hd tl] sp.
      * have c := spine_nil_inv _ _ _ sp.
        by case: (prod_ind_x HR Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HE c).
      * move/spine_prod: sp => [_].
        rw /subst1 subst_it_mkProd_or_LetIn subst_mkApps Nat.add_0_r /= => sp.
        have [|isub [Hisub Hinst Hind Hargs]] := IH (subst_context [hd] 0 Γ') _ _ _ sp.
        { by rw subst_context_length; lia. }
        have hl : #|Γ'| = #|isub|.
        { apply make_context_subst_spec in Hisub; apply context_subst_length in Hisub.
          by rw List.rev_involutive subst_context_length in Hisub. }
        exists (isub ++ [hd]); split => //.
        -- apply make_context_subst_spec_inv.
           apply make_context_subst_spec in Hisub.
           rw List.rev_app_distr /= List.rev_involutive.
           rw List.rev_involutive in Hisub.
           apply: (context_subst_subst [vass na ty] [hd] [hd] Γ' _ _ _ Hisub).
           apply: (context_subst_ass _ [] []); constructor.
        -- by rw context_assumptions_app /= Hinst context_assumptions_subst; lia.
        -- move: Hargs; rw map_map_compose.
           congr (All2 _ _ _); apply map_ext => x /=.
           by rw hl -(subst_app_simpl isub [hd] 0).
Qed.

(** ** The constructor's type *)

(** The inductive type of the constructor and its parameters, for the
    declaration found by inverting the typing. *)
Lemma Construct_Ind_aux Γ i k u args ind u' args' :
  Σ ;;; Γ |-x mkApps (tConstruct i k u) args : mkApps (tInd ind u') args' ->
  ∑ mdecl idecl cdecl, declared_constructor Σ.1 (i, k) mdecl idecl cdecl ×
    (i = ind) ×
    All2 (ws_cumul_pb_x Conv Σ Γ) (firstn mdecl.(ind_npars) args)
      (firstn mdecl.(ind_npars) args').
Proof.
  move=> h.
  have [A [hC sp]] := inv_mkApps _ _ _ _ h.
  have [mdecl [idecl [cdecl [wfΓ decl cu c]]]] :=
    inversion_Construct_xm HR rmb_cumul_ws Σ (wfΣ := wfΣ) Γ _ _ _ _ HE hC.
  have hty : Σ ;;; Γ |-x tConstruct i k u : type_of_constructor mdecl cdecl (i, k) u.
  { exact: typeg_Construct wfΓ decl cu. }
  have sp' := spine_strengthen _ _ _ _ _ sp (@rmb_validity Σ wfΣ _ _ _ HE hty) c.
  exists mdecl, idecl, cdecl; split => //.
  have [[onmind onind] [cs [_ onc]]] := on_declared_constructor decl.
  have Hind : inductive_ind i < #|ind_bodies mdecl|.
  { by case: decl => -[_ H] _; apply: nth_error_Some_length H. }
  move: sp'; rw /type_of_constructor (cstr_eq onc) /cstr_concl /cstr_concl_head.
  rw !subst_instance_it_mkProd_or_LetIn !subst_it_mkProd_or_LetIn subst_instance_length
    Nat.add_0_r subst_instance_mkApps subst_mkApps subst_instance_length.
  rw (subst_inds_concl_head i) // -it_mkProd_or_LetIn_app => sp'.
  have [isub [Hisub Hlen <- Hargs]] := mkApps_ind_typing_spine_x _ _ _ _ _ _ _ _ _ sp'.
  split => //.
  have Hnpars : ind_npars mdecl = context_assumptions (ind_params mdecl).
  { by rw (onNpars onmind). }
  have clpars : closed_ctx (ind_params mdecl).
  { exact: (@closed_wf_local _ (Σ.1, ind_universes mdecl) _ wfΣ (onParams onmind)). }
  apply make_context_subst_spec in Hisub; move: Hisub.
  rw List.rev_involutive => /context_subst_app.
  rw !subst_context_length !subst_instance_length context_assumptions_subst
    context_assumptions_subst_instance -Hnpars => -[argsub parsub].
  rw closed_ctx_subst in parsub; first by rw closedn_subst_instance_context.
  move: (All2_firstn _ _ _ _ _ mdecl.(ind_npars) Hargs); clear Hargs.
  have hlen : #|cstr_args cdecl| = #|firstn #|cstr_args cdecl| isub|.
  { by have := context_subst_length argsub; rw !subst_context_length subst_instance_length. }
  set s := inds _ _ _.
  rw !map_app firstn_app_left; first by rw !length_map to_extended_list_k_length.
  rw subst_instance_to_extended_list_k -to_extended_list_k_map_subst;
    first by rw subst_instance_length; lia.
  rw -(firstn_skipn #|cstr_args cdecl| isub) (map_subst_app_to_extended_list_k _ _ _ _ hlen).
  rw (subst_to_extended_list_k _ _ (firstn (ind_npars mdecl) args)) ?map_lift0 //.
  by apply make_context_subst_spec_inv; rw List.rev_involutive.
Qed.

End Fixed.

(** ** The statements of RewMetaProved.v *)

(** [rmb_Construct_Ind_ind_eq] *)
Lemma Construct_Ind_ind_eq_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ i k u args ind u' args' :
  rew_env Σ -> Σ ;;; Γ |-x mkApps (tConstruct i k u) args : mkApps (tInd ind u') args' ->
  i = ind.
Proof. by move=> HE /(Construct_Ind_aux Σ HE) [m [id [c [_ [-> _]]]]]. Qed.

(** [rmb_Construct_Ind_params] *)
Lemma Construct_Ind_params_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ i k u args ind u' args'
    mdecl idecl cdecl :
  rew_env Σ -> Σ ;;; Γ |-x mkApps (tConstruct i k u) args : mkApps (tInd ind u') args' ->
  declared_constructor Σ.1 (i, k) mdecl idecl cdecl ->
  All2 (ws_cumul_pb_x Conv Σ Γ) (firstn mdecl.(ind_npars) args)
    (firstn mdecl.(ind_npars) args').
Proof.
  move=> HE /(Construct_Ind_aux Σ HE) [m [id [c [d' [_ H]]]]] d.
  have [-> _] := declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) d')
    (declared_constructor_to_gen (wfΣ := wfΣ) d).
  exact: H.
Qed.

End ConstructInd.
