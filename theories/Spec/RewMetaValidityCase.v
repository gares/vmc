(** * Validity at a match ([RewMeta.validity_case_hyp])

    The [tCase] case of MetaRocq's [PCUICValidity.validity] (the "Case
    predicate application" bullet), for [RewTyping.typing_x]: the type
    [mkApps ptm (indices ++ [c])] of a match, where
    [ptm = it_mkLambda_or_LetIn predctx p.(preturn)], has the sort [ps] of
    the return type. The statement is exactly the hypothesis
    [RewMeta.validity_case_hyp] of [RewMetaValidity.validity_x]
    ([RewMetaProved.rmb_validity_case]): [validity_case_x].

    ** The argument

    MetaRocq types [ptm] at [it_mkProd_or_LetIn predctx (tSort ps)] and
    follows the spine of the indices and the scrutinee through
    [spine_subst]s of the parameters and indices
    ([PCUICSpine.ctx_inst_spine_subst], [spine_subst_smash],
    [spine_subst_smash_app_inv]), [PCUICInductives.isType_case_predicate]
    and [arity_spine_case_predicate]. Here:
    - the predicate context is well formed (premise [wf_pctx] of
      [case_side_conditions]), so [ptm] is typed at
      [it_mkProd_or_LetIn predctx (tSort ps)], which is a type, by
      [RewMetaCtxInst.type_it_mkLambda_or_LetIn_x] and
      [isType_it_mkProd_or_LetIn_sort_x] ([ps] is well formed: the
      hypothesis [wf_sort_typed], MetaRocq's [typing_wf_sort]); MetaRocq's
      [isType_case_predicate], which rebuilds this from the declaration,
      is not needed;
    - the indices and the scrutinee are an instance of the predicate
      context ([case_predicate_ctx_inst]): from the instance [ind_inst] of
      the parameters and indices of the declaration, by expanding the
      let-ins of the parameters ([RewMetaCtxInst.ctx_inst_smash_g],
      MetaRocq's [smash_context_app_expand]), and the instance of the
      self binder is the type of the scrutinee (the computation of
      MetaRocq's [arity_spine_case_predicate]);
    - an instance gives an arity spine ([arity_spine_ctx_inst_x]), hence
      a typing spine ([wf_arity_spine_typing_spine_x]), and the
      application is typed by [type_mkApps_x].

    ** What is used

    As RewMetaCtxInst.v: [rmb_cumul_ws] (a section hypothesis,
    instantiated in RewMetaProved.v), the rule
    conditions [HR], the guard axioms [RG], and [wf_sort_typed] (the sort
    of a typed type is well formed). Validity is not used: this lemma is
    a hypothesis of [RewMetaValidity.validity_x]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICInduction
     PCUICOnFreeVars PCUICReduction PCUICClosed PCUICClosedTyp PCUICContextSubst
     PCUICContexts PCUICSpine PCUICSigmaCalculus PCUICSubstitution PCUICUnivSubst
     PCUICUnivSubstitutionConv PCUICGlobalEnv PCUICInductives PCUICInductiveInversion.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewMeta RewMetaSubstTyp
     RewMetaSpine RewMetaRenameTyp RewMetaCtxInst.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Syntax *)

(** [make_context_subst] on a telescope without let-ins. *)
Lemma make_context_subst_assumptions Δ args acc :
  tele_assumptions Δ -> #|args| = #|Δ| ->
  make_context_subst Δ args acc = Some (List.rev args ++ acc).
Proof.
  elim: Δ args acc => [|[na [b|] ty] Δ IH] [|a args] acc //= hΔ [hl].
  by rw IH // -app_assoc.
Qed.

(** As [PCUICSpine.spine_subst_subst_to_extended_list_k], for a
    [context_subst] (same proof). *)
Lemma context_subst_subst_to_extended_list_k {Δ args s} :
  context_subst Δ args s -> map (subst0 s) (to_extended_list_k Δ 0) = args.
Proof.
  move=> sub.
  rw /to_extended_list_k.
  rw -(map_lift0 args).
  generalize 0 at 1 2 3.
  induction sub; simpl; auto.
  - intros n.
    rw reln_acc.
    rw !map_app.
    simpl. rw Nat.leb_refl Nat.sub_diag /=.
    simpl.
    f_equal. rw -IHsub.
    rw reln_lift.
    rw (reln_lift 1).
    rw -{4}(Nat.add_0_r n).
    rw (reln_lift n 0).
    rw !map_map_compose.
    apply map_ext.
    intros x. rw (subst_app_decomp [a] s).
    f_equal. simpl.
    rw -(commut_lift_subst_rec _ _ _ 0) //.
    rw simpl_subst_k //.
  - intros n.
    rw -IHsub.
    rw reln_lift.
    rw (reln_lift 1).
    rw -{4}(Nat.add_0_r n).
    rw (reln_lift n 0).
    rw !map_map_compose.
    apply map_ext.
    intros x. rw (subst_app_decomp [subst0 s b] s).
    f_equal. simpl.
    rw -(commut_lift_subst_rec _ _ _ 0) //.
    rw simpl_subst_k //.
Qed.

Section Case.
Context `{R : rew_rules} {cf : checker_flags}.

Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
Context (HR : rew_rules_ok R) (RG : rew_guard R).
Context (wf_sort_typed : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ t s,
  Σ ;;; Γ |-x t : tSort s -> wf_sort Σ s).

Section Fixed.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

(** The indices and the scrutinee are an instance of the predicate
    context (without its names), from the instance of the parameters and
    indices of the declaration (MetaRocq's [arity_spine_case_predicate]
    and the [spine_subst]s of PCUICValidity's [tCase] case). *)
Lemma case_predicate_ctx_inst Γ ind p mdecl idecl indices c :
  declared_inductive Σ ind mdecl idecl ->
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ (p.(pparams) ++ indices)
    (List.rev (subst_instance p.(puinst) (ind_params mdecl ,,, ind_indices idecl))) ->
  Σ ;;; Γ |-x c : mkApps (tInd ind p.(puinst)) (p.(pparams) ++ indices) ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ (indices ++ [c])
    (List.rev (pre_case_predicate_context_gen ind mdecl idecl p.(pparams) p.(puinst))).
Proof.
  move=> decli wfp cu ii hc.
  set u := puinst p in cu ii hc *; set pars := pparams p in ii hc *.
  have hnp : #|pars| = context_assumptions (ind_params mdecl).
  { rw /pars (wf_predicate_length_pars wfp).
    exact: (declared_minductive_ind_npars (wfΣ := wfΣ) decli.p1). }
  (* the let-ins of the parameters and indices expanded *)
  move: ii; rw subst_instance_app_ctx => /(fst (ctx_inst_smash_g _)).
  rw smash_context_app_expand /app_context List.rev_app_distr => ii.
  have ass : assumption_context (smash_context [] (ind_params mdecl)@[u]).
  { apply: smash_context_assumption_context; constructor. }
  have hl : #|pars| = #|smash_context [] (ind_params mdecl)@[u]|.
  { by rw smash_context_length /= context_assumptions_subst_instance -hnp. }
  have [cpar cidx] := ctx_inst_app_inv_assumptions _ ass hl ii.
  move: cidx; rw subst_telescope_subst_context.
  rw (expand_lets_smash_context _ []) expand_lets_k_ctx_nil.
  rw -(smash_context_subst []) subst_context_nil.
  move/(snd (ctx_inst_smash_g _)) => cidx.
  (* the predicate context *)
  rw /pre_case_predicate_context_gen /inst_case_context /ind_predicate_context.
  rw subst_instance_cons subst_instance_expand_lets_ctx subst_context_snoc /=.
  apply: (ctx_inst_app_g _ cidx).
  rw /subst_telescope /=.
  constructor; last by constructor.
  apply: (meta_conv_x hc).
  (* the type of the self binder, instantiated *)
  set IC := subst_context _ 0 _ in cidx *.
  have hsub : context_subst IC indices (ctx_inst_sub_g cidx).
  { have := make_context_subst_spec _ _ _ (ctx_inst_sub_spec_g _ cidx).
    by rw List.rev_involutive. }
  have hlen : #|ctx_inst_sub_g cidx| = #|(ind_indices idecl)|.
  { by rw (ctx_inst_subst_length_g _ cidx) /IC; len. }
  have hpars : make_context_subst (List.rev (smash_context [] (ind_params mdecl))) pars [] = Some (List.rev pars).
  { rw make_context_subst_assumptions ?app_nil_r //.
    - apply: tele_assumptions_rev; apply: smash_context_assumption_context; constructor.
    - by rw List.length_rev smash_context_length /= -hnp. }
  have hext : forall Γ' k, to_extended_list_k Γ'@[u] k = to_extended_list_k Γ' k.
  { by move=> Γ' k; rw -subst_instance_to_extended_list_k map_subst_instance_to_extended_list_k. }
  have eind : forall ui, (tInd ind ui)@[u] = tInd ind ui@[u] by [].
  rw /= subst_instance_mkApps eind (subst_instance_id_mdecl _ _ _ cu).
  rw /to_extended_list map_subst_instance_to_extended_list_k.
  rw !subst_mkApps /= to_extended_list_k_app !map_app.
  have -> : #|expand_lets_ctx (ind_params mdecl)@[u] (ind_indices idecl)@[u]| + 0 =
    #|expand_lets_ctx (ind_params mdecl) (ind_indices idecl)| + 0.
  { by rw !expand_lets_ctx_length subst_instance_length. }
  rw (subst_to_extended_list_k _ _ _ _ hpars).
  rw -(to_extended_list_k_map_subst _ _ _ 0) //.
  f_equal; f_equal.
  - rw map_map_compose -{1}(map_id pars); apply: map_ext => x /=.
    by symmetry; apply: simpl_subst_k; rw hlen; len.
  - symmetry; etransitivity; last exact: context_subst_subst_to_extended_list_k hsub.
    f_equal; rw /IC to_extended_list_k_subst.
    by rw -subst_instance_expand_lets_ctx hext.
Qed.

End Fixed.

(** [RewMeta.validity_case_hyp]: the type of a match is a type of sort [ps]. *)
Lemma validity_case_x : validity_case_hyp.
Proof.
  move=> Σ wfΣ Γ ci p c indices ps mdecl idecl HE predctx ptm decli pret hc _
    [_ wfp cu wf_pctx conv_pctx _ _ ii _].
  have hptm := type_it_mkLambda_or_LetIn_x Σ Γ predctx _ _ pret.
  have wps := @wf_sort_typed Σ wfΣ _ _ _ pret.
  have isty := isType_it_mkProd_or_LetIn_sort_x wf_sort_typed Σ (wfΣ := wfΣ) _ _ _ wf_pctx wps.
  have ci0 := case_predicate_ctx_inst Σ (wfΣ := wfΣ) Γ ci.(ci_ind) p mdecl idecl indices c
    decli wfp cu ii hc.
  have hlen : #|forget_types (pcontext p)| =
      #|pre_case_predicate_context_gen ci.(ci_ind) mdecl idecl p.(pparams) p.(puinst)|.
  { rw /forget_types length_map /pre_case_predicate_context_gen; len.
    by rw (All2_length conv_pctx); len. }
  have ci1 := ctx_inst_eq_names _ ci0 (eq_names_rev_map2 _ _ hlen).
  have asp := arity_spine_ctx_inst_x Σ ci1 (tSort ps) [] (tSort ps) (arity_spine_x_nil Σ Γ _).
  move: asp; rw List.rev_involutive app_nil_r => asp.
  have sp := wf_arity_spine_typing_spine_x rmb_cumul_ws HR RG wf_sort_typed Σ (wfΣ := wfΣ) HE
    _ _ _ _ isty asp.
  exact: type_mkApps_x hptm sp.
Qed.

End Case.
