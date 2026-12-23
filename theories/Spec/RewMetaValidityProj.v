(** * Validity at a projection ([RewMeta.validity_proj_hyp])

    The [tProj] case of MetaRocq's [PCUICValidity.validity], for
    [RewTyping.typing_x]: the type
    [subst0 (c :: List.rev args) (proj_type pdecl)@[u]] of a projection of
    [c : mkApps (tInd (proj_ind p) u) args] has a well-formed sort. The
    statement is exactly the hypothesis [RewMeta.validity_proj_hyp] of
    [RewMetaValidity.validity_x] ([RewMetaProved.rmb_validity_proj]):
    [validity_proj_x].

    ** The argument

    As MetaRocq ([PCUICInductives.declared_projection_type],
    [isType_mkApps_Ind_inv]), the type of the projection is a type in the
    context [vass _ I :: smash_context [] (ind_params mdecl)] of the
    declaration, and the record and its parameters are a substitution
    for this context:
    - the declaration facts come from MetaRocq on the well-formed
      environment: [declared_projection_type], instantiated at [u]
      ([isType_subst_instance_decl]), then transported to the extended
      typing ([RewTyping.typing_typing_x]) and weakened under [Γ] (the
      context is closed);
    - the parameters [args] are an instance of the parameters of the
      inductive ([RewMetaCtxInst.invert_type_mkApps_ind_x] and
      [typing_spine_ctx_inst_x], from the premise that
      [mkApps (tInd _ u) args] is a type), hence of their smashed
      context, hence a substitution [List.rev args]
      ([ctx_inst_smash_g], [ctx_inst_subslet_x]); [c] completes it
      ([cons_let_ass_x]);
    - [RewMetaSubstTyp.substitution_x] concludes.

    ** Premises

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
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp PCUICGlobalEnv PCUICWeakeningEnvTyp
     PCUICInductives PCUICWfUniverses.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewMeta RewMetaSubstTyp
     RewMetaSpine RewMetaRenameTyp RewMetaWeak RewMetaCtxInst RewMetaValidityCase RewMetaWfUniv.
Import ListNotations.

Set Default Goal Selector "!".

Section Proj.
Context `{R : rew_rules} {cf : checker_flags}.

Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
Context (HR : rew_rules_ok R) (RG : rew_guard R).
Context (wf_sort_typed : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ t s,
  Σ ;;; Γ |-x t : tSort s -> wf_sort Σ s).

(** [RewMeta.validity_proj_hyp]. *)
Lemma validity_proj_x : validity_proj_hyp.
Proof.
  move=> Σ wfΣ Γ p c u mdecl idecl cdecl pdecl args HE declp hc isI hlen.
  have decli : declared_inductive Σ p.(proj_ind) mdecl idecl := declp.p1.p1.
  have [onmind onind] := on_declared_inductive (wfΣ := wfΣ) decli.
  (* the parameters, as a substitution *)
  have [s hs] := isType_x_typing Σ _ _ isI.
  have [sp cu] := invert_type_mkApps_ind_x rmb_cumul_ws HR RG Σ (wfΣ := wfΣ) HE _ _ _ _ _ _ _
    decli hs.
  move: sp; rw (ind_arity_eq onind) subst_instance_it_mkProd_or_LetIn => sp.
  have ci : PCUICTyping.ctx_inst (typing_x Σ) Γ args (List.rev (ind_params mdecl)@[u]).
  { have hl : #|args| = context_assumptions (ind_params mdecl)@[u].
    { by rw hlen context_assumptions_subst_instance (onNpars onmind). }
    have sp' := sp; rw -(app_nil_r args) in sp'.
    exact: (typing_spine_ctx_inst_x rmb_cumul_ws HR RG wf_sort_typed Σ (wfΣ := wfΣ) HE
      Γ _ _ args [] _ hl sp'). }
  move/(fst (ctx_inst_smash_g _)): ci => ci.
  have sl := ctx_inst_subslet_x Σ (@smash_context_assumption_context [] _ (PCUICLiftSubst.assumption_context_nil)) ci.
  have e : smash_context [] (ind_params mdecl)@[u] = (smash_context [] (ind_params mdecl))@[u].
  { by rw subst_instance_smash. }
  rw e in sl.
  (* the record completes the substitution *)
  have hsub : context_subst (smash_context [] (ind_params mdecl)) args (List.rev args).
  { have := make_context_subst_spec (List.rev (smash_context [] (ind_params mdecl))) args (List.rev args).
    rw List.rev_involutive; apply.
    rw make_context_subst_assumptions ?app_nil_r //.
    - apply: tele_assumptions_rev; apply: smash_context_assumption_context; constructor.
    - by rw List.length_rev smash_context_length /= hlen (onNpars onmind). }
  set na := {| binder_name := nNamed (ind_name idecl); binder_relevance := ind_relevance idecl |}.
  set I := mkApps (tInd p.(proj_ind) (abstract_instance (ind_universes mdecl)))
    (to_extended_list (smash_context [] (ind_params mdecl))).
  have hI : subst0 (List.rev args) I@[u] = mkApps (tInd p.(proj_ind) u) args.
  { have eind : forall ui, (tInd p.(proj_ind) ui)@[u] = tInd p.(proj_ind) ui@[u] by [].
    rw /I subst_instance_mkApps eind (subst_instance_id_mdecl _ _ _ cu).
    rw /to_extended_list map_subst_instance_to_extended_list_k subst_mkApps /=.
    by rw (context_subst_subst_to_extended_list_k hsub). }
  have sl' : subslet_x Σ Γ (c :: List.rev args) (vass na I :: smash_context [] (ind_params mdecl))@[u].
  { by apply: cons_let_ass_x => //; rw hI. }
  (* the type of the projection, from the declaration *)
  have isT := declared_projection_type (Σ := Σ) wfΣ declp.
  have hlk : lookup_env Σ.1 (inductive_mind p.(proj_ind)) = Some (InductiveDecl mdecl).
  { exact: (declared_minductive_to_gen (wfΣ := wfΣ) decli.p1). }
  have [_ [s' [hs' _]]] := isType_subst_instance_decl Σ _ _ _ _ u wfΣ hlk isT cu.
  have ws' := typing_wf_sort wfΣ hs'.
  have cctx := closed_wf_local wfΣ (typing_wf_local hs').
  have ct := subject_closed (wfΣ := wfΣ) hs'.
  have hx := typing_typing_x (R := R) Σ (wfΣ := wfΣ) _ _ _ hs'.
  have wfΓ : wf_local_x Σ ([] ,,, Γ) by rw app_context_nil_l; exact (typing_gen_wf_local _ hc).
  set C := (vass na I :: smash_context [] (ind_params mdecl))@[u] in sl' hx cctx ct.
  rw -(app_context_nil_l C) in hx.
  have hw := weakening_typing_x HR Σ (wfΣ := wfΣ) [] _ Γ _ _ HE wfΓ hx.
  move: hw; rw app_context_nil_l.
  rw (closed_ctx_lift _ _ _ cctx) (lift_closed _ _ _ ct) /= => hw.
  have := substitution_x HR RG Σ (wfΣ := wfΣ) HE (Δ := []) sl' hw.
  rw /= => h.
  by exists s'.
Qed.

End Proj.

(** ** Both hypotheses of [RewMetaValidity.validity_x], with well-formed
    sorts discharged ([RewMetaWfUniv.typing_x_wf_sort]): only
    [rmb_cumul_ws], the rule conditions and the guard axioms remain. *)
Section Discharged.
Context `{R : rew_rules} {cf : checker_flags}.

Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
Context (HR : rew_rules_ok R) (RG : rew_guard R).

(** [RewMeta.validity_case_hyp] (the field [rmb_validity_case]). *)
Lemma rmb_validity_case_x : validity_case_hyp.
Proof. exact: validity_case_x rmb_cumul_ws HR RG (@typing_x_wf_sort R cf). Qed.

(** [RewMeta.validity_proj_hyp] (the field [rmb_validity_proj]). *)
Lemma rmb_validity_proj_x : validity_proj_hyp.
Proof. exact: validity_proj_x rmb_cumul_ws HR RG (@typing_x_wf_sort R cf). Qed.

End Discharged.
