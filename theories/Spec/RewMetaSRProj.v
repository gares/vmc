(** * Subject reduction at a projection

    Two fields of [RewMetaSR.sr_residue]:
    - [sr_proj_red_x] ([srr_proj_red]): a step in the argument of a
      projection;
    - [sr_proj_x] ([srr_proj]): the projection of an applied
      constructor.

    ** The argument

    As MetaRocq ([PCUICSR.sr_red1], [tProj] cases):
    - a step in the argument: the type of the projection is
      [(subst (List.rev args) 1 P) {0 := c}], and
      [RewMetaSR.convx_subst10] substitutes the convertible argument;
    - the projection of [mkApps (tConstruct I 0 u0) args0]: the arguments
      [args0] form a substitution [s] for the context of the constructor
      ([Construct_app_inv_x], first section, reusable for the iota rule
      of [match]); the projected argument is the substitution by [s] of
      the generic one, whose type comes from MetaRocq on the well-formed
      environment ([proj_arg_typing_gen]), transported to the extended
      typing, weakened and substituted; its type is then related to the
      type of the projection, at the instance [u] and the parameters
      [args] of the type of the record, by
      [projection_cumulative_indices] ([proj_type_univ_cumul_x], through
      its copy without proof irrelevance, RewMetaProjCumul.v) and the
      conversion of the parameters ([convx_subst_list]).

    ** Premises

    The section hypotheses of RewMetaSR.v; only [MB], [wf Σ] and
    [rew_env Σ] are used. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosed PCUICClosedTyp PCUICOnOne
  PCUICInductives PCUICContextSubst PCUICContexts PCUICSubstitution PCUICUnivSubst
  PCUICWellScopedCumulativity PCUICConversion PCUICArities PCUICSpine PCUICInductiveInversion
  PCUICSR PCUICValidity PCUICConvCumInversion.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaRed RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaWeak RewMetaSpine
  RewMetaCtxInst RewMetaInd RewMetaWfUniv RewMetaValidityCase RewMetaValidity RewMetaProved RewMetaCtxConv RewMetaSR.
From VMC.Spec Require RewMetaProjCumul.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Section SRProj.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.
Let RG := rm_guard MB.
Let spine_letin := @typing_spine_letin_inv_x R cf (rmb_cumul_ws MB) (rmb_ws_cumul MB)
  (fun Σ wfΣ => @rmb_validity R cf MB Σ wfΣ) HR RG Σ wfΣ HE.
Let spine_prod := @typing_spine_prod_inv_x R cf (rmb_cumul_ws MB) (rmb_ws_cumul MB) HR RG Σ wfΣ HE.

(** ** The arguments of an applied constructor *)

(** The context of the arguments of a constructor (parameters, then
    arguments), with the inductive types substituted, and the arguments
    of the inductive type in the conclusion. *)
Definition cstr_ctx (mdecl : mutual_inductive_body) (cdecl : constructor_body) ind u : context :=
  subst_context (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
    (subst_instance u (ind_params mdecl ,,, cstr_args cdecl)).

Definition cstr_concl_args (mdecl : mutual_inductive_body) (cdecl : constructor_body) ind u :=
  map (subst (inds (inductive_mind ind) u (ind_bodies mdecl)) #|ind_params mdecl ,,, cstr_args cdecl|
    ∘ subst_instance u)
    (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl).

Lemma type_of_constructor_eq ind k mdecl idecl cdecl u :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  type_of_constructor mdecl cdecl (ind, k) u =
  it_mkProd_or_LetIn (cstr_ctx mdecl cdecl ind u) (mkApps (tInd ind u) (cstr_concl_args mdecl cdecl ind u)).
Proof.
  move=> decl.
  have [[onmind onind] [cs [_ onc]]] := on_declared_constructor decl.
  have Hind : inductive_ind ind < #|ind_bodies mdecl|.
  { by case: decl => -[_ H] _; apply: nth_error_Some_length H. }
  rw /type_of_constructor (cstr_eq onc) /cstr_concl /cstr_concl_head.
  rw !subst_instance_it_mkProd_or_LetIn !subst_it_mkProd_or_LetIn subst_instance_length
    Nat.add_0_r subst_instance_mkApps subst_mkApps subst_instance_length.
  rw (subst_inds_concl_head ind) // -it_mkProd_or_LetIn_app.
  rw /cstr_ctx /cstr_concl_args PCUICUnivSubstitutionConv.subst_instance_app_ctx subst_context_app
    Nat.add_0_r subst_instance_length map_map_compose app_context_length Nat.add_comm.
  reflexivity.
Qed.

Lemma cstr_concl_args_length mdecl cdecl ind u :
  #|cstr_concl_args mdecl cdecl ind u| = context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|.
Proof. by rw /cstr_concl_args length_map length_app to_extended_list_k_length. Qed.

Lemma cstr_ctx_assumptions mdecl cdecl ind u :
  context_assumptions (cstr_ctx mdecl cdecl ind u) =
  context_assumptions (ind_params mdecl) + context_assumptions (cstr_args cdecl).
Proof.
  by rw /cstr_ctx context_assumptions_subst context_assumptions_subst_instance
    context_assumptions_app Nat.add_comm.
Qed.

(** The type of a constructor is closed: so is its context. *)
Lemma cstr_ctx_wf ind k mdecl idecl cdecl u :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ (cstr_ctx mdecl cdecl ind u) ×
  isType Σ (cstr_ctx mdecl cdecl ind u) (mkApps (tInd ind u) (cstr_concl_args mdecl cdecl ind u)).
Proof.
  move=> decl cu.
  have := declared_constructor_valid_ty Σ [] mdecl idecl ind k cdecl u wfΣ localenv_nil decl cu.
  rw (type_of_constructor_eq _ _ _ _ _ _ decl) => isT.
  have := isType_it_mkProd_or_LetIn_inv isT.
  rw app_context_nil_l => /(_ wfΣ) isT'.
  split => //; exact: isType_wf_local isT'.
Qed.

(** As [PCUICSpine.ctx_inst_spine_subst]: an instance of a context is a
    well-typed substitution, when the context is well formed (for its
    let-ins). *)
Lemma ctx_inst_subslet_wf_x Γ Δ args s :
  wf_local_x Σ (Γ ,,, Δ) ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ args (List.rev Δ) ->
  context_subst Δ args s ->
  subslet_x Σ Γ s Δ.
Proof.
  elim: Δ args s => [|d Δ IH] args s wf ci cs; first by depelim cs; constructor.
  have wfΔ : wf_local_x Σ (Γ ,,, Δ) by depelim wf.
  have ci' : PCUICTyping.ctx_inst (typing_x Σ) Γ args (List.rev Δ ++ [d]) := ci.
  have [dom codom] := ctx_inst_app_inv_g _ ci'.
  have esd := ctx_inst_sub_spec_g _ dom.
  move/make_context_subst_spec: esd; rw List.rev_involutive => esd.
  have hl := context_subst_assumptions_length cs.
  case: d wf ci ci' cs dom codom esd hl => na [b|] t wf ci ci' cs dom codom esd hl.
  - depelim cs.
    have e : firstn (context_assumptions (List.rev Δ)) args = args.
    { by rw firstn_all2 // context_assumptions_rev (context_subst_assumptions_length cs). }
    have dom' := dom; rw e in dom'.
    have sl := IH _ _ wfΔ dom' cs.
    apply: cons_let_def_x => //.
    depelim wf; case: l => [/= hb _].
    exact: (substitution_x HR RG Σ (wfΣ := wfΣ) HE (Δ := []) sl hb).
  - depelim cs.
    have hl' : context_assumptions (List.rev Δ) = #|args0|.
    { by rw context_assumptions_rev (context_subst_assumptions_length cs). }
    have e1 : firstn (context_assumptions (List.rev Δ)) (args0 ++ [a]) = args0.
    { by rw hl' firstn_app_left. }
    have e2 : skipn (context_assumptions (List.rev Δ)) (args0 ++ [a]) = [a].
    { by rw hl' skipn_all_app. }
    move: (ctx_inst_sub_g dom) esd codom => sd esd codom.
    rw e1 in esd; rw e2 (context_subst_fun esd cs) in codom.
    have dom' := dom; rw e1 in dom'.
    apply: cons_let_ass_x; first exact: IH _ _ wfΔ dom' cs.
    by depelim codom.
Qed.

(** As [RewMetaSpine.typing_spine_inv_len], with the substitution of the
    arguments and the conversion at the end of the spine. *)
Lemma typing_spine_context_subst_x Γ Δ T args T' :
  #|args| = context_assumptions Δ ->
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) args T' ->
  ∑ s, context_subst Δ args s × ws_cumul_pb_x Cumul Σ Γ (subst0 s T) T'.
Proof.
  elim/ctx_length_rev_ind: Δ T args => [|d Δ IH] T args.
  - case: args => //= _ sp; exists []; split; first by constructor.
    by rw subst_empty; inversion sp.
  - rw context_assumptions_app it_mkProd_or_LetIn_app /=.
    case: d => [na [b|] ty] /=; rw /mkProd_or_LetIn /=.
    + rw Nat.add_0_r => len /spine_letin; rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      have [s [cs ws]] := IH (subst_context [b] 0 Δ) ltac:(rw subst_context_length; lia)
        (subst [b] #|Δ| T) args ltac:(rw context_assumptions_subst; lia) sp.
      have hl : #|Δ| = #|s|.
      { by have := context_subst_length cs; rw subst_context_length. }
      exists (s ++ [b]); split; last by rw subst_app_simpl /= -hl.
      apply: (context_subst_subst [vdef na b ty] [] [b] Δ) cs.
      rw -{2}(subst_empty 0 b); apply: context_subst_def; constructor.
    + rw Nat.add_1_r; case: args => [|a args] //= [len] /spine_prod [_].
      rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      have [s [cs ws]] := IH (subst_context [a] 0 Δ) ltac:(rw subst_context_length; lia)
        (subst [a] #|Δ| T) args ltac:(rw context_assumptions_subst; lia) sp.
      have hl : #|Δ| = #|s|.
      { by have := context_subst_length cs; rw subst_context_length. }
      exists (s ++ [a]); split; last by rw subst_app_simpl /= -hl.
      apply: (context_subst_subst [vass na ty] [a] [a] Δ _ _ _ cs).
      apply: (context_subst_ass _ [] []); constructor.
Qed.

(** As [RewMetaInd.ws_Ind_Ind_x], with the universe instances. *)
Lemma ws_Ind_Ind_inst_x Γ pb ind u args ind' u' args' :
  ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) (mkApps (tInd ind' u') args') ->
  [× ind = ind',
    cmp_global_instance Σ (compare_universe Σ) pb (IndRef ind) #|args| u u' &
    All2 (ws_cumul_pb_x Conv Σ Γ) args args'].
Proof.
  move=> h.
  have [e hargs] := @ws_Ind_Ind_x R cf HR Σ wfΣ HE _ _ _ _ _ _ _ _ h; subst ind'.
  split => //.
  have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ HE h.
  have [a1 [? ha1]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v HE hv; subst v.
  have [a2 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u' args' v' HE hv';
    subst v'.
  have [u2 [a3 [E hu _]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ hc.
  have := f_equal decompose_app E; rw !decompose_app_mkApps // => -[] e _; subst u2.
  by rw (All2_length ha1).
Qed.

(** The arguments of an applied constructor (MetaRocq's
    [PCUICInductiveInversion.Construct_Ind_ind_eq]): their substitution
    for the constructor's context is well typed, and the type of the
    application is above the declared conclusion. *)
Lemma Construct_app_inv_x Γ ind k u0 args0 ind' u args :
  Σ ;;; Γ |-x mkApps (tConstruct ind k u0) args0 : mkApps (tInd ind' u) args ->
  ∑ mdecl idecl cdecl s,
    [× declared_constructor Σ (ind, k) mdecl idecl cdecl,
      consistent_instance_ext Σ (ind_universes mdecl) u0,
      context_subst (cstr_ctx mdecl cdecl ind u0) args0 s,
      subslet_x Σ Γ s (cstr_ctx mdecl cdecl ind u0) &
      ws_cumul_pb_x Cumul Σ Γ (mkApps (tInd ind u0) (map (subst0 s) (cstr_concl_args mdecl cdecl ind u0)))
        (mkApps (tInd ind' u) args)].
Proof.
  move=> h.
  have [A [hC sp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE h.
  have [mdecl [idecl [cdecl [wfΓ decl cu c]]]] :=
    rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE hC.
  have hty : Σ ;;; Γ |-x tConstruct ind k u0 : type_of_constructor mdecl cdecl (ind, k) u0.
  { exact: typeg_Construct wfΓ decl cu. }
  have sp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE sp
    (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hty) c.
  rw (type_of_constructor_eq _ _ _ _ _ _ decl) in sp'.
  have [isub [_ hlen _ _]] := @mkApps_ind_typing_spine_x R cf (rmb_cumul_ws MB)
    (fun Σ wfΣ => @rmb_validity R cf MB Σ wfΣ) HR RG Σ wfΣ HE _ _ _ _ _ _ _ _ _ sp'.
  have [s [cs ws]] := typing_spine_context_subst_x _ _ _ _ _ hlen sp'.
  have ci : PCUICTyping.ctx_inst (typing_x Σ) Γ args0 (List.rev (cstr_ctx mdecl cdecl ind u0)).
  { rw -(app_nil_r args0) in sp'.
    exact: (@typing_spine_ctx_inst_x R cf (rmb_cumul_ws MB) HR RG (@typing_x_wf_sort R cf)
      Σ wfΣ HE _ _ _ _ [] _ hlen sp'). }
  have [wfc _] := cstr_ctx_wf _ _ _ _ _ _ decl cu.
  have wfc' : wf_local_x Σ (Γ ,,, cstr_ctx mdecl cdecl ind u0).
  { have := @weakening_wf_local_x R cf HR Σ wfΣ [] (cstr_ctx mdecl cdecl ind u0) Γ.
    rw !app_context_nil_l closed_ctx_lift; first exact: closed_wf_local wfc.
    apply; [exact: wf_local_wf_local_x wfc|exact: wfΓ]. }
  exists mdecl, idecl, cdecl, s; split => //.
  - exact: ctx_inst_subslet_wf_x wfc' ci cs.
  - by move: ws; rw subst_mkApps.
Qed.

(** ** Substitution of convertible terms *)

Lemma subst_cons_lift b l t : subst0 (b :: l) t = subst0 l (subst0 [lift0 #|l| b] t).
Proof.
  rw (distr_subst l [lift0 #|l| b] t 0) /= (simpl_subst_k l b 0 #|l|) //.
  exact: (subst_app_simpl [b] l 0 t).
Qed.

(** As [RewMetaSR.convx_subst10], for a list: one beta-expansion per
    term. *)
Lemma convx_subst_list pb Γ s s' t :
  is_closed_context Γ ->
  All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) s s' ->
  forallb (is_open_term Γ) s -> forallb (is_open_term Γ) s' ->
  closedn (#|Γ| + #|s|) t ->
  Σ ;;; Γ ⊢ subst0 s t ≤x[pb] subst0 s' t.
Proof.
  move=> hΓ h; elim: h t => [|a b l l' hab hall IH] t /=.
  - by move=> _ _ _; rw !subst_empty; exact: cumulx_Refl.
  - move=> /andP[ha hl] /andP[hb hl'] ht.
    have cl x : is_open_term Γ x -> closedn #|Γ| x by rw is_open_term_closed.
    have cll : forallb (closedn #|Γ|) l by apply: forallb_impl hl => x _; exact: cl.
    have ht1 : closedn (#|Γ| + 1) (subst l 1 t).
    { apply: closedn_subst cll _; move: ht; rw /=; by rw Nat.add_1_r -Nat.add_succ_comm. }
    have hmid : is_open_term Γ (subst0 (b :: l) t).
    { rw -is_open_term_closed -(Nat.add_0_r #|Γ|); apply: closedn_subst => /=.
      - by rw cl.
      - by move: ht; rw /= Nat.add_0_r. }
    apply: (cumulx_Trans _ _ _ _ (subst0 (b :: l) t) _ hΓ hmid).
    + rw !(subst_app_simpl [_] l 0 t) /=.
      refine (@convx_subst10 R cf Σ pb Γ {| binder_name := nAnon; binder_relevance := Relevant |}
        b (subst l 1 t) a b hΓ _ ha hb hab).
      rw /= hb /= -(is_open_term_snoc_shiftnP Γ (vass {| binder_name := nAnon;
        binder_relevance := Relevant |} b)) -is_open_term_closed /=.
      by rw Nat.add_1_r in ht1.
    + rw (subst_cons_lift b l t) (subst_cons_lift b l' t) -(All2_length hall).
      apply: IH => //.
      have hbl : closedn (#|Γ| + #|l|) (lift0 #|l| b).
      { exact: (closedn_lift #|l| #|Γ| 0 b (cl _ hb)). }
      rw -(Nat.add_0_r (#|Γ| + #|l|)); apply: closedn_subst => /=.
      * by rw hbl.
      * by move: ht; rw /= Nat.add_0_r Nat.add_1_r -Nat.add_succ_comm.
Qed.

(** ** Projections *)

(** A record has no index. *)
Lemma proj_concl_args_length p mdecl idecl cdecl pdecl u :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|cstr_concl_args mdecl cdecl (proj_ind p) u| = ind_npars mdecl.
Proof.
  move=> declp.
  have [[onmind onind] [cs [_ onc]]] := on_declared_constructor declp.p1.
  have [_ [[[_ onps] _] _]] := on_declared_projection declp.
  have e0 : ind_indices idecl = [].
  { by apply/length_zero_iff_nil; exact: on_projs_noidx onps. }
  have ci := on_cindices onc; rw e0 /= in ci.
  have ei : cstr_indices cdecl = [] by depelim ci.
  by rw cstr_concl_args_length ei /= Nat.add_0_r (onNpars onmind).
Qed.

(** The type of a projected constructor argument, in MetaRocq's typing,
    for the generic application of the constructor to the variables of
    its context. *)
Lemma proj_arg_typing_gen p mdecl idecl cdecl pdecl u0 a :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u0 ->
  nth_error (to_extended_list (cstr_ctx mdecl cdecl (proj_ind p) u0))
    (proj_npars p + proj_arg p) = Some a ->
  Σ ;;; cstr_ctx mdecl cdecl (proj_ind p) u0 |- a :
    subst0 (mkApps (tConstruct (proj_ind p) 0 u0) (to_extended_list (cstr_ctx mdecl cdecl (proj_ind p) u0))
      :: List.rev (cstr_concl_args mdecl cdecl (proj_ind p) u0)) (proj_type pdecl)@[u0].
Proof.
  move=> declp cu hnth.
  have decl := declp.p1.
  set Δ := cstr_ctx mdecl cdecl (proj_ind p) u0.
  set C := mkApps (tInd (proj_ind p) u0) (cstr_concl_args mdecl cdecl (proj_ind p) u0).
  have [wfc isT] := cstr_ctx_wf _ _ _ _ _ _ decl cu.
  have hC : Σ ;;; Δ |- tConstruct (proj_ind p) 0 u0 : lift0 #|Δ| (it_mkProd_or_LetIn Δ C).
  { rw -(type_of_constructor_eq _ _ _ _ _ _ decl) lift_closed.
    - have := declared_constructor_valid_ty Σ [] mdecl idecl (proj_ind p) 0 cdecl u0 wfΣ
        localenv_nil decl cu.
      by move/isType_closed.
    - exact: type_Construct _ _ _ _ _ _ _ _ wfc decl cu. }
  have sp : typing_spine Σ Δ (lift0 #|Δ| (it_mkProd_or_LetIn Δ C)) (to_extended_list Δ) C.
  { have := @typing_spine_to_extended_list_app cf Σ wfΣ [] Δ C [] C.
    rw app_context_nil_l app_nil_r; apply.
    exact: typing_spine_refl isT. }
  have hP := type_Proj _ _ _ _ _ _ _ _ _ _ declp (PCUICSpine.type_mkApps hC sp)
    (proj_concl_args_length _ _ _ _ _ u0 declp).
  apply: (subject_reduction1 hP).
  exact: red_proj.
Qed.

(** The type of a projection at two related universe instances
    (MetaRocq's [projection_cumulative_indices], here its copy without
    proof irrelevance [RewMetaProjCumul.projection_cumulative_indices_dec], in the projection
    context), instantiated by an untyped substitution. *)
Lemma proj_type_univ_cumul_x Γ p mdecl idecl cdecl pdecl u0 u s :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u0 ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  cmp_ind_universes Σ (proj_ind p) (ind_npars mdecl) u0 u ->
  is_closed_context Γ -> forallb (is_open_term Γ) s -> #|s| = S (ind_npars mdecl) ->
  Σ ;;; Γ ⊢ subst0 s (proj_type pdecl)@[u0] ≤x[Cumul] subst0 s (proj_type pdecl)@[u].
Proof.
  move=> declp cu0 cu Ru hΓ hs hl.
  have onu : PCUICWeakeningEnv.on_udecl_prop Σ (ind_universes mdecl).
  { have decli' := declared_inductive_to_gen (wfΣ := wfΣ) declp.p1.p1.
    exact: (PCUICWeakeningEnv.weaken_lookup_on_global_env' _ _ _ wfΣ (proj1 decli')). }
  have /(_ wfΣ) h := RewMetaProjCumul.projection_cumulative_indices_dec declp onu cu0 cu Ru.
  set pctx := projection_context _ _ _ _ in h.
  have /(_ wfΣ) hc := ws_cumul_pb_is_closed_context h.
  have /(_ wfΣ) hP0 := ws_cumul_pb_is_open_term_left h.
  have /(_ wfΣ) hP1 := ws_cumul_pb_is_open_term_right h.
  have /(_ R) hx := cumulSpec0_cumulSpecx _ _ _ _ _ (cumulAlgo_cumulSpec Σ (pb := Cumul) _ _ _ h).
  have hw : Σ ;;; Γ ,,, pctx ⊢ (proj_type pdecl)@[u0] ≤x[Cumul] (proj_type pdecl)@[u].
  { have := @weakening_cumulSpecx R cf HR Σ wfΣ Cumul [] pctx Γ _ _.
    rw !app_context_nil_l => /(_ _ _ hc hΓ hP0 hP1 hx).
    have cl : closed_ctx pctx.
    { exact: closed_wf_local (wf_projection_context _ wfΣ declp cu0). }
    rw closed_ctx_lift // !lift_closed //; by rw is_open_term_closed. }
  have hcl : is_closed_context (Γ ,,, pctx ,,, []) by apply: (is_closed_context_weaken Γ pctx hΓ hc).
  have hop t : is_open_term pctx t -> is_open_term (Γ ,,, pctx ,,, []) t.
  { rw -!is_open_term_closed /= app_context_length => ht.
    apply: (closed_upwards _ ht); lia. }
  have hus : untyped_subslet Γ s pctx.
  { apply: untyped_subslet_ass.
    - rw /pctx /projection_context.
      constructor; apply: smash_context_assumption_context; constructor.
    - have [onmind _] := on_declared_inductive declp.p1.p1.
      by rw hl /pctx /projection_context /= context_assumptions_smash_context /=
        context_assumptions_subst_instance (onNpars onmind). }
  exact: (substitution_cumulSpecx HR Σ Cumul Γ pctx [] s _ _ hus hs hcl (hop _ hP0)
    (hop _ hP1) hw).
Qed.

(** ** The projection of an applied constructor *)

(** As MetaRocq ([PCUICSR], [tProj] iota case): the projected argument
    [arg] is the substitution, by the constructor arguments [s], of the
    generic argument [a] ([proj_arg_typing_gen]); its type is the type of
    the projection at the instance [u0] of the constructor and the
    parameters [map (subst0 s) L] of its conclusion. These are related to
    the instance [u] and parameters [args] of the type of the record by
    [proj_type_univ_cumul_x] and [convx_subst_list]. *)
Lemma sr_proj_x : sr_proj_hyp Σ.
Proof.
  move=> Γ p args0 u0 arg hnth T h.
  have [u [mdecl [idecl [cdecl [pdecl [args [declp [hc [hlen hcum]]]]]]]]] :=
    inversion_Proj cumulx Σ (Rcx Σ) (@Rcx_refl _ _ Σ) (@Rcx_step _ _ Σ wfΣ HE) h.
  have [mdecl' [idecl' [cdecl' [s [declc cu0 cs subs ws]]]]] :=
    Construct_app_inv_x _ _ _ _ _ _ _ _ hc.
  have [? [? ?]] := declared_constructor_inj
    (declared_constructor_to_gen (wfΣ := wfΣ) declp.p1)
    (declared_constructor_to_gen (wfΣ := wfΣ) declc).
  subst mdecl' idecl' cdecl'.
  set c := mkApps (tConstruct (proj_ind p) 0 u0) args0 in h hc hcum *.
  set Δ := cstr_ctx mdecl cdecl (proj_ind p) u0 in cs subs *.
  set L := cstr_concl_args mdecl cdecl (proj_ind p) u0 in ws *.
  have hL : #|L| = ind_npars mdecl by exact: proj_concl_args_length _ _ _ _ _ u0 declp.
  have [_ Ru alls] := ws_Ind_Ind_inst_x _ _ _ _ _ _ _ _ ws.
  rw length_map hL in Ru.
  (* the type of the projected argument *)
  have ea := context_subst_subst_to_extended_list_k cs.
  move: hnth; rw -ea nth_error_map.
  case ha: (nth_error (to_extended_list_k Δ 0) _) => [a|] //= [ea'].
  have hta := proj_arg_typing_gen _ _ _ _ _ _ _ declp cu0 ha.
  have /(_ R wfΣ) hta' := typing_typing_x _ _ _ _ hta.
  have [wfc _] := cstr_ctx_wf _ _ _ _ _ _ declc cu0.
  have clΔ : closed_ctx Δ by exact: closed_wf_local wfc.
  have [_ hao hTo] := @tyx_closed R cf Σ wfΣ HE _ _ _ hta'.
  have hw := @weakening_typing_x R cf HR Σ wfΣ [] Δ Γ _ _ HE.
  rw !app_context_nil_l in hw.
  move/(_ _ _ (typing_gen_wf_local _ hc) hta'): hw.
  rw closed_ctx_lift // !lift_closed; try by rw is_open_term_closed.
  move=> hw.
  have := @substitution_x R cf HR RG Σ wfΣ HE Γ Δ s [] _ _ subs hw.
  have clP : closedn (S (ind_npars mdecl)) (proj_type pdecl)@[u0].
  { rw closedn_subst_instance; exact: declared_projection_closed declp. }
  have e : subst s 0 (subst0 (mkApps (tConstruct (proj_ind p) 0 u0) (to_extended_list Δ)
      :: List.rev L) (proj_type pdecl)@[u0]) =
    subst0 (c :: List.rev (map (subst0 s) L)) (proj_type pdecl)@[u0].
  { rw (distr_subst s _ _ 0) [#|_ :: _|]/=.
    rw List.length_rev hL Nat.add_0_r (subst_closedn s _ _ clP).
    by rw [map _ (_ :: _)]/= subst_mkApps map_rev /to_extended_list ea. }
  rw /= e ea' => harg.
  (* the instance [u] is consistent *)
  have isI := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hc.
  have [ss hs] := isType_x_typing Σ _ _ isI.
  have [_ cu] := invert_type_mkApps_ind_x (rmb_cumul_ws MB) HR RG Σ (wfΣ := wfΣ) HE
    _ _ _ _ _ _ _ declp.p1.p1 hs.
  (* the conversion of the types *)
  have hp := @typeg_Proj _ cumulx Σ Γ p c u mdecl idecl cdecl pdecl args declp hc hlen.
  have [hΓ hco hT] := @tyx_closed R cf Σ wfΣ HE _ _ _ hp.
  have [_ _ hIo] := @tyx_closed R cf Σ wfΣ HE _ _ _ hc.
  have hwso : is_open_term Γ (mkApps (tInd (proj_ind p) u0) (map (subst0 s) L)) by case: ws.
  move: hwso hIo; rw !on_free_vars_mkApps /= => hL'o hargso.
  apply: (@retype R cf MB Σ wfΣ HE _ _ _ _ _ h harg).
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hT _ hcum).
  have hc' : is_open_term Γ c by move: hco => /=.
  have hs1 : forallb (is_open_term Γ) (c :: List.rev (map (subst0 s) L)).
  { by rw /= hc' forallb_rev. }
  have hs2 : forallb (is_open_term Γ) (c :: List.rev args) by rw /= hc' forallb_rev.
  have hl1 : #|c :: List.rev (map (subst0 s) L)| = S (ind_npars mdecl).
  { by rw /= List.length_rev length_map hL. }
  have clPu : closedn (#|Γ| + #|c :: List.rev (map (subst0 s) L)|) (proj_type pdecl)@[u].
  { rw hl1 closedn_subst_instance.
    apply: (closed_upwards _ (declared_projection_closed declp)); lia. }
  have hmid : is_open_term Γ (subst0 (c :: List.rev (map (subst0 s) L)) (proj_type pdecl)@[u]).
  { rw -is_open_term_closed -(Nat.add_0_r #|Γ|); apply: closedn_subst.
    - by apply: forallb_impl hs1 => x _; rw is_open_term_closed.
    - by rw Nat.add_0_r. }
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hmid).
  - exact: proj_type_univ_cumul_x declp cu0 cu Ru hΓ hs1 hl1.
  - apply: convx_subst_list hΓ _ hs1 hs2 clPu.
    constructor; first exact: cumulx_Refl.
    apply: All2_rev; apply: (All2_impl alls).
    move=> x y; exact: ws_x_cumulSpecx.
Qed.

(** ** A step in the argument of a projection *)

(** As MetaRocq: the type [subst0 (c :: List.rev args) P] is
    [(subst (List.rev args) 1 P) {0 := c}], and [convx_subst10]
    substitutes the convertible [c']. *)
Lemma sr_proj_red_x : sr_proj_red_hyp Σ.
Proof.
  move=> Γ p c c' [r ih] T h.
  have [u [mdecl [idecl [cdecl [pdecl [args [declp [hc [hlen hcum]]]]]]]]] :=
    inversion_Proj cumulx Σ (Rcx Σ) (@Rcx_refl _ _ Σ) (@Rcx_step _ _ Σ wfΣ HE) h.
  have hp' := @typeg_Proj _ cumulx Σ Γ p c' u mdecl idecl cdecl pdecl args declp (ih _ hc) hlen.
  have hp := @typeg_Proj _ cumulx Σ Γ p c u mdecl idecl cdecl pdecl args declp hc hlen.
  apply: (@retype R cf MB Σ wfΣ HE _ _ _ _ _ h hp').
  have [hΓ hco hT] := @tyx_closed R cf Σ wfΣ HE _ _ _ hp.
  have [_ hc'o _] := @tyx_closed R cf Σ wfΣ HE _ _ _ hp'.
  have [_ _ hIo] := @tyx_closed R cf Σ wfΣ HE _ _ _ hc.
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hT _ hcum).
  set P := (proj_type pdecl)@[u].
  have e x : subst0 (x :: List.rev args) P = (subst (List.rev args) 1 P) {0 := x}.
  { exact: (subst_app_simpl [x] (List.rev args) 0 P). }
  rw !e; rw e in hT.
  set na := {| binder_name := nAnon; binder_relevance := Relevant |}.
  refine (@convx_subst10 R cf Σ Cumul Γ na (mkApps (tInd (proj_ind p) u) args) _ c' c hΓ _ _ _
    (@red1x_conv_sym R cf Σ Conv Γ c c' r)).
  - rw /= hIo /= -(is_open_term_snoc_shiftnP Γ (vass na (mkApps (tInd (proj_ind p) u) args))).
    rw -is_open_term_closed /=.
    move: hT; rw -is_open_term_closed => hT.
    have := closedn_subst_eq' [c] #|Γ| 0 (subst (List.rev args) 1 P).
    by rw Nat.add_0_r /= Nat.add_1_r; apply.
  - by move: hc'o => /=.
  - by move: hco => /=.
Qed.

End SRProj.
