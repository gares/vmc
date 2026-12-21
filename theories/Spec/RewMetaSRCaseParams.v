(** * Subject reduction for the extended system: a step in a parameter of a match

    The field [srr_case_params] of [RewMetaSR.sr_residue] ([sr_case_params_x]),
    under the hypotheses of RewMetaSR.v's section (MetaRocq's
    [PCUICSR.sr_red1], case [case_red_param]).

    MetaRocq rebuilds the new predicate and branch contexts from the
    declaration ([wf_case_branches_types']). Here this is done once, in
    MetaRocq's typing, for a generic match whose parameters and indices are
    the variables of [gen_ctx] (the parameters and indices of the inductive
    without let-ins, [gen_types]); the contexts and types of the old and new
    match are the instances of the generic ones by the old and new
    parameters ([gen_pctx_subst], [gen_cbt_subst], from MetaRocq's
    [inst_case_predicate_context] and [inst_case_branch_type]). The generic
    facts move to the extended typing as closed facts ([typing_closed_x])
    and are substituted ([gen_typing_sub]); the old and new instances are
    related by [redx_subst_pw] (substitutions of pointwise reducing terms
    reduce) and [cumul_ctx_subst_red] (the contexts are in cumulativity),
    which [context_cumulativity_x] uses. The new branch types have the sort
    of the return type as in RewMetaSRCase.v
    ([type_mkApps_it_mkLambda_sort]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosedTyp PCUICOnOne
  PCUICCasesContexts PCUICCasesHelper PCUICContexts PCUICSpine PCUICInductives
  PCUICInductiveInversion PCUICInstDef PCUICInstConv PCUICValidity PCUICContextSubst.
From Equations.Type Require Import Relation Relation_Properties.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewEvar RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaValidity RewMetaProved
  RewMetaCtxConv RewMetaSR RewMetaSpine RewMetaCtxInst RewMetaWfUniv RewMetaRename
  RewMetaCumulWs RewMetaSRCase RewMetaWeak RewMetaInv RewMetaValidityCase.

Set Default Goal Selector "!".

(** ** Substitution of pointwise reducing terms *)

Section RedSubst.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Lemma redx_weaken0 Γ Δ t u : is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝x* u ->
  Σ ;;; Γ ,,, Δ |- lift0 #|Δ| t ⇝x* lift0 #|Δ| u.
Proof.
  move=> hΓ ht h.
  have := weakening_redx HR Σ (shiftnP #|Γ| xpred0) Γ [] Δ t u HE.
  move=> /(_ cf wfΣ) /= ; apply => //.
  exact: on_ctx_free_vars_closed.
Qed.

(** Substituting pointwise reducing terms gives reducing results (as
    MetaRocq's [PCUICSubstitution.red_red]), on terms without existential
    variables (a rule step cannot be taken under a [tEvar]). *)
Lemma redx_subst_pw Γ s s' : is_closed_context Γ -> forallb (is_open_term Γ) s ->
  All2 (redx Σ Γ) s s' ->
  forall t Δ, noevar t -> Σ ;;; Γ ,,, Δ |- subst s #|Δ| t ⇝x* subst s' #|Δ| t.
Proof.
  move=> hΓ hs a t; elim/term_forall_list_ind: t => [n|i|ev l _|so|na A IHA B IHB
    |na A IHA B IHB|na b IHb B IHB t IHt|f u IHf IHu|kn ui|ind ui|ind k ui
    |ci p [hpars [_ hret]] c IHc brs hbrs|pr c IHc|mfix idx hm|mfix idx hm|pv hpv] Δ /= hn;
    try exact: rt_refl.
  - case: (_ <=? _); last exact: rt_refl.
    case E: (nth_error s (n - #|Δ|)) => [b|].
    + have [b' [E' r]] := All2_nth_error_Some _ _ a E.
      rw E'; apply: redx_weaken0 => //.
      exact: forallb_nth_error_some hs E.
    + rw (All2_nth_error_None _ a E) (All2_length a); exact: rt_refl.
  - by [].
  - move/andP: hn => [h1 h2]; apply: redx_prod; first exact: IHA.
    exact: (IHB (Δ ,, vass na (subst s #|Δ| A))).
  - move/andP: hn => [h1 h2]; apply: redx_lambda; first exact: IHA.
    exact: (IHB (Δ ,, vass na (subst s #|Δ| A))).
  - move/andP: hn => [/andP[h1 h2] h3].
    apply: rt_trans.
    + exact: redx_letin_body (IHt (Δ ,, vdef na (subst s #|Δ| b) (subst s #|Δ| B)) h3).
    + by apply: redx_letin_head; [exact: IHb|exact: IHB].
  - by move/andP: hn => [h1 h2]; apply: redx_app; [exact: IHf|exact: IHu].
  - move: hpars hret hn; case: p => pars ui pctx pret /= hpars hret
      /andP[/andP[/andP[/andP[h1 _] h3] h4] h5].
    set ps := map_predicate_k id (subst s) #|Δ| _.
    apply: rt_trans.
    + apply: (redx_case_bodies Σ _ ci _ _ _ (subst s' (#|pctx| + #|Δ|) pret)
        (map_branches_k (subst s') id #|Δ| brs)).
      * rw /= -app_context_assoc.
        have := hret (Δ ,,, PCUICCases.inst_case_predicate_context ps) h3.
        by rw length_app inst_case_predicate_context_length.
      * apply: All2_map.
        apply: (All_All2 (All_mix hbrs (forallb_All _ _ h5))) => br [[_ IH] /andP[_ hb]].
        split => //=; rw -app_context_assoc.
        have := IH (Δ ,,, inst_case_branch_context ps (map_branch_k (subst s) id #|Δ| br)) hb.
        by rw length_app inst_case_branch_context_length.
    + apply: (redx_case_heads Σ _ ci _ _ (subst s' #|Δ| c) _ (map (subst s' #|Δ|) pars));
        last exact: IHc.
      apply: All2_map.
      apply: (All_All2 (All_mix hpars (forallb_All _ _ h1))) => x [IH hx].
      exact: IH.
  - exact: redx_proj (IHc _ hn).
  - refine (redx_fix_congr_gen Σ true _ _ _ idx _).
    apply: All2_map.
    apply: (All_All2 (All_mix hm (forallb_All _ _ hn))) => d [[IH1 IH2] /andP[hd1 hd2]].
    split => //=; first exact: IH1.
    rw -app_context_assoc.
    have := IH2 (Δ ,,, fix_context (map (map_def (subst s #|Δ|) (subst s (#|mfix| + #|Δ|))) mfix)) hd2.
    by rw length_app fix_context_length length_map.
  - refine (redx_fix_congr_gen Σ false _ _ _ idx _).
    apply: All2_map.
    apply: (All_All2 (All_mix hm (forallb_All _ _ hn))) => d [[IH1 IH2] /andP[hd1 hd2]].
    split => //=; first exact: IH1.
    rw -app_context_assoc.
    have := IH2 (Δ ,,, fix_context (map (map_def (subst s #|Δ|) (subst s (#|mfix| + #|Δ|))) mfix)) hd2.
    by rw length_app fix_context_length length_map.
  - case: pv hpv hn => [t [i|f|str|arr]] /= hpv hn; try exact: rt_refl.
    case: arr hpv hn => u vals def ty /= [hty [hdef hvals]] /andP[/andP[h1 h2] h3].
    apply: redx_array; [exact: hty|exact: hdef|].
    apply: All2_map.
    apply: (All_All2 (All_mix hvals (forallb_All _ _ h3))) => x [IH hx].
    exact: IH.
Qed.

End RedSubst.

(** ** Conversion of contexts substituted by pointwise reducing terms *)

Section CtxSubst.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

Lemma redx_cumulx_sym pb Γ t u : is_closed_context Γ -> is_open_term Γ t ->
  Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ ⊢ u ≤x[pb] t.
Proof.
  move=> hΓ ht r; apply: cumulx_Sym; apply: ws_x_cumulSpecx.
  exact: (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) Γ Conv t u HE hΓ ht r).
Qed.

Lemma cumul_ctx_subst_red pb Γ s s' X : is_closed_context Γ -> forallb (is_open_term Γ) s ->
  All2 (redx Σ Γ) s s' -> noevar_ctx X ->
  is_closed_context (Γ ,,, subst_context s 0 X) ->
  is_closed_context (Γ ,,, subst_context s' 0 X) ->
  cumul_ctx_x pb Σ (Γ ,,, subst_context s' 0 X) (Γ ,,, subst_context s 0 X).
Proof.
  move=> hΓ hs a; elim: X => [|d X IH] /=; first by move=> *; exact: cumul_ctx_x_refl.
  rw /noevar_ctx /= => /andP[hX hd].
  rw !subst_context_snoc /= !Nat.add_0_r.
  rw /app_context /= !on_free_vars_ctx_snoc => /andP[c1 o1] /andP[c2 _].
  constructor; first exact: IH.
  have key pb' t : noevar t -> is_open_term (subst_context s 0 X ++ Γ) (subst s #|X| t) ->
    Σ ;;; (subst_context s' 0 X ++ Γ) ⊢ subst s' #|X| t ≤x[pb'] subst s #|X| t.
  { move=> ht ho; apply: redx_cumulx_sym => //.
    - by apply: is_open_term_length ho; rw !length_app !subst_context_length.
    - have := redx_subst_pw HR Σ (wfΣ := wfΣ) HE Γ s s' hΓ hs a t (subst_context s' 0 X) ht.
      by rw subst_context_length. }
  move: hd o1; case: d => na [b|] T; rw /test_decl /on_free_vars_decl /test_decl /=.
  - move=> /andP[hb hT] /andP[ob oT]; constructor; [reflexivity|exact: key|exact: key].
  - move=> hT oT; constructor; [reflexivity|exact: key].
Qed.

End CtxSubst.

(** ** The generic match, in MetaRocq's typing *)

Section Generic.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {ci : case_info} {mdecl idecl}
  (decli : declared_inductive Σ ci mdecl idecl) {u : Instance.t}
  (cu : consistent_instance_ext Σ (ind_universes mdecl) u).

(** The parameters and indices of the inductive, without let-ins. *)
Definition gen_ctx := smash_context [] (subst_instance u (ind_params mdecl ,,, ind_indices idecl)).

Lemma gen_ctx_wf : wf_local Σ gen_ctx.
Proof.
  rw /gen_ctx; apply: wf_local_smash_context.
  exact: (PCUICInductives.on_minductive_wf_params_indices_inst decli u cu).
Qed.

Lemma gen_ind_type : isType Σ gen_ctx (mkApps (tInd ci u) (to_extended_list gen_ctx)).
Proof.
  have hT : Σ ;;; gen_ctx |- tInd ci u : (ind_type idecl)@[u]
    by econstructor; [exact: gen_ctx_wf|exact: decli|exact: cu].
  have [_ [s [hs _]]] := PCUICInductives.on_inductive_inst decli [] u localenv_nil cu.
  have sp := typing_spine_to_extended_list Σ (ind_params mdecl ,,, ind_indices idecl) u
    (ind_sort idecl) wfΣ.
  have eT : ind_type idecl =
      it_mkProd_or_LetIn (ind_params mdecl ,,, ind_indices idecl) (tSort (ind_sort idecl)).
  { rw it_mkProd_or_LetIn_app; exact: (on_declared_inductive decli).2.(ind_arity_eq). }
  rw eT in hT.
  have isT : isType Σ [] (it_mkProd_or_LetIn (ind_params mdecl ,,, ind_indices idecl)
      (tSort (ind_sort idecl)))@[u].
  { rw PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn /=; exact: has_sort_isType hs. }
  apply: has_sort_isType; eapply type_mkApps; first exact: hT.
  exact: sp isT.
Qed.

(** The generic predicate: the parameters are the variables of
    [gen_ctx], the return type is [ret]. *)
Definition gen_pred (p : predicate term) (ret : term) : predicate term :=
  {| pparams := firstn (ind_npars mdecl) (to_extended_list gen_ctx); puinst := u;
     pcontext := pcontext p; preturn := ret |}.

Lemma gen_pred_wf p ret : wf_predicate mdecl idecl p -> wf_predicate mdecl idecl (gen_pred p ret).
Proof.
  move=> [h1 h2]; split => //=.
  rw firstn_length_le // /to_extended_list to_extended_list_k_length /gen_ctx; len.
  by have -> := declared_minductive_ind_npars (wfΣ := wfΣ) decli; lia.
Qed.

Lemma gen_types p brs :
  wf_predicate mdecl idecl p -> wf_branches idecl brs ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci mdecl idecl) ->
  let gp := gen_pred p (tSort sProp) in
  let ptm := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl gp) (tSort sProp) in
  wf_local Σ (gen_ctx ,,, case_predicate_context ci mdecl idecl gp) ×
  All2i (fun i cdecl br =>
    let brctxty := case_branch_type ci mdecl idecl gp br ptm i cdecl in
    wf_local Σ (gen_ctx ,,, brctxty.1) ×
    Σ ;;; gen_ctx ,,, brctxty.1 |- brctxty.2 : tSort (Sort.super sProp))
    0 (ind_ctors idecl) brs.
Proof.
  move=> wfp wfbrs eqc gp ptm.
  have wfgp := gen_pred_wf p (tSort sProp) wfp.
  have Hc : isType Σ gen_ctx (mkApps (tInd ci (puinst gp))
      (pparams gp ++ skipn (ind_npars mdecl) (to_extended_list gen_ctx))).
  { by rw /= firstn_skipn; exact: gen_ind_type. }
  have wfc : wf_local Σ (gen_ctx ,,, case_predicate_context ci mdecl idecl gp).
  { have := wf_case_predicate_context decli Hc wfgp; apply. }
  have hret : Σ ;;; gen_ctx ,,, case_predicate_context ci mdecl idecl gp |-
      preturn gp : tSort (Sort.super sProp) by apply: type_Sort.
  split => //.
  apply: (All2i_impl (wf_case_branches_types' (wfΣ := wfΣ) (Sort.super sProp) _ brs decli Hc wfgp
    hret wfbrs eqc)).
  by move=> i cdecl br [] *; split.
Qed.

Lemma gen_ctx_assumptions : context_assumptions gen_ctx = #|gen_ctx|.
Proof. by rw /gen_ctx smash_context_length context_assumptions_smash_context. Qed.

(** Substituting the variables of [gen_ctx]. *)
Lemma gen_ext_subst l : #|l| = #|gen_ctx| ->
  map (subst0 (List.rev l)) (to_extended_list gen_ctx) = l.
Proof.
  move=> hl.
  have hm : make_context_subst (List.rev gen_ctx) l [] = Some (List.rev l).
  { rw make_context_subst_assumptions ?app_nil_r //.
    - apply: tele_assumptions_rev; apply: smash_context_assumption_context; constructor.
    - by rw List.length_rev. }
  rw /to_extended_list (PCUICSubstitution.subst_to_extended_list_k _ _ _ _ hm).
  exact: map_lift0.
Qed.

Lemma inst_up_subst s k t : inst (up k (s ⋅n ids)) t = subst s k t.
Proof. rw subst_inst; apply: inst_ext; exact: up_Upn. Qed.

Lemma inst_ctx_subst s Γ : inst_context (s ⋅n ids) Γ = subst_context s 0 Γ.
Proof. by rw subst_context_inst_context; apply: inst_context_ext => // n; rw Upn_0. Qed.

Lemma gen_inst_pred p R0 l : #|l| = #|gen_ctx| ->
  inst_predicate (List.rev l ⋅n ids) (gen_pred p R0) =
  {| pparams := firstn (ind_npars mdecl) l; puinst := u; pcontext := pcontext p;
     preturn := subst (List.rev l) #|pcontext p| R0 |}.
Proof.
  move=> hl; rw /map_predicate_shift /gen_pred /= inst_up_subst; f_equal.
  rw -firstn_map -{2}(gen_ext_subst l hl); f_equal.
  by apply: map_ext => t; rw subst0_inst.
Qed.

(** The instance of the generic predicate by [l]. *)
Definition gen_inst_p (p : predicate term) l R0 :=
  {| pparams := firstn (ind_npars mdecl) l; puinst := u; pcontext := pcontext p;
     preturn := subst (List.rev l) #|pcontext p| R0 |}.

Lemma gen_pctx_subst p R0 l : wf_predicate mdecl idecl p -> #|l| = #|gen_ctx| ->
  case_predicate_context ci mdecl idecl (gen_inst_p p l R0) =
  subst_context (List.rev l) 0 (case_predicate_context ci mdecl idecl (gen_pred p R0)).
Proof.
  move=> wfp hl.
  have := inst_case_predicate_context (f := List.rev l ⋅n ids) decli (gen_pred_wf p R0 wfp).
  by rw gen_inst_pred // inst_ctx_subst => ->.
Qed.

Lemma gen_cbt_subst p R0 br i cdecl l :
  declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p -> wf_branch cdecl br -> #|l| = #|gen_ctx| ->
  let q := gen_inst_p p l R0 in
  let gp := gen_pred p R0 in
  case_branch_type ci mdecl idecl q br
    (it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl q) (preturn q)) i cdecl =
  map_pair (subst_context (List.rev l) 0) (subst (List.rev l) #|bcontext br|)
    (case_branch_type ci mdecl idecl gp br
      (it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl gp) R0) i cdecl).
Proof.
  move=> declc wfp wfbr hl q gp.
  have := inst_case_branch_type (List.rev l ⋅n ids) ci i mdecl idecl gp br cdecl declc
    (gen_pred_wf p R0 wfp) wfbr.
  cbv zeta; rw gen_inst_pred // inst_closed_constructor_body;
    first exact: declared_constructor_closed declc.
  by rw /map_pair inst_ctx_subst inst_up_subst => <-.
Qed.

End Generic.

(** ** Closed facts of MetaRocq's typing, in the extended typing *)

Section Transport.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

Lemma wf_local_closed_x Γ Δ : wf_local Σ Δ -> wf_local_x Σ Γ -> wf_local_x Σ (Γ ,,, Δ).
Proof.
  move=> hΔ hΓ.
  have := weakening_wf_local_x HR (wfΣ := wfΣ) (Γ := []) (Γ' := Δ) (Γ'' := Γ).
  rw !app_context_nil_l => /(_ (wf_local_wf_local_x Σ _ hΔ) hΓ).
  by rw PCUICClosed.closed_ctx_lift //; exact: PCUICClosedTyp.closed_wf_local hΔ.
Qed.

Lemma typing_closed_x Γ Δ t T : Σ ;;; Δ |- t : T -> wf_local_x Σ Γ -> Σ ;;; Γ ,,, Δ |-x t : T.
Proof.
  move=> h hΓ; have hΔ := typing_wf_local h.
  have := weakening_typing_x HR Σ (wfΣ := wfΣ) [] Δ Γ t T HE.
  rw !app_context_nil_l => /(_ hΓ (typing_typing_x Σ _ _ _ h)).
  rw PCUICClosed.closed_ctx_lift; first exact: PCUICClosedTyp.closed_wf_local hΔ.
  rw !lift_closed //; [exact: PCUICClosedTyp.subject_closed h|exact: PCUICClosedTyp.type_closed h].
Qed.

End Transport.

(** ** The congruence *)

Section SRParams.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

(** Subject reduction for a step in an argument of an application. *)
Lemma sr_mkApps_OnOne2 Γ f l l' : OnOne2 (SRstep Σ Γ) l l' -> SRs Σ Γ (mkApps f l) (mkApps f l').
Proof.
  have app g g' l0 : SRs Σ Γ g g' -> SRs Σ Γ (mkApps g l0) (mkApps g' l0).
  { elim: l0 g g' => [|a l0 IH] g g' //= hg; apply: IH; exact: sr_app_l. }
  move=> o; elim: o f => [x y l0 r|x l0 l0' _ ih] f /=.
  - by apply: app; exact: sr_app_r.
  - exact: ih.
Qed.

Let CW := fun Σ wfΣ => @rmb_cumul_ws R cf MB Σ wfΣ.
Let RG := rm_guard MB.
Let WS := @typing_x_wf_sort R cf.

(** The arguments of a typed applied inductive type are an instance of
    its parameters and indices. *)
Lemma ctx_inst_of_ind_app Γ ind mdecl idecl u args s :
  declared_inductive Σ ind mdecl idecl -> Σ ;;; Γ |-x mkApps (tInd ind u) args : tSort s ->
  #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ args
    (List.rev (subst_instance u (ind_params mdecl ,,, ind_indices idecl))).
Proof.
  move=> decli h hl.
  have [sp _] := invert_type_mkApps_ind_x CW HR RG Σ (wfΣ := wfΣ) HE Γ ind u args _ mdecl idecl
    decli h.
  have ha : ind_type idecl =
    it_mkProd_or_LetIn (ind_params mdecl ,,, ind_indices idecl) (tSort (ind_sort idecl)).
  { rw it_mkProd_or_LetIn_app; exact: (on_declared_inductive decli).2.(ind_arity_eq). }
  move: sp; rw ha PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn => sp.
  have sp' := sp; rw -[args]app_nil_r in sp'.
  apply: (typing_spine_ctx_inst_x CW HR RG WS Σ (wfΣ := wfΣ) HE Γ _ _ args [] _ _ sp').
  by rw context_assumptions_subst_instance.
Qed.

Lemma wf_local_x_noevar Γ : wf_local_x Σ Γ -> noevar_ctx Γ.
Proof.
  move=> h; apply: All_local_env_noevar; apply: (All_local_env_impl _ _ _ h) => Γ' j.
  exact: lift_typing_gen_noevar.
Qed.

(** An instance of the parameters and indices substitutes [gen_ctx]. *)
Lemma gen_subslet Γ mdecl idecl u l :
  PCUICTyping.ctx_inst (typing_x Σ) Γ l (List.rev (subst_instance u (ind_params mdecl ,,, ind_indices idecl))) ->
  subslet_x Σ Γ (List.rev l) (@gen_ctx mdecl idecl u).
Proof.
  move=> /(fst (ctx_inst_smash_g _)) h; apply: (ctx_inst_subslet_x Σ _ h).
  apply: smash_context_assumption_context; constructor.
Qed.

Lemma gen_wf_local_sub Γ G s X : subslet_x Σ Γ s G -> wf_local Σ (G ,,, X) -> wf_local_x Σ Γ ->
  wf_local_x Σ (Γ ,,, subst_context s 0 X).
Proof.
  move=> sub h hΓ; have := wf_local_closed_x MB Σ Γ _ h hΓ.
  rw app_context_assoc => /(_ wfΣ) hw.
  exact: (substitution_wf_local_x HR RG Σ HE sub hw).
Qed.

Lemma gen_typing_sub Γ G s X t A : subslet_x Σ Γ s G -> Σ ;;; G ,,, X |- t : A -> wf_local_x Σ Γ ->
  Σ ;;; Γ ,,, subst_context s 0 X |-x subst s #|X| t : subst s #|X| A.
Proof.
  move=> sub h hΓ; have := typing_closed_x MB Σ HE Γ _ _ _ h hΓ.
  rw app_context_assoc => hw.
  exact: (substitution_x HR RG Σ HE sub (hw wfΣ)).
Qed.

Lemma subst_it_mkLambda_or_LetIn s k Δ t :
  subst s k (it_mkLambda_or_LetIn Δ t) =
  it_mkLambda_or_LetIn (subst_context s k Δ) (subst s (#|Δ| + k) t).
Proof.
  by elim: Δ s k t => [|[na [b|] B] Δ IH] s k t //=; rw subst_context_snoc IH /=.
Qed.

Lemma predicate_eta (q : predicate term) :
  {| pparams := pparams q; puinst := puinst q; pcontext := pcontext q; preturn := preturn q |} = q.
Proof. by case: q. Qed.

Lemma cpc_same ci mdecl idecl p1 p2 :
  pparams p1 = pparams p2 -> puinst p1 = puinst p2 -> pcontext p1 = pcontext p2 ->
  case_predicate_context ci mdecl idecl p1 = case_predicate_context ci mdecl idecl p2.
Proof. by rw /case_predicate_context => -> -> ->. Qed.

Lemma cbt_same ci mdecl idecl p1 p2 br ptm i cdecl :
  pparams p1 = pparams p2 -> puinst p1 = puinst p2 ->
  case_branch_type ci mdecl idecl p1 br ptm i cdecl =
  case_branch_type ci mdecl idecl p2 br ptm i cdecl.
Proof. by rw /case_branch_type => -> ->. Qed.

Lemma sr_case_params_x : sr_case_params_hyp Σ.
Proof.
  move=> Γ ci p params' c brs o T h.
  have [mdecl [idecl [isdecl [indices [data hc]]]]] :=
    inversion_Case cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  destruct data.
  have hl : #|pparams p| = #|params'| := OnOne2_length o.
  have rp : All2 (redx Σ Γ) (pparams p) params'.
  { elim: o {hl} => [x y l [r _]|x l l' _ ih]; constructor => //.
    - exact: rt_step r.
    - by apply: All2_refl => t; exact: rt_refl. }
  have hΓw := typing_x_wf_local Σ (wfΣ := wfΣ) _ _ _ HE scrut_ty.
  have [hΓ _ hIo] := tyx_closed Σ HE scrut_ty.
  (* the new parameters are an instance of the parameters *)
  have [_ [si [hI _]]] := rmb_validity MB Σ _ _ _ HE scrut_ty.
  have hI' : Σ ;;; Γ |-x mkApps (tInd ci (puinst p)) (params' ++ indices) : tSort si.
  { exact: (sr_mkApps_OnOne2 _ _ _ _ (OnOne2_app_r _ _ _ _ o) _ hI). }
  have hlen : #|pparams p ++ indices| = context_assumptions (ind_params mdecl ,,, ind_indices idecl).
  { have := ctx_inst_length_g _ ind_inst.
    by rw context_assumptions_rev context_assumptions_subst_instance. }
  have ii' := ctx_inst_of_ind_app _ _ _ _ _ _ _ isdecl hI' ltac:(by rw length_app -hl -length_app).
  set l := pparams p ++ indices in hlen ind_inst scrut_ty hIo hI.
  set l' := params' ++ indices in hI' ii'.
  have rl : All2 (redx Σ Γ) l l'.
  { apply: All2_app rp _; apply: All2_refl => t; exact: rt_refl. }
  have hcty' : Σ ;;; Γ |-x c : mkApps (tInd ci (puinst p)) l'.
  { apply: (@typeg_Cumul _ cumulx Σ _ _ _ _ _ scrut_ty hI').
    apply: ws_x_cumulSpecx; apply: (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) Γ Cumul _ _ HE hΓ hIo).
    apply: redx_mkApps => //; exact: rt_refl. }
  (* the generic match, instantiated by the old and new parameters *)
  have sub := gen_subslet _ _ _ _ _ ind_inst.
  have sub' := gen_subslet _ _ _ _ _ ii'.
  have hlG := subslet_x_length sub; rw List.length_rev in hlG.
  have hlG' := subslet_x_length sub'; rw List.length_rev in hlG'.
  have hnp := wf_predicate_length_pars wf_pred.
  set R0 := lift #|l| #|pcontext p| (preturn p).
  have ep : @gen_inst_p mdecl (puinst p) p l R0 = p.
  { rw /gen_inst_p /R0 /l firstn_app_left -?hnp // simpl_subst_k ?List.length_rev //.
    exact: predicate_eta. }
  have ep' : @gen_inst_p mdecl (puinst p) p l' R0 = set_pparams p params'.
  { rw /gen_inst_p /R0 /l' firstn_app_left -?hl -?hnp // simpl_subst_k ?List.length_rev //.
    by rw /l !length_app hl. }
  set GP := case_predicate_context ci mdecl idecl (@gen_pred mdecl idecl (puinst p) p (tSort sProp)).
  have epc : predctx = subst_context (List.rev l) 0 GP.
  { by rw /predctx -{1}ep (gen_pctx_subst isdecl p R0 l wf_pred hlG). }
  have epc' : case_predicate_context ci mdecl idecl (set_pparams p params') =
    subst_context (List.rev l') 0 GP.
  { by rw -ep' (gen_pctx_subst isdecl p R0 l' wf_pred hlG'). }
  have [wfGP hbrsG] := gen_types isdecl cons p brs wf_pred wf_brs conv_pctx.
  have wfpc' : wf_local_x Σ (Γ ,,, subst_context (List.rev l') 0 GP) :=
    gen_wf_local_sub _ _ _ _ sub' wfGP hΓw.
  have neGP : noevar_ctx GP.
  { move: (wf_local_x_noevar _ wf_pctx); rw epc noevar_ctx_app => /andP[_].
    exact: noevar_ctx_subst_context_inv. }
  have hlo : forallb (is_open_term Γ) (List.rev l).
  { by move: hIo; rw on_free_vars_mkApps forallb_rev => /andP[_]. }
  have rl' := All2_rev _ _ _ _ _ rl.
  have pret' : Σ ;;; Γ ,,, subst_context (List.rev l') 0 GP |-x preturn p : tSort ps.
  { apply: (context_cumulativity_x HR HG Σ _ _ _ _ _ wfpc'); first exact: pret_ty.
    have [hcl _ _] := tyx_closed Σ HE pret_ty; rw epc in hcl; rw epc.
    apply: (cumul_ctx_subst_red MB Σ HE Cumul Γ _ _ GP hΓ hlo rl' neGP hcl).
    exact: RewMetaRenameTyp.wf_local_x_closed_context wfpc'. }
  (* the return type *)
  have eR : subst (List.rev l) #|pcontext p| R0 = preturn p := f_equal preturn ep.
  have eR' : subst (List.rev l') #|pcontext p| R0 = preturn p := f_equal preturn ep'.
  have hGPl : #|GP| = #|pcontext p| := case_predicate_context_length (ci := ci)
    (gen_pred_wf (cf := cf) (wfΣ := wfΣ) isdecl (u := puinst p) p (tSort sProp) wf_pred).
  set ptm' := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl (set_pparams p params'))
    (preturn p).
  have eptm : ptm = subst (List.rev l) 0 (it_mkLambda_or_LetIn GP R0).
  { by rw /ptm subst_it_mkLambda_or_LetIn -epc Nat.add_0_r hGPl eR. }
  have eptm' : ptm' = subst (List.rev l') 0 (it_mkLambda_or_LetIn GP R0).
  { by rw /ptm' subst_it_mkLambda_or_LetIn -epc' Nat.add_0_r hGPl eR'. }
  have neR0 : noevar R0 by rw /R0 noevar_lift; exact: typing_x_noevar_term pret_ty.
  have neG := noevar_it_mkLambda_or_LetIn _ _ neGP neR0.
  have rptm : Σ ;;; Γ |- ptm ⇝x* ptm'.
  { rw eptm eptm'; exact: (redx_subst_pw HR Σ HE Γ _ _ hΓ hlo rl' _ [] neG). }
  have pret'' : Σ ;;; Γ ,,, case_predicate_context ci mdecl idecl (set_pparams p params') |-x
    preturn p : tSort ps by rw epc'.
  have hca : context_assumptions (case_predicate_context ci mdecl idecl (set_pparams p params')) =
    S (context_assumptions (ind_indices idecl)).
  { rw (PCUICCasesContexts.inst_case_predicate_context_eq (p := set_pparams p params') conv_pctx).
    rw /PCUICCases.inst_case_predicate_context /inst_case_context context_assumptions_subst_context
      context_assumptions_subst_instance (PCUICCasesContexts.alpha_eq_context_assumptions _ _ conv_pctx)
      /ind_predicate_context /=.
    by len. }
  (* the branches *)
  have hbrs' : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci (set_pparams p params')
    ps mdecl idecl ptm' brs.
  { constructor => //.
    have a := All2i_All2_mix_left (Forall2_All2 _ _ wf_brs)
      (All2i_All2i_mix (All2i_nth_hyp _ _ _ brs_ty) hbrsG).
    apply: (All2i_impl a) => n cdecl br [wb [[hnth [eqc [hw [hb hs]]]] [hGw hGs]]].
    have dc : declared_constructor Σ (ci.(ci_ind), n) mdecl idecl cdecl := conj isdecl hnth.
    split => //.
    set X := case_branch_type ci mdecl idecl (@gen_pred mdecl idecl (puinst p) p R0) br
      (it_mkLambda_or_LetIn GP R0) n cdecl.
    have eX : case_branch_type ci mdecl idecl p br ptm n cdecl =
      map_pair (subst_context (List.rev l) 0) (subst (List.rev l) #|bcontext br|) X.
    { have := gen_cbt_subst isdecl p R0 br n cdecl l dc wf_pred wb hlG.
      by cbv zeta; rw ep => E; exact: E. }
    have eX' : case_branch_type ci mdecl idecl (set_pparams p params') br ptm' n cdecl =
      map_pair (subst_context (List.rev l') 0) (subst (List.rev l') #|bcontext br|) X.
    { have := gen_cbt_subst isdecl p R0 br n cdecl l' dc wf_pred wb hlG'.
      by cbv zeta; rw ep' => E; exact: E. }
    have hk : #|X.1| = #|bcontext br|.
    { exact: etrans (case_branch_type_length wb) (esym (wf_branch_length wb)). }
    have wf' : wf_local_x Σ (Γ ,,, subst_context (List.rev l') 0 X.1) :=
      gen_wf_local_sub _ _ _ _ sub' hGw hΓw.
    (* the new branch type has sort [ps]: the generic branch type of sort
       [Sort.super sProp], with the body of the predicate swapped *)
    have hsG := gen_typing_sub _ _ _ _ _ _ sub' hGs hΓw.
    rw (case_branch_type_length wb) -(wf_branch_length wb) in hsG.
    have E0 := gen_cbt_subst isdecl p (tSort sProp) br n cdecl l' dc wf_pred wb hlG'.
    cbv zeta in E0.
    have eq1 : pparams (@gen_inst_p mdecl (puinst p) p l' (tSort sProp)) = params'.
    { rw /gen_inst_p /l' /= firstn_app_left //; by rw -hl hnp. }
    have ept : preturn (@gen_inst_p mdecl (puinst p) p l' (tSort sProp)) = tSort sProp by [].
    rw (cbt_same ci mdecl idecl _ (set_pparams p params') br _ n cdecl eq1 erefl)
      (cpc_same ci mdecl idecl _ (set_pparams p params') eq1 erefl erefl) ept in E0.
    set ptm0 := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl (set_pparams p params'))
      (tSort sProp) in E0.
    have hs0 : Σ ;;; Γ ,,, (case_branch_type ci mdecl idecl (set_pparams p params') br ptm0 n cdecl).1
      |-x (case_branch_type ci mdecl idecl (set_pparams p params') br ptm0 n cdecl).2
      : tSort (Sort.super sProp) by rw E0; exact: hsG.
    have hw' : wf_local_x Σ
      (Γ ,,, (case_branch_type ci mdecl idecl (set_pparams p params') br ptm' n cdecl).1)
      by rw eX'; exact: wf'.
    have hgs : Σ ;;; Γ ,,, (case_branch_type ci mdecl idecl (set_pparams p params') br ptm' n cdecl).1
      |-x (case_branch_type ci mdecl idecl (set_pparams p params') br ptm' n cdecl).2 : tSort ps.
    { have hlc := @cstr_indices_length _ Σ.1 wfΣ (ci.(ci_ind), n) mdecl idecl cdecl dc.
      have hbl : #|(case_branch_type ci mdecl idecl (set_pparams p params') br ptm' n cdecl).1| =
        #|cstr_args cdecl| := case_branch_type_length wb.
      move: hs0 hw' hbl; rw /case_branch_type /case_branch_type_gen /ptm0 /ptm' /=.
      set brctx := case_branch_context_gen _ _ _ _ _ _.
      rw !lift_it_mkLambda_or_LetIn => hs0 hw' hbl.
      apply: (type_mkApps_it_mkLambda_sort MB Σ HE _ _ _ _ _ _ _ _ hs0).
      - by rw length_app !length_map /= context_assumptions_lift_context hca hlc Nat.add_1_r.
      - move=> _; rw Nat.add_0_r -hbl.
        exact: (rmb_weakening_typing MB Σ (wfΣ := wfΣ) Γ _ brctx (preturn p) (tSort ps) HE hw' pret''). }
    (* the new branch body has the new branch type *)
    have [hw1 [hb1 hs1]] : wf_local_x Σ (Γ ,,, subst_context (List.rev l) 0 X.1) ×
      (Σ ;;; Γ ,,, subst_context (List.rev l) 0 X.1 |-x bbody br : subst (List.rev l) #|bcontext br| X.2) ×
      (Σ ;;; Γ ,,, subst_context (List.rev l) 0 X.1 |-x subst (List.rev l) #|bcontext br| X.2 : tSort ps).
    { by move: hw hb hs; rw eX => hw hb hs. }
    have hs' : Σ ;;; Γ ,,, subst_context (List.rev l') 0 X.1 |-x
      subst (List.rev l') #|bcontext br| X.2 : tSort ps by move: hgs; rw eX'.
    split; first exact: hw'.
    split; last exact: hgs.
    clear hw hb hs hs0 hsG E0 hw' hgs.
    rw eX'.
    have [hcl hso _] := tyx_closed Σ HE hs1.
    have hcl' : is_closed_context (Γ ,,, subst_context (List.rev l') 0 X.1)
      by exact: RewMetaRenameTyp.wf_local_x_closed_context wf'.
    have neX1 : noevar_ctx X.1.
    { move: (wf_local_x_noevar _ hw1); rw noevar_ctx_app => /andP[_].
      exact: noevar_ctx_subst_context_inv. }
    have neX2 : noevar X.2 :=
      noevar_subst_inv _ _ _ (typing_x_noevar_term Σ (wfΣ := wfΣ) _ _ _ hs1).
    have ccb := cumul_ctx_subst_red MB Σ HE Cumul Γ _ _ X.1 hΓ hlo rl' neX1 hcl hcl'.
    have hb2 : Σ ;;; Γ ,,, subst_context (List.rev l') 0 X.1 |-x bbody br :
      subst (List.rev l) #|bcontext br| X.2.
    { apply: (context_cumulativity_x HR HG Σ _ _ _ _ hb1 wf'); exact: ccb. }
    apply: (@typeg_Cumul _ cumulx Σ _ _ _ _ _ hb2 hs').
    apply: ws_x_cumulSpecx; apply: (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) _ Cumul _ _ HE hcl').
    - by move: hso; rw !length_app !subst_context_length.
    - have := redx_subst_pw HR Σ HE Γ _ _ hΓ hlo rl' X.2 (subst_context (List.rev l') 0 X.1) neX2.
      move=> /(_ cf wfΣ); by rw subst_context_length hk. }
  (* the match *)
  have hsc' : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci
    (set_pparams p params') ps mdecl idecl indices
    (case_predicate_context ci mdecl idecl (set_pparams p params')).
  { constructor => //.
    - by case: wf_pred => h1 h2; split => //=; rw -hl.
    - by rw epc'. }
  have hnew := @typeg_Case _ cumulx Σ Γ ci (set_pparams p params') c brs indices ps mdecl idecl
    isdecl pret'' hcty' hsc' hbrs'.
  have hsc : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci p ps mdecl idecl
    indices predctx by constructor.
  have hbrs : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci p ps mdecl idecl ptm brs
    by constructor.
  have hto := @typeg_Case _ cumulx Σ Γ ci p c brs indices ps mdecl idecl isdecl pret_ty scrut_ty
    hsc hbrs.
  have [_ _ hto'] := tyx_closed Σ HE hto.
  have [_ hptmo _] := tyx_closed Σ HE (type_it_mkLambda_or_LetIn_x Σ _ _ _ _ pret_ty).
  apply: (retype MB Σ HE h hnew).
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hto' _ hc).
  apply: cumulx_mkApps_l.
  exact: (redx_cumulx_sym MB Σ HE Cumul Γ _ _ hΓ hptmo rptm).
Qed.

End SRParams.
