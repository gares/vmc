(** * Eta postponement with auxiliary rules: head steps of the virtual term

    The head steps other than rule steps: a head
    step of the virtual term [M̃] of [vr Σ Δ M M̃] is simulated by
    gathering in [M0] (the recorded reduct of [M] at the node) the
    recorded reductions of the principal children, firing the same redex
    and relating the reducts by the substitution lemmas (EtaPostponeGenSubst.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICSubstitution PCUICCases.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaSubst RewMetaCumulWs EtaDefs
     EtaBasic EtaPostponeBase EtaPostponeGen EtaPostponeGenSubst.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Inversions *)

Section Inv.
Context `{R : rew_rules} (Σ : global_env).

Lemma vr_inv Δ X Y : vr Σ Δ X Y -> (forall na A b, Y <> tLambda na A b) ->
  ∑ X0, (Σ ;;; Δ |- X ⇝x* X0) × vrc (vr Σ) Δ X0 Y.
Proof.
  case=> [? ? m u r' r _ _ _ _ /(_ eta_ann eta_dom r) //|? ? X0 ? h c _].
  by exists X0.
Qed.

Lemma vr_lambda_inv Δ X na A b : vr Σ Δ X (tLambda na A b) ->
  (∑ A0 b0, [× Σ ;;; Δ |- X ⇝x* tLambda na A0 b0, vr Σ Δ A0 A & vr Σ (Δ ,, vass na A0) b0 b]) +
  (∑ m u r', [× na = eta_ann, A = eta_dom, Σ ;;; Δ |- X ⇝x* m, eta_rule Σ m u,
     Σ ;;; Δ ,, vdom |- tApp (lift0 1 m) (tRel 0) ⇝x* r' & vr Σ (Δ ,, vdom) r' b]).
Proof.
  move E: (tLambda na A b) => Y h; case: h E => {Δ X Y}.
  - move=> Δ X m u r' r h1 h2 h3 h4 [e1 e2 e3]; subst; right; by exists m, u, r'.
  - move=> Δ X X0 Y h c E; subst Y; left.
    move E: (tLambda na A b) c => Y c; case: c h E => // na' A0 A' b0 b' h1 h2 h [e1 e2 e3].
    subst; by exists A0, b0.
Qed.

Lemma vr_mkApps_inv_gen Δ X h args : vr Σ Δ X (mkApps h args) ->
  ∑ h0 args0, [× Σ ;;; Δ |- X ⇝x* mkApps h0 args0, vr Σ Δ h0 h & All2 (vr Σ Δ) args0 args].
Proof.
  elim/(@rev_ind term): args X => [|a args ih] X.
  - by move=> hv; exists X, []; split.
  - rw mkApps_app /= => /vr_inv[//|X0 [hX c]].
    move E: (tApp _ a) c => Y c; case: c hX E => // f f' a0 a' hf ha hX [ef ea]; subst f' a'.
    have [h0 [args0 [hf0 hh ha0]]] := ih _ hf.
    exists h0, (args0 ++ [a0]); split => //.
    + rw mkApps_app /=; apply: rt_trans hX _; apply: redx_app hf0 _; exact: rt_refl.
    + by apply: All2_app => //; constructor.
Qed.

Lemma vr_atom_inv Δ X Y : vr Σ Δ X Y ->
  match Y with
  | tRel _ | tConst _ _ | tConstruct _ _ _ => Σ ;;; Δ |- X ⇝x* Y
  | tFix mfix idx | tCoFix mfix idx => ∑ mfix0, (Σ ;;; Δ |- X ⇝x* (match Y with tFix _ _ => tFix | _ => tCoFix end) mfix0 idx) ×
      All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
        vr Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
        (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix0 mfix
  | _ => True
  end.
Proof.
  case=> {Δ X Y} // Δ X X0 Y h c.
  case: c h => // *; by [|eexists; split; eauto].
Qed.

Lemma vr_mkApps Δ h h' args args' : vr Σ Δ h h' -> All2 (vr Σ Δ) args args' ->
  vr Σ Δ (mkApps h args) (mkApps h' args').
Proof.
  move=> hh a; elim: a h h' hh => //= x y l l' r _ ih h h' hh.
  by apply: ih; apply: (vr_c _ _ _ (tApp h x)); [exact: rt_refl|constructor].
Qed.

Lemma vr_mkApps_construct_inv Δ X i k u args : vr Σ Δ X (mkApps (tConstruct i k u) args) ->
  ∑ args0, (Σ ;;; Δ |- X ⇝x* mkApps (tConstruct i k u) args0) × All2 (vr Σ Δ) args0 args.
Proof.
  move=> /vr_mkApps_inv_gen[h0 [args0 [hX /vr_atom_inv /= hh ha]]].
  exists args0; split => //; apply: rt_trans hX _; apply: redx_mkApps hh _.
  by apply: All2_refl => ?; exact: rt_refl.
Qed.

Lemma vr_mkApps_fix_inv (isfix : bool) Δ X mfix idx args :
  vr Σ Δ X (mkApps ((if isfix then tFix else tCoFix) mfix idx) args) ->
  ∑ mfix0 args0, [× Σ ;;; Δ |- X ⇝x* mkApps ((if isfix then tFix else tCoFix) mfix0 idx) args0,
    All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
      vr Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix0 mfix &
    All2 (vr Σ Δ) args0 args].
Proof.
  move=> /vr_mkApps_inv_gen[h0 [args0 [hX hh ha]]].
  have [mfix0 [hh' hm]] : ∑ mfix0, (Σ ;;; Δ |- h0 ⇝x* (if isfix then tFix else tCoFix) mfix0 idx) ×
    All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
      vr Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix0 mfix.
  { by case: isfix hh => /vr_atom_inv. }
  exists mfix0, args0; split => //; apply: rt_trans hX _; apply: redx_mkApps hh' _.
  by apply: All2_refl => ?; exact: rt_refl.
Qed.

Lemma isConstruct_app_inv a : isConstruct_app a ->
  ∑ i k u l, a = mkApps (tConstruct i k u) l.
Proof.
  rw /isConstruct_app => hc; have := mkApps_decompose_app a; move: hc.
  by case: (decompose_app a) => [h l] /=; case: h => // i k u _ ->; exists i, k, u, l.
Qed.

(** The recorded reductions of the argument at [n], a constructor
    application, gathered. *)
Lemma All2_vr_construct_at Δ args0 args n a : All2 (vr Σ Δ) args0 args ->
  nth_error args n = Some a -> isConstruct_app a ->
  ∑ args1, [× All2 (redx Σ Δ) args0 args1, All2 (vr Σ Δ) args1 args &
    is_constructor n args1].
Proof.
  move=> h; elim: h n => [|x y l l' hxy hl ih] [|n] //=.
  - move=> [ey]; subst y; move=> /isConstruct_app_inv[i [k [u [l0 ea]]]]; subst a.
    have [args' [hr ha]] := vr_mkApps_construct_inv _ _ _ _ _ _ hxy.
    exists (mkApps (tConstruct i k u) args' :: l); split.
    + constructor => //; apply: All2_refl => ?; exact: rt_refl.
    + constructor => //; apply: vr_mkApps ha; exact: vr_refl.
    + by rw /is_constructor /= /isConstruct_app decompose_app_mkApps.
  - move=> hn hc; have [args1 [h1 h2 h3]] := ih _ hn hc.
    by exists (x :: args1); split => //; constructor => //; exact: rt_refl.
Qed.

Lemma cvr_nth Δ Δ' i body : cvr Σ Δ Δ' ->
  option_map decl_body (nth_error Δ' i) = Some (Some body) ->
  ∑ d b0, [× nth_error Δ i = Some d, decl_body d = Some b0 & vr Σ (skipn (S i) Δ) b0 body].
Proof.
  move=> h; elim: h i => [|d d' Γ Γ' _ ih hd] [|i] //=.
  - move=> [e]; rw e in hd; case E: (decl_body d) hd => [b0|] // hv.
    by exists d, b0.
  - exact: ih.
Qed.

End Inv.

(** ** Head steps *)

Section Head.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R)
  (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ)
  (Δ : context) (M : term) (hΔ : is_closed_context Δ) (hM : is_open_term Δ M).

Let ro Γ t u (hΓ : is_closed_context Γ) (ht : is_open_term Γ t) (h : Σ ;;; Γ |- t ⇝x* u) :
  is_open_term Γ u := redx_open HR Σ (wfΣ := wfΣ) Γ t u hΓ ht h.

Lemma vr_mkApps_inv_proof h args : vr Σ Δ M (mkApps h args) ->
  ∑ h0 args0, [× Σ ;;; Δ |- M ⇝x* mkApps h0 args0, vr Σ Δ h0 h & All2 (vr Σ Δ) args0 args].
Proof using All. exact: vr_mkApps_inv_gen. Qed.

Lemma vr_beta_proof na t b a : vr Σ Δ M (tApp (tLambda na t b) a) -> vr Σ Δ M (b {0 := a}).
Proof using All.
  move=> /vr_inv[//|M0 [hM0 c]].
  move E: (tApp _ a) c => Y c; case: c hM0 E => // f f' a0 a' hf ha hM0 [ef ea]; subst f' a'.
  have /= /andP[hof hoa] := ro Δ M _ hΔ hM hM0.
  case/vr_lambda_inv: hf => [[A0 [b0 [hf hA hb]]]|[m [u [r' [e1 e2 hf hm hr hv]]]]].
  - have /= /andP[hoA hob] := ro Δ f _ hΔ hof hf.
    apply: vr_redx_l (vr_subst1_proof HR Σ (wfΣ := wfΣ) hE Δ (vass na A0) a0 a b0 b _ hoa _ _ ha hb).
    + apply: rt_trans hM0 _; apply: rt_trans; first (apply: redx_app hf _; exact: rt_refl).
      by apply: rt_step; apply: red1x_red1; exact: red_beta.
    + by repeat constructor.
    + exact: on_free_vars_ctx_snoc_ass.
    + by rw is_open_term_snoc_shiftnP.
  - subst na t.
    have hom := ro Δ f _ hΔ hof hf.
    have hcl : is_closed_context (Δ ,, vdom) by apply: on_free_vars_ctx_snoc_ass.
    have hoapp : is_open_term (Δ ,, vdom) (tApp (lift0 1 m) (tRel 0)).
    { rw (is_open_term_snoc_shiftnP Δ vdom) /=; apply/andP; split; last done.
      by apply: on_free_vars_lift0; rw addnP_shiftnP. }
    have hor' := ro _ _ _ hcl hoapp hr.
    apply: vr_redx_l (vr_subst1_proof HR Σ (wfΣ := wfΣ) hE Δ vdom a0 a r' b _ hoa hcl hor' ha hv).
    + apply: rt_trans hM0 _; apply: rt_trans; first (apply: redx_app hf _; exact: rt_refl).
      have := substitution_untyped_redx HR Σ (wfΣ := wfΣ) Δ [vdom] [] [a0] _ _ hE _ hcl hoapp hr.
      rw /= simpl_subst_k // lift0_id => h; apply: h; by repeat constructor.
    + by repeat constructor.
Qed.

Lemma vr_zeta_proof na b t b' : vr Σ Δ M (tLetIn na b t b') -> vr Σ Δ M (b' {0 := b}).
Proof using All.
  move=> /vr_inv[//|M0 [hM0 c]].
  move E: (tLetIn na b t b') c => Y c.
  case: c hM0 E => // na' d0 d' A0 A' b0 b0' hd hA hb hM0 [e1 e2 e3 e4]; subst.
  have /= /and3P[hod hoA hob] := ro Δ M _ hΔ hM hM0.
  apply: vr_redx_l (vr_subst1_proof HR Σ (wfΣ := wfΣ) hE Δ (vdef na' d0 A0) d0 d' b0 b0' _ hod _ _ hd hb).
  - by apply: rt_trans hM0 _; apply: rt_step; apply: red1x_red1; exact: red_zeta.
  - by have := untyped_cons_let_def Δ [] [] na' d0 A0 (untyped_emptyslet _); rw subst_empty.
  - exact: on_free_vars_ctx_snoc_def.
  - by rw is_open_term_snoc_shiftnP.
Qed.

Lemma vr_rel_proof Δ' i body : cvr Σ Δ Δ' ->
  option_map decl_body (nth_error Δ' i) = Some (Some body) ->
  vr Σ Δ M (tRel i) -> vr Σ Δ M (lift0 (S i) body).
Proof using All.
  move=> hc hb /vr_atom_inv /= hr.
  have [d [b0 [hd hdb hv]]] := cvr_nth _ _ _ _ _ hc hb.
  have hlt : S i <= #|Δ| by have := nth_error_Some_length hd; lia.
  have eΔ : Δ = skipn (S i) Δ ,,, firstn (S i) Δ by rw /app_context firstn_skipn.
  have hcl : is_closed_context (skipn (S i) Δ).
  { by move: hΔ; rw {1}eΔ on_free_vars_ctx_app => /andP[]. }
  have := PCUICContextConversionTyp.nth_error_closed_context hΔ hd.
  case: d hd hdb => [na [b|] ty] hd //= [eb]; subst b => /andP[/= hob _].
  have := vr_weaken_proof HR Σ (wfΣ := wfΣ) hE (skipn (S i) Δ) [] (firstn (S i) Δ) b0 body hcl _ hob hv.
  rw /= length_firstn -eΔ; have -> : Nat.min (S i) #|Δ| = S i by lia.
  move/(_ hΔ); apply: vr_redx_l; apply: rt_trans hr _.
  by apply: rt_step; apply: red1x_red1; apply: red_rel; rw hd.
Qed.

Lemma vr_delta_proof c decl body u :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  vr Σ Δ M (tConst c u) -> vr Σ Δ M (subst_instance u body).
Proof using All.
  move=> hd hb /vr_atom_inv /= h; apply: vr_redx_l (vr_refl _ _ _).
  by apply: rt_trans h _; apply: rt_step; apply: red1x_red1; by apply: red_delta; eassumption.
Qed.

Lemma vr_proj_proof pr args u arg :
  nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
  vr Σ Δ M (tProj pr (mkApps (tConstruct pr.(proj_ind) 0 u) args)) -> vr Σ Δ M arg.
Proof using All.
  move=> hn /vr_inv[//|M0 [hM0 c]].
  move E: (tProj pr _) c => Y c; case: c hM0 E => // pr' c0 c' hc hM0 [e1 e2]; subst.
  have [args0 [hc0 ha]] := vr_mkApps_construct_inv _ _ _ _ _ _ _ hc.
  have [arg0 [hn0 hv]] := All2_nth_error_Some_r _ _ ha hn.
  apply: vr_redx_l hv; apply: rt_trans hM0 _; apply: rt_trans (redx_proj _ _ _ _ _ hc0) _.
  by apply: rt_step; apply: red1x_red1; exact: red_proj.
Qed.

Lemma vr_iota_proof ci c u args p brs br :
  nth_error brs c = Some br -> #|args| = ci.(ci_npar) + context_assumptions br.(bcontext) ->
  vr Σ Δ M (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs) ->
  vr Σ Δ M (iota_red ci.(ci_npar) p args br).
Proof using All.
  move=> hbr hn /vr_inv[//|M0 [hM0 cc]].
  move E: (tCase ci p _ brs) cc => Y cc.
  case: cc hM0 E => // ci' p0 p' c0 c' brs0 brs' hpar hu hctx hret hc hbrs hM0 [e1 e2 e3 e4].
  subst ci' p' c' brs'.
  have [args0 [hc0 ha]] := vr_mkApps_construct_inv _ _ _ _ _ _ _ hc.
  have [br0 [hbr0 [ebc hbb]]] := All2_nth_error_Some_r _ _ hbrs hbr.
  have hM1 : Σ ;;; Δ |- M ⇝x* tCase ci p0 (mkApps (tConstruct ci.(ci_ind) c u) args0) brs0.
  { apply: rt_trans hM0 _; exact: (redx_ctx1 Σ Δ (Case_discr ci p0 brs0) _ _ hc0). }
  have /= /and5P[hpA _ _ hcA hbrsA] := ro Δ _ _ hΔ hM hM1.
  move: hcA; rw on_free_vars_mkApps => /andP[_ hoargs].
  have := forallb_nth_error _ _ c hbrsA; rw hbr0 /= => /andP[hbc hbb0].
  apply: vr_redx_l (vr_iota_red_proof HR Σ (wfΣ := wfΣ) hE Δ ci.(ci_npar) p0 p args0 args br0 br hΔ hpA
    _ _ hoargs _ hpar hu ebc hbb ha).
  - apply: rt_trans hM1 _; apply: rt_step; apply: red1x_red1; apply: red_iota => //.
    by rw (All2_length ha) hn ebc.
  - by rw -test_context_k_closed_on_free_vars_ctx.
  - by rw is_open_term_app inst_case_branch_context_length.
  - by rw (All2_length ha) hn ebc.
Qed.

(** The unfolding of the fixpoint of [M̃] is related to that of [M0]. *)
Lemma vr_unfold_back (isfix : bool) mfix0 mfix idx narg fn :
  forallb (test_def (is_open_term Δ) (on_free_vars (shiftnP #|mfix0| (shiftnP #|Δ| xpred0)))) mfix0 ->
  All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
    vr Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix0 mfix ->
  (if isfix then unfold_fix mfix idx else unfold_cofix mfix idx) = Some (narg, fn) ->
  ∑ fn0, ((if isfix then unfold_fix mfix0 idx else unfold_cofix mfix0 idx) = Some (narg, fn0)) ×
    vr Σ Δ fn0 fn.
Proof using All.
  move=> ho hm hu.
  have [d hd] : ∑ d, nth_error mfix idx = Some d.
  { by case: isfix hu; rw /unfold_fix /unfold_cofix;
      case: (nth_error mfix idx) => [d|] // _; exists d. }
  have [d0 [hd0 [_ [_ [_ er]]]]] := All2_nth_error_Some_r _ _ hm hd.
  case: isfix hu => hu.
  - have [fn' [hu' hv]] := vr_unfold_gen_proof HR Σ (wfΣ := wfΣ) hE true Δ mfix0 mfix idx (rarg d0) _
      hΔ ho hm (ltac:(by rw /unfold_fix hd0)).
    move: hu hu'; rw /= /unfold_fix hd hd0 er => -[<- ->] [->]; by eexists; split.
  - have [fn' [hu' hv]] := vr_unfold_gen_proof HR Σ (wfΣ := wfΣ) hE false Δ mfix0 mfix idx (rarg d0) _
      hΔ ho hm (ltac:(by rw /unfold_cofix hd0)).
    move: hu hu'; rw /= /unfold_cofix hd hd0 er => -[<- ->] [->]; by eexists; split.
Qed.

Lemma vr_fix_proof mfix idx args narg fn :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args = true ->
  vr Σ Δ M (mkApps (tFix mfix idx) args) -> vr Σ Δ M (mkApps fn args).
Proof using All.
  move=> hu hc /(vr_mkApps_fix_inv _ true)[mfix0 [args0 [hM0 hm ha]]].
  have /= := ro Δ _ _ hΔ hM hM0; rw on_free_vars_mkApps => /andP[hof hoargs].
  have [fn0 [hu0 hv]] := vr_unfold_back true mfix0 mfix idx narg fn hof hm hu.
  move: hc; rw /is_constructor; case E: (nth_error args narg) => [a|] // hca.
  have [args1 [hr1 hv1 hc1]] := All2_vr_construct_at _ _ _ _ _ _ ha E hca.
  apply: vr_redx_l (vr_mkApps _ _ _ _ _ _ hv hv1).
  apply: rt_trans hM0 _; apply: rt_trans; first (apply: redx_mkApps hr1; exact: rt_refl).
  by apply: rt_step; apply: red1x_red1; apply: red_fix; eassumption.
Qed.

Lemma vr_cofix_case_proof ip p mfix idx args narg fn brs :
  unfold_cofix mfix idx = Some (narg, fn) ->
  vr Σ Δ M (tCase ip p (mkApps (tCoFix mfix idx) args) brs) ->
  vr Σ Δ M (tCase ip p (mkApps fn args) brs).
Proof using All.
  move=> hu /vr_inv[//|M0 [hM0 cc]].
  move E: (tCase ip p _ brs) cc => Y cc.
  case: cc hM0 E => // ci' p0 p' c0 c' brs0 brs' hpar hu' hctx hret hc hbrs hM0 [e1 e2 e3 e4].
  subst ci' p' c' brs'.
  have [mfix0 [args0 [hc0 hm ha]]] := vr_mkApps_fix_inv _ false _ _ _ _ _ hc.
  have hM1 : Σ ;;; Δ |- M ⇝x* tCase ip p0 (mkApps (tCoFix mfix0 idx) args0) brs0.
  { apply: rt_trans hM0 _; exact: (redx_ctx1 Σ Δ (Case_discr ip p0 brs0) _ _ hc0). }
  have /= /and5P[_ _ _ hcA _] := ro Δ _ _ hΔ hM hM1.
  move: hcA; rw on_free_vars_mkApps => /andP[hof _].
  have [fn0 [hu0 hv]] := vr_unfold_back false mfix0 mfix idx narg fn hof hm hu.
  apply: (vr_redx_l _ _ _ (tCase ip p0 (mkApps fn0 args0) brs0)).
  - apply: rt_trans hM1 _; apply: rt_step; apply: red1x_red1; apply: red_cofix_case; eassumption.
  - apply: (vr_c _ _ _ (tCase ip p0 (mkApps fn0 args0) brs0)); first exact: rt_refl.
    by apply: vrc_case => //; exact: vr_mkApps hv ha.
Qed.

Lemma vr_cofix_proj_proof pr mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  vr Σ Δ M (tProj pr (mkApps (tCoFix mfix idx) args)) ->
  vr Σ Δ M (tProj pr (mkApps fn args)).
Proof using All.
  move=> hu /vr_inv[//|M0 [hM0 cc]].
  move E: (tProj pr _) cc => Y cc; case: cc hM0 E => // pr' c0 c' hc hM0 [e1 e2].
  subst pr' c'.
  have [mfix0 [args0 [hc0 hm ha]]] := vr_mkApps_fix_inv _ false _ _ _ _ _ hc.
  have hM1 : Σ ;;; Δ |- M ⇝x* tProj pr (mkApps (tCoFix mfix0 idx) args0).
  { by apply: rt_trans hM0 _; apply: redx_proj. }
  have /= := ro Δ _ _ hΔ hM hM1; rw on_free_vars_mkApps => /andP[hof _].
  have [fn0 [hu0 hv]] := vr_unfold_back false mfix0 mfix idx narg fn hof hm hu.
  apply: (vr_redx_l _ _ _ (tProj pr (mkApps fn0 args0))).
  - apply: rt_trans hM1 _; apply: rt_step; apply: red1x_red1; apply: red_cofix_proj; eassumption.
  - apply: (vr_c _ _ _ (tProj pr (mkApps fn0 args0))); first exact: rt_refl.
    by apply: vrc_proj; exact: vr_mkApps hv ha.
Qed.

End Head.
