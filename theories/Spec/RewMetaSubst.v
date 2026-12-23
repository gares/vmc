(** * Extended reduction and conversion under substitution

    Stability of [RewRules.red1x], [redx] and [ws_cumul_pb_x] under
    instantiation ([inst σ], with MetaRocq's [usubst] / [closed_subst]
    conditions), substitution ([subst s k], with [untyped_subslet]) and
    universe instantiation, without typing; the field
    [rmb_substitution_ws_cumul_vass] of MetaRocq's metatheory restated
    (RewMeta.v).

    Method, as in RewMetaRename.v: a [red1x] step is a MetaRocq [red1]
    step, for which MetaRocq's lemma applies ([PCUICInstConv.red1_inst],
    [PCUICUnivSubstitutionConv.red1_subst_instance],
    [PCUICRedTypeIrrelevance.context_pres_let_bodies_red1]), or a rule
    step under a context, which is a parallel rule step
    ([RewParConfl.rew1_prew]); parallel rule steps are stable under
    instantiation by the same substitution on both sides
    ([prew_inst_same], the head case by [rr_inst]: unlike
    [RewPar.prew_inst], which relates two different substitutions, it
    needs no [noevar] premise) and under universe instantiation
    ([prew_subst_instance], by [rr_subst_instance]).

    Existential variables do not matter: no rule step happens under a
    [tEvar], and substituting in a term with existential variables maps
    each rule step to rule steps (the [tEvar] subterms are mapped alike on
    both sides).

    Correspondence with MetaRocq (premises [rew_rules_ok R] and
    [rew_env Σ] added; one [red1x] step maps to a [redx] reduction, as
    MetaRocq's [red1_inst] already concludes [red]):
    - [PCUICInstConv.red1_inst] ↦ [red1x_inst]; [redx_inst] for [redx];
    - [PCUICSubstitution.substitution_untyped_let_red] ↦
      [substitution_untyped_red1x];
      [PCUICSubstitution.substitution_untyped_red] ↦
      [substitution_untyped_redx];
    - inst of [ws_cumul_pb] ↦ [ws_cumul_pb_x_inst] (with [closed_subst],
      as [PCUICInstTyp.inst_cumulSpec]);
    - [PCUICConversion.untyped_substitution_ws_cumul_pb] ↦
      [untyped_substitution_ws_cumul_pb_x]; the typed
      [substitution_ws_cumul_pb] follows from it, a typed substitution
      being an untyped one whose terms are well scoped;
    - [PCUICSpine.substitution_ws_cumul_pb_vass] /
      [PCUICConversion.substitution0_ws_cumul_pb] ↦
      [substitution_ws_cumul_pb_x_vass] (the field
      [rmb_substitution_ws_cumul_vass]); [substitution_ws_cumul_pb_vdef]
      ↦ [substitution_ws_cumul_pb_x_vdef];
    - [PCUICUnivSubstitutionConv.red1_subst_instance] ↦
      [red1x_subst_instance]; [PCUICInductiveInversion.red_subst_instance]
      ↦ [redx_subst_instance];
    - [PCUICRedTypeIrrelevance.context_pres_let_bodies_red] ↦
      [RewMetaRed.context_pres_let_bodies_redx] (used here);
    - [cumulSpecx], replayed on [RewMetaRename.cumulSpecx_rect_all] (one
      more case, [cumulx_rew], by [rr_inst] / [rr_subst_instance]; no
      [rew_env] premise): [PCUICInstTyp.inst_cumulSpec] ↦
      [inst_cumulSpecx]; [PCUICRenameTyp.cumulSpec_renameP] ↦
      [cumulSpecx_renameP] (derived: [urenaming_closed_subst]);
      weakening ↦ [weakening_cumulSpecx]; substitution by an
      [untyped_subslet] ↦ [substitution_cumulSpecx];
      [PCUICUnivSubstitutionTyp.cumulSpec_subst_instance] ↦
      [cumulSpecx_subst_instance].

    Not provided: MetaRocq's two-substitution form
    [substitution_ws_cumul_pb_subst_conv] (convertible substitutions give
    convertible results): for [ws_cumul_pb_x] it needs the common reducts
    of the substituted terms (from confluence, under [noevar] premises:
    [RewMetaRed.ws_x_trans]) and context conversion of [ws_cumul_pb_x],
    which is not proved yet. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICEquality PCUICPosition
     PCUICSigmaCalculus PCUICInstDef PCUICClosedTyp PCUICInstConv PCUICOnFreeVarsConv
     PCUICSubstitution PCUICConversion PCUICUnivSubst PCUICUnivSubstitutionConv
     PCUICRedTypeIrrelevance PCUICInduction PCUICCases PCUICCumulativitySpec PCUICRenameDef
     PCUICInstTyp PCUICClosed PCUICWeakeningConv PCUICUnivSubstitutionTyp.
From MetaRocq.Common Require Import Universes.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewPar RewParConfl RewConfluence RewTyping
     RewTypingClosed RewMeta RewMetaRed RewMetaRename.
Import ListNotations.

Set Default Goal Selector "!".

Section Subst.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

(** ** Parallel rule steps under one substitution *)

Lemma prew_inst_same (Σ : global_env) σ t u :
  prew Σ t u -> prew Σ (inst σ t) (inst σ u).
Proof.
  move=> h; move: σ; apply: (prew_rect_all Σ (fun t u => forall σ,
    prew Σ (inst σ t) (inst σ u))) h => /=; try by move=> *; constructor.
  - move=> kn ui args args' u0 a hr σ; rw inst_mkApps /=.
    apply: (prew_rule _ _ _ _ (map (inst σ) args')).
    + by apply: All2_map_prew a _ => x y [_ ih]; exact: ih.
    + by have := rr_inst HR Σ σ _ _ hr; rw inst_mkApps /=.
  - by move=> n σ; exact: prew_refl.
  - by move=> na A A' B B' [_ ih1] [_ ih2] σ; constructor; [exact: ih1|exact: ih2].
  - by move=> na A A' b b' [_ ih1] [_ ih2] σ; constructor; [exact: ih1|exact: ih2].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] σ; constructor;
      [exact: ih1|exact: ih2|exact: ih3].
  - by move=> f f' a a' [_ ih1] [_ ih2] σ; constructor; [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs σ.
    apply: prew_case => /=.
    + by apply: All2_map_prew hpar _ => x y [_ ih]; exact: ih.
    + by rw hu.
    + by [].
    + by rw hctx; exact: ihr.
    + exact: ihc.
    + apply: All2_map_prew hbrs _ => x y [e [_ ih]] /=; rw e.
      by split; [|exact: ih].
  - by move=> p c c' [_ ih] σ; constructor; exact: ih.
  - move=> mfix mfix' idx a σ; constructor; rw (All2_length a).
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> mfix mfix' idx a σ; constructor; rw (All2_length a).
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> p p' hp σ; case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /=.
    1-3: by do 2 constructor.
    do 2 constructor => //=.
    all: first [exact: ihd|exact: iht|by apply: All2_map_prew hv _ => x y [_ ih]; exact: ih].
Qed.

(** A rule step under a context, instantiated, is a sequence of rule
    steps. *)
Lemma rew1_inst (Σ : global_env) Γ Δ σ t u :
  rew_env Σ -> rew1 Σ Γ t u -> Σ ;;; Δ |- inst σ t ⇝x* inst σ u.
Proof.
  move=> hΣ h; apply: rews_redx; apply: prew_rews.
  exact: prew_inst_same (rew1_prew HR Σ Γ t u hΣ h).
Qed.

(** ** Instantiation *)

(** As [PCUICInstConv.red1_inst]. *)
Lemma red1x_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ u v σ :
  rew_env Σ -> usubst Γ σ Δ -> is_open_term Γ u ->
  Σ ;;; Γ |- u ⇝x v -> Σ ;;; Δ |- u.[σ] ⇝x* v.[σ].
Proof.
  move=> hΣ hσ hu /red1x_red1_rew1 [h|h].
  - by apply: red_redx; exact: red1_inst hσ hu h.
  - exact: rew1_inst hΣ h.
Qed.

Lemma redx_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ u v σ :
  rew_env Σ -> usubst Γ σ Δ -> is_closed_context Γ -> is_open_term Γ u ->
  Σ ;;; Γ |- u ⇝x* v -> Σ ;;; Δ |- u.[σ] ⇝x* v.[σ].
Proof.
  move=> hΣ hσ hΓ + h; elim: h => [x y h|x|x y z h1 ih1 _ ih2] hx.
  - exact: red1x_inst hΣ hσ hx h.
  - exact: rt_refl.
  - exact: rt_trans (ih1 hx) (ih2 (redx_open HR Σ Γ x y hΓ hx h1)).
Qed.

Lemma compare_term_inst (Σ : global_env_ext) pb t u σ :
  compare_term Σ (global_ext_constraints Σ) pb t u ->
  compare_term Σ (global_ext_constraints Σ) pb t.[σ] u.[σ].
Proof. by move=> h; apply: eq_term_upto_univ_inst h; typeclasses eauto. Qed.

(** Instantiation of [ws_cumul_pb_x], with the condition of
    [PCUICInstTyp.inst_cumulSpec]. *)
Lemma ws_cumul_pb_x_inst (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Δ σ t u :
  rew_env Σ -> closed_subst Γ σ Δ ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Δ t.[σ] u.[σ].
Proof.
  move=> hΣ hσ; have [hΔ [_ hus]] := hσ.
  elim=> {t u} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ ih|t u v hΓ ht hu hv _ ih r].
  - apply: wsx_compare => //; try exact: inst_is_open_term hσ hΓ _.
    exact: compare_term_inst.
  - apply: (redx_ws_cumul_pb_x_left HR _ _ _ _ _ _ _ _ ih).
    + exact: red1x_inst hΣ hus ht r.
    + exact: inst_is_open_term hσ hΓ ht.
  - apply: (redx_ws_cumul_pb_x_right HR _ _ _ _ _ _ _ _ ih).
    + exact: red1x_inst hΣ hus hu r.
    + exact: inst_is_open_term hσ hΓ hu.
Qed.

(** ** Substitution *)

(** As [PCUICSubstitution.substitution_untyped_let_red]. *)
Lemma substitution_untyped_red1x (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ Γ' s M N :
  rew_env Σ -> untyped_subslet Γ s Δ -> is_open_term (Γ ,,, Δ ,,, Γ') M ->
  Σ ;;; Γ ,,, Δ ,,, Γ' |- M ⇝x N ->
  Σ ;;; Γ ,,, subst_context s 0 Γ' |- subst s #|Γ'| M ⇝x* subst s #|Γ'| N.
Proof.
  move=> hΣ hs hM h; rw !subst_inst.
  exact: red1x_inst hΣ (subslet_usubst hs) hM h.
Qed.

(** As [PCUICSubstitution.substitution_untyped_red]. *)
Lemma substitution_untyped_redx (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ Γ' s M N :
  rew_env Σ -> untyped_subslet Γ s Δ -> is_closed_context (Γ ,,, Δ ,,, Γ') ->
  is_open_term (Γ ,,, Δ ,,, Γ') M ->
  Σ ;;; Γ ,,, Δ ,,, Γ' |- M ⇝x* N ->
  Σ ;;; Γ ,,, subst_context s 0 Γ' |- subst s #|Γ'| M ⇝x* subst s #|Γ'| N.
Proof.
  move=> hΣ hs hΓ hM h; rw !subst_inst.
  exact: redx_inst hΣ (subslet_usubst hs) hΓ hM h.
Qed.

(** As [PCUICConversion.untyped_substitution_ws_cumul_pb]. *)
Lemma untyped_substitution_ws_cumul_pb_x (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Γ' Γ'' s M N :
  rew_env Σ -> untyped_subslet Γ s Γ' -> forallb (is_open_term Γ) s ->
  ws_cumul_pb_x pb Σ (Γ ,,, Γ' ,,, Γ'') M N ->
  ws_cumul_pb_x pb Σ (Γ ,,, subst_context s 0 Γ'') (subst s #|Γ''| M) (subst s #|Γ''| N).
Proof.
  move=> hΣ hs hs'; have hl := untyped_subslet_length hs.
  elim=> {M N} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ ih|t u v hΓ ht hu hv _ ih r].
  - apply: wsx_compare.
    + exact: is_closed_subst_context hΓ hs' hl.
    + exact: is_open_term_subst hΓ hs' hl ht.
    + exact: is_open_term_subst hΓ hs' hl hu.
    + exact: subst_compare_term.
  - apply: (redx_ws_cumul_pb_x_left HR _ _ _ _ _ _ _ _ ih).
    + exact: substitution_untyped_red1x hΣ hs ht r.
    + exact: is_open_term_subst hΓ hs' hl ht.
  - apply: (redx_ws_cumul_pb_x_right HR _ _ _ _ _ _ _ _ ih).
    + exact: substitution_untyped_red1x hΣ hs hu r.
    + exact: is_open_term_subst hΓ hs' hl hu.
Qed.

(** As [PCUICSpine.substitution_ws_cumul_pb_vass], with the scoping of
    [a] for its typing. *)
Lemma substitution_ws_cumul_pb_x_vass (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ na A M N a :
  rew_env Σ -> is_open_term Γ a -> ws_cumul_pb_x pb Σ (Γ ,, vass na A) M N ->
  ws_cumul_pb_x pb Σ Γ (M {0 := a}) (N {0 := a}).
Proof.
  move=> hΣ ha h.
  apply: (untyped_substitution_ws_cumul_pb_x Σ pb Γ [vass na A] [] [a] M N hΣ _ _ h).
  - by constructor; constructor.
  - by rw /= ha.
Qed.

(** As [PCUICSpine.substitution_ws_cumul_pb_vdef]; the body is well
    scoped since the context is. *)
Lemma substitution_ws_cumul_pb_x_vdef (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ na a A M N :
  rew_env Σ -> ws_cumul_pb_x pb Σ (Γ ,, vdef na a A) M N ->
  ws_cumul_pb_x pb Σ Γ (M {0 := a}) (N {0 := a}).
Proof.
  move=> hΣ h; have [hΓ _ _] := ws_x_open _ _ _ _ h.
  move: hΓ; rw on_free_vars_ctx_snoc => /andP[_ /andP[/= ha _]].
  have hs : untyped_subslet Γ [a] [vdef na a A].
  { have := untyped_cons_let_def Γ [] [] na a A (untyped_emptyslet Γ).
    by rw subst_empty. }
  apply: (untyped_substitution_ws_cumul_pb_x Σ pb Γ [vdef na a A] [] [a] M N hΣ hs _ h).
  by rw /= ha.
Qed.

End Subst.

(** The field [rmb_substitution_ws_cumul_vass]: the typing premise only
    gives the scoping of [a] ([RewTypingClosed.typing_x_closed]). *)
Lemma rmb_substitution_ws_cumul_vass_proof `{R : rew_rules} {cf : checker_flags}
    (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ na A B B' a :
  rew_env Σ -> Σ ;;; Γ |-x a : A -> ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B' ->
  ws_cumul_pb_x pb Σ Γ (B {0 := a}) (B' {0 := a}).
Proof.
  move=> hΣ ha h; have [_ hao _] := typing_x_closed Σ Γ a A hΣ ha.
  exact: (@substitution_ws_cumul_pb_x_vass R cf HR Σ wfΣ pb Γ na A B B' a hΣ hao h).
Qed.

(** ** Instantiation and renaming of [cumulSpecx]

    [inst_cumulSpecx] replays [PCUICInstTyp.inst_cumulSpec] on the copy
    [cumulSpecx] of [cumulSpec0], by [RewMetaRename.cumulSpecx_rect_all];
    the extra case [cumulx_rew] is [rr_inst]. Renaming is the
    instantiation by [ren f] ([cumulSpecx_renameP], with the conditions of
    [PCUICRenameTyp.cumulSpec_renameP]: a [urenaming] on the scope of
    [Γ] is a [closed_subst], [urenaming_closed_subst]). *)

Section CumulInst.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

Lemma All2_map_fb {A : Type} (p q : A -> bool) (Q S : A -> A -> Type) (f g : A -> A) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  (forall x y, Q x y -> p x -> q y -> S (f x) (g y)) -> All2 S (map f l) (map g l').
Proof.
  move=> a; elim: a => //= x y l0 l0' r _ ih /andP[h1 h2] /andP[h3 h4] h.
  by constructor; [exact: h|exact: ih].
Qed.

Lemma is_open_term_app (Γ Δ : context) (t : term) :
  is_open_term (Γ ,,, Δ) t = on_free_vars (shiftnP #|Δ| (shiftnP #|Γ| xpred0)) t.
Proof. by rw length_app; apply: on_free_vars_ext => i; rw shiftnP_add. Qed.

Lemma is_open_term_snoc (Γ : context) (d : context_decl) (t : term) :
  is_open_term (Γ ,, d) t = on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) t.
Proof. exact: is_open_term_app Γ [d] t. Qed.

Lemma forallb_inst_open (Γ Δ : context) σ (l : list term) :
  closed_subst Γ σ Δ -> is_closed_context Γ -> forallb (is_open_term Γ) l ->
  forallb (is_open_term Δ) (map (inst σ) l).
Proof.
  move=> hσ hΓ; elim: l => //= x l ih /andP[hx hl].
  by rw (inst_is_open_term _ _ _ _ hσ hΓ hx) (ih hl).
Qed.

(** The instantiated context of a [tCase] predicate or branch. *)
Lemma closed_subst_inst_case_context (Γ Δ : context) σ (pars : list term) ui (ctx : context) :
  closed_subst Γ σ Δ -> is_closed_context Γ -> forallb (is_open_term Γ) pars ->
  on_free_vars_ctx (closedP #|pars| xpredT) ctx ->
  closed_subst (Γ ,,, inst_case_context pars ui ctx) (up #|ctx| σ)
    (Δ ,,, inst_context σ (inst_case_context pars ui ctx)) ×
  is_closed_context (Γ ,,, inst_case_context pars ui ctx).
Proof.
  move=> hσ hΓ hpars hctx; split.
  - have := closed_subst_app (Δ' := inst_case_context pars ui ctx) hσ.
    rw inst_case_context_length => h; apply: closed_subst_ext (h _) _.
    + rw inst_inst_case_context_wf; first by rw test_context_k_closed_on_free_vars_ctx.
      apply: on_free_vars_ctx_inst_case_context_nil; last by rw length_map.
      exact: forallb_inst_open hσ hΓ hpars.
    + by move=> i; rw up_Upn.
  - exact: on_free_vars_ctx_inst_case_context.
Qed.

Lemma closed_subst_fix_context (Γ Δ : context) σ (mfix : mfixpoint term) :
  closed_subst Γ σ Δ -> is_closed_context Γ ->
  forallb (test_def (is_open_term Γ) (on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0)))) mfix ->
  closed_subst (Γ ,,, fix_context mfix) (up #|mfix| σ)
    (Δ ,,, inst_context σ (fix_context mfix)) ×
  is_closed_context (Γ ,,, fix_context mfix).
Proof.
  move=> hσ hΓ hm; split.
  - have := closed_subst_app (Δ' := fix_context mfix) hσ.
    rw fix_context_length => h; apply: closed_subst_ext (h _) _.
    + rw -inst_fix_context_up; apply: on_free_vars_fix_context; apply: forallb_All.
      rw forallb_map length_map; apply: forallb_impl hm => d _ /andP[h1 h2].
      rw /test_def /= (inst_is_open_term _ _ _ _ hσ hΓ h1) /=.
      exact: usubst_on_free_vars_shift hσ hΓ h2.
    + by move=> i; rw up_Upn.
  - rw on_free_vars_ctx_app hΓ /=; apply: on_free_vars_fix_context; exact: forallb_All.
Qed.

(** As [PCUICInstTyp.inst_cumulSpec]. *)
Lemma inst_cumulSpecx (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Δ σ A B :
  closed_subst Γ σ Δ -> is_closed_context Γ -> is_open_term Γ A -> is_open_term Γ B ->
  Σ ;;; Γ ⊢ A ≤x[pb] B -> Σ ;;; Δ ⊢ A.[σ] ≤x[pb] B.[σ].
Proof.
  move=> hσ hΓ hA hB h; move: Δ σ hσ hΓ hA hB.
  apply: (cumulSpecx_rect_all Σ (fun Γ pb A B => forall Δ σ, closed_subst Γ σ Δ ->
    is_closed_context Γ -> is_open_term Γ A -> is_open_term Γ B ->
    Σ ;;; Δ ⊢ A.[σ] ≤x[pb] B.[σ])) h => {Γ pb A B}.
  - (* Trans *)
    move=> Γ pb t u v hcl hu [_ ih1] [_ ih2] Δ σ hσ hΓ ht hv.
    apply: (cumulx_Trans _ _ _ _ u.[σ]); [exact: hσ.1|exact: inst_is_open_term hσ hΓ hu| |].
    + exact: ih1.
    + exact: ih2.
  - (* Sym *)
    by move=> Γ pb t u [_ ih] Δ σ hσ hΓ hu ht; apply: cumulx_Sym; exact: ih.
  - (* Refl *)
    by move=> *; exact: cumulx_Refl.
  - (* Ind *)
    move=> Γ pb i u u' args args' hu a Δ σ hσ hΓ.
    rw !on_free_vars_mkApps !inst_mkApps /= => hA hB.
    apply: cumulx_Ind; first by rw length_map.
    by apply: All2_map_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - (* Construct *)
    move=> Γ pb i k u u' args args' hu a Δ σ hσ hΓ.
    rw !on_free_vars_mkApps !inst_mkApps /= => hA hB.
    apply: cumulx_Construct; first by rw length_map.
    by apply: All2_map_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - (* Sort *)
    by move=> Γ pb s s' h *; exact: cumulx_Sort.
  - (* Const *)
    by move=> Γ pb c u u' h *; exact: cumulx_Const.
  - (* Evar *)
    move=> Γ pb e args args' a Δ σ hσ hΓ /= hA hB; apply: cumulx_Evar.
    by apply: All2_map_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - (* App *)
    move=> Γ pb t t' u u' [_ ih1] [_ ih2] Δ σ hσ hΓ /= /andP[h1 h2] /andP[h1' h2'].
    by apply: cumulx_App; [exact: ih1|exact: ih2].
  - (* Lambda *)
    move=> Γ pb na na' ty ty' t t' e [_ ih1] [_ ih2] Δ σ hσ hΓ /= /andP[hty ht] /andP[hty' ht'].
    apply: cumulx_Lambda => //; first exact: ih1.
    apply: ih2.
    + by apply: (closed_subst_up_vass hσ); exact: inst_is_open_term hσ hΓ hty.
    + by rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= hty.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* Prod *)
    move=> Γ pb na na' a a' b b' e [_ ih1] [_ ih2] Δ σ hσ hΓ /= /andP[ha hb] /andP[ha' hb'].
    apply: cumulx_Prod => //; first exact: ih1.
    apply: ih2.
    + by apply: (closed_subst_up_vass hσ); exact: inst_is_open_term hσ hΓ ha.
    + by rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= ha.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* LetIn *)
    move=> Γ pb na na' t t' ty ty' u u' e [_ ih1] [_ ih2] [_ ih3] Δ σ hσ hΓ
      /= /and3P[ht hty hu] /and3P[ht' hty' hu'].
    apply: cumulx_LetIn => //; [exact: ih1|exact: ih2|].
    apply: ih3.
    + by apply: (closed_subst_up_vdef hσ); exact: inst_is_open_term hσ hΓ _.
    + exact: on_free_vars_ctx_snoc_def hΓ ht hty.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* Case *)
    move=> Γ pb indn p p' c c' brs brs' [hpar [hu [hctx [_ ihret]]]] [_ ihc] hbrs Δ σ hσ hΓ
      /= /and5P[hpA hretA hctxA hcA hbrsA] /and5P[hpB hretB hctxB hcB hbrsB].
    rw test_context_k_closed_on_free_vars_ctx in hctxA hctxB.
    have el := All2_length hctx.
    apply: cumulx_Case; last first.
    + (* branches *)
      rw /cumul_branches; apply: All2_map_fb hbrs hbrsA hbrsB _.
      move=> br br' [e [_ ihb]] /andP[hbc hbb] /andP[_ hbb'].
      have el' := All2_length e.
      rw test_context_k_closed_on_free_vars_ctx in hbc.
      split => //=; rw inst_case_branch_context_inst // -el'.
      have [hcs hcl] := closed_subst_inst_case_context _ _ _ _ (puinst p) _ hσ hΓ hpA hbc.
      apply: (ihb _ _ hcs hcl).
      * by rw is_open_term_app inst_case_branch_context_length.
      * by rw is_open_term_app inst_case_branch_context_length el'.
    + exact: ihc.
    + (* predicate *)
      split; [|split; [exact: hu|split; [exact: hctx|]]].
      * by apply: All2_map_fb hpar hpA hpB _ => x y [_ ih] hx hy; exact: ih.
      * rw /= inst_case_predicate_context_inst // -el.
        have [hcs hcl] := closed_subst_inst_case_context _ _ _ _ (puinst p) _ hσ hΓ hpA hctxA.
        apply: (ihret _ _ hcs hcl).
        -- by rw is_open_term_app inst_case_predicate_context_length.
        -- by rw is_open_term_app inst_case_predicate_context_length el.
  - (* Proj *)
    by move=> Γ pb p c c' [_ ih] Δ σ hσ hΓ /= hA hB; apply: cumulx_Proj; exact: ih.
  - (* Fix *)
    move=> Γ pb mfix mfix' idx hm Δ σ hσ hΓ /= hA hB.
    have el := All2_length hm; rw -el in hB *.
    have [hcs hcl] := closed_subst_fix_context _ _ _ _ hσ hΓ hA.
    apply: cumulx_Fix; rw /cumul_mfixpoint inst_fix_context_up.
    apply: All2_map_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
    split; first exact: ih1.
    split => //=; apply: ih2 => //; by rw is_open_term_app fix_context_length.
  - (* CoFix *)
    move=> Γ pb mfix mfix' idx hm Δ σ hσ hΓ /= hA hB.
    have el := All2_length hm; rw -el in hB *.
    have [hcs hcl] := closed_subst_fix_context _ _ _ _ hσ hΓ hA.
    apply: cumulx_CoFix; rw /cumul_mfixpoint inst_fix_context_up.
    apply: All2_map_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
    split; first exact: ih1.
    split => //=; apply: ih2 => //; by rw is_open_term_app fix_context_length.
  - (* Prim *)
    move=> Γ pb p p' hp Δ σ hσ hΓ /= hA hB; apply: cumulx_Prim.
    case: hp hA hB => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /=; try by constructor.
    rw /test_prim /= => /andP[/andP[hv1 hd1] ht1] /andP[/andP[hv2 hd2] ht2].
    constructor => //=; [exact: ihd|exact: iht|].
    by apply: All2_map_fb hv hv1 hv2 _ => x y [_ ih] hx hy; exact: ih.
  - (* beta *)
    move=> Γ pb na t b a Δ σ *; rw /= subst10_inst -(inst_ext _ _ (up_Up σ) b).
    exact: cumulx_beta.
  - (* zeta *)
    move=> Γ pb na b t b' Δ σ *; rw /= subst10_inst -(inst_ext _ _ (up_Up σ) b').
    exact: cumulx_zeta.
  - (* rel *)
    move=> Γ pb i body hb Δ σ hσ hΓ _ _.
    case E: (nth_error Γ i) hb => [d|] //= [hbd].
    have [_ [_ hus]] := hσ.
    case: (hus i d E body hbd) => [[x' [d' [hx [hnth hbod]]]]|eqr].
    + rw /= hx lift0_inst inst_assoc.
      case Ed: (decl_body d') hbod => [b'|] //= [<-].
      rw -(lift0_rename (S x') b'); apply: cumulx_rel.
      by rw hnth /= Ed.
    + by rw /= eqr lift0_inst inst_assoc; exact: cumulx_Refl.
  - (* iota *)
    move=> Γ pb ci c u args p brs br hbr hn Δ σ hσ hΓ hA _.
    move: hA; rw /= => /and5P[_ _ _ _ hbrsA].
    have := nth_error_forallb hbr hbrsA; rw /= => /andP[hcl _].
    rw /= inst_mkApps /= inst_iota_red.
    + by rw length_skipn; lia.
    + by rw closedn_ctx_on_free_vars -test_context_k_closed_on_free_vars_ctx.
    + apply: cumulx_iota; first by rw nth_error_map hbr.
      by rw length_map.
  - (* fix *)
    move=> Γ pb mfix idx args narg fn hf hc *; rw /= !inst_mkApps /=.
    apply: cumulx_fix; first exact: inst_unfold_fix hf.
    exact: is_constructor_inst.
  - (* cofix_case *)
    move=> Γ pb ip p mfix idx args narg fn brs hf *; rw /= !inst_mkApps /=.
    apply: cumulx_cofix_case; exact: inst_unfold_cofix hf.
  - (* cofix_proj *)
    move=> Γ pb p mfix idx args narg fn hf *; rw /= !inst_mkApps /=.
    apply: cumulx_cofix_proj; exact: inst_unfold_cofix hf.
  - (* delta *)
    move=> Γ pb c decl body hd u hb *; rw /= inst_closed0.
    + rw closedn_subst_instance; exact: (declared_constant_closed_body _ _ _ _ wfΣ hd hb).
    + exact: (cumulx_delta _ _ _ _ _ _ hd _ hb).
  - (* proj *)
    move=> Γ pb p args u arg h *; rw /= inst_mkApps /=.
    by apply: cumulx_proj; rw nth_error_map h.
  - (* rule step *)
    by move=> Γ pb t u h *; apply: cumulx_rew; exact: rr_inst HR _ _ _ _ h.
Qed.

(** A [urenaming] on the scope of [Γ] is a [closed_subst]. *)
Lemma urenaming_closed_subst P (Γ Δ : context) f :
  urenaming (shiftnP #|Γ| P) Γ Δ f -> is_closed_context Δ -> closed_subst Γ (ren f) Δ.
Proof.
  move=> hf hΔ.
  have hP x d : nth_error Γ x = Some d -> shiftnP #|Γ| P x.
  { move=> hx; rw /shiftnP; apply/orP; left; apply/Nat.ltb_lt.
    exact: nth_error_Some_length hx. }
  split => //; split.
  - move=> x d hx; have [d' [hd' _]] := hf x d (hP _ _ hx) hx.
    rw /ren /= /shiftnP; apply/orP; left; apply/Nat.ltb_lt.
    exact: nth_error_Some_length hd'.
  - move=> x d hx b hb; have [d' [hd' [_ [_ hbod]]]] := hf x d (hP _ _ hx) hx.
    left; exists (f x), d'; split => //; split => //.
    rw hb /= in hbod; rw -hbod; congr Some.
    by rw rename_inst; apply: inst_ext => i.
Qed.

(** As [PCUICRenameTyp.cumulSpec_renameP]. *)
Lemma cumulSpecx_renameP (Σ : global_env_ext) {wfΣ : wf Σ} pb P Γ Δ f A B :
  let sP := shiftnP #|Γ| P in
  urenaming sP Γ Δ f -> is_closed_context Γ -> is_open_term Γ A -> is_open_term Γ B ->
  is_closed_context Δ ->
  Σ ;;; Γ ⊢ A ≤x[pb] B -> Σ ;;; Δ ⊢ rename f A ≤x[pb] rename f B.
Proof.
  move=> sP hf hΓ hA hB hΔ h; rw (rename_inst f A) (rename_inst f B).
  exact: inst_cumulSpecx (urenaming_closed_subst _ _ _ _ hf hΔ) hΓ hA hB h.
Qed.

(** Weakening of [cumulSpecx] (the conversion step of
    [PCUICWeakeningTyp.weakening_typing], through [cumulSpec_renameP]). *)
Lemma weakening_cumulSpecx (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Γ' Γ'' M N :
  is_closed_context (Γ ,,, Γ') -> is_closed_context (Γ ,,, Γ'') ->
  is_open_term (Γ ,,, Γ') M -> is_open_term (Γ ,,, Γ') N ->
  Σ ;;; Γ ,,, Γ' ⊢ M ≤x[pb] N ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' ⊢ lift #|Γ''| #|Γ'| M ≤x[pb] lift #|Γ''| #|Γ'| N.
Proof.
  move=> hΓ hΓ'' hM hN h; rw !lift_rename.
  apply: (cumulSpecx_renameP Σ pb xpred0 _ _ _ _ _ _ hΓ hM hN _ h).
  - exact: weakening_renaming.
  - exact: is_closed_context_lift.
Qed.

(** The substitution of an [untyped_subslet] is a [closed_subst]. *)
Lemma untyped_subslet_closed_subst (Γ Δ Γ' : context) s :
  untyped_subslet Γ s Δ -> forallb (is_open_term Γ) s -> is_closed_context (Γ ,,, Δ ,,, Γ') ->
  closed_subst (Γ ,,, Δ ,,, Γ') (⇑^#|Γ'| (s ⋅n ids)) (Γ ,,, subst_context s 0 Γ').
Proof.
  move=> hs hs' hΓ; have hl := untyped_subslet_length hs.
  split; first exact: is_closed_subst_context hΓ hs' hl.
  split; last exact: subslet_usubst hs.
  move=> x d hx; have h := @is_open_term_subst Γ Δ Γ' s (tRel x) hΓ hs' hl.
  rw subst_inst /= in h; apply: h.
  rw /shiftnP; apply/orP; left; apply/Nat.ltb_lt; exact: nth_error_Some_length hx.
Qed.

(** Substitution in [cumulSpecx] ([PCUICSubstitution]'s
    [substitution_cumulSpec] form, through [inst_cumulSpecx]). *)
Lemma substitution_cumulSpecx (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Δ Γ' s M N :
  untyped_subslet Γ s Δ -> forallb (is_open_term Γ) s -> is_closed_context (Γ ,,, Δ ,,, Γ') ->
  is_open_term (Γ ,,, Δ ,,, Γ') M -> is_open_term (Γ ,,, Δ ,,, Γ') N ->
  Σ ;;; Γ ,,, Δ ,,, Γ' ⊢ M ≤x[pb] N ->
  Σ ;;; Γ ,,, subst_context s 0 Γ' ⊢ subst s #|Γ'| M ≤x[pb] subst s #|Γ'| N.
Proof.
  move=> hs hs' hΓ hM hN h; rw !subst_inst.
  exact: inst_cumulSpecx (untyped_subslet_closed_subst _ _ _ _ hs hs' hΓ) hΓ hM hN h.
Qed.

End CumulInst.

(** ** Universe instantiation *)

Section Univ.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

Lemma prew_subst_instance (Σ : global_env) ui t u :
  prew Σ t u -> prew Σ (subst_instance ui t) (subst_instance ui u).
Proof.
  move=> h; apply: (prew_rect_all Σ (fun t u =>
    prew Σ (subst_instance ui t) (subst_instance ui u))) h => /=; try by move=> *; constructor.
  - move=> kn ui0 args args' u0 a hr; rw subst_instance_mkApps /=.
    apply: (prew_rule _ _ _ _ (map (subst_instance ui) args')).
    + by apply: All2_map_prew a _ => x y [_ ih].
    + by have := rr_subst_instance HR Σ ui _ _ hr; rw subst_instance_mkApps.
  - by move=> na A A' B B' [_ ih1] [_ ih2]; constructor.
  - by move=> na A A' b b' [_ ih1] [_ ih2]; constructor.
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3]; constructor.
  - by move=> f f' a a' [_ ih1] [_ ih2]; constructor.
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs.
    apply: prew_case => /=.
    + by apply: All2_map_prew hpar _ => x y [_ ih].
    + by rw hu.
    + by rw hctx.
    + exact: ihr.
    + exact: ihc.
    + by apply: All2_map_prew hbrs _ => x y [e [_ ih]] /=; rw e.
  - by move=> p c c' [_ ih]; constructor.
  - move=> mfix mfix' idx a; constructor.
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [|split].
  - move=> mfix mfix' idx a; constructor.
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [|split].
  - move=> p p' hp; case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /=.
    1-3: by do 2 constructor.
    do 2 constructor => //=; first by rw hu.
    all: first [exact: ihd|exact: iht|by apply: All2_map_prew hv _ => x y [_ ih]].
Qed.

Lemma rew1_subst_instance (Σ : global_env) Γ Δ ui t u :
  rew_env Σ -> rew1 Σ Γ t u -> Σ ;;; Δ |- subst_instance ui t ⇝x* subst_instance ui u.
Proof.
  move=> hΣ h; apply: rews_redx; apply: prew_rews.
  exact: prew_subst_instance (rew1_prew HR Σ Γ t u hΣ h).
Qed.

(** As [PCUICUnivSubstitutionConv.red1_subst_instance]. *)
Lemma red1x_subst_instance (Σ : global_env) Γ u s t :
  rew_env Σ -> Σ ;;; Γ |- s ⇝x t ->
  Σ ;;; subst_instance u Γ |- subst_instance u s ⇝x* subst_instance u t.
Proof.
  move=> hΣ /red1x_red1_rew1 [h|h].
  - by apply: rt_step; apply: red1x_red1; exact: red1_subst_instance.
  - exact: rew1_subst_instance hΣ h.
Qed.

(** As [PCUICInductiveInversion.red_subst_instance]. *)
Lemma redx_subst_instance (Σ : global_env) Γ u s t :
  rew_env Σ -> Σ ;;; Γ |- s ⇝x* t ->
  Σ ;;; subst_instance u Γ |- subst_instance u s ⇝x* subst_instance u t.
Proof.
  move=> hΣ; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - exact: red1x_subst_instance hΣ h.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma length_subst_instance_ctx u (Γ : context) : #|subst_instance u Γ| = #|Γ|.
Proof. exact: length_map. Qed.

(** As [PCUICUnivSubstitutionTyp.cumulSpec_subst_instance]; the rule
    case by [rr_subst_instance]. *)
Lemma subst_instance_tCase u ci p c brs :
  subst_instance u (tCase ci p c brs) =
  tCase ci (subst_instance u p) (subst_instance u c) (map (map_branch (subst_instance u) id) brs).
Proof. by []. Qed.

Lemma subst_instance_tProj u p c : subst_instance u (tProj p c) = tProj p (subst_instance u c).
Proof. by []. Qed.

Lemma cumulSpecx_subst_instance (Σ : global_env_ext) Γ u A B pb univs :
  valid_constraints (global_ext_constraints (Σ.1, univs)) (subst_instance_cstrs u Σ) ->
  Σ ;;; Γ ⊢ A ≤x[pb] B ->
  (Σ.1, univs) ;;; subst_instance u Γ ⊢ subst_instance u A ≤x[pb] subst_instance u B.
Proof.
  move=> hv h.
  apply: (cumulSpecx_rect_all Σ (fun Γ pb A B =>
    (Σ.1, univs) ;;; subst_instance u Γ ⊢ subst_instance u A ≤x[pb] subst_instance u B)) h
    => {Γ pb A B}.
  - (* Trans *)
    move=> Γ pb t t' v hcl ho [_ ih1] [_ ih2].
    apply: (cumulx_Trans _ _ _ _ (subst_instance u t')) => //.
    + by rw on_free_vars_ctx_subst_instance.
    + by rw on_free_vars_subst_instance length_subst_instance_ctx.
  - (* Sym *)
    by move=> Γ pb t t' [_ ih]; apply: cumulx_Sym.
  - (* Refl *)
    by move=> *; apply: cumulx_Refl.
  - (* Ind *)
    move=> Γ pb i u0 u' args args' hu a; rw !subst_instance_mkApps /=.
    apply: cumulx_Ind.
    + apply precompose_subst_instance_global; rw length_map.
      eapply cmp_global_instance_impl_same_napp; try eapply hu; eauto.
      * now apply eq_universe_subst_instance.
      * now apply compare_universe_subst_instance.
    + by apply: All2_map_prew a _ => x y [_ ih].
  - (* Construct *)
    move=> Γ pb i k u0 u' args args' hu a; rw !subst_instance_mkApps /=.
    apply: cumulx_Construct.
    + apply precompose_subst_instance_global; rw length_map.
      eapply cmp_global_instance_impl_same_napp; try eapply hu; eauto.
      * now apply eq_universe_subst_instance.
      * now apply compare_universe_subst_instance.
    + by apply: All2_map_prew a _ => x y [_ ih].
  - (* Sort *)
    move=> Γ pb s s' hs; apply: cumulx_Sort.
    exact: (compare_sort_subst_instance pb univs u hv _ _ hs).
  - (* Const *)
    move=> Γ pb c u0 u' hu; apply: cumulx_Const.
    apply precompose_subst_instance; eapply cmp_universe_instance_impl; eauto.
    now apply compare_universe_subst_instance.
  - (* Evar *)
    move=> Γ pb e args args' a; apply: cumulx_Evar.
    by apply: All2_map_prew a _ => x y [_ ih].
  - (* App *)
    by move=> Γ pb t t' w w' [_ ih1] [_ ih2]; apply: cumulx_App.
  - (* Lambda *)
    by move=> Γ pb na na' ty ty' t t' e [_ ih1] [_ ih2]; apply: cumulx_Lambda.
  - (* Prod *)
    by move=> Γ pb na na' a a' b b' e [_ ih1] [_ ih2]; apply: cumulx_Prod.
  - (* LetIn *)
    by move=> Γ pb na na' t t' ty ty' w w' e [_ ih1] [_ ih2] [_ ih3]; apply: cumulx_LetIn.
  - (* Case *)
    move=> Γ pb indn p p' c c' brs brs' [hpar [hu [hctx [_ ihret]]]] [_ ihc] hbrs.
    apply: cumulx_Case => //.
    + split; [|split; [|split]].
      * by apply: All2_map_prew hpar _ => x y [_ ih].
      * apply precompose_subst_instance; eapply cmp_universe_instance_impl; last exact: hu.
        now apply compare_universe_subst_instance.
      * exact: hctx.
      * by rw subst_instance_app inst_case_predicate_context_subst_instance in ihret.
    + apply: All2_map_prew hbrs _ => br br' [e [_ ihb]]; split => //=.
      by rw subst_instance_app inst_case_branch_context_subst_instance in ihb.
  - (* Proj *)
    by move=> Γ pb p c c' [_ ih]; apply: cumulx_Proj.
  - (* Fix *)
    move=> Γ pb mfix mfix' idx a; apply: cumulx_Fix.
    apply: All2_map_prew a _ => d d' [[_ ih1] [[_ ih2] [er ena]]].
    rw subst_instance_app fix_context_subst_instance in ih2.
    by split; [|split].
  - (* CoFix *)
    move=> Γ pb mfix mfix' idx a; apply: cumulx_CoFix.
    apply: All2_map_prew a _ => d d' [[_ ih1] [[_ ih2] [er ena]]].
    rw subst_instance_app fix_context_subst_instance in ih2.
    by split; [|split].
  - (* Prim *)
    move=> Γ pb p p' hp; apply: cumulx_Prim.
    case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hvl] /=; try by constructor.
    constructor => //=.
    + exact: (compare_universe_subst_instance Conv _ _ u hv _ _ hu).
    + by apply: All2_map_prew hvl _ => x y [_ ih].
  - (* beta *)
    by move=> *; rw /= subst_instance_subst; apply: cumulx_beta.
  - (* zeta *)
    by move=> *; rw /= subst_instance_subst; apply: cumulx_zeta.
  - (* rel *)
    move=> Γ pb i body hb; rw /= subst_instance_lift; apply: cumulx_rel.
    have -> : nth_error (subst_instance u Γ) i = option_map (subst_instance u) (nth_error Γ i).
    { exact: nth_error_map. }
    by case: (nth_error Γ i) hb => [d|] //= [hb]; rw /= hb.
  - (* iota *)
    move=> Γ pb ci c u0 args p brs br hbr hn.
    rw subst_instance_tCase subst_instance_mkApps iota_red_subst_instance.
    by apply: cumulx_iota; [rw nth_error_map hbr|rw length_map].
  - (* fix *)
    move=> Γ pb mfix idx args narg fn hf hc; rw !subst_instance_mkApps /=.
    apply: (cumulx_fix _ _ _ _ _ _ narg).
    + move: hf; rw /unfold_fix nth_error_map; case: (nth_error mfix idx) => [d|] //= [<- <-].
      by rw subst_instance_subst fix_subst_instance_subst.
    + move: hc; rw /is_constructor nth_error_map; case: (nth_error args narg) => [a|] //=.
      by rw isConstruct_app_subst_instance.
  - (* cofix_case *)
    move=> Γ pb ip p mfix idx args narg fn brs hf; rw !subst_instance_tCase !subst_instance_mkApps.
    apply: (cumulx_cofix_case _ _ _ _ _ _ _ _ narg).
    move: hf; rw /unfold_cofix nth_error_map; case: (nth_error mfix idx) => [d|] //= [<- <-].
    by rw subst_instance_subst cofix_subst_instance_subst.
  - (* cofix_proj *)
    move=> Γ pb p mfix idx args narg fn hf; rw !subst_instance_tProj !subst_instance_mkApps.
    apply: (cumulx_cofix_proj _ _ _ _ _ _ _ narg).
    move: hf; rw /unfold_cofix nth_error_map; case: (nth_error mfix idx) => [d|] //= [<- <-].
    by rw subst_instance_subst cofix_subst_instance_subst.
  - (* delta *)
    move=> Γ pb c decl body hd u0 hb; rw /= subst_instance_two.
    have := @cumulx_delta _ _ (Σ.1, univs) (subst_instance u Γ) pb c decl body hd (subst_instance u u0) hb.
    exact.
  - (* proj *)
    move=> Γ pb p args u0 arg h; rw subst_instance_tProj subst_instance_mkApps.
    by apply: cumulx_proj; rw nth_error_map h.
  - (* rule step *)
    by move=> Γ pb t t' h; apply: cumulx_rew; exact: rr_subst_instance HR _ _ _ _ h.
Qed.

End Univ.
