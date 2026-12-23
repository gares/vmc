(** * Eta: from the conversion with eta and rules to joinability

    [convηx_ejoin_proof] (the first half of J, see
    EtaInvFinal.v): two well-scoped terms without existential variable related by
    [=ηx] are [ejoin]ed: their domain erasures have [xes]-reducts equal
    up to universes ([compare_eta]).

    By induction on the derivation of [=ηx] (and of MetaRocq's [=η]
    inside [convηx_eta]), for the images of the terms and of the context
    by [erase_evars]: the middle term of a transitivity may have
    existential variables even when the ends have none, and confluence
    ([xes_confluent_proof]) holds only without them (as RewMetaCumulWs.v does
    for [cumulSpecx]).
    - [=s] ([convSpec]): RewMetaCumulWs.v's [cumulx_erase_joinx] gives
      common extended reducts up to [compare_term]; an extended step
      erases to at most one step of the erased system
      ([EtaDom.red1xp_erase_proof]), [compare_term] survives the erasure
      ([EtaDom.eq_term_erase_dom_proof]) and is included in
      [compare_eta] ([EtaJoinCmp.compare_term_eta]).
    - the eta rule: one [xe1_eta] step after erasure; [convη_rel]: equal
      erasures ([erase_dom_relevance]); a rule step: [rr_erase], then one
      extended step.
    - symmetry: [ejoin] is symmetric; transitivity: [xes_confluent_proof] on
      the erased middle term, then [xes_eq_term_proof] and the transitivity of
      [compare_eta] ([ejoin_trans]).
    - congruence: the erasure of existential variables maps a stack
      entry to a stack entry ([ee_se]), the domain erasure too, or
      forgets the hole of a lambda domain; steps of the erased system
      depend on the erased let-bodies of the context only
      ([xes_ctx_er]); [compare_eta] is a congruence. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta ConvEtaWeak RewRules RewEvar RewMetaCumulWsErase RewMetaCumulWs
     EtaDefs EtaBasic EtaDom EtaDomEq EtaCR EtaJoinCmp.
Import ListNotations.

Set Default Goal Selector "!".

#[local] Abbreviation E := erase_evars.

(** ** The erasure of existential variables on stack entries *)

Definition ee_dh (dh : def_hole) : def_hole :=
  match dh with
  | def_hole_type na bo ra => def_hole_type na (E bo) ra
  | def_hole_body na ty ra => def_hole_body na (E ty) ra
  end.

Definition ee_ph (ph : predicate_hole) : predicate_hole :=
  match ph with
  | pred_hole_params p1 p2 u ctx ret =>
      pred_hole_params (map E p1) (map E p2) u (erase_ctx ctx) (E ret)
  | pred_hole_return pars u ctx => pred_hole_return (map E pars) u (erase_ctx ctx)
  end.

Definition ee_se (s : stack_entry) : stack_entry :=
  match s with
  | App_l v => App_l (E v)
  | App_r u => App_r (E u)
  | Fix_app mfix idx args => Fix_app (erase_mfix mfix) idx (map E args)
  | Fix (m1, dh, m2) idx => Fix (erase_mfix m1, ee_dh dh, erase_mfix m2) idx
  | CoFix_app mfix idx args => CoFix_app (erase_mfix mfix) idx (map E args)
  | CoFix (m1, dh, m2) idx => CoFix (erase_mfix m1, ee_dh dh, erase_mfix m2) idx
  | Case_pred ci ph c brs => Case_pred ci (ee_ph ph) (E c) (erase_brs brs)
  | Case_discr ci p brs => Case_discr ci (erase_pred p) (erase_brs brs)
  | Case_branch ci p c (b1, branch_hole_body ctx, b2) =>
      Case_branch ci (erase_pred p) (E c)
        (erase_brs b1, branch_hole_body (erase_ctx ctx), erase_brs b2)
  | Proj p => Proj p
  | Prod_l na B => Prod_l na (E B)
  | Prod_r na A => Prod_r na (E A)
  | Lambda_ty na b => Lambda_ty na (E b)
  | Lambda_bd na A => Lambda_bd na (E A)
  | LetIn_bd na B t => LetIn_bd na (E B) (E t)
  | LetIn_ty na b t => LetIn_ty na (E b) (E t)
  | LetIn_in na b B => LetIn_in na (E b) (E B)
  | PrimArray_ty l v d => PrimArray_ty l (map E v) (E d)
  | PrimArray_def l v ty => PrimArray_def l (map E v) (E ty)
  | PrimArray_val l bef aft d ty => PrimArray_val l (map E bef) (map E aft) (E d) (E ty)
  end.

Lemma erase_evars_fill t s : E (fill_hole t s) = fill_hole (E t) (ee_se s).
Proof.
  case: s => //=.
  all: try by move=> *; rw ?erase_evars_mkApps.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; rw /erase_mfix map_app.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; rw /erase_mfix map_app.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs /=; rw /map_predicate /= ?map_app //.
  - by move=> ci p c [[b1 [ctx]] b2] /=; rw /map_branches /erase_brs map_app.
  - by move=> l bef aft d ty /=; rw /map_array_model /= map_app.
Qed.

Lemma erase_ctx_fix_context_alt l :
  erase_ctx (fix_context_alt l) = fix_context_alt (map (fun d => (d.1, E d.2)) l).
Proof.
  rw /erase_ctx /fix_context_alt /map_context map_rev mapi_map map_mapi; congr List.rev.
  apply: mapi_ext => i [na ty] /=.
  by rw /map_decl /vass /= erase_evars_lift.
Qed.

Lemma erase_ctx_se s : erase_ctx (stack_entry_context s) = stack_entry_context (ee_se s).
Proof.
  case: s => //=.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx //=.
    by rw erase_ctx_fix_context_alt map_app /= /erase_mfix !map_map.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx //=.
    by rw erase_ctx_fix_context_alt map_app /= /erase_mfix !map_map.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs //=; exact: erase_inst_case_context.
  - move=> ci [pars u ctx ret] c [[b1 [bctx]] b2] /=; exact: erase_inst_case_context.
Qed.

(** ** Annotations *)

Lemma erase_dom_relevance t u : relevance_step t u -> erase_dom t = erase_dom u.
Proof.
  case=> //= [ci ci' p c brs e1 e2|mfix mfix' idx h|mfix mfix' idx h].
  - by rw /erase_ci e1 e2.
  - congr tFix; elim: h => //= d d' l l' [e1 e2 e3] _ ->.
    by rw /erase_def e1 e2 e3.
  - congr tCoFix; elim: h => //= d d' l l' [e1 e2 e3] _ ->.
    by rw /erase_def e1 e2 e3.
Qed.

Lemma relevance_step_erase_evars t u : relevance_step t u -> relevance_step (E t) (E u).
Proof.
  case=> /= [na na' A b|na na' A B|na na' b B b'|ci ci' p c brs e1 e2
         |mfix mfix' idx h|mfix mfix' idx h]; try by constructor.
  - constructor; apply: All2_map; apply: (All2_impl h) => d d' [e1 e2 e3].
    by rw /relevance_def /= e1 e2 e3.
  - constructor; apply: All2_map; apply: (All2_impl h) => d d' [e1 e2 e3].
    by rw /relevance_def /= e1 e2 e3.
Qed.

(** ** The erased system: contexts and stack entries *)

Section Erased.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

Lemma red1x_red1xp (Σ : global_env) Γ t u : red1x Σ Γ t u -> red1xp Σ Γ t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u _ ih].
  - exact: red1x_red1.
  - by apply: red1x_rew; left.
  - exact: red1x_ctx.
Qed.

(** An extended step (with auxiliary rules) gives zero or one step of the
    erased system between the erasures. *)
Lemma red1xp_xes (Σ : global_env) Γ t u :
  rew_env Σ -> red1xp Σ Γ t u -> xes Σ Γ (erase_dom t) (erase_dom u).
Proof.
  move=> henv h; case: (red1xp_erase_proof HR HE Σ Γ t u henv h) => [->|[u0 [h0 ->]]].
  - exact: rt_refl.
  - by apply: rt_step; apply: xe1_red.
Qed.

Lemma redx_xes (Σ : global_env) Γ t u :
  rew_env Σ -> redx Σ Γ t u -> xes Σ Γ (erase_dom t) (erase_dom u).
Proof.
  move=> henv; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - exact: (red1xp_xes Σ Γ x y henv (red1x_red1xp Σ Γ x y h)).
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

(** Steps from an erased term depend on the erased let-bodies only. *)
Lemma xe1_ctx_er (Σ : global_env) Γ Γ' t u :
  rew_env Σ -> ctx_er Γ Γ' -> erased t -> xe1 Σ Γ t u -> xes Σ Γ' t u.
Proof.
  move=> henv hΓ ht h; case: h ht => {t u} [t u0 h|t u h] ht.
  - case: (red1xp_eprop HE Σ Γ t u0 henv h Γ' hΓ) => [e|[u1 [h1 e]]].
    + rw -e ht; exact: rt_refl.
    + move: h1; rw ht e => h1; apply: rt_step; exact: xe1_red.
  - by apply: rt_step; apply: xe1_eta.
Qed.

Lemma xe1_erased (Σ : global_env) Γ t u : erased t -> xe1 Σ Γ t u -> erased u.
Proof.
  move=> ht h; case: h ht => {t u} [t u0 _|t u h] ht.
  - exact: erased_erase_dom.
  - exact: eta1_erased_proof ht h.
Qed.

Lemma xes_erased (Σ : global_env) Γ t u : erased t -> xes Σ Γ t u -> erased u.
Proof.
  move=> + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: xe1_erased hx h.
  - exact: ih2 (ih1 hx).
Qed.

Lemma xes_ctx_er (Σ : global_env) Γ Γ' t u :
  rew_env Σ -> ctx_er Γ Γ' -> erased t -> xes Σ Γ t u -> xes Σ Γ' t u.
Proof.
  move=> henv hΓ + h; elim: h => [x y h|x|x y z h1 ih1 _ ih2] hx.
  - exact: xe1_ctx_er henv hΓ hx h.
  - exact: rt_refl.
  - apply: rt_trans (ih1 hx) (ih2 _); exact: xes_erased hx h1.
Qed.

(** A stack entry of an erased term, not a lambda domain. *)
Lemma xe1_fill (Σ : global_env) Γ s t u :
  erase_se s = s -> ~~ is_lambda_ty s ->
  xe1 Σ (Γ ,,, stack_entry_context s) t u -> xe1 Σ Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> es hs h; case: h => {t u} [t u0 h|t u h].
  - have -> : fill_hole (erase_dom u0) s = erase_dom (fill_hole u0 s).
    { by rw (erase_fill _ _ hs) es. }
    apply: xe1_red; exact: red1xp_fill.
  - apply: xe1_eta; exact: (eta1_ctx [s]).
Qed.

Lemma xes_fill (Σ : global_env) Γ s t u :
  erase_se s = s -> ~~ is_lambda_ty s ->
  xes Σ (Γ ,,, stack_entry_context s) t u -> xes Σ Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> es hs; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; exact: xe1_fill.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

End Erased.

(** ** Joinability *)

Section Join.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R)
  (Σ : global_env_ext) {wfΣ : wf Σ} (henv : rew_env Σ).

Lemma ejoin_refl Γ t : ejoin Σ Γ t t.
Proof.
  exists (erase_dom t), (erase_dom t); split; [exact: rt_refl|exact: rt_refl|].
  exact: compare_eta_refl.
Qed.

Lemma ejoin_sym Γ t u : ejoin Σ Γ t u -> ejoin Σ Γ u t.
Proof. by move=> [a [b [ha hb hab]]]; exists b, a; split => //; exact: compare_eta_sym. Qed.

Lemma ejoin_trans Γ t u v :
  noevar_ctx Γ -> is_closed_context Γ -> is_open_term Γ u -> noevar u ->
  ejoin Σ Γ t u -> ejoin Σ Γ u v -> ejoin Σ Γ t v.
Proof.
  move=> hΓe hΓ hu hue [a [b [ha hb hab]]] [c [d [hc hd hcd]]].
  have [w [hbw hcw]] := xes_confluent_proof HR HE Σ Γ (erase_dom u) b c henv hΓe hΓ
    (is_open_term_erase_dom _ _ hu) (noevar_erase_dom _ hue) (erased_erase_dom u) hb hc.
  have [w1 [haw1 hw1]] := xes_eq_term_proof HR HE Σ Γ b a w henv (compare_eta_sym _ _ _ _ hab) hbw.
  have [w2 [hdw2 hw2]] := xes_eq_term_proof HR HE Σ Γ c d w henv hcd hcw.
  exists w1, w2; split; [exact: rt_trans ha haw1|exact: rt_trans hd hdw2|].
  exact: compare_eta_trans (compare_eta_sym _ _ _ _ hw1) hw2.
Qed.

Lemma ejoin_fill Δ s x y :
  ejoin Σ (Δ ,,, stack_entry_context s) x y -> ejoin Σ Δ (fill_hole x s) (fill_hole y s).
Proof.
  case hs: (is_lambda_ty s).
  { move=> _; case: s hs => //= na b _; exact: ejoin_refl. }
  have hs' : ~~ is_lambda_ty s by rw hs.
  have hes : ~~ is_lambda_ty (erase_se s) by rw is_lambda_ty_erase_se hs.
  move=> [a [b [ha hb hab]]].
  have hctx := ctx_er_app _ _ _ _ (ctx_er_refl Δ) (ctx_er_se s).
  exists (fill_hole a (erase_se s)), (fill_hole b (erase_se s)); rw !(erase_fill _ _ hs').
  split.
  - apply: (xes_fill Σ Δ (erase_se s) _ _ (erase_se_idem s) hes).
    exact: (xes_ctx_er HE Σ _ _ _ _ henv hctx (erased_erase_dom x) ha).
  - apply: (xes_fill Σ Δ (erase_se s) _ _ (erase_se_idem s) hes).
    exact: (xes_ctx_er HE Σ _ _ _ _ henv hctx (erased_erase_dom y) hb).
  - exact: compare_eta_fill.
Qed.

(** The invariant of the induction: the images by [erase_evars]. *)
Definition PJ Γ t u : Type :=
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  ejoin Σ (erase_ctx Γ) (E t) (E u).

Lemma pj_red1xp Γ t u : red1xp Σ (erase_ctx Γ) (E t) (E u) -> PJ Γ t u.
Proof.
  move=> h _ _ _; exists (erase_dom (E u)), (erase_dom (E u)); split.
  - exact: red1xp_xes HR HE Σ _ _ _ henv h.
  - exact: rt_refl.
  - exact: compare_eta_refl.
Qed.

Lemma pj_spec Γ t u : Σ ;;; Γ |- t =s u -> PJ Γ t u.
Proof.
  move=> h hΓ ht hu.
  have := @cumulx_erase_joinx R cf HR Σ wfΣ henv Γ Conv t u (cumulSpec0_cumulSpecx Σ Γ Conv t u h)
    hΓ ht hu.
  move=> [v [v' [h1 h2 c]]]; exists (erase_dom v), (erase_dom v'); split.
  - exact: redx_xes HR HE Σ _ _ _ henv h1.
  - exact: redx_xes HR HE Σ _ _ _ henv h2.
  - apply: compare_term_eta; exact: eq_term_erase_dom_proof.
Qed.

Lemma pj_eta Γ na A t : PJ Γ (tLambda na A (tApp (lift0 1 t) (tRel 0))) t.
Proof.
  move=> _ _ _; exists (erase_dom (E t)), (erase_dom (E t)); split.
  - apply: rt_step; apply: xe1_eta; rw /= erase_evars_lift erase_dom_lift; exact: eta1_head.
  - exact: rt_refl.
  - exact: compare_eta_refl.
Qed.

Lemma pj_rel Γ t u : relevance_step t u -> PJ Γ t u.
Proof.
  move=> h _ _ _; exists (erase_dom (E u)), (erase_dom (E u)); split.
  - rw (erase_dom_relevance _ _ (relevance_step_erase_evars _ _ h)); exact: rt_refl.
  - exact: rt_refl.
  - exact: compare_eta_refl.
Qed.

Lemma pj_rew Γ t u : rew_step Σ t u -> PJ Γ t u.
Proof. by move=> h; apply: pj_red1xp; apply: red1x_rew; left; exact: (rr_erase HR). Qed.

Lemma pj_sym Γ t u : PJ Γ t u -> PJ Γ u t.
Proof. by move=> h hΓ hu ht; apply: ejoin_sym; exact: h. Qed.

Lemma pj_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u -> PJ Γ t u -> PJ Γ u v -> PJ Γ t v.
Proof.
  move=> _ hu h1 h2 hΓ ht hv.
  apply: (ejoin_trans _ _ (E u)).
  - exact: noevar_ctx_erase_ctx.
  - exact: closed_erase.
  - exact: open_erase.
  - exact: noevar_erase_evars.
  - exact: h1.
  - exact: h2.
Qed.

Lemma pj_fill Γ s t u : PJ (Γ ,,, stack_entry_context s) t u -> PJ Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> h hΓ /on_free_vars_fill_hole [ht hctx _] /on_free_vars_fill_hole [hu _ _].
  have hop x : on_free_vars (shiftnP #|stack_entry_context s| (shiftnP #|Γ| xpred0)) x ->
      is_open_term (Γ ,,, stack_entry_context s) x.
  { by move=> hx; rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ _)). }
  have hc : is_closed_context (Γ ,,, stack_entry_context s).
  { by rw on_free_vars_ctx_app hΓ hctx. }
  have := h hc (hop _ ht) (hop _ hu).
  rw erase_ctx_app erase_ctx_se !erase_evars_fill; exact: ejoin_fill.
Qed.

Lemma pj_zipc Γ π t u : PJ (Γ ,,, stack_context π) t u -> PJ Γ (zipc t π) (zipc u π).
Proof.
  elim: π t u => [|s π ih] t u //= h; apply: ih; apply: pj_fill.
  by move: h; rw /stack_context /= -/(stack_context π) app_context_assoc.
Qed.

Lemma convη_pj Γ t u : Σ ;;; Γ |- t =η u -> PJ Γ t u.
Proof.
  elim=> {Γ t u}.
  - move=> Γ t u h; exact: pj_spec.
  - move=> Γ na A t; exact: pj_eta.
  - move=> Γ t u h; exact: pj_rel.
  - move=> Γ t u _ ih; exact: pj_sym.
  - move=> Γ t u v hΓ hu _ ih1 _ ih2; exact: pj_trans hΓ hu ih1 ih2.
  - move=> Γ π t u _ ih; exact: pj_zipc.
Qed.

Lemma convηx_pj Γ t u : Σ ;;; Γ |- t =ηx u -> PJ Γ t u.
Proof.
  elim=> {Γ t u}.
  - move=> Γ t u h; exact: convη_pj.
  - move=> Γ t u h; exact: pj_rew.
  - move=> Γ t u _ ih; exact: pj_sym.
  - move=> Γ t u v hΓ hu _ ih1 _ ih2; exact: pj_trans hΓ hu ih1 ih2.
  - move=> Γ π t u _ ih; exact: pj_zipc.
Qed.

End Join.

(** ** [=ηx] implies [ejoin] *)

Section Final.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma convηx_ejoin_proof (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t u :
  rew_env Σ -> is_closed_context Γ -> noevar_ctx Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar t -> noevar u -> Σ ;;; Γ |- t =ηx u -> ejoin Σ Γ t u.
Proof.
  move=> henv hΓ hΓe ht hu hte hue h.
  have := convηx_pj HR HE Σ (wfΣ := wfΣ) henv Γ t u h hΓ ht hu.
  by rw (erase_ctx_noevar _ hΓe) (erase_evars_noevar _ hte) (erase_evars_noevar _ hue).
Qed.

End Final.
