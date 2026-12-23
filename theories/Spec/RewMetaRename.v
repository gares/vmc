(** * Extended reduction and conversion under renaming and weakening

    Stability of [RewRules.red1x], [redx] and [ws_cumul_pb_x] under
    renaming ([rename f], with MetaRocq's [urenaming] condition on the
    contexts) and lifting (weakening), without typing; and the facts on
    the rule steps alone that RewMetaSubst.v also uses.

    Method. A [red1x] step is a MetaRocq [red1] step or a rule step under
    a context ([RewConfluence.red1x_red1_rew1]). The [red1] part is
    MetaRocq's lemma ([PCUICRenameConv.red1_rename]). A rule step under a
    context is a parallel rule step ([RewParConfl.rew1_prew], which needs
    [rew_env Σ]: [rr_head]), parallel rule steps are stable under
    renaming ([RewPar.prew_rename], the head case by [rr_inst]), and a
    parallel step is a sequence of rule steps
    ([RewParConfl.prew_rews]). The image of one [red1x] step is
    therefore a [redx] reduction (one MetaRocq step, or several rule
    steps), not a single step as in MetaRocq's [red1_rename]; [redx]
    and [ws_cumul_pb_x] are stable as in MetaRocq.

    Existential variables do not matter here: a rule step never happens
    under a [tEvar] (no stack reaches there), and renaming or substituting
    a rule step under a context gives a rule step under the renamed
    context, whatever the rest of the term contains.

    Correspondence with MetaRocq (premises [rew_rules_ok R] and
    [rew_env Σ] added):
    - [PCUICRenameConv.red1_rename] ↦ [red1x_rename] (conclusion [redx]);
    - [PCUICRenameConv.red_rename] ↦ [redx_rename];
    - [PCUICClosedTyp.red1_on_free_vars] ↦ [red1x_on_free_vars],
      [PCUICRenameConv.red_on_free_vars] ↦ [redx_on_free_vars];
    - [PCUICWeakeningConv.weakening_red1] ↦ [weakening_red1x],
      [weakening_red] ↦ [weakening_redx];
    - [PCUICWellScopedCumulativity.red_ws_cumul_pb_left] /
      [red_ws_cumul_pb_right] ↦ [redx_ws_cumul_pb_x_left] /
      [redx_ws_cumul_pb_x_right];
    - renaming of [ws_cumul_pb] (MetaRocq goes through [cumulAlgo]:
      [cumul_renameP]) ↦ [ws_cumul_pb_x_rename];
    - [PCUICConversion.weakening_ws_cumul_pb] ↦ [weakening_ws_cumul_pb_x]
      (the field [rmb_weakening_ws_cumul]).

    The file ends with [cumulSpecx_rect_all], an induction principle for
    [cumulSpecx] with the hypotheses on the nested premises (the
    counterpart of [PCUICCumulativitySpec.cumulSpec0_rect]), used by the
    replays of RewMetaSubst.v. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICEquality PCUICPosition
     PCUICSigmaCalculus PCUICRenameDef PCUICClosedTyp PCUICRenameConv PCUICOnFreeVarsConv
     PCUICWeakeningConv PCUICConversion PCUICInduction PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewPar RewParConfl RewConfluence RewMeta.
Import ListNotations.

Set Default Goal Selector "!".

Section Rename.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

(** ** Extended reduction and free variables *)

Lemma red1x_on_free_vars (Σ : global_env_ext) {wfΣ : wf Σ} P Γ u v :
  rew_env Σ -> Σ ;;; Γ |- u ⇝x v -> on_free_vars P u -> on_ctx_free_vars P Γ ->
  on_free_vars P v.
Proof.
  move=> hΣ /red1x_red1_rew1 [h|h] hu hΓ.
  - exact: red1_on_free_vars h hu hΓ.
  - exact: prew_on_free_vars HR _ _ _ _ (rew1_prew HR Σ Γ u v hΣ h) hu.
Qed.

Lemma redx_on_free_vars (Σ : global_env_ext) {wfΣ : wf Σ} P Γ u v :
  rew_env Σ -> on_ctx_free_vars P Γ -> on_free_vars P u -> Σ ;;; Γ |- u ⇝x* v ->
  on_free_vars P v.
Proof.
  move=> hΣ hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: red1x_on_free_vars hΣ h hx hΓ.
  - exact: ih2 (ih1 hx).
Qed.

(** ** Renaming *)

(** A rule step under a context, renamed, is a sequence of rule steps. *)
Lemma rew1_rename (Σ : global_env) Γ Δ f t u :
  rew_env Σ -> rew1 Σ Γ t u -> Σ ;;; Δ |- rename f t ⇝x* rename f u.
Proof.
  move=> hΣ h; apply: rews_redx; apply: prew_rews.
  exact: prew_rename HR _ _ _ _ (rew1_prew HR Σ Γ t u hΣ h).
Qed.

(** As [PCUICRenameConv.red1_rename]. *)
Lemma red1x_rename (Σ : global_env_ext) {wfΣ : wf Σ} P Γ Δ u v f :
  rew_env Σ -> urenaming P Γ Δ f -> on_free_vars P u ->
  Σ ;;; Γ |- u ⇝x v -> Σ ;;; Δ |- rename f u ⇝x* rename f v.
Proof.
  move=> hΣ hf hu /red1x_red1_rew1 [h|h].
  - by apply: rt_step; apply: red1x_red1; exact: red1_rename hf hu h.
  - exact: rew1_rename hΣ h.
Qed.

(** As [PCUICRenameConv.red_rename]. *)
Lemma redx_rename (Σ : global_env_ext) {wfΣ : wf Σ} P Γ Δ u v f :
  rew_env Σ -> urenaming P Γ Δ f -> on_ctx_free_vars P Γ -> on_free_vars P u ->
  Σ ;;; Γ |- u ⇝x* v -> Σ ;;; Δ |- rename f u ⇝x* rename f v.
Proof.
  move=> hΣ hf hΓ + h; elim: h => [x y h|x|x y z h1 ih1 _ ih2] hx.
  - exact: red1x_rename hΣ hf hx h.
  - exact: rt_refl.
  - apply: rt_trans (ih1 hx) (ih2 _).
    exact: redx_on_free_vars hΣ hΓ hx h1.
Qed.

(** ** Weakening *)

Lemma on_ctx_free_vars_closed Γ : is_closed_context Γ ->
  on_ctx_free_vars (shiftnP #|Γ| xpred0) Γ.
Proof. by move=> h; rw on_free_vars_ctx_on_ctx_free_vars. Qed.

(** As [PCUICWeakeningConv.weakening_red1]. *)
Lemma weakening_red1x (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' Γ'' M N :
  rew_env Σ -> on_free_vars xpredT M ->
  Σ ;;; Γ ,,, Γ' |- M ⇝x N ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |- lift #|Γ''| #|Γ'| M ⇝x* lift #|Γ''| #|Γ'| N.
Proof.
  move=> hΣ hM h; rw !lift_rename.
  exact: red1x_rename hΣ (weakening_renaming _ Γ Γ' Γ'') hM h.
Qed.

(** As [PCUICWeakeningConv.weakening_red]. *)
Lemma weakening_redx (Σ : global_env_ext) {wfΣ : wf Σ} P Γ Γ' Γ'' M N :
  rew_env Σ -> on_ctx_free_vars P (Γ ,,, Γ') -> on_free_vars P M ->
  Σ ;;; Γ ,,, Γ' |- M ⇝x* N ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |- lift #|Γ''| #|Γ'| M ⇝x* lift #|Γ''| #|Γ'| N.
Proof.
  move=> hΣ hΓ hM h; rw !lift_rename.
  exact: redx_rename hΣ (weakening_renaming _ Γ Γ' Γ'') hΓ hM h.
Qed.

(** ** Reductions inside [ws_cumul_pb_x] *)

(** As [PCUICWellScopedCumulativity.red_ws_cumul_pb_left]. *)
Lemma redx_ws_cumul_pb_x_left (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ t v u :
  Σ ;;; Γ |- t ⇝x* v -> is_open_term Γ t ->
  ws_cumul_pb_x pb Σ Γ v u -> ws_cumul_pb_x pb Σ Γ t u.
Proof.
  elim=> [x y r|x|x y z r1 ih1 _ ih2] hx hw //.
  - have [hΓ hy hu] := ws_x_open _ _ _ _ hw.
    exact: wsx_red_l hΓ hx hu hy r hw.
  - have [hΓ _ _] := ws_x_open _ _ _ _ hw.
    exact: ih1 hx (ih2 (redx_open HR Σ Γ x y hΓ hx r1) hw).
Qed.

(** As [PCUICWellScopedCumulativity.red_ws_cumul_pb_right]. *)
Lemma redx_ws_cumul_pb_x_right (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ t u v :
  Σ ;;; Γ |- u ⇝x* v -> is_open_term Γ u ->
  ws_cumul_pb_x pb Σ Γ t v -> ws_cumul_pb_x pb Σ Γ t u.
Proof.
  elim=> [x y r|x|x y z r1 ih1 _ ih2] hx hw //.
  - have [hΓ ht hy] := ws_x_open _ _ _ _ hw.
    exact: wsx_red_r hΓ ht hx hy hw r.
  - have [hΓ _ _] := ws_x_open _ _ _ _ hw.
    exact: ih1 hx (ih2 (redx_open HR Σ Γ x y hΓ hx r1) hw).
Qed.

(** ** Renaming and weakening of [ws_cumul_pb_x] *)

Lemma ws_cumul_pb_x_rename (Σ : global_env_ext) {wfΣ : wf Σ} pb P Γ Δ f t u :
  let sP := shiftnP #|Γ| P in
  rew_env Σ -> urenaming sP Γ Δ f -> is_closed_context Δ ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Δ (rename f t) (rename f u).
Proof.
  move=> sP hΣ hf hΔ.
  have ho x : is_closed_context Γ -> is_open_term Γ x -> is_open_term Δ (rename f x).
  { by move=> hΓ hx; exact: urename_is_open_term hf hΓ hΔ hx. }
  have hP x : is_open_term Γ x -> on_free_vars sP x.
  { by apply: on_free_vars_impl => i; rw /sP /shiftnP => /orP[->|]. }
  elim=> {t u} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ ih|t u v hΓ ht hu hv _ ih r].
  - by apply: wsx_compare; [|exact: ho|exact: ho|exact: eq_term_upto_univ_rename].
  - apply: redx_ws_cumul_pb_x_left (ho _ hΓ ht) ih.
    exact: red1x_rename hΣ hf (hP _ ht) r.
  - apply: redx_ws_cumul_pb_x_right (ho _ hΓ hu) ih.
    exact: red1x_rename hΣ hf (hP _ hu) r.
Qed.

(** As [PCUICConversion.weakening_ws_cumul_pb]. *)
Lemma weakening_ws_cumul_pb_x (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Γ' Γ'' M N :
  rew_env Σ -> ws_cumul_pb_x pb Σ (Γ ,,, Γ') M N -> is_closed_context (Γ ,,, Γ'') ->
  ws_cumul_pb_x pb Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
    (lift #|Γ''| #|Γ'| M) (lift #|Γ''| #|Γ'| N).
Proof.
  move=> hΣ h hΓ''; have [hΓ _ _] := ws_x_open _ _ _ _ h.
  rw !lift_rename.
  apply: (ws_cumul_pb_x_rename Σ pb xpred0 _ _ _ _ _ hΣ _ _ h).
  - exact: weakening_renaming.
  - exact: is_closed_context_lift.
Qed.

End Rename.

(** The former hypothesis [rmb_weakening_ws_cumul]. *)
Lemma rmb_weakening_ws_cumul_proof `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ Γ' Γ'' M N :
  rew_env Σ -> ws_cumul_pb_x pb Σ (Γ ,,, Γ') M N -> is_closed_context (Γ ,,, Γ'') ->
  ws_cumul_pb_x pb Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
    (lift #|Γ''| #|Γ'| M) (lift #|Γ''| #|Γ'| N).
Proof. exact: weakening_ws_cumul_pb_x. Qed.

(** ** Induction on [cumulSpecx] with hypotheses on the nested premises

    [cumulSpecx] is declared without elimination schemes (as
    [cumulSpec0], whose [cumulSpec0_rect] carries [All2_dep] hypotheses);
    this principle gives, for each premise, the derivation and the
    property ([P'], as [RewPar.prew_rect_all]), inside the nested
    structures ([All2], [cumul_predicate], [cumul_branches],
    [cumul_mfixpoint], [onPrims]). *)

Section CumulInd.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext)
  (P : context -> conv_pb -> term -> term -> Type).
Let P' Γ pb t u := (Σ ;;; Γ ⊢ t ≤x[pb] u × P Γ pb t u)%type.

Hypothesis Htrans : forall Γ pb t u v, is_closed_context Γ -> is_open_term Γ u ->
  P' Γ pb t u -> P' Γ pb u v -> P Γ pb t v.
Hypothesis Hsym : forall Γ pb t u, P' Γ Conv t u -> P Γ pb u t.
Hypothesis Hrefl : forall Γ pb t, P Γ pb t t.
Hypothesis Hind : forall Γ pb i u u' args args', cumul_Ind_univ Σ pb i #|args| u u' ->
  All2 (P' Γ Conv) args args' -> P Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args').
Hypothesis Hconstruct : forall Γ pb i k u u' args args',
  cumul_Construct_univ Σ pb i k #|args| u u' -> All2 (P' Γ Conv) args args' ->
  P Γ pb (mkApps (tConstruct i k u) args) (mkApps (tConstruct i k u') args').
Hypothesis Hsort : forall Γ pb s s', compare_sort Σ pb s s' -> P Γ pb (tSort s) (tSort s').
Hypothesis Hconst : forall Γ pb c u u', cmp_universe_instance (compare_universe Σ Conv) u u' ->
  P Γ pb (tConst c u) (tConst c u').
Hypothesis Hevar : forall Γ pb e args args', All2 (P' Γ Conv) args args' ->
  P Γ pb (tEvar e args) (tEvar e args').
Hypothesis Happ : forall Γ pb t t' u u', P' Γ pb t t' -> P' Γ Conv u u' ->
  P Γ pb (tApp t u) (tApp t' u').
Hypothesis Hlambda : forall Γ pb na na' ty ty' t t', eq_binder_annot na na' ->
  P' Γ Conv ty ty' -> P' (Γ ,, vass na ty) Conv t t' ->
  P Γ pb (tLambda na ty t) (tLambda na' ty' t').
Hypothesis Hprod : forall Γ pb na na' a a' b b', eq_binder_annot na na' ->
  P' Γ Conv a a' -> P' (Γ ,, vass na a) pb b b' -> P Γ pb (tProd na a b) (tProd na' a' b').
Hypothesis Hletin : forall Γ pb na na' t t' ty ty' u u', eq_binder_annot na na' ->
  P' Γ Conv t t' -> P' Γ Conv ty ty' -> P' (Γ ,, vdef na t ty) Conv u u' ->
  P Γ pb (tLetIn na t ty u) (tLetIn na' t' ty' u').
Hypothesis Hcase : forall Γ pb indn p p' c c' brs brs',
  cumul_predicate (fun Γ t u => P' Γ Conv t u) (compare_universe Σ Conv) Γ p p' ->
  P' Γ Conv c c' ->
  cumul_branches (fun Γ t u => P' Γ Conv t u) Γ p brs brs' ->
  P Γ pb (tCase indn p c brs) (tCase indn p' c' brs').
Hypothesis Hproj : forall Γ pb p c c', P' Γ Conv c c' -> P Γ pb (tProj p c) (tProj p c').
Hypothesis Hfix : forall Γ pb mfix mfix' idx,
  cumul_mfixpoint (fun Γ t u => P' Γ Conv t u) Γ mfix mfix' ->
  P Γ pb (tFix mfix idx) (tFix mfix' idx).
Hypothesis Hcofix : forall Γ pb mfix mfix' idx,
  cumul_mfixpoint (fun Γ t u => P' Γ Conv t u) Γ mfix mfix' ->
  P Γ pb (tCoFix mfix idx) (tCoFix mfix' idx).
Hypothesis Hprim : forall Γ pb p p', onPrims (P' Γ Conv) (compare_universe Σ Conv) p p' ->
  P Γ pb (tPrim p) (tPrim p').
Hypothesis Hbeta : forall Γ pb na t b a, P Γ pb (tApp (tLambda na t b) a) (b {0 := a}).
Hypothesis Hzeta : forall Γ pb na b t b', P Γ pb (tLetIn na b t b') (b' {0 := b}).
Hypothesis Hrel : forall Γ pb i body, option_map decl_body (nth_error Γ i) = Some (Some body) ->
  P Γ pb (tRel i) (lift0 (S i) body).
Hypothesis Hiota : forall Γ pb ci c u args p brs br, nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  P Γ pb (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
    (iota_red ci.(ci_npar) p args br).
Hypothesis Hfixr : forall Γ pb mfix idx args narg fn, unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true -> P Γ pb (mkApps (tFix mfix idx) args) (mkApps fn args).
Hypothesis Hcofix_case : forall Γ pb ip p mfix idx args narg fn brs,
  unfold_cofix mfix idx = Some (narg, fn) ->
  P Γ pb (tCase ip p (mkApps (tCoFix mfix idx) args) brs) (tCase ip p (mkApps fn args) brs).
Hypothesis Hcofix_proj : forall Γ pb p mfix idx args narg fn,
  unfold_cofix mfix idx = Some (narg, fn) ->
  P Γ pb (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args)).
Hypothesis Hdelta : forall Γ pb c decl body, declared_constant Σ c decl -> forall u,
  decl.(cst_body) = Some body -> P Γ pb (tConst c u) body@[u].
Hypothesis Hprojr : forall Γ pb p args u arg,
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  P Γ pb (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg.
Hypothesis Hrew : forall Γ pb t u, rew_step Σ t u -> P Γ pb t u.

Lemma cumulSpecx_rect_all Γ pb t u : Σ ;;; Γ ⊢ t ≤x[pb] u -> P Γ pb t u.
Proof.
  move: Γ pb t u; fix aux 5 => Γ pb t u [].
  - by move=> t0 u0 v hΓ hu h1 h2; apply: Htrans hΓ hu (h1, aux _ _ _ _ h1) (h2, aux _ _ _ _ h2).
  - by move=> t0 u0 h; apply: Hsym (h, aux _ _ _ _ h).
  - by move=> t0; apply: Hrefl.
  - move=> i u0 u' args args' hu a; apply: (Hind _ _ _ _ _ _ _ hu).
    elim: a => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
  - move=> i k u0 u' args args' hu a; apply: (Hconstruct _ _ _ _ _ _ _ _ hu).
    elim: a => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
  - by move=> s s' h; apply: Hsort.
  - by move=> c u0 u' h; apply: Hconst.
  - move=> e args args' a; apply: Hevar.
    elim: a => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
  - by move=> t0 t' u0 u' h1 h2; apply: Happ; split => //; exact: aux.
  - by move=> na na' ty ty' t0 t' e h1 h2; apply: Hlambda => //; split => //; exact: aux.
  - by move=> na na' a a' b b' e h1 h2; apply: Hprod => //; split => //; exact: aux.
  - by move=> na na' t0 t' ty ty' u0 u' e h1 h2 h3; apply: Hletin => //; split => //; exact: aux.
  - move=> indn p p' c c' brs brs' [hpar [hu [hctx hret]]] hc hbrs.
    apply: Hcase; try (split => //; exact: aux).
    + split; last by split => //; split => //; split => //; exact: aux.
      elim: hpar => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
    + elim: hbrs => [|x y l l' [e r] rs ih]; constructor => //.
      by split => //; split => //; exact: aux.
  - by move=> p c c' h; apply: Hproj; split => //; exact: aux.
  - move=> mfix mfix' idx; rw /cumul_mfixpoint => a; apply: Hfix; move: a.
    rw /cumul_mfixpoint; move: (fix_context mfix) => Δ a.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> mfix mfix' idx; rw /cumul_mfixpoint => a; apply: Hcofix; move: a.
    rw /cumul_mfixpoint; move: (fix_context mfix) => Δ a.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> p p' h; apply: Hprim.
    case: h => [i|f|s|a a' hu hd ht hv]; constructor => //; try (split => //; exact: aux).
    elim: hv => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
  - by move=> *; apply: Hbeta.
  - by move=> *; apply: Hzeta.
  - by move=> i body h; apply: Hrel.
  - by move=> ci c u0 args p brs br h1 h2; apply: Hiota.
  - by move=> mfix idx args narg fn h1 h2; apply: Hfixr h1 h2.
  - by move=> ip p mfix idx args narg fn brs h; apply: Hcofix_case h.
  - by move=> p mfix idx args narg fn h; apply: Hcofix_proj h.
  - by move=> c decl body hd u0 hb; apply: Hdelta hd u0 hb.
  - by move=> p args u0 arg h; apply: Hprojr.
  - by move=> t0 u0 h; apply: Hrew.
Qed.

End CumulInd.
