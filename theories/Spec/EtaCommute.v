(** * Extended steps and parallel eta commute

    On erased terms without existential variables, scoped as far as
    [on_free_vars xpredT] goes, a step of the erased extended reduction
    ([EtaDefs.xer1]: an [R⁺] step followed by the domain erasure) and a
    parallel eta step close with one parallel eta step and the erased
    extended reduction ([xer1_peta_proof]).

    The proof is by induction on the size of the term ([xer_peta_size]),
    on the one-level view of the step ([EtaCommuteView.red1x_view]):
    - a step at the root: [EtaCommuteHead.head1_peta] and
      [EtaCommuteHead.rew_peta];
    - a step under a stack entry: the parallel reduct is the same entry
      ([EtaCommuteHole.peta_fill_hole_inv]) and the induction hypothesis
      applies to the hole, in contexts related by [peta] on their
      let-bodies; a step in a lambda domain is impossible ([eta_dom] has
      no step, [no_step_tVar]);
    - a step in the body of an eta-redex [λx. (lift0 1 g) x] whose
      parallel reduct contracts it ([eta_peta]): the step comes from a
      step of [g] ([eta_inner]), by the strengthening of
      [EtaCommuteStr.red1xp_strengthen] for a step of [lift0 1 g] (also
      for a fixpoint step of the whole application, whose recursive
      argument is in [g], [fix_app_tRel0]); by the auxiliary rules for a
      rule step ([EtaDefs.er_rule], [EtaDefs.er_eta]); or it is a beta
      step, which gives [g] back up to the erasure. Then the induction
      hypothesis applies to [g].

    The scoping hypothesis is needed: [lift] does not touch the contexts
    of a [tCase] ([pcontext], [bcontext]), so a step in the return clause
    of a lifted [tCase] whose context is not closed by the parameters is
    not the lift of a step (see EtaCommuteStr.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICSigmaCalculus PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICCases
     PCUICSize PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewParConfl ConvEtaWeak EtaDefs EtaBasic
     EtaConfl EtaCommuteView EtaCommuteStr EtaCommutePeta EtaCommuteHole EtaCommuteHead.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Applications *)

Lemma lift_mkApps_tConst_inv n k t kn ui l :
  lift n k t = mkApps (tConst kn ui) l -> ∑ l', t = mkApps (tConst kn ui) l'.
Proof.
  elim/(@rev_ind term): l t => [|a l ih] t /=.
  - by case: t => //= kn' ui' [-> ->]; exists [].
  - rw mkApps_app /=; case: t => //= f a' [/ih [l' ->] _].
    by exists (l' ++ [a']); rw mkApps_app.
Qed.

Lemma tApp_mkApps_tConst_inv f a kn ui args :
  tApp f a = mkApps (tConst kn ui) args ->
  ∑ args0, (args = args0 ++ [a]) × (f = mkApps (tConst kn ui) args0).
Proof.
  elim/(@rev_ind term): args => // x l _; rw mkApps_app /= => -[-> ->].
  by exists l.
Qed.

(** A fixpoint step at an application to [tRel 0] is a fixpoint step of
    the function: [tRel 0] is not a constructor. *)
Lemma fix_app_tRel0 mfix idx args narg fn g :
  mkApps (tFix mfix idx) args = tApp g (tRel 0) -> is_constructor narg args ->
  ∑ args0, [× g = mkApps (tFix mfix idx) args0, is_constructor narg args0 &
    mkApps fn args = tApp (mkApps fn args0) (tRel 0)].
Proof.
  elim/(@rev_ind term): args => // a args0 _; rw mkApps_app /= => -[<- ->] hc.
  exists args0; split => //; last by rw mkApps_app.
  move: hc; rw /is_constructor; case: (Nat.ltb_spec narg #|args0|) => hl.
  - by rw nth_error_app_lt.
  - by rw nth_error_app_ge //; case: (narg - #|args0|) => [|[|k]].
Qed.

Section Main.
Context {R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).
Context (Σ : global_env) {wfΣ : wf Σ} (HΣ : rew_env Σ).

(** ** Terms without steps *)

Lemma eta_rule_lhs t r : eta_rule Σ t r -> ∑ kn ui args, t = mkApps (tConst kn ui) args.
Proof.
  elim=> {t r} [na D t r hr|na D t r _ [kn [ui [args e]]]].
  - have [kn [ui [args e]]] := rew_step_lhs HR Σ _ _ HΣ hr.
    have [args0 [_ e0]] := tApp_mkApps_tConst_inv _ _ _ _ _ e.
    have [l' ->] := lift_mkApps_tConst_inv _ _ _ _ _ _ e0.
    by exists kn, ui, l'.
  - have [args0 [_ e0]] := tApp_mkApps_tConst_inv _ _ _ _ _ e.
    have [l' ->] := lift_mkApps_tConst_inv _ _ _ _ _ _ e0.
    by exists kn, ui, l'.
Qed.

Lemma rew_plus_lhs t u : @rew_step (rew_rules_plus R) Σ t u ->
  ∑ kn ui args, t = mkApps (tConst kn ui) args.
Proof. by case=> h; [exact: rew_step_lhs HR Σ _ _ HΣ h|exact: eta_rule_lhs h]. Qed.

Lemma no_step_tVar Γ i u : red1xp Σ Γ (tVar i) u -> False.
Proof.
  move E: (tVar i) => t h; case: (@red1x_view (rew_rules_plus R) Σ Γ t u h) E.
  - move=> t0 u0; case=> //.
    move=> mfix idx args narg fn _ _ /(f_equal decompose_app); rw decompose_app_mkApps //.
  - move=> t0 u0 /rew_plus_lhs [kn [ui [args ->]]] /(f_equal decompose_app).
    by rw decompose_app_mkApps.
  - by [].
  - by move=> se t0 u0 _; case: se.
Qed.

Lemma no_step_rel0 Γ na A u : red1xp Σ (Γ ,,, [vass na A]) (tRel 0) u -> False.
Proof.
  move E: (tRel 0) => t h; case: (@red1x_view (rew_rules_plus R) Σ _ t u h) E.
  - move=> t0 u0; case=> //.
    + by move=> i body hb [ei]; subst i.
    + move=> mfix idx args narg fn _ _ /(f_equal decompose_app).
      by rw decompose_app_mkApps.
  - move=> t0 u0 /rew_plus_lhs [kn [ui [args ->]]] /(f_equal decompose_app).
    by rw decompose_app_mkApps.
  - by [].
  - by move=> se t0 u0 _; case: se.
Qed.

(** ** The body of an eta-redex *)

(** A step in the body of an eta-redex [λx. (lift0 1 g) x]: a beta step
    gives [g] back up to the erasure; otherwise it comes from a step of
    [g], up to the erasure. *)
Lemma eta_inner Γ na A g u1 :
  red1xp Σ (Γ ,,, [vass na A]) (tApp (lift0 1 g) (tRel 0)) u1 ->
  on_free_vars xpredT g -> noevar g -> erased g ->
  ((erase_dom (tLambda na A u1) = g) + red1xp Σ Γ g (tLambda na A u1)) +
  ∑ g2, red1xp Σ Γ g g2 × erase_dom u1 = tApp (lift0 1 (erase_dom g2)) (tRel 0).
Proof.
  move=> h ho hn he.
  have hstr y : red1xp Σ (Γ ,,, [vass na A]) (lift0 1 g) y ->
    ∑ g2, red1xp Σ Γ g g2 × erase_dom (tApp y (tRel 0)) = tApp (lift0 1 (erase_dom g2)) (tRel 0).
  { move=> hy.
    have [g2 [hg2 ey]] := red1xp_strengthen HR Σ _ _ _ hy Γ [vass na A] [] g erefl erefl ho hn.
    by exists g2; split => //=; rw ey. }
  move E: (tApp (lift0 1 g) (tRel 0)) h => t h.
  case: (@red1x_view (rew_rules_plus R) Σ _ t u1 h) E.
  - move=> t0 u0; case=> //.
    + move=> na0 t1 b a [eg <-].
      case: g eg he ho hn hstr => //= na1 A1 b1 [_ _ <-] he _ _ _.
      left; left.
      rw /subst1 subst_reli_lift_id // lift0_id; exact: he.
    + move=> mfix idx args narg fn hu hc /esym E.
      have [args0 [eg hc0 efn]] := fix_app_tRel0 _ _ _ _ fn _ E hc.
      right; rw efn; apply: hstr; rw eg.
      by apply: red1x_red1; apply: head1_red1; apply: h_fix hu hc0.
  - move=> t0 u0 [hr|hr] et; subst t0; left; right.
    all: apply: (@red1x_rew (rew_rules_plus R)); right.
    + exact: er_rule hr.
    + exact: er_eta hr.
  - by [].
  - move=> se x y hxy; case: se hxy => //=.
    + move=> v hxy [ex ev]; subst x v; right.
      have [g2 [hg2 e]] := hstr _ hxy.
      by exists g2; split.
    + by move=> u hxy [_ ex]; subst x; case: (no_step_rel0 _ _ _ _ hxy).
    + by move=> mfix idx args hxy [_ ex]; subst x; case: (no_step_rel0 _ _ _ _ hxy).
    + by move=> mfix idx args hxy [_ ex]; subst x; case: (no_step_rel0 _ _ _ _ hxy).
Qed.

(** The property proved by induction. *)
Definition MP (t : term) : Type :=
  forall Γ Δ u0 v, peta_ctx Γ Δ -> erased t -> noevar t -> on_free_vars xpredT t ->
    red1xp Σ Γ t u0 -> peta t v -> commP Σ Δ u0 v.

Lemma eta_peta Γ Δ na A g u1 v : MP g -> peta_ctx Γ Δ ->
  erased (tLambda na A (tApp (lift0 1 g) (tRel 0))) ->
  noevar (tLambda na A (tApp (lift0 1 g) (tRel 0))) ->
  on_free_vars xpredT (tLambda na A (tApp (lift0 1 g) (tRel 0))) ->
  red1xp Σ (Γ ,,, [vass na A]) (tApp (lift0 1 g) (tRel 0)) u1 -> peta g v ->
  commP Σ Δ (tLambda na A u1) v.
Proof.
  move=> ih hΓ he hn ho hr hp.
  have heg : erased g.
  { move: he; rw /erased /= erase_dom_lift => -[_ _ /lift_inj]; exact. }
  have hng : noevar g by move: hn => /= /andP[_ /andP[]]; rw noevar_lift.
  have hog : on_free_vars xpredT g.
  { move: ho => /= /andP[_ /andP[h _]]; exact: on_free_vars_lift01 h. }
  case: (eta_inner _ _ _ _ _ hr hog hng heg) => [[e|hg2]|[g2 [hg2 e]]].
  - by exists v; split; [rw e|exact: rt_refl].
  - exact: ih hΓ heg hng hog hg2 hp.
  - have [w [hw hx]] := ih _ _ _ _ hΓ heg hng hog hg2 hp.
    by exists w; split => //=; rw e; constructor.
Qed.

Lemma xer_peta_size n t : size t < n -> MP t.
Proof.
  elim: n t => [|n ih] t hs; first lia.
  move=> Γ Δ u0 v hΓ he hn ho hr hp.
  have hv := peta_erased _ _ hp he.
  move: hs he hn ho hp hv; case: (@red1x_view (rew_rules_plus R) Σ Γ t u0 hr) => {t u0 hr}.
  - move=> t u0 h _ _ hn _ hp hv; exact: head1_peta hΓ hn hv h hp.
  - move=> t u0 h _ _ _ _ hp _; exact: rew_peta HR HE Σ HΣ Δ _ _ _ h hp.
  - by [].
  - move=> se t1 u1 hr1 hs he hn ho hp hv.
    case hl: (is_lam_ty se).
    + (* a lambda domain: [eta_dom] has no step *)
      case: se hl hr1 he {hs hn ho hp} => // na b _ hr1 [_ eA _].
      by move: hr1; rw -eA /eta_dom => /no_step_tVar.
    + case: (peta_fill_hole_inv _ _ _ hn hl hp) =>
        [[na [A [g [es et hg]]]]|[v1 [se' [ev hv1 hframe hctx hl']]]].
      * (* the body of a contracted eta-redex *)
        subst se t1; apply: eta_peta hΓ he hn ho hr1 hg; apply: ih.
        move: hs => /=; rw size_lift; lia.
      * (* congruence *)
        subst v.
        have hs1 := size_fill_hole t1 se.
        have he1 := erased_fill_hole _ _ he hl.
        have hn1 := noevar_fill_hole _ _ hn.
        have [ho1 _ _] := on_free_vars_fill_hole _ _ _ ho.
        have {}ho1 : on_free_vars xpredT t1 by move: ho1; apply: on_free_vars_impl.
        have [w1 [hw1 hx1]] := ih t1 ltac:(lia) _ _ u1 v1 (peta_ctx_app _ _ _ _ hΓ hctx)
          he1 hn1 ho1 hr1 hv1.
        exists (fill_hole w1 se'); split.
        -- rw (erase_fill_hole _ _ u1 he hl); exact: hframe.
        -- apply: xers_fill_hole hx1 => z; exact: erase_fill_hole hv hl'.
Qed.

Lemma xer1_peta_gen Γ t u v :
  erased t -> noevar t -> on_free_vars xpredT t ->
  xer1 Σ Γ t u -> peta t v -> ∑ w, peta u w × xers Σ Γ v w.
Proof.
  move=> he hn ho [u0 [hr ->]] hp.
  exact: (xer_peta_size (S (size t)) t (ltac:(lia)) Γ Γ u0 v (peta_ctx_refl Γ) he hn ho hr hp).
Qed.

End Main.

Lemma xer1_peta_proof {R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (HE : rew_rules_eta R) (Σ : global_env) {wfΣ : wf Σ} Γ t u v :
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> erased t -> noevar t ->
  xer1 Σ Γ t u -> peta t v -> ∑ w, peta u w × xers Σ Γ v w.
Proof.
  move=> hΣ _ ho he hn; apply: (xer1_peta_gen HR HE Σ hΣ) => //.
  exact: on_free_vars_impl ho.
Qed.
