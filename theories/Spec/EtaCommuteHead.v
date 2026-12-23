(** * Root steps of the extended reduction against parallel eta

    A step at the root of a term ([EtaCommuteView.head1]: MetaRocq's head
    rules; a rule step; an auxiliary rule step) and a parallel eta step
    from the same term close with one parallel eta step and the erased
    system ([commP]). MetaRocq's head rules: the redex is kept by parallel
    eta ([peta_mkApps_inv]) and the reducts are related
    ([EtaConfl.peta_subst_proof], [peta_iota_red], [peta_unfold_fix]); for
    beta, the lambda may be an eta-redex [λx. (lift0 1 s) x] contracted by
    parallel eta: both sides then give [s a] ([h_beta_peta]). Rule steps:
    [EtaDefs.re_peta]; an auxiliary rule step [t ⇝ λy. r] is replayed on
    the parallel reduct ([eta_rule_peta]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewParConfl EtaDefs EtaBasic EtaConfl
     EtaPattern EtaCommuteView EtaCommutePeta.
Import ListNotations.

Set Default Goal Selector "!".

Section Head.
Context {R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).
Context (Σ : global_env) (HΣ : rew_env Σ).

(** The conclusion of the commutation. *)
Definition commP (Δ : context) (u0 v : term) : Type :=
  ∑ w, peta (erase_dom u0) w × xers Σ Δ v w.

Lemma xers_red1 Δ v u : red1 Σ Δ v u -> xers Σ Δ v (erase_dom u).
Proof.
  by move=> h; apply: rt_step; exists u; split => //; apply: (@red1x_red1 (rew_rules_plus R)).
Qed.

Lemma xers_rew Δ v u : @rew_step (rew_rules_plus R) Σ v u -> xers Σ Δ v (erase_dom u).
Proof.
  by move=> h; apply: rt_step; exists u; split => //; apply: (@red1x_rew (rew_rules_plus R)).
Qed.

Lemma commP_red1 Δ u0 v u : peta u0 u -> red1 Σ Δ v u -> commP Δ u0 v.
Proof. move=> hp hr; exists (erase_dom u); split; [exact: peta_erase_dom|exact: xers_red1]. Qed.

(** ** Rule steps *)

Lemma eta_rule_peta t r t' : eta_rule Σ t r -> peta t t' ->
  ∑ r', eta_rule Σ t' r' × peta (erase_dom r) (erase_dom r').
Proof.
  move=> h; elim: h t' => {t r} [na D t r hr|na D t r _ ih] t' ht.
  - have hp : peta (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 t') (tRel 0)).
    { by apply: peta_app; [exact: peta_lift_proof|constructor]. }
    have [kn [ui [args e]]] := rew_step_lhs HR Σ _ _ HΣ hr.
    rw e in hr hp; have [args' [e' ha]] := peta_mkApps_atom_inv (tConst kn ui) _ _ isT hp.
    have [u' [hr' hu]] := re_peta HE Σ kn ui args args' r HΣ hr ha.
    exists (tLambda na D u'); split; first by apply: er_rule; rw e'.
    by apply: peta_lambda; [constructor|exact: peta_erase_dom].
  - have hp : peta (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 t') (tRel 0)).
    { by apply: peta_app; [exact: peta_lift_proof|constructor]. }
    have [r' [hr' hu]] := ih _ hp.
    exists (tLambda na D r'); split; first exact: er_eta.
    by apply: peta_lambda => //; constructor.
Qed.

Lemma rew_peta Δ t u0 v : @rew_step (rew_rules_plus R) Σ t u0 -> peta t v -> commP Δ u0 v.
Proof.
  case=> [hr|hr] hp.
  - have [kn [ui [args e]]] := rew_step_lhs HR Σ _ _ HΣ hr.
    rw e in hr hp; have [args' [-> ha]] := peta_mkApps_atom_inv (tConst kn ui) _ _ isT hp.
    have [u' [hr' hu]] := re_peta HE Σ kn ui args args' u0 HΣ hr ha.
    exists (erase_dom u'); split; first exact: peta_erase_dom.
    by apply: xers_rew; left.
  - have [r' [hr' hu]] := eta_rule_peta _ _ _ hr hp.
    exists (erase_dom r'); split => //.
    by apply: xers_rew; right.
Qed.

(** ** MetaRocq's head rules *)

Lemma h_beta_peta Δ na A b a v : noevar b -> erased v ->
  peta (tApp (tLambda na A b) a) v -> commP Δ (b {0 := a}) v.
Proof.
  move=> hn hv hp; case: (peta_tApp_inv _ _ _ hp) hv => f' [a' [-> hf ha]] hv.
  case: (peta_tLambda_inv _ _ _ _ hf) => [[A' [b' [-> hA hb]]]|[s [-> hs]]].
  - apply: (commP_red1 _ _ _ (b' {0 := a'})); last exact: red_beta.
    by apply: peta_subst_proof => //; constructor.
  - exists (tApp f' a'); split; last exact: rt_refl.
    rw /= simpl_subst_k // lift0_p; rw /erased in hv; rw -{1}hv.
    exact: (peta_erase_dom (tApp s a) _ (peta_app _ _ _ _ hs ha)).
Qed.

Lemma h_zeta_peta Δ na d A b v : noevar b ->
  peta (tLetIn na d A b) v -> commP Δ (b {0 := d}) v.
Proof.
  move=> hn /peta_tLetIn_inv [d' [A' [b' [-> hd hA hb]]]].
  apply: (commP_red1 _ _ _ (b' {0 := d'})); last exact: red_zeta.
  by apply: peta_subst_proof => //; constructor.
Qed.

Lemma h_rel_peta Γ Δ i body v : peta_ctx Γ Δ ->
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  peta (tRel i) v -> commP Δ (lift0 (S i) body) v.
Proof.
  move=> hΓ hi hp; rw (peta_atom_inv _ _ hp isT).
  move: hi; case E: (nth_error Γ i) => [d|] //= [hb].
  have [d' [E' hd]] := All2_nth_error_Some _ _ hΓ E.
  move: hd; rw /peta_decl hb; case hb': (decl_body d') => [b'|] // hp'.
  apply: (commP_red1 _ _ _ (lift0 (S i) b')); first exact: peta_lift_proof.
  by apply: red_rel; rw E' /= hb'.
Qed.

Lemma h_iota_peta Δ ci c u args p brs br v :
  noevar (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs) ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  peta (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs) v ->
  commP Δ (iota_red ci.(ci_npar) p args br) v.
Proof.
  move=> /= /andP[/andP[/andP[/andP[hnp _] _] _] hnb] hbr hl
    /peta_tCase_inv [p' [c' [brs' [-> hp [hu _] [_ hc] hbrs]]]].
  have [args' [-> ha]] := peta_mkApps_atom_inv (tConstruct ci.(ci_ind) c u) _ _ isT hc.
  have [[bc' bb'] [hbr' [/= ebc hb]]] := All2_nth_error_Some _ _ hbrs hbr.
  have /andP[hnc hnbb] := forallb_nth_error_some _ _ _ _ hnb hbr.
  apply: (commP_red1 _ _ _ (iota_red ci.(ci_npar) p' args' {| bcontext := bc'; bbody := bb' |})).
  - exact: peta_iota_red.
  - apply: head1_red1; apply: h_iota => //.
    by rw -(All2_length ha) hl /= -ebc.
Qed.

Lemma h_fix_peta Δ mfix idx args narg fn v :
  noevar (mkApps (tFix mfix idx) args) ->
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args = true ->
  peta (mkApps (tFix mfix idx) args) v -> commP Δ (mkApps fn args) v.
Proof.
  rw noevar_mkApps => /andP[hm _] hu hc /peta_mkApps_fix_inv [mfix' [args' [-> hm' ha]]].
  have [fn' [hu' hf]] := peta_unfold_fix _ _ _ _ _ hm' hm hu.
  apply: (commP_red1 _ _ _ (mkApps fn' args')); first exact: peta_mkApps.
  by apply: head1_red1; apply: h_fix hu' _; apply: peta_is_constructor ha hc.
Qed.

Lemma h_cofix_case_peta Δ ip p mfix idx args narg fn brs v :
  noevar (tCase ip p (mkApps (tCoFix mfix idx) args) brs) ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  peta (tCase ip p (mkApps (tCoFix mfix idx) args) brs) v ->
  commP Δ (tCase ip p (mkApps fn args) brs) v.
Proof.
  move=> /= /andP[/andP[_ hn] _]; move: hn; rw noevar_mkApps => /andP[hm _] hu
    /peta_tCase_inv [p' [c' [brs' [-> hp [hu' hctx] [hr hc] hbrs]]]].
  have [mfix' [args' [-> hm' ha]]] := peta_mkApps_cofix_inv _ _ _ _ hc.
  have [fn' [hu2 hf]] := peta_unfold_cofix _ _ _ _ _ hm' hm hu.
  apply: (commP_red1 _ _ _ (tCase ip p' (mkApps fn' args') brs')).
  - by apply: peta_case => //; exact: peta_mkApps.
  - by apply: head1_red1; apply: h_cofix_case hu2.
Qed.

Lemma h_cofix_proj_peta Δ p mfix idx args narg fn v :
  noevar (tProj p (mkApps (tCoFix mfix idx) args)) ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  peta (tProj p (mkApps (tCoFix mfix idx) args)) v ->
  commP Δ (tProj p (mkApps fn args)) v.
Proof.
  rw /= noevar_mkApps => /andP[hm _] hu /peta_tProj_inv [c' [-> hc]].
  have [mfix' [args' [-> hm' ha]]] := peta_mkApps_cofix_inv _ _ _ _ hc.
  have [fn' [hu2 hf]] := peta_unfold_cofix _ _ _ _ _ hm' hm hu.
  apply: (commP_red1 _ _ _ (tProj p (mkApps fn' args'))).
  - by apply: peta_proj; exact: peta_mkApps.
  - by apply: head1_red1; apply: h_cofix_proj hu2.
Qed.

Lemma h_delta_peta Δ c decl body u v :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  peta (tConst c u) v -> commP Δ (subst_instance u body) v.
Proof.
  move=> hd hb hp; rw (peta_atom_inv _ _ hp isT).
  apply: (commP_red1 _ _ _ (subst_instance u body)); first exact: peta_refl.
  by apply: head1_red1; apply: h_delta hb.
Qed.

Lemma h_proj_peta Δ p args u arg v :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  peta (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) v -> commP Δ arg v.
Proof.
  move=> ha /peta_tProj_inv [c' [-> hc]].
  have [args' [-> ha']] := peta_mkApps_atom_inv (tConstruct p.(proj_ind) 0 u) _ _ isT hc.
  have [arg' [ha2 hp]] := All2_nth_error_Some _ _ ha' ha.
  apply: (commP_red1 _ _ _ arg') => //.
  by apply: head1_red1; apply: h_proj.
Qed.

Lemma head1_peta Γ Δ t u0 v : peta_ctx Γ Δ -> noevar t -> erased v ->
  head1 Σ Γ t u0 -> peta t v -> commP Δ u0 v.
Proof.
  move=> hΓ hn hv h; move: h hn; case.
  - move=> na A b a /= /andP[/andP[_ hb] _]; exact: h_beta_peta.
  - move=> na d A b /= /andP[_ hb]; exact: h_zeta_peta.
  - by move=> i body hi _; apply: h_rel_peta hΓ hi.
  - by move=> ci c u args p brs br hbr hl hn; apply: h_iota_peta hn hbr hl.
  - by move=> mfix idx args narg fn hu hc hn; apply: h_fix_peta hn hu hc.
  - by move=> ip p mfix idx args narg fn brs hu hn; apply: h_cofix_case_peta hn hu.
  - by move=> p mfix idx args narg fn hu hn; apply: h_cofix_proj_peta hn hu.
  - by move=> c decl body hd u hb _; apply: h_delta_peta hd hb.
  - by move=> p args u arg ha _; apply: h_proj_peta ha.
Qed.

End Head.
