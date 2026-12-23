(** * Eta: from joinability back to the conversion with eta and rules

    [ejoin_convηx_proof] (the second half of J, see
    EtaInvFinal.v): two well-scoped terms without existential variable that are
    [ejoin]ed are related by [=ηx].
    - A term is related to its domain erasure ([convηx_erase_dom]): a
      lambda domain is replaced by eta-expanding with the new domain, then
      beta-reducing under it ([convηx_lambda_dom]); the annotations are
      changed by [convη_rel]. The arguments of an existential variable are
      no position of [=ηx]: the terms have none.
    - A step of the erased system is in [=ηx] ([red1xp_xp], [eta1_convηx],
      iterated in [xes_convηx]): an extended step, then the erasure of its
      reduct; an auxiliary rule
      ([EtaDefs.er_rule], [er_eta]) is an eta-expansion followed by a step
      under the lambda.
    - Equality up to universes at full application is in [=ηx]
      ([EtaJoinEq.compare_eta_convηx]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICPosition PCUICCases PCUICConversion PCUICClosed PCUICClosedTyp.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta ConvEtaWeak RewRules RewEvar RewMetaInv EtaDefs EtaBasic
     EtaConfl EtaCommuteView EtaCommuteStr EtaJoinCongr EtaJoinEq.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** A term and its domain erasure *)

Section Erase.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

(** Changing the domain of a lambda: eta-expand with the new domain, then
    beta-reduce under it. *)
Lemma convηx_lambda_dom Γ na A b na' A' :
  is_closed_context Γ -> is_open_term Γ (tLambda na A b) -> is_open_term Γ A' ->
  Σ ;;; Γ |- tLambda na A b =ηx tLambda na' A' b.
Proof.
  move=> hΓ hl hA'.
  have hmid : is_open_term Γ (tLambda na' A' (tApp (lift0 1 (tLambda na A b)) (tRel 0))).
  { rw /= hA' /=; have := is_open_term_lift1 Γ (vass na' A') _ hl.
    move=> h; have : on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) (lift0 1 (tLambda na A b)).
    { by rw -(on_free_vars_ext _ _ _ (shiftnP_S _ _)). }
    by move=> /= /andP[-> ->]. }
  apply: (convSpecηx_trans _ _ _ _ _ hΓ hmid).
  { apply: convηx_sym; apply: convηx_eta; exact: convη_eta. }
  apply: convSpecηx_Lambda_bd; apply: red1x_convSpecηx; apply: red1x_red1.
  rw /= -{2}(subst_rel0_lift_id 0 b); exact: red_beta.
Qed.

Definition EIH (x : term) : Type := forall Γ, is_closed_context Γ -> is_open_term Γ x ->
  noevar x -> Σ ;;; Γ |- x =ηx erase_dom x.

Lemma convηx_erase_dom_mfix Γ (mk : mfixpoint term -> term) mfix :
  (forall P m, on_free_vars P (mk m) =
     forallb (test_def (on_free_vars P) (on_free_vars (shiftnP #|m| P))) m) ->
  (forall m m', is_closed_context Γ -> is_open_term Γ (mk m) -> is_open_term Γ (mk m') ->
    All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηx d'.(dtype) &
     Σ ;;; Γ ,,, fix_context m |- d.(dbody) =ηx d'.(dbody)]) m m' ->
    Σ ;;; Γ |- mk m =ηx mk m') ->
  (forall m m', All2 relevance_def m m' -> Σ ;;; Γ |- mk m =ηx mk m') ->
  All (fun d => EIH d.(dtype) × EIH d.(dbody)) mfix ->
  is_closed_context Γ -> is_open_term Γ (mk mfix) -> forallb (test_def noevar noevar) mfix ->
  Σ ;;; Γ |- mk mfix =ηx mk (map (erase_def erase_dom) mfix).
Proof.
  move=> hfv hcong hrel hih hΓ hl hn.
  (* The intermediate fixpoint: erased types and bodies, the names kept. *)
  pose f d := {| dname := d.(dname); dtype := erase_dom d.(dtype); dbody := erase_dom d.(dbody);
                 rarg := d.(rarg) |}.
  have hl' := hl; rw hfv in hl'; have := forallb_All _ _ hl' => {}hl'.
  have hΓf : is_closed_context (Γ ,,, fix_context mfix).
  { rw on_free_vars_ctx_app hΓ /=; apply: on_free_vars_fix_context.
    by apply: (All_impl hl') => d /andP[h1 h2]; rw /test_def h1 /=. }
  have hop x : on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0)) x ->
      is_open_term (Γ ,,, fix_context mfix) x.
  { by move=> h; apply: open_app_ctx; rw fix_context_length. }
  have hopen g : (forall d, dtype (g d) = erase_dom (dtype d)) ->
      (forall d, dbody (g d) = erase_dom (dbody d)) -> is_open_term Γ (mk (map g mfix)).
  { move=> e1 e2; rw hfv length_map forallb_map; apply: All_forallb.
    apply: (All_impl hl') => d /andP[h1 h2].
    by rw /test_def e1 e2 (on_free_vars_erase_dom _ _ h1) (on_free_vars_erase_dom _ _ h2). }
  have hf := hopen f (fun _ => erefl) (fun _ => erefl).
  apply: (convSpecηx_trans _ _ _ (mk (map f mfix)) _ hΓ hf).
  - apply: hcong => //; apply: All2_map_right.
    apply: (All_All2 (All_mix hih (All_mix hl' (forallb_All _ _ hn))))
      => d [[ih1 ih2] [/andP[h1 h2] /andP[n1 n2]]].
    split => //=; [exact: ih1|exact: ih2 _ hΓf (hop _ h2) n2].
  - apply: hrel; apply: All2_map; apply: All2_refl => d; by split.
Qed.

Lemma convηx_erase_dom t : EIH t.
Proof.
  elim/term_forall_list_ind: t; rw /EIH.
  all: try by move=> *; exact: convSpecηx_refl.
  - by [].
  - move=> na A ihA B ihB Γ hΓ ht /andP[nA nB].
    have he := is_open_term_erase_dom _ _ ht.
    move: (ht) => /= /andP[hA hB].
    apply: convSpecηx_Prod => //; first exact: ihA.
    apply: ihB => //; [exact: closed_vass|exact: PCUICSR.is_open_term_snoc].
  - move=> na A ihA b ihb Γ hΓ ht /andP[nA nb].
    move: (ht) => /= /andP[hA hb].
    have hmid : is_open_term Γ (tLambda na A (erase_dom b)).
    { by rw /= hA /= on_free_vars_erase_dom. }
    apply: (convSpecηx_trans _ _ _ _ _ hΓ hmid).
    + apply: convSpecηx_Lambda_bd; apply: ihb => //; [exact: closed_vass|exact: PCUICSR.is_open_term_snoc].
    + exact: convηx_lambda_dom.
  - move=> na d ihd A ihA b ihb Γ hΓ ht /andP[/andP[nd nA] nb].
    have he := is_open_term_erase_dom _ _ ht.
    move: (ht) => /= /and3P[hd hA hb].
    apply: convSpecηx_LetIn => //; [exact: ihd|exact: ihA|].
    apply: ihb => //; [exact: closed_vdef|exact: PCUICSR.is_open_term_snoc].
  - move=> f a ihf iha Γ hΓ ht /andP[nf na].
    have he := is_open_term_erase_dom _ _ ht.
    move: (ht) => /= /andP[hf ha].
    apply: convSpecηx_App => //; [exact: ihf|exact: iha].
  - move=> ci [pars u ctx ret] [hpp [_ ihr]] c ihc brs hb Γ hΓ ht hn.
    have he := is_open_term_erase_dom _ _ ht.
    move: (ht) => /= /and5P[hpl hctxl hrl hcl hbl].
    move: hn => /= /andP[/andP[/andP[/andP[npl _] nr] nc] nb].
    have hctxΓ bctx : test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pars| bctx ->
        is_closed_context (Γ ,,, inst_case_context pars u bctx).
    { move=> h; rw on_free_vars_ctx_app hΓ /=; exact: on_free_vars_ctx_inst_case_context. }
    have hopc bctx x : on_free_vars (shiftnP #|bctx| (shiftnP #|Γ| xpred0)) x ->
        is_open_term (Γ ,,, inst_case_context pars u bctx) x.
    { by move=> h; apply: open_app_ctx; rw inst_case_context_length. }
    (* first the components, then the relevance *)
    apply: (convSpecηx_trans _ _ _ (tCase ci {| pparams := map erase_dom pars; puinst := u;
      pcontext := ctx; preturn := erase_dom ret |} (erase_dom c) (map_branches erase_dom id brs))
      _ hΓ he); last first.
    { apply: convηx_eta; apply: convη_rel; exact: relevance_Case. }
    apply: convSpecηx_Case => //=.
    + apply: All2_map_right.
      apply: (All_All2 (All_mix hpp (All_mix (forallb_All _ _ hpl) (forallb_All _ _ npl))))
        => x [ih [hx nx]]; exact: ih.
    + apply: ihr => //; [exact: hctxΓ|exact: hopc].
    + exact: ihc.
    + apply: All2_map_right.
      apply: (All_All2 (All_mix hb (All_mix (forallb_All _ _ hbl) (forallb_All _ _ nb))))
        => br [[_ ih] [/andP[hk hbb] /andP[_ nbb]]].
      split => //; apply: ih => //; [exact: hctxΓ|exact: hopc].
  - move=> pr c ihc Γ hΓ ht nc; apply: convSpecηx_Proj; exact: ihc.
  - move=> m idx hm Γ hΓ ht hn.
    apply: (convηx_erase_dom_mfix Γ (fun m => tFix m idx)) => //.
    + by move=> m1 m1' *; exact: convSpecηx_Fix.
    + by move=> m1 m1' h; apply: convηx_eta; apply: convη_rel; exact: relevance_Fix.
  - move=> m idx hm Γ hΓ ht hn.
    apply: (convηx_erase_dom_mfix Γ (fun m => tCoFix m idx)) => //.
    + by move=> m1 m1' *; exact: convSpecηx_CoFix.
    + by move=> m1 m1' h; apply: convηx_eta; apply: convη_rel; exact: relevance_CoFix.
  - move=> [? []] /=.
    1-3: by move=> *; exact: convSpecηx_refl.
    move=> a [ihty [ihd ihv]] Γ hΓ ht hn.
    have he := is_open_term_erase_dom Γ (tPrim (primArray; primArrayModel a)) ht.
    move: (ht) (hn); cbn => /andP[/andP[hvs hd] hty] /andP[/andP[nty nd] nvs].
    apply: convSpecηx_Array => //=.
    + exact: ihd.
    + exact: ihty.
    + apply: All2_map_right.
      apply: (All_All2 (All_mix ihv (All_mix (forallb_All _ _ hvs) (forallb_All _ _ nvs))))
        => x [ih [hx nx]]; exact: ih.
Qed.

End Erase.

(** ** Replacing the hole of a stack entry *)

Lemma open_fill_hole (Γ : context) t t' se :
  is_open_term Γ (fill_hole t se) -> is_open_term (Γ ,,, stack_entry_context se) t' ->
  is_open_term Γ (fill_hole t' se).
Proof.
  rw !is_open_term_closedn !closedn_fill_hole length_app => /andP[_ ->].
  by rw Nat.add_comm => ->.
Qed.

Lemma noevar_fill_hole_repl t t' se :
  noevar (fill_hole t se) -> noevar t' -> noevar (fill_hole t' se).
Proof.
  case: se => /=; intros; rw ?noevar_mkApps /= in H *; rtoProp; repeat split => //.
  1,2: by case: mfix H => [[m1 [na b ra|na ty ra]] m2] /=; rw !forallb_app /= /test_def /=;
    move=> H; rtoProp; repeat split.
  1-3: by case: p H H4 H3 => [p1 p2 u ctx ret|pars u ctx] /=; rw ?forallb_app /= => *; rtoProp.
  - by case: brs H1 => [[b1 [bc]] b2] /=; rw !forallb_app /= => *; rtoProp.
  - by [].
  - by move: H1; rw !forallb_app /= => /andP[-> /andP[_ ->]]; rw H0.
Qed.

Lemma noevar_fix_context_alt l :
  forallb (fun d => noevar d.2) l -> noevar_ctx (fix_context_alt l).
Proof.
  rw /fix_context_alt noevar_ctx_forallb forallb_rev /mapi => hl.
  suff : forall n, forallb (test_decl noevar)
    (mapi_rec (fun i d => vass d.1 (lift0 i d.2)) l n) by apply.
  elim: l hl => //= [[na ty] l ih] /andP[h hl] n.
  by rw /test_decl /= noevar_lift h ih.
Qed.

Lemma noevar_fill_hole_ctx t se :
  noevar (fill_hole t se) -> noevar_ctx (stack_entry_context se).
Proof.
  case: se => /=; intros; rw ?noevar_mkApps /= in H *; rtoProp => //.
  1,2: case: mfix H => [[m1 [na b ra|na ty ra]] m2] //= H; apply: noevar_fix_context_alt.
  1,2: move: H; rw !forallb_app /= !forallb_map /test_def /=;
    move=> /andP[h1 /andP[/andP[h2 _] h3]]; rw h2 /=; apply/andP; split;
    [move: h1|move: h3]; by apply: forallb_impl => x _ /andP[].
  - case: p H H3 H2 => [p1 p2 u ctx ret|pars u ctx] //= hp hc _.
    by apply: noevar_inst_case_context.
  - case: brs H0 => [[b1 [bc]] b2] /=; rw forallb_app /= => /andP[_ /andP[/andP[hc _] _]].
    by apply: noevar_inst_case_context.
  - by move: H; rw /test_decl /= => ->.
Qed.

(** ** A step of the erased system is in [=ηx] *)

Section Step.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (Σ : global_env_ext)
  {wfΣ : wf Σ}.

Definition XP (Γ : context) (t u : term) : Type :=
  is_closed_context Γ -> noevar_ctx Γ -> is_open_term Γ t -> noevar t ->
  [× is_open_term Γ (erase_dom u), noevar (erase_dom u) & Σ ;;; Γ |- t =ηx erase_dom u].

(** A step to a well-scoped term without existential variable, then the
    erasure of the reduct. *)
Lemma xp_of Γ t u :
  is_closed_context Γ -> is_open_term Γ u -> noevar u -> Σ ;;; Γ |- t =ηx u ->
  [× is_open_term Γ (erase_dom u), noevar (erase_dom u) & Σ ;;; Γ |- t =ηx erase_dom u].
Proof.
  move=> hΓ hu hn h; split; [exact: is_open_term_erase_dom|exact: noevar_erase_dom|].
  apply: (convSpecηx_trans _ _ _ _ _ hΓ hu h); exact: convηx_erase_dom.
Qed.

Lemma rule_xp Γ t u : rew_step Σ t u -> is_closed_context Γ -> is_open_term Γ t ->
  noevar t ->
  [× is_open_term Γ (erase_dom u), noevar (erase_dom u) & Σ ;;; Γ |- t =ηx erase_dom u].
Proof.
  move=> h hΓ ht hn; apply: xp_of => //.
  - exact: rr_on_free_vars HR _ _ _ _ h ht.
  - exact: rr_noevar HR _ _ _ h hn.
  - exact: convηx_rew.
Qed.

(** An auxiliary rule: eta-expand, then a step under the lambda. *)
Lemma eta_rule_xp t u : eta_rule Σ t u -> forall Γ, is_closed_context Γ ->
  is_open_term Γ t -> noevar t ->
  [× is_open_term Γ (erase_dom u), noevar (erase_dom u) & Σ ;;; Γ |- t =ηx erase_dom u].
Proof.
  have hx Γ t0 : is_closed_context Γ -> is_open_term Γ t0 -> noevar t0 ->
    [× is_closed_context (Γ ,, vass eta_ann eta_dom),
       is_open_term (Γ ,, vass eta_ann eta_dom) (tApp (lift0 1 t0) (tRel 0)) &
       noevar (tApp (lift0 1 t0) (tRel 0))].
  { move=> hΓ ht hn; split.
    - by rw on_free_vars_ctx_snoc hΓ.
    - by rw /= (is_open_term_lift1 Γ (vass eta_ann eta_dom) _ ht).
    - by rw /= noevar_lift hn. }
  have hl Γ x : is_open_term (Γ ,, vass eta_ann eta_dom) x ->
      is_open_term Γ (tLambda eta_ann eta_dom x).
  { by move=> hx'; rw /= -(on_free_vars_ext _ _ _ (shiftnP_S _ _)). }
  have wrap Γ t0 e : is_closed_context Γ -> is_open_term Γ t0 -> noevar t0 ->
      is_open_term (Γ ,, vass eta_ann eta_dom) e -> noevar e ->
      Σ ;;; Γ ,, vass eta_ann eta_dom |- tApp (lift0 1 t0) (tRel 0) =ηx e ->
      [× is_open_term Γ (tLambda eta_ann eta_dom e), noevar (tLambda eta_ann eta_dom e) &
         Σ ;;; Γ |- t0 =ηx tLambda eta_ann eta_dom e].
  { move=> hΓ ht hn he hne h.
    split; [exact: hl|by rw /= hne|].
    have [_ hx' _] := hx Γ t0 hΓ ht hn.
    apply: (convSpecηx_trans _ _ _ _ _ hΓ (hl _ _ hx')).
    - apply: convηx_sym; apply: convηx_eta; exact: convη_eta.
    - exact: convSpecηx_Lambda_bd. }
  elim=> {t u} [na D t r h|na D t r h ih] Γ hΓ ht hn; have [hΓ1 hx1 hn1] := hx Γ t hΓ ht hn.
  - have [he hne hc] := rule_xp _ _ _ h hΓ1 hx1 hn1; exact: wrap.
  - have [he hne hc] := ih _ hΓ1 hx1 hn1; exact: wrap.
Qed.

Lemma red1xp_xp Γ t u : red1xp Σ Γ t u -> XP Γ t u.
Proof.
  apply: (red1x_rect_se (R := rew_rules_plus R) Σ XP).
  - move=> Γ0 t0 u0 /head1_red1 h hΓ hΓe ht hn; apply: xp_of => //.
    + by apply: (red1_on_free_vars h ht); rw on_free_vars_ctx_on_ctx_free_vars.
    + exact: red1_noevar (RewMetaInv.wf_noevar_env (Σ := Σ)) hΓe hn h.
    + exact: red1x_convSpecηx (red1x_red1 _ _ _ _ h).
  - by move=> Γ0 t0 u0 [h|h] hΓ _ ht hn; [exact: rule_xp|exact: eta_rule_xp].
  - by move=> *.
  - move=> Γ0 se t0 u0 _ ih hΓ hΓe ht hn.
    have [ht' hctx _] := on_free_vars_fill_hole _ _ _ ht.
    have hΓ' : is_closed_context (Γ0 ,,, stack_entry_context se).
    { by rw on_free_vars_ctx_app hΓ hctx. }
    have hΓe' : noevar_ctx (Γ0 ,,, stack_entry_context se).
    { by rw noevar_ctx_app hΓe (noevar_fill_hole_ctx _ _ hn). }
    have [he hne hc] := ih hΓ' hΓe' (open_app_ctx _ _ _ ht') (noevar_fill_hole _ _ hn).
    rw -(erase_fill_hole_idem u0 se); apply: xp_of => //.
    + exact: open_fill_hole ht he.
    + exact: noevar_fill_hole_repl hn hne.
    + exact: convSpecηx_fill.
Qed.

Lemma eta1_convηx Γ t u : eta1 t u -> Σ ;;; Γ |- t =ηx u.
Proof.
  move=> h; apply: convηx_eta; elim: h Γ => [na A t0 Γ0|π t0 u0 _ ih Γ0].
  - exact: convη_eta.
  - exact: convη_ctx.
Qed.

Lemma xes_convηx Γ t u : xes Σ Γ t u -> is_closed_context Γ -> noevar_ctx Γ ->
  is_open_term Γ t -> noevar t ->
  [× is_open_term Γ u, noevar u & Σ ;;; Γ |- t =ηx u].
Proof.
  move=> h hΓ hΓe; elim: h => [x y [x0 y0 h|x0 y0 h]|x|x y z _ ih1 _ ih2] ht hn.
  - exact: red1xp_xp.
  - have hp := eta1_peta_proof _ _ h.
    split; [exact: peta_on_free_vars_proof hp ht|exact: peta_noevar_proof hp hn|].
    exact: eta1_convηx.
  - by split => //; exact: convSpecηx_refl.
  - have [hy ny c1] := ih1 ht hn; have [hz nz c2] := ih2 hy ny.
    split => //; exact: (convSpecηx_trans _ _ _ y _ hΓ hy).
Qed.

End Step.

(** ** J2 *)

Lemma ejoin_convηx_proof `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u :
  rew_env Σ -> is_closed_context Γ -> noevar_ctx Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar t -> noevar u -> ejoin Σ Γ t u -> Σ ;;; Γ |- t =ηx u.
Proof.
  move=> _ hΓ hΓe ht hu nt nu [v [w [h1 h2 hc]]].
  have [hv nv c1] := xes_convηx HR Σ _ _ _ h1 hΓ hΓe (is_open_term_erase_dom _ _ ht)
    (noevar_erase_dom _ nt).
  have [hw nw c2] := xes_convηx HR Σ _ _ _ h2 hΓ hΓe (is_open_term_erase_dom _ _ hu)
    (noevar_erase_dom _ nu).
  have cvw : Σ ;;; Γ |- v =ηx w by apply: compare_eta_convηx.
  (* t =ηx erase t =ηx v =ηx w =ηx erase u =ηx u *)
  apply: (convSpecηx_trans _ _ _ (erase_dom t) _ hΓ (is_open_term_erase_dom _ _ ht)).
  { exact: convηx_erase_dom. }
  apply: (convSpecηx_trans _ _ _ _ _ hΓ hv c1).
  apply: (convSpecηx_trans _ _ _ _ _ hΓ hw cvw).
  apply: (convSpecηx_trans _ _ _ _ _ hΓ (is_open_term_erase_dom _ _ hu)).
  all: apply: convηx_sym => //; exact: convηx_erase_dom.
Qed.
