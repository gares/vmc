(** * Confluence of the erased system (3): steps at minimal arity and
    terms with the same erasure

    A step of the rules at minimal arity ([EtaCRMin.rules_min]) from a
    term [x] is matched, from any term [s] with the same domain erasure
    and no existential variable, by steps of [rules_min] to a term with
    the same erasure as the reduct ([red1x_min_lift], [redx_min_lift]):
    the steps never look at a lambda domain, a step inside a domain
    changes nothing after the erasure, and the left-hand sides are
    instances of patterns ([re_pattern]) whose erasures are instances of
    the same patterns ([erase_rpat_fill_inv]). The inversions of the
    erasure on frames ([erase_fill_inv]) and applications
    ([erase_mkApps_inv]) come first. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICReduction PCUICPosition PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta RewRules RewEvar RewPar RewParConfl RewConfluence
    RewMetaCumulWs EtaDefs EtaBasic EtaPattern
     EtaCommuteView EtaCommuteStr EtaDom EtaCRMin.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Inversions of the erasure *)

Lemma erase_mkApps_inv s h l : erase_dom s = mkApps h l ->
  ∑ h0 l0, [× s = mkApps h0 l0, erase_dom h0 = h & map erase_dom l0 = l].
Proof.
  elim/(@rev_ind term): l s => [|a l ih] s /=; first by move=> <-; exists s, [].
  rw mkApps_app /=; case: s => //= f a0 [/ih [h0 [l0 [-> e1 e2]]] e3].
  by exists h0, (l0 ++ [a0]); split => //; rw ?mkApps_app ?map_app /= ?e2 ?e3.
Qed.

Lemma erase_fill_inv t se s : ~~ is_lambda_ty se -> erase_dom s = erase_dom (fill_hole t se) ->
  ∑ se0 t0, [× s = fill_hole t0 se0, erase_dom t0 = erase_dom t & erase_se se0 = erase_se se].
Proof.
  move=> hl; rw (erase_fill _ _ hl).
  case: se hl => [v|u|mfix idx args|[[m1 dh] m2] idx|mfix idx args|[[m1 dh] m2] idx|ci ph c brs
    |ci p brs|ci p c [[b1 [bc]] b2]|pr|na B|na A|na b|na A|na B t'|na b t'|na b B|l v d|l v ty
    |l bef aft d ty] //= _.
  - by case: s => //= f a [e1 e2]; exists (App_l a), f; split => //=; rw e2.
  - by case: s => //= f a [e1 e2]; exists (App_r f), a; split => //=; rw e1.
  - case: s => //= f a [/erase_mkApps_inv [h0 [l0 [-> eh el]]] e2].
    case: h0 eh => //= m0 idx0 [em <-].
    by exists (Fix_app m0 idx0 l0), a; split => //=; rw /erase_dom_mfix em el.
  - case: s => //= m0 idx0 [em <-].
    have [l1 [x [l2 [-> e1 ex e2]]]] := map_eq_split _ _ _ _ _ em.
    clear em; case: dh ex => [na bo ra|na ty ra]; case: x => na0 ty0 bo0 ra0 /= [ety ebo era].
    + exists (Fix (l1, def_hole_type na0 bo0 ra0, l2) idx0), ty0; split => //=.
      by rw /erase_dom_mfix -e1 -e2 ebo era.
    + exists (Fix (l1, def_hole_body na0 ty0 ra0, l2) idx0), bo0; split => //=.
      by rw /erase_dom_mfix -e1 -e2 ety era.
  - case: s => //= f a [/erase_mkApps_inv [h0 [l0 [-> eh el]]] e2].
    case: h0 eh => //= m0 idx0 [em <-].
    by exists (CoFix_app m0 idx0 l0), a; split => //=; rw /erase_dom_mfix em el.
  - case: s => //= m0 idx0 [em <-].
    have [l1 [x [l2 [-> e1 ex e2]]]] := map_eq_split _ _ _ _ _ em.
    clear em; case: dh ex => [na bo ra|na ty ra]; case: x => na0 ty0 bo0 ra0 /= [ety ebo era].
    + exists (CoFix (l1, def_hole_type na0 bo0 ra0, l2) idx0), ty0; split => //=.
      by rw /erase_dom_mfix -e1 -e2 ebo era.
    + exists (CoFix (l1, def_hole_body na0 ty0 ra0, l2) idx0), bo0; split => //=.
      by rw /erase_dom_mfix -e1 -e2 ety era.
  - case: s => //= ci0 [pars0 u0 ctx0 ret0] c0 brs0 [eci] enpar.
    case: ph => [p1 p2 u ctx ret|pars u ctx] /= [ep eu ectx eret] ec ebrs.
    + have [l1 [x [l2 [-> e1 ex e2]]]] := map_eq_split _ _ _ _ _ ep.
      exists (Case_pred ci0 (pred_hole_params l1 l2 u0 ctx0 ret0) c0 brs0), x; split => //=.
      by rw /erase_ci eci enpar -e1 -e2 eret ec /erase_dom_br -ebrs eu ectx.
    + exists (Case_pred ci0 (pred_hole_return pars0 u0 ctx0) c0 brs0), ret0; split => //=.
      by rw /erase_ci eci enpar ep ec /erase_dom_br -ebrs eu ectx.
  - case: s => //= ci0 p0 c0 brs0 [eci enpar ep eu ectx eret ec ebrs].
    exists (Case_discr ci0 p0 brs0), c0; split => //=.
    by rw /erase_ci eci enpar /erase_dom_pred /map_predicate /= ep eu ectx eret /erase_dom_br -ebrs.
  - case: s => //= ci0 p0 c0 brs0 [eci enpar ep eu ectx eret ec ebrs].
    have [l1 [x [l2 [-> e1 ex e2]]]] := map_eq_split _ _ _ _ _ ebrs.
    case: x ex => [bc0 bb0] /= [ebc ebb].
    exists (Case_branch ci0 p0 c0 (l1, branch_hole_body bc0, l2)), bb0; split => //=.
    by rw /erase_ci eci enpar /erase_dom_pred /map_predicate /= ep eu ectx eret ec /erase_dom_br
      -e1 -e2 ebc.
  - by case: s => //= pr0 c0 [-> e]; exists (Proj pr), c0.
  - by case: s => //= na0 A0 B0 [eA eB]; exists (Prod_l na0 B0), A0; split => //=; rw eB.
  - by case: s => //= na0 A0 B0 [eA eB]; exists (Prod_r na0 A0), B0; split => //=; rw eA.
  - by case: s => //= na0 A0 B0 [eB]; exists (Lambda_bd na0 A0), B0.
  - by case: s => //= na0 d0 A0 B0 [ed eA eB]; exists (LetIn_bd na0 A0 B0), d0; split => //=;
      rw eA eB.
  - by case: s => //= na0 d0 A0 B0 [ed eA eB]; exists (LetIn_ty na0 d0 B0), A0; split => //=;
      rw ed eB.
  - by case: s => //= na0 d0 A0 B0 [ed eA eB]; exists (LetIn_in na0 d0 A0), B0; split => //=;
      rw ed eA.
  - case: s => // -[tg md] /= E; have := f_equal get_arr E.
    case: md E => //= -[u0 t0 d0 v0] _ /= [eu et ed ev]; move: eu; rw /Datatypes.id => ?; subst u0.
    by exists (PrimArray_ty l v0 d0), t0; split => //=; rw ed ev.
  - case: s => // -[tg md] /= E; have := f_equal get_arr E.
    case: md E => //= -[u0 t0 d0 v0] _ /= [eu et ed ev]; move: eu; rw /Datatypes.id => ?; subst u0.
    by exists (PrimArray_def l v0 t0), d0; split => //=; rw et ev.
  - case: s => // -[tg md] /= E; have := f_equal get_arr E.
    case: md E => //= -[u0 t0 d0 v0] _ /= [eu et ed ev]; move: eu; rw /Datatypes.id => ?; subst u0.
    have [l1 [x [l2 [-> e1 ex e2]]]] := map_eq_split _ _ _ _ _ ev.
    by exists (PrimArray_val l l1 l2 d0 t0), x; split => //=; rw et ed -e1 -e2.
Qed.

Lemma unfold_fix_erase_None mfix idx :
  unfold_fix mfix idx = None -> unfold_fix (erase_dom_mfix mfix) idx = None.
Proof. by rw /unfold_fix /erase_dom_mfix nth_error_map; case: nth_error. Qed.

Lemma unfold_cofix_erase_None mfix idx :
  unfold_cofix mfix idx = None -> unfold_cofix (erase_dom_mfix mfix) idx = None.
Proof. by rw /unfold_cofix /erase_dom_mfix nth_error_map; case: nth_error. Qed.

Lemma unfold_fix_erase_inv mfix mfix0 idx narg fn :
  erase_dom_mfix mfix0 = erase_dom_mfix mfix -> unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn0, unfold_fix mfix0 idx = Some (narg, fn0) × erase_dom fn0 = erase_dom fn.
Proof.
  move=> e /erase_dom_unfold_fix; rw -e.
  case E: (unfold_fix mfix0 idx) => [[n0 f0]|].
  - by rw (erase_dom_unfold_fix _ _ _ _ E) => -[<- <-]; exists f0.
  - by rw (unfold_fix_erase_None _ _ E).
Qed.

Lemma unfold_cofix_erase_inv mfix mfix0 idx narg fn :
  erase_dom_mfix mfix0 = erase_dom_mfix mfix -> unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn0, unfold_cofix mfix0 idx = Some (narg, fn0) × erase_dom fn0 = erase_dom fn.
Proof.
  move=> e /erase_dom_unfold_cofix; rw -e.
  case E: (unfold_cofix mfix0 idx) => [[n0 f0]|].
  - by rw (erase_dom_unfold_cofix _ _ _ _ E) => -[<- <-]; exists f0.
  - by rw (unfold_cofix_erase_None _ _ E).
Qed.

Lemma erase_rpat_fill_inv1 p xs a0 : #|xs| = rpat_arity p ->
  erase_dom a0 = erase_dom (rpat_fill p xs) ->
  ∑ xs0, [× a0 = rpat_fill p xs0, #|xs0| = rpat_arity p & map erase_dom xs0 = map erase_dom xs].
Proof.
  case: p => [|i|f|u n]; case: xs => [|x [|y xs]] //= e.
  - by move=> E; exists [a0]; split => //=; rw E.
  - case: a0 => // -[tg md] /= E; exists []; split => //; by case: md E => //= ? [->].
  - case: a0 => // -[tg md] /= E; exists []; split => //; by case: md E => //= ? [->].
  - case: a0 => // -[tg md] /= E.
    have := f_equal get_arr E; case: md E => //= -[u0 t0 d0 v0] _ /= [eu et ed ev].
    move: eu; rw /Datatypes.id => ?; subst u0.
    exists (t0 :: d0 :: v0); split => //=.
    + by rw -e -(length_map erase_dom v0) ev length_map.
    + by rw et ed ev.
Qed.

Lemma erase_rpat_fill_inv ps xss l0 : rpat_inst ps xss ->
  map erase_dom l0 = map erase_dom (map2 rpat_fill ps xss) ->
  ∑ xss0, [× l0 = map2 rpat_fill ps xss0, rpat_inst ps xss0 &
    map (map erase_dom) xss0 = map (map erase_dom) xss].
Proof.
  move=> hi; elim: hi l0 => [|p ps' xs xss' e _ ih] [|a0 l0] //= E.
  - by exists []; split => //; constructor.
  - case: E => /(erase_rpat_fill_inv1 _ _ _ e) [xs0 [-> e0 ex]] /ih [xss0 [-> hi0 exs]].
    by exists (xs0 :: xss0); split => //=; [constructor|rw ex exs].
Qed.

Lemma map_erase_concat xss : map erase_dom (concat xss) = concat (map (map erase_dom) xss).
Proof. by elim: xss => //= xs xss ih; rw map_app ih. Qed.

(** ** Steps from terms with the same erasure *)

Section Lift.
Context `{R : rew_rules} {cf : checker_flags} (HE : rew_rules_eta R) (HR : rew_rules_ok R)
  (Σ0 : global_env) (henv : @rew_env R Σ0).

Notation Rmin := (rules_min HE Σ0).

Definition liftP (Γ' : context) (x z : term) : Type :=
  forall Γ s, ctx_er Γ Γ' -> erase_dom x = erase_dom s -> noevar s ->
    ∑ z', @redx Rmin Σ0 Γ s z' × erase_dom z' = erase_dom z.

Lemma liftP_step Γ s z z' :
  @red1x Rmin Σ0 Γ s z' -> erase_dom z' = erase_dom z ->
  ∑ z'', @redx Rmin Σ0 Γ s z'' × erase_dom z'' = erase_dom z.
Proof. by move=> h e; exists z'; split => //; exact: rt_step. Qed.

Lemma lift_head Γ' x z : head1 Σ0 Γ' x z -> liftP Γ' x z.
Proof.
  case=> {x z}.
  - move=> na t b a Γ s _ /= E _.
    case: s E => //= f a0 [+ ea]; case: f => //= na0 t0 b0 [eb].
    apply: (liftP_step _ _ _ (b0 {0 := a0})); first by apply: red1x_red1; exact: red_beta.
    by rw !erase_dom_subst1 eb ea.
  - move=> na b t b' Γ s _ /= E _.
    case: s E => //= na0 b0 t0 b'0 [eb et eb'].
    apply: (liftP_step _ _ _ (b'0 {0 := b0})); first by apply: red1x_red1; exact: red_zeta.
    by rw !erase_dom_subst1 eb eb'.
  - move=> i body hb Γ s hΓ /= E _.
    case: s E => //= i0 [<-].
    have := f_equal (fun l => nth_error l i) hΓ; rw /= !nth_error_map.
    case: (nth_error Γ' i) hb => [d'|] //= [hd'].
    case E: (nth_error Γ i) => [d|] //= [].
    rw /body_er hd' /=; case hd: (decl_body d) => [b0|] //= [eb].
    apply: (liftP_step _ _ _ (lift0 (S i) b0)).
    + by apply: red1x_red1; apply: red_rel; rw E /= hd.
    + by rw !erase_dom_lift eb.
  - move=> ci c u args p brs br hnth hlen Γ s _ /= E _.
    case: s E => //= ci0 p0 c0 brs0 [eci enpar ep eu ectx eret ec ebrs].
    move: ec; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
    case: h0 eh => //= ind0 c1 u1 [? ? ?]; subst ind0 c1 u1.
    have := f_equal (fun l => nth_error l c) ebrs; rw /= !nth_error_map hnth.
    case E: (nth_error brs0 c) => [br0|] //= [ebc ebb].
    apply: (liftP_step _ _ _ (iota_red (ci_npar ci0) p0 l0 br0)).
    + apply: red1x_red1; rw eci; apply: red_iota => //.
      by rw -(length_map erase_dom l0) el length_map hlen enpar /id -ebc.
    + rw erase_dom_iota_red [in RHS]erase_dom_iota_red el enpar.
      have -> : erase_dom_pred p0 = erase_dom_pred p.
      { by rw /erase_dom_pred /map_predicate ep eu ectx eret. }
      have -> : erase_dom_br br0 = erase_dom_br br.
      { by rw /erase_dom_br /map_branch ebc ebb. }
      by [].
  - move=> mfix idx args narg fn hunf hc Γ s _ E _.
    move: E; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
    case: h0 eh => //= m0 idx0 [em ?]; subst idx0.
    have [fn0 [hunf0 efn]] := unfold_fix_erase_inv _ _ _ _ _ em hunf.
    apply: (liftP_step _ _ _ (mkApps fn0 l0)).
    + apply: red1x_red1; apply: red_fix hunf0 _.
      by rw -erase_dom_is_constructor el erase_dom_is_constructor.
    + by rw !erase_dom_mkApps efn el.
  - move=> ip p mfix idx args narg fn brs hunf Γ s _ /= E _.
    case: s E => //= ip0 p0 c0 brs0 [eci enpar ep eu ectx eret ec ebrs].
    move: ec; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
    case: h0 eh => //= m0 idx0 [em ?]; subst idx0.
    have [fn0 [hunf0 efn]] := unfold_cofix_erase_inv _ _ _ _ _ em hunf.
    exists (tCase ip0 p0 (mkApps fn0 l0) brs0); split.
    + by apply: rt_step; apply: red1x_red1; apply: red_cofix_case hunf0.
    + by cbn [erase_dom]; rw !erase_dom_mkApps efn el /erase_ci /map_predicate /= -eci -enpar
        -ep -eu -ectx -eret -ebrs.
  - move=> p mfix idx args narg fn hunf Γ s _ /= E _.
    case: s E => //= p0 c0 [? ec]; subst p0.
    move: ec; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
    case: h0 eh => //= m0 idx0 [em ?]; subst idx0.
    have [fn0 [hunf0 efn]] := unfold_cofix_erase_inv _ _ _ _ _ em hunf.
    exists (tProj p (mkApps fn0 l0)); split.
    + by apply: rt_step; apply: red1x_red1; apply: red_cofix_proj hunf0.
    + by cbn [erase_dom]; rw !erase_dom_mkApps efn el.
  - move=> c decl body hd u hb Γ s _ /= E _.
    case: s E => //= c0 u0 [? ?]; subst c0 u0.
    exists (subst_instance u body); split => //.
    by apply: rt_step; apply: red1x_red1; econstructor; eauto.
  - move=> p args u arg hnth Γ s _ /= E _.
    case: s E => //= p0 c0 [? ec]; subst p0.
    move: ec; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
    case: h0 eh => //= ind0 k0 u0 [? ? ?]; subst ind0 k0 u0.
    have := f_equal (fun l => nth_error l (proj_npars p + proj_arg p)) el; rw /= !nth_error_map hnth.
    case E: (nth_error l0 _) => [arg0|] //= [ea].
    exists arg0; split => //.
    by apply: rt_step; apply: red1x_red1; econstructor; eauto.
Qed.

Lemma lift_rew Γ' x z : @rew_step Rmin Σ0 x z -> liftP Γ' x z.
Proof.
  move=> [kn [ui [args [r [-> hr ->]]]]] Γ s _ E _.
  move: E; rw erase_dom_mkApps => /esym /erase_mkApps_inv [h0 [l0 [-> eh el]]].
  case: h0 eh => //= kn0 ui0 [? ?]; subst kn0 ui0.
  have [kn1 [ui1 [ps [xss [r0 [E -> hi hn hall]]]]]] := re_pattern HE Σ0 _ _ henv hr.
  move: E; rw mkApps_lift_rels => /mkApps_tConst_inj [? ? E]; subst kn1 ui1.
  set k := ntr HE Σ0 kn in hr E *.
  have hml l : map erase_dom (map (lift0 k) l) = map (lift0 k) (map erase_dom l).
  { by rw !map_map; apply: map_ext => y; exact: erase_dom_lift. }
  have [xss0 [E0 hi0 exs]] := erase_rpat_fill_inv _ _ (map (lift0 k) l0 ++ rels k) hi
    (ltac:(by rw -E !map_app !hml el)).
  have hr0 := hall _ hi0; rw -E0 -mkApps_lift_rels in hr0.
  apply: (liftP_step _ _ _ (lams k (subst0 (concat xss0) r0))).
  - by apply: red1x_rew; exists kn, ui, l0, (subst0 (concat xss0) r0).
  - by rw !erase_dom_lams !erase_dom_subst0 !map_erase_concat exs.
Qed.

Lemma red1x_min_lift Γ' x z : @red1x Rmin Σ0 Γ' x z -> liftP Γ' x z.
Proof.
  apply: (red1x_rect_se Σ0 liftP).
  - exact: lift_head.
  - exact: lift_rew.
  - by move=> Γ1 ev l l' _ Γ s _ /=; case: s.
  - move=> Γ1 se t u _ ih Γ s hΓ E hn.
    case hl: (is_lambda_ty se).
    + exists s; split; first exact: rt_refl.
      by rw -E; case: se {ih E} hl.
    + have hl' : ~~ is_lambda_ty se by rw hl.
      have [se0 [t0 [es et ese]]] := erase_fill_inv _ _ _ hl' (esym E).
      subst s; have hn0 := noevar_fill_hole _ _ hn.
      have hΓ0 : ctx_er (Γ ,,, stack_entry_context se0) (Γ1 ,,, stack_entry_context se).
      { apply: ctx_er_app hΓ _; have h1 := ctx_er_se se0; have h2 := ctx_er_se se.
        by rw /ctx_er in h1 h2 *; rw h1 h2 ese. }
      have [z0 [hz0 ez0]] := ih _ _ hΓ0 (esym et) hn0.
      exists (fill_hole z0 se0); split; first exact: redx_ctx1.
      have hl0 : ~~ is_lambda_ty se0 by rw -is_lambda_ty_erase_se ese is_lambda_ty_erase_se.
      by rw (erase_fill _ _ hl0) (erase_fill _ _ hl') ez0 ese.
Qed.

Lemma redx_min_noevar {wfΣ0 : wf Σ0} Γ t u : noevar_env Σ0 -> noevar_ctx Γ -> noevar t ->
  @redx Rmin Σ0 Γ t u -> noevar u.
Proof.
  move=> hΣe hΓe + /redx_red_rews h; elim: h => [x y [h|h]|x|x y z _ ih1 _ ih2] hx //.
  - exact: red1_noevar hΣe hΓe hx h.
  - have hr : @rews Rmin Σ0 Γ x y by apply: rt_step.
    have hok := @rules_min_ok _ _ HE Σ0 HR henv wfΣ0.
    have hp := rews_prews hok _ _ _ _ (erefl : @rew_env Rmin Σ0) hr.
    clear h hr; elim: hp hx => [x0 y0 h0|x0|x0 y0 z0 _ ih1 _ ih2] hx0 //.
    + exact: prew_noevar hok _ _ _ hx0 h0.
    + exact: ih2 (ih1 hx0).
  - exact: ih2 (ih1 hx).
Qed.

Lemma redx_min_lift {wfΣ0 : wf Σ0} Γ' x z : noevar_env Σ0 -> @redx Rmin Σ0 Γ' x z ->
  forall Γ s, noevar_ctx Γ -> ctx_er Γ Γ' -> erase_dom x = erase_dom s -> noevar s ->
  ∑ z', @redx Rmin Σ0 Γ s z' × erase_dom z' = erase_dom z.
Proof.
  move=> hΣe; elim=> {x z} [x z h|x|x y z _ ih1 _ ih2] Γ s hΓe hΓ E hs.
  - exact: red1x_min_lift h _ _ hΓ E hs.
  - by exists s; split; [exact: rt_refl|].
  - have [y' [h1 e1]] := ih1 _ _ hΓe hΓ E hs.
    have hy' : noevar y' by apply: redx_min_noevar h1.
    have [z' [h2 e2]] := ih2 _ _ hΓe hΓ (esym e1) hy'.
    by exists z'; split; [exact: rt_trans h1 h2|].
Qed.

End Lift.
