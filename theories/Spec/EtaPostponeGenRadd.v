(** * Eta postponement with auxiliary rules: replacements open regions

    [vr_radd_proof]: a replacement [radd]
    of a subterm [m̃] of the virtual term by [λ^j. r̃], where
    [m̃ #j-1 … #0 ⇝ r̃], keeps it a virtual reduct. The recorded
    reductions of the arguments of [m̃] are gathered into a reduct [m0] of
    [M] that is an instance of the same patterns
    ([EtaPostponeGenSimRule.vr_rpat_fills_inv]);
    [m0] then has nested regions ([vr_lams]): empty chains, then the rule
    step, whose right-hand side is related to [r̃] by [vr_subst_proof]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICSubstitution PCUICCases PCUICInstDef PCUICConvCumInversion.
From MetaRocq.PCUIC Require PCUICConversion PCUICOnFreeVarsConv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaSubst RewMetaCumulWs EtaDefs EtaBasic
     EtaPattern EtaPostponeBase EtaPostponeGen EtaPostponeGenSubst EtaPostponeGenSimHead
     EtaPostponeGenSimRule.
From VMC.Spec Require EtaCRMin EtaCRSim.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Derive Signature for vrc.

(** ** Patterns *)

Lemma lift_rpat_fill n k p xs : #|xs| = rpat_arity p ->
  lift n k (rpat_fill p xs) = rpat_fill p (map (lift n k) xs).
Proof. by case: p => [|i|f|u m]; case: xs => [|x [|y xs]]. Qed.

Lemma lift_rpat_fill_inv n k p xs a : #|xs| = rpat_arity p -> lift n k a = rpat_fill p xs ->
  ∑ xs1, (a = rpat_fill p xs1) × (xs = map (lift n k) xs1).
Proof.
  case: p => [|i|f|u m]; case: xs => [|x [|y xs]] //= e.
  - by move=> <-; exists [a].
  - case: a => // -[t pm] /= []; case: pm => //= ? [->]; by exists [].
  - case: a => // -[t pm] /= []; case: pm => //= ? [->]; by exists [].
  - case: a => // -[t pm] /= []; case: pm => //= -[u' t' d' v'] /= [].
    rw /Datatypes.id => -> <- <- <-; by exists (t' :: d' :: v').
Qed.

Lemma map_lift_map2_rpat_fill n k ps xss : rpat_inst ps xss ->
  map (lift n k) (map2 rpat_fill ps xss) = map2 rpat_fill ps (map (map (lift n k)) xss).
Proof. by elim=> [|p ps' xs xss' e _ ih] //=; rw ih lift_rpat_fill. Qed.

(** The arguments of a left-hand side [mkApps (lift0 j m) (rels j)]. *)
Lemma map_lift_rpat_split j args1 tl ps xss :
  map (lift0 j) args1 ++ tl = map2 rpat_fill ps xss -> rpat_inst ps xss ->
  ∑ ps1 ps2 xss1 xss2, [× ps = ps1 ++ ps2, xss = map (map (lift0 j)) xss1 ++ xss2,
    args1 = map2 rpat_fill ps1 xss1, rpat_inst ps1 xss1, rpat_inst ps2 xss2 &
    map2 rpat_fill ps2 xss2 = tl].
Proof.
  elim: args1 ps xss => [|a args1 ih] ps xss /= e hi.
  - by exists [], ps, [], xss; split => //; constructor.
  - case: hi e => [|p xs ps' xss' hl hi] //= [e1 e2].
    have [xs1 [ea exs]] := lift_rpat_fill_inv _ _ _ _ _ hl e1.
    have [ps1 [ps2 [xss1 [xss2 [-> -> -> h1 h2 h3]]]]] := ih _ _ e2 hi.
    exists (p :: ps1), ps2, (xs1 :: xss1), xss2; split => //=; first by rw exs.
    + by rw ea.
    + by constructor => //; rw -hl exs length_map.
Qed.

Lemma mkApps_lift_rels_const_inv j t kn ui L :
  mkApps (lift0 j t) (ConvEta.rels j) = mkApps (tConst kn ui) L ->
  ∑ args1, (t = mkApps (tConst kn ui) args1) × (L = map (lift0 j) args1 ++ ConvEta.rels j).
Proof.
  have := mkApps_decompose_app t; have := decompose_app_notApp t.
  case: (decompose_app t) => h args1 /= hh ->.
  rw lift_mkApps -mkApps_app => /mkApps_eq_inj.
  have {}hh := hh _ _ erefl.
  case: h hh => //=;
    try by move=> *; match goal with H : _ -> _ -> _ /\ _ |- _ => case: (H isT isT) end.
  move=> kn' ui' _ /(_ isT isT) [[-> ->] e2]; by exists args1.
Qed.

Section Radd.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

(** ** Nested regions *)

Lemma vr_lams Σ k : forall Γ t r0 r,
  rew_step Σ (mkApps (lift0 k t) (ConvEta.rels k)) r0 ->
  vr Σ (Γ ,,, repeat vdom k) r0 r -> vr Σ Γ t (EtaCRMin.lams k r).
Proof.
  elim: k => [|k ih] Γ t r0 r /=.
  - rw lift0_id => h hv; apply: vr_redx_l hv; apply: rt_step; exact: red1x_rew.
  - move=> h hv.
    apply: (vr_reg _ _ t t (EtaCRMin.lams (S k) r0) (tApp (lift0 1 t) (tRel 0))).
    + exact: rt_refl.
    + by apply: auxh_eta_rule; exists (S k), r0; split => //; lia.
    + exact: rt_refl.
    + apply: (ih _ _ r0).
      * by move: h; rw -EtaCRSim.lift_rels_succ.
      * have ec : forall Γ0 : context, vdom :: Γ0 ,,, repeat vdom k = (Γ0 ,, vdom) ,,, repeat vdom k.
        { by rw /app_context /snoc; elim: k {ih h hv} => //= k ih Γ0; rw ih. }
        by rw -ec.
Qed.

Section Gen.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ).

Lemma raddh_const t u : raddh Σ t u -> ∑ kn ui args, t = mkApps (tConst kn ui) args.
Proof.
  move=> [j [r [_ h _]]].
  have [kn [ui [ps [xss [rr [E _ _ _ _]]]]]] := re_pattern HE Σ _ _ hE h.
  have [args1 [-> _]] := mkApps_lift_rels_const_inv _ _ _ _ _ E.
  by exists kn, ui, args1.
Qed.

Lemma raddh_lambda na A b u : raddh Σ (tLambda na A b) u -> False.
Proof.
  move=> /raddh_const [kn [ui [args e]]]; move: e.
  by elim/(@rev_ind term): args => [|a args _] //; rw mkApps_app.
Qed.

Lemma raddh_var i u : raddh Σ (tVar i) u -> False.
Proof.
  move=> /raddh_const [kn [ui [args e]]]; move: e.
  by elim/(@rev_ind term): args => [|a args _] //; rw mkApps_app.
Qed.

Lemma vr_raddh Γ X t u : is_closed_context Γ -> is_open_term Γ X ->
  vr Σ Γ X t -> raddh Σ t u -> vr Σ Γ X u.
Proof.
  move=> hΓ hX hv [j [r [hj hstep ->]]].
  have [kn [ui [ps [xss [rr [E -> hi hne hall]]]]]] := re_pattern HE Σ _ _ hE hstep.
  have [args1 [et eL]] := mkApps_lift_rels_const_inv _ _ _ _ _ E; subst t.
  have [ps1 [ps2 [xss1 [xss2 [eps exss eargs hi1 hi2 htl]]]]] :=
    map_lift_rpat_split _ _ _ _ _ (esym eL) hi.
  subst ps xss args1.
  have [h0 [args0 [hred hh ha]]] := vr_mkApps_inv_gen Σ _ _ _ _ hv.
  have [a0 [hr0 c]] := vr_node_inv Σ _ _ _ hh (fun _ _ _ => ltac:(discriminate)).
  have {c} ? : a0 = tConst kn ui by move eq: (tConst kn ui) c => t c; case: c eq.
  subst a0.
  have [xss0 [hred' hi0 hxx]] := vr_rpat_fills_inv Σ _ _ _ _ hi1 ha.
  have hred1 : Σ ;;; Γ |- X ⇝x* mkApps (tConst kn ui) (map2 rpat_fill ps1 xss0).
  { apply: rt_trans hred _; exact: redx_mkApps. }
  have ho1 := redx_open HR Σ (wfΣ := wfΣ) Γ _ _ hΓ hX hred1.
  apply: (vr_redx_l Σ _ _ _ _ hred1).
  set m0 := mkApps (tConst kn ui) (map2 rpat_fill ps1 xss0).
  have hi0' : rpat_inst (ps1 ++ ps2) (map (map (lift0 j)) xss0 ++ xss2).
  { by apply: All2_app => //; exact: rpat_inst_map. }
  have el0 : #|ps1| = #|map (map (lift0 j)) xss0| by rw length_map (All2_length hi0).
  have elhs : mkApps (lift0 j m0) (ConvEta.rels j) =
    mkApps (tConst kn ui) (map2 rpat_fill (ps1 ++ ps2) (map (map (lift0 j)) xss0 ++ xss2)).
  { rw /m0 lift_mkApps map2_app //.
    - exact: All2_length hi2.
    - by rw htl map_lift_map2_rpat_fill // mkApps_app. }
  have hstep0 := hall _ hi0'; rw -elhs in hstep0.
  apply: (vr_lams _ _ _ _ _ _ hstep0).
  set Γ' := Γ ,,, repeat vdom j.
  have [hP1 hP2 hP3 hP4] := repeat_vdom_props Γ j.
  have hΓ' : is_closed_context Γ' by rw /Γ' on_free_vars_ctx_app hΓ hP4.
  have hrels : forallb (is_open_term Γ') (ConvEta.rels j).
  { have : forall k n, k <= n -> forallb (on_free_vars (shiftnP n xpred0)) (ConvEta.rels k).
    { elim=> [|k ih] n hk //=.
      rw ih; first lia.
      rw /shiftnP orbF andbT; apply/Nat.ltb_lt; lia. }
    apply; rw /Γ' length_app hP3; lia. }
  have hom0 : is_open_term Γ' (lift0 j m0).
  { have := PCUICConversion.is_open_term_lift Γ [] (repeat vdom j) m0 ho1; by rw /= hP3. }
  have holhs : is_open_term Γ' (mkApps (lift0 j m0) (ConvEta.rels j)).
  { by rw on_free_vars_mkApps hom0 hrels. }
  have ho2 := rr_on_free_vars HR Σ _ _ _ hstep0 holhs.
  have hs : forallb (is_open_term Γ') (concat (map (map (lift0 j)) xss0 ++ xss2)).
  { apply: rpat_fills_open hi0' _; by move: holhs; rw elhs on_free_vars_mkApps. }
  have ha' : All2 (vr Σ Γ') (concat (map (map (lift0 j)) xss0 ++ xss2))
    (concat (map (map (lift0 j)) xss1 ++ xss2)).
  { rw !concat_app -!concat_map; apply: All2_app; last by apply: All2_refl => ?; exact: vr_refl.
    have hos : forallb (is_open_term Γ) (concat xss0).
    { apply: rpat_fills_open hi0 _; by move: ho1; rw on_free_vars_mkApps. }
    move: hos; elim: (All2_concat _ _ _ hxx) => [|x x' l l' hx _ ih] //=.
    move=> /andP[hox hol]; constructor; last exact: ih.
    have := vr_weaken_proof HR Σ (wfΣ := wfΣ) hE Γ [] (repeat vdom j) x x' hΓ hΓ' hox hx.
    by rw /= hP3. }
  move: (concat _) (concat _) hs ha' ho2 => s s' hs ha' ho2.
  clearbody Γ'.
  have [hQ1 hQ2 hQ3 hQ4] := repeat_vdom_props Γ' #|s'|.
  have hsub : untyped_subslet Γ' s' (repeat vdom #|s'|) by apply: untyped_subslet_ass.
  have hΞ : is_closed_context (Γ' ,,, repeat vdom #|s'| ,,, []).
  { by rw /= on_free_vars_ctx_app hΓ' hQ4. }
  have hr : is_open_term (Γ' ,,, repeat vdom #|s'| ,,, []) rr.
  { move: ho2; rw !is_open_term_closedn /= length_app hQ3 => ho2.
    by have := PCUICClosed.closedn_subst_eq' s' #|Γ'| 0 rr; rw Nat.add_0_r Nat.add_comm; apply. }
  move: (vr_subst_proof HR Σ (wfΣ := wfΣ) hE Γ' _ [] s' s rr rr hsub hs hΞ hr ha' (vr_refl _ _ _)).
  by rw subst_context_nil.
Qed.

Lemma vr_radd_gen Δ M M1 : vr Σ Δ M M1 -> is_closed_context Δ -> is_open_term Δ M ->
  forall M1', radd Σ M1 M1' -> vr Σ Δ M M1'.
Proof.
  move=> h; apply: (vr_rect_all Σ (fun Δ M M1 => is_closed_context Δ -> is_open_term Δ M ->
    forall M1', radd Σ M1 M1' -> vr Σ Δ M M1')) h => {Δ M M1}.
  - move=> Δ M m u r' r hM ha hr hv ih hΔ hMo M1' hp.
    move E: (tLambda eta_ann eta_dom r) hp => Y hp.
    case: hp E => // [t u0 hh E|na A A' b b' hA hb [e1 e2 e3]].
    { by subst; case: (raddh_lambda _ _ _ _ hh). }
    subst na A b.
    have {hA} -> : A' = eta_dom.
    { move E: eta_dom hA => Z hA; case: hA E => // t u0 hh E.
      by subst; case: (raddh_var _ _ hh). }
    have hm := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΔ hMo hM.
    have hΔ' : is_closed_context (Δ ,, vdom) by rw on_free_vars_ctx_snoc hΔ.
    have ho : is_open_term (Δ ,, vdom) (tApp (lift0 1 m) (tRel 0)).
    { rw /= andbT; exact: (PCUICConversion.is_open_term_lift Δ [] [vdom] _ hm). }
    have ho' := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΔ' ho hr.
    apply: vr_reg hM ha hr _; exact: ih hΔ' ho' _ hb.
  - move=> Δ M M0 M1 hM c hΔ hMo M1' hp.
    have ho := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΔ hMo hM.
    apply: (vr_redx_l Σ _ _ _ _ hM).
    have hv1 : vr Σ Δ M0 M1.
    { apply: (vr_c _ _ _ M0); first exact: rt_refl.
      exact: (vrc_map (fun Δ x y (h : vr Σ Δ x y × _) => h.1) c). }
    have hvc : forall x y, vrc (vr Σ) Δ x y -> vr Σ Δ x y.
    { by move=> x y c0; apply: vr_c c0; exact: rt_refl. }
    have hl : forall Γ l0 l l', All2 (fun x y => vr Σ Γ x y × (is_closed_context Γ ->
        is_open_term Γ x -> forall y', radd Σ y y' -> vr Σ Γ x y')) l0 l ->
        All2 (radd Σ) l l' -> is_closed_context Γ -> forallb (is_open_term Γ) l0 ->
        All2 (vr Σ Γ) l0 l'.
    { move=> Γ l0 l l' a; elim: a l' => [|x y l1 l1' [_ ih] _ ihl] l' a' hΓ /=.
      - by depelim a'; constructor.
      - depelim a'; move=> /andP[hx hl1]; constructor; [exact: ih|exact: ihl]. }
    have hfix : forall mfix0 mfix mfix', All2 (fun d d' =>
        (vr Σ Δ (dtype d) (dtype d') × (is_closed_context Δ -> is_open_term Δ (dtype d) ->
          forall y', radd Σ (dtype d') y' -> vr Σ Δ (dtype d) y')) ×
        ((vr Σ (Δ ,,, fix_context mfix0) (dbody d) (dbody d') ×
          (is_closed_context (Δ ,,, fix_context mfix0) ->
           is_open_term (Δ ,,, fix_context mfix0) (dbody d) ->
           forall y', radd Σ (dbody d') y' -> vr Σ (Δ ,,, fix_context mfix0) (dbody d) y')) ×
         (dname d = dname d') × (rarg d = rarg d'))) mfix0 mfix ->
      All2 (fun d d' => radd Σ (dtype d) (dtype d') × radd Σ (dbody d) (dbody d') ×
        (dname d = dname d') × (rarg d = rarg d')) mfix mfix' ->
      forallb (test_def (is_open_term Δ)
        (on_free_vars (shiftnP #|mfix0| (shiftnP #|Δ| xpred0)))) mfix0 ->
      All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
        vr Σ (Δ ,,, fix_context mfix0) d.(dbody) d'.(dbody) ×
        (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix0 mfix'.
    { move=> mfix0 mfix mfix' a hm ho0.
      have hcl : is_closed_context (Δ ,,, fix_context mfix0).
      { apply: on_free_vars_ctx_fix_context_weak hΔ; exact: forallb_All. }
      have eΓ : forall t, is_open_term (Δ ,,, fix_context mfix0) t =
        on_free_vars (shiftnP #|mfix0| (shiftnP #|Δ| xpred0)) t.
      { by move=> t; rw is_open_term_app fix_context_length. }
      set n := #|mfix0| in ho0 eΓ. set Γ' := Δ ,,, fix_context mfix0 in a hcl eΓ *.
      clearbody n Γ'.
      elim: a mfix' hm ho0 => [|x y l1 l1' [[_ iht] [[_ ihb] [e1 e2]]] _ ihl] mfix' hm /=.
      - by depelim hm; constructor.
      - depelim hm; move=> /andP[/andP[hd1 hd2] hl1]; constructor; last exact: ihl.
        case: p => [ht [hb [e3 e4]]]; split; first exact: iht hΔ hd1 _ ht.
        split; last by rw e1 e2.
        by apply: ihb hb; rw ?eΓ. }
    case: hp c ho hv1 => [t u0 hh c ho hv1|n c|i c|ev l c|s c|na A A' B B' hA hB c|
      na A A' b b' hA hb c|na d d' A A' b b' hd hA hb c|f f' a a' hf ha c|kn ui c|i ui c|
      i k ui c|ci p p' cc cc' brs brs' hpar hu hctx hret hc hbrs c|pr cc cc' hc c|
      mfix mfix' idx hm c|mfix mfix' idx hm c|p p' hpp c].
    all: try by move=> *; assumption.
    + exact: vr_raddh hΔ ho hv1 hh.
    + move=> ho _; depelim c.
      move: ho => /= /andP[hoA hoB]; apply: hvc; constructor; first exact: p.2 hΔ hoA _ hA.
      apply: p0.2 hB; first exact: on_free_vars_ctx_snoc_ass.
      by rw is_open_term_snoc_shiftnP.
    + move=> ho _; depelim c.
      move: ho => /= /andP[hoA hoB]; apply: hvc; constructor; first exact: p.2 hΔ hoA _ hA.
      apply: p0.2 hb; first exact: on_free_vars_ctx_snoc_ass.
      by rw is_open_term_snoc_shiftnP.
    + move=> ho _; depelim c.
      move: ho => /= /and3P[hod hoA hob]; apply: hvc; constructor.
      * exact: p.2 hΔ hod _ hd.
      * exact: p0.2 hΔ hoA _ hA.
      * apply: p1.2 hb; first exact: on_free_vars_ctx_snoc_def.
        by rw is_open_term_snoc_shiftnP.
    + move=> ho _; depelim c.
      move: ho => /= /andP[hof hoa]; apply: hvc; constructor.
      * exact: p.2 hΔ hof _ hf.
      * exact: p0.2 hΔ hoa _ ha.
    + move=> ho _; depelim c.
      move: ho => /= /and5P[hpA hretA hctxA hcA hbrsA].
      rw test_context_k_closed_on_free_vars_ctx in hctxA.
      apply: hvc; apply: vrc_case => //.
      * exact: hl a hpar hΔ hpA.
      * by rw e.
      * by rw e0.
      * apply: p1.2 hret.
        -- exact: PCUICConversion.on_free_vars_ctx_inst_case_context_xpred0 hpA hctxA hΔ.
        -- by rw is_open_term_app inst_case_predicate_context_length.
      * exact: p2.2 hΔ hcA _ hc.
      * elim: a0 brs' hbrs hbrsA => [|br br1 l1 l1' [eb [_ ihb]] _ ihl] brs' hbrs /=.
        -- by depelim hbrs; constructor.
        -- depelim hbrs; move=> /andP[/andP[hbc hbb] hl1]; constructor; last exact: ihl.
           case: p3 => e1 hp1; split; first by rw eb.
           rw test_context_k_closed_on_free_vars_ctx in hbc.
           apply: ihb hp1.
           ++ exact: PCUICConversion.on_free_vars_ctx_inst_case_context_xpred0 hpA hbc hΔ.
           ++ by rw is_open_term_app inst_case_branch_context_length.
    + move=> ho _; depelim c; apply: hvc; constructor; exact: p.2 hΔ ho _ hc.
    + move=> ho _; depelim c; apply: hvc; constructor; exact: hfix _ _ _ a hm ho.
    + move=> ho _; depelim c; apply: hvc; constructor; exact: hfix _ _ _ a hm ho.
    + move=> ho _; depelim c; apply: hvc; apply: vrc_prim.
      case: o hpp ho => [i|f|s|a1 a2 hu hd ht hv] hpp ho; depelim hpp; try constructor.
      all: move: ho => /= /andP[/andP[hv1 hd1] ht1].
      * by rw hu.
      * exact: hd.2 hΔ hd1 _ p1.
      * exact: ht.2 hΔ ht1 _ p2.
      * exact: hl hv a0 hΔ hv1.
Qed.

End Gen.

Lemma vr_radd_proof (Σ : global_env_ext) {wfΣ : wf Σ} Δ M M1 M1' : rew_env Σ ->
  is_closed_context Δ -> is_open_term Δ M ->
  vr Σ Δ M M1 -> radd Σ M1 M1' -> vr Σ Δ M M1'.
Proof. by move=> hE hΔ hM h; apply: vr_radd_gen. Qed.

End Radd.
