(** * Confluence of the erased system (2): the rules at minimal arity
    simulate the extended steps

    The rules at minimal arity ([EtaCRMin.rules_min]) and the extended
    steps with the auxiliary rules ([EtaDefs.red1xp]) simulate each other:
    - a step of [rules_min] is an extended step ([red1x_min_red1xp]): at
      [K = 0] a rule step, at [K > 0] an auxiliary step ([eta_rule_lams]);
    - an extended step is simulated by steps of [rules_min], up to the
      erasure ([red1xp_min]): a rule or auxiliary step at [f a1 … am] (an
      [R]-step at [f a1 … am #j-1 … #0], [j <= K] by the uniformity
      [re_ntrail_max] / [re_ntrail_cover]) is the [rules_min] step at the
      first [m + j - K] arguments followed by [K - j] beta steps
      ([root_sim]). Each beta step instantiates the [R]-step ([rr_inst]),
      the last one is the given step ([rr_det]): [beta_chain].
    Hence the erasure maps the steps of [rules_min] to the erased system
    ([redx_min_xers]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICSigmaCalculus PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta RewRules RewParConfl RewMetaCumulWs EtaDefs EtaBasic EtaPattern
     EtaCommuteStr EtaCommute EtaDom EtaCRMin.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Iterated lambdas, variables and substitutions *)

Lemma subst_lams s k m t : subst s k (lams m t) = lams m (subst s (m + k) t).
Proof. by elim: m k => //= m ih k; rw ih; do 3 f_equal; lia. Qed.

Lemma lift_rels_succ k t :
  mkApps (lift0 (S k) t) (rels (S k)) = mkApps (lift0 k (tApp (lift0 1 t) (tRel 0))) (rels k).
Proof.
  rw /= simpl_lift; [lia|lia|]; rw Nat.add_1_r.
  by have -> : k + 0 = k by lia.
Qed.

(** One beta step on the left-hand side: the variable [#m] becomes [b]. *)
Lemma inst_lhs_succ m b kn ui pre :
  inst (up m (subst_fn [b])) (mkApps (lift0 (S m) (mkApps (tConst kn ui) pre)) (rels (S m))) =
  mkApps (lift0 m (mkApps (tConst kn ui) (pre ++ [b]))) (rels m).
Proof.
  rw /= inst_mkApps /= mkApps_app; f_equal; last exact: map_inst_up_rels.
  have -> : lift0 (S m) (mkApps (tConst kn ui) pre) = lift0 m (lift0 1 (mkApps (tConst kn ui) pre)).
  { by rw simpl_lift; [lia|lia|]; rw Nat.add_1_r. }
  rw inst_up_lift0.
  have e : (lift0 1 (mkApps (tConst kn ui) pre)).[subst_fn [b]] = mkApps (tConst kn ui) pre.
  { rw -(inst_ext _ _ (PCUICInstConv.up_0 _)) -subst_inst_aux; exact: simpl_subst_k. }
  by rw e /up Nat.leb_refl Nat.sub_diag /= lift0_rename.
Qed.

Lemma mkApps_tConst_prefix f l kn ui args :
  mkApps f l = mkApps (tConst kn ui) args -> ∑ l0, f = mkApps (tConst kn ui) l0.
Proof.
  elim/(@rev_ind term): l f args => [|a l ih] f args /=; first by move=> ->; exists args.
  rw mkApps_app /=.
  elim/(@rev_ind term): args => [|a' args' _] //=; rw mkApps_app /= => -[e _].
  exact: ih e.
Qed.

Lemma erase_dom_zipc x y π :
  erase_dom x = erase_dom y -> erase_dom (zipc x π) = erase_dom (zipc y π).
Proof.
  elim: π x y => [|se π ih] x y //= e; apply: ih.
  by rw -erase_fill_hole_idem e erase_fill_hole_idem.
Qed.

Lemma erase_dom_lams k t : erase_dom (lams k t) = lams k (erase_dom t).
Proof. by elim: k => //= k ->. Qed.

(** ** Patterns ending with variables *)

Lemma rpat_fill_rel p xs i : #|xs| = rpat_arity p -> rpat_fill p xs = tRel i -> p = rp_var.
Proof. by case: p => [|?|?|? ?] //=; case: xs => [|? [|? ?]]. Qed.

Lemma rpat_ntrail_app_repeat ps n : n <= rpat_ntrail (ps ++ repeat rp_var n).
Proof.
  rw /rpat_ntrail rev_app_distr rev_repeat.
  by elim: n => [|n ih] /=; lia.
Qed.

Lemma rpat_fills_rels ps xss : rpat_inst ps xss ->
  (forall t, In t (map2 rpat_fill ps xss) -> exists i, t = tRel i) -> ps = repeat rp_var #|ps|.
Proof.
  elim=> [|p ps' xs xss' e _ ih] //= h.
  have [i hi] := h _ (or_introl erefl).
  rw (rpat_fill_rel _ _ _ e hi); congr (_ :: _).
  by apply: ih => t ht; exact: h _ (or_intror ht).
Qed.

Lemma rpat_ntrail_rels ps xss l j : rpat_inst ps xss ->
  map2 rpat_fill ps xss = l ++ rels j -> j <= rpat_ntrail ps.
Proof.
  move=> hi E.
  have hl : #|ps| = #|l| + j.
  { by rw -(length_rels j) -length_app -E (map2_length _ _ _ (All2_length hi)). }
  rw -(firstn_skipn #|l| ps) in hi E *.
  have [xss1 [xss2 [exs [hi1 hi2]]]] := All2_app_inv_l _ _ _ _ _ _ hi; subst xss.
  have l2 : #|skipn #|l| ps| = j by rw length_skipn; lia.
  move: E; rw map2_app; [exact: All2_length hi1|exact: All2_length hi2|].
  move=> /app_inj_length_r [].
  { by rw (map2_length _ _ _ (All2_length hi2)) l2 length_rels. }
  move=> _ E2.
  have := rpat_fills_rels _ _ hi2; rw E2 l2 => -> //.
  - by move=> t /in_rels [i [-> _]]; exists i.
  - exact: rpat_ntrail_app_repeat.
Qed.

Section Sim.
Context `{R : rew_rules} {cf : checker_flags} (HE : rew_rules_eta R) (HR : rew_rules_ok R)
  (Σ0 : global_env) (henv : @rew_env R Σ0).

Notation Rmin := (rules_min HE Σ0).
Notation K kn := (ntr HE Σ0 kn).

(** ** Steps at minimal arity are extended steps *)

Lemma eta_rule_lams k t r : 0 < k ->
  @rew_step R Σ0 (mkApps (lift0 k t) (rels k)) r -> eta_rule Σ0 t (lams k r).
Proof.
  elim: k t r => [|k ih] t r; first lia.
  move=> _; case: k ih => [|k] ih h.
  - exact: er_rule.
  - apply: er_eta; apply: ih; first lia.
    by rw -lift_rels_succ.
Qed.

Lemma rmin_red1xp t u : @rew_step Rmin Σ0 t u -> @rew_step (rew_rules_plus R) Σ0 t u.
Proof.
  move=> [kn [ui [args [r [-> hr ->]]]]] /=.
  case E: (K kn) hr => [|k] hr.
  - by left; move: hr; rw /= lift0_id.
  - by right; apply: eta_rule_lams => //; lia.
Qed.

Lemma red1x_min_red1xp Γ t u : @red1x Rmin Σ0 Γ t u -> red1xp Σ0 Γ t u.
Proof.
  elim=> {Γ t u} Γ.
  - by move=> t u h; apply: red1x_red1.
  - by move=> t u h; apply: red1x_rew; exact: rmin_red1xp.
  - by move=> π t u _ ih; apply: red1x_ctx.
Qed.

Lemma redx_min_xers Γ t u : @redx Rmin Σ0 Γ t u -> xers Σ0 Γ (erase_dom t) (erase_dom u).
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - case: (red1xp_erase_proof HR HE Σ0 Γ x y henv (red1x_min_red1xp _ _ _ h)) => [->|h'].
    + exact: rt_refl.
    + exact: rt_step.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

(** ** Extended steps are steps at minimal arity, up to the erasure *)

Lemma beta_chain Γ kn ui bs j pre r1 r :
  @rew_step R Σ0 (mkApps (lift0 (#|bs| + j) (mkApps (tConst kn ui) pre)) (rels (#|bs| + j))) r1 ->
  @rew_step R Σ0 (mkApps (lift0 j (mkApps (tConst kn ui) (pre ++ bs))) (rels j)) r ->
  red Σ0 Γ (mkApps (lams (#|bs| + j) r1) bs) (lams j r).
Proof.
  elim: bs pre r1 => [|b bs ih] pre r1 /= h1 h2.
  - by rw app_nil_r in h2; rw (rr_det HR _ _ _ _ h1 h2); exact: rt_refl.
  - have h1' := rr_inst HR Σ0 (up (#|bs| + j) (subst_fn [b])) _ _ h1.
    rw inst_lhs_succ -subst_inst_aux in h1'.
    apply: red_trans (ih (pre ++ [b]) _ h1' _); last by rw -app_assoc.
    apply: rt_step; apply: red1_mkApps_f.
    have := red_beta Σ0 Γ eta_ann eta_dom (lams (#|bs| + j) r1) b.
    by rw /subst1 subst_lams Nat.add_0_r.
Qed.

Lemma root_sim Γ j s r :
  @rew_step R Σ0 (mkApps (lift0 j s) (rels j)) r -> @redx Rmin Σ0 Γ s (lams j r).
Proof.
  move=> hr.
  have [kn [ui [ps [xss [r0 [E er hi hn hrule hK]]]]]] := re_ntrail_cover HE Σ0 _ _ henv hr.
  have [l0 el] := mkApps_tConst_prefix _ _ _ _ _ E.
  have [args es] := lift_mkApps_tConst_inv _ _ _ _ _ _ el; subst s.
  move: E; rw mkApps_lift_rels => /mkApps_tConst_inj [_ _ E].
  have hj := rpat_ntrail_rels _ _ _ _ hi (esym E).
  have hmax := re_ntrail_max HE Σ0 _ _ _ _ henv hrule.
  have [ps1 eps] := rpat_ntrail_split _ _ hK; subst ps.
  have [xss1 [xss2 [exss [hi1 hi2]]]] := All2_app_inv_l _ _ _ _ _ _ hi; subst xss.
  have [ys [exs2 ef2]] := rpat_inst_repeat_var _ _ hi2; subst xss2.
  change (re_ntrail HE Σ0 kn) with (K kn) in *.
  move: E; rw map2_app; [exact: All2_length hi1|exact: All2_length hi2|]; rw ef2 => E.
  have hys : #|ys| = K kn by have := All2_length hi2; rw repeat_length length_map.
  have hlen : #|args| + j = #|ps1| + K kn.
  { have := f_equal (@length _) E.
    by rw !length_app length_map length_rels (map2_length _ _ _ (All2_length hi1)) hys. }
  set n := #|args| - (K kn - j).
  rw -(firstn_skipn n args) in hr E *.
  set args1 := firstn n args; set args2 := skipn n args.
  have l2 : #|args2| = K kn - j by rw /args2 length_skipn; lia.
  move: E; rw map_app -app_assoc => /app_inj_length_r [].
  { rw length_app length_map length_rels hys -/args2 l2; lia. }
  move=> E1 E2.
  have [yss1 [exs1 eargs1 hiy]] := unlift_map2_rpat_fill _ _ _ _ hi1 (esym E1).
  pose xss' := map (map (lift0 (K kn))) yss1 ++ map (fun x => [x]) (rels (K kn)).
  have hi' : rpat_inst (ps1 ++ repeat rp_var (K kn)) xss'.
  { apply: All2_app; first exact: rpat_inst_map.
    by apply: rpat_inst_repeat_var_map; rw length_rels. }
  have hr1 := hrule _ hi'.
  have hr1' : @rew_step R Σ0 (mkApps (lift0 (K kn) (mkApps (tConst kn ui) args1)) (rels (K kn)))
    (subst0 (concat xss') r0).
  { have l1 : #|ps1| = #|map (map (lift0 (K kn))) yss1| by rw length_map (All2_length hiy).
    have l3 : #|repeat rp_var (K kn)| = #|map (fun x => [x]) (rels (K kn))|.
    { by rw repeat_length length_map length_rels. }
    move: hr1; rw mkApps_lift_rels /xss' (map2_app _ _ _ _ _ l1 l3).
    have e2 := map2_rpat_fill_var (rels (K kn)); rw length_rels in e2.
    by rw e2 /args1 eargs1 (map_lift_rpat_fill _ _ _ _ hiy). }
  have hmin : @rew_step Rmin Σ0 (mkApps (tConst kn ui) args1)
      (lams (K kn) (subst0 (concat xss') r0)).
  { by exists kn, ui, args1, (subst0 (concat xss') r0). }
  rw mkApps_app.
  have h1 : @redx Rmin Σ0 Γ (mkApps (mkApps (tConst kn ui) args1) args2)
      (mkApps (lams (K kn) (subst0 (concat xss') r0)) args2).
  { apply: redx_mkApps; first by apply: rt_step; apply: red1x_rew; exact: hmin.
    by apply: All2_refl => x; exact: rt_refl. }
  apply: rt_trans h1 _; apply: red_redx.
  have e : K kn = #|args2| + j by lia.
  rw e in hr1'; rw e.
  exact: beta_chain hr1' hr.
Qed.

Lemma eta_rule_R t u : eta_rule Σ0 t u ->
  ∑ j r, @rew_step R Σ0 (mkApps (lift0 j t) (rels j)) r × erase_dom u = erase_dom (lams j r).
Proof.
  elim=> {t u}.
  - move=> na D t r h; exists 1, r; split => //.
  - move=> na D t r _ [j [r' [h e]]]; exists (S j), r'; split.
    + by rw lift_rels_succ.
    + by rw /= e erase_dom_lams.
Qed.

Lemma red1xp_min Γ s u : red1xp Σ0 Γ s u ->
  ∑ z, @redx Rmin Σ0 Γ s z × erase_dom z = erase_dom u.
Proof.
  elim=> {Γ s u} Γ.
  - by move=> t u h; exists u; split => //; apply: rt_step; apply: red1x_red1.
  - move=> t u [h|h].
    + exists u; split => //; have := root_sim Γ 0 t u.
      by rw /= lift0_id; apply.
    + have [j [r [h' e]]] := eta_rule_R _ _ h.
      by exists (lams j r); split => //; exact: root_sim h'.
  - move=> π t u _ [z [hz e]]; exists (zipc z π); split.
    + exact: redx_ctx.
    + exact: erase_dom_zipc.
Qed.

End Sim.
