(** * Confluence of the erased system (1): the rules at minimal arity

    The auxiliary rules ([EtaDefs.eta_rule]) of a head [kn] overlap with
    its rules and with each other, and these critical pairs close only
    by beta ([f x y z ⇝ r]: [f a b] reduces to [λ. r[a,b,#0]] and to
    [(λλ. r[a,#1,#0]) b]); so the auxiliary rules are not confluent on
    their own, and the confluence of the rules with them is not a
    Hindley–Rosen combination. Instead, every rule and auxiliary rule of
    a head [kn] is simulated by one rule at the minimal arity: with
    [K := re_ntrail Σ kn] (the number of trailing pattern variables of
    the rules of [kn], [EtaDefs.re_ntrail]),
    [f a1 … am ⇝ λ^K. r] when [f a1 … am #K-1 … #0 ⇝ r] is a rule step
    ([rmin_step]; domains [eta_dom], annotations [eta_ann]). This rule
    set [rules_min Σ0] (for a fixed environment [Σ0]) has one arity per
    head, and it is orthogonal: it satisfies [RewRules.rew_rules_ok]
    ([rules_min_ok]), so [RewConfluence.redx_confluent] applies to it.

    The stability of the parallel rule steps ([rr_prew]) is the only
    field that uses the patterns ([re_ntrail_cover]): parallel steps in
    the arguments keep them instances of the same patterns. It needs the
    parallel steps of [rules_min] under substitution, which RewPar.v
    proves from [rew_rules_ok]; they are reproved here from [rr_inst]
    alone ([prew_inst_gen]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICSigmaCalculus PCUICOnFreeVars PCUICUnivSubst PCUICTyping PCUICReduction PCUICEquality
     PCUICWeakeningConv.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewPar RewParConfl RewEvar RewMetaCumulWsErase
     EtaDefs EtaBasic EtaPattern EtaCommuteStr EtaCommute.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Parallel rule steps under substitution, from [rr_inst] alone *)

Section PrewGen.
Context `{R : rew_rules}.
Hypothesis hinst : forall Σ σ t u, rew_step Σ t u -> rew_step Σ (inst σ t) (inst σ u).

Lemma prew_rename_gen (Σ : global_env) f t u :
  prew Σ t u -> prew Σ (rename f t) (rename f u).
Proof.
  move=> h; move: f; apply: (prew_rect_all Σ (fun t u => forall f,
    prew Σ (rename f t) (rename f u))) h => /=; try by move=> *; constructor.
  - move=> kn ui args args' u0 a hr f; rw rename_mkApps_rp /=.
    apply: (prew_rule _ _ _ _ (map (rename f) args')).
    + by apply: All2_map_prew a _ => x y [_ ih]; exact: ih.
    + have h1 := hinst Σ (ren f) _ _ hr.
      by rw -(rename_inst f u0) -(rename_inst f (mkApps _ _)) rename_mkApps_rp /= in h1.
  - by move=> na A A' B B' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na A A' b b' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] f; constructor;
      [exact: ih1|exact: ih2|exact: ih3].
  - by move=> f f' a a' [_ ih1] [_ ih2] g; constructor; [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs f.
    apply: prew_case => /=.
    + by apply: All2_map_prew hpar _ => x y [_ ih]; exact: ih.
    + by rw hu.
    + by [].
    + by rw hctx; exact: ihr.
    + exact: ihc.
    + apply: All2_map_prew hbrs _ => x y [e [_ ih]] /=; rw e.
      by split; [|exact: ih].
  - by move=> p c c' [_ ih] f; constructor; exact: ih.
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_prew a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> p p' hp f; constructor.
    by apply: onPrims_map_prew hp _ => x y [_ ih]; exact: ih.
Qed.

Lemma prew_lift_gen (Σ : global_env) n k t u :
  prew Σ t u -> prew Σ (lift n k t) (lift n k u).
Proof. by move=> h; rw !lift_rename; exact: prew_rename_gen. Qed.

Lemma prew_up_gen (Σ : global_env) k σ τ :
  (forall i, prew Σ (σ i) (τ i)) -> forall i, prew Σ (up k σ i) (up k τ i).
Proof.
  move=> h i; rw /up; case: (k <=? i); last exact: prew_refl.
  exact: prew_rename_gen.
Qed.

Lemma prew_inst_gen (Σ : global_env) σ τ t u :
  (forall i, prew Σ (σ i) (τ i)) -> noevar t -> prew Σ t u -> prew Σ (inst σ t) (inst τ u).
Proof.
  move=> + + h; move: σ τ; apply: (prew_rect_all Σ (fun t u => forall σ τ,
    (forall i, prew Σ (σ i) (τ i)) -> noevar t -> prew Σ (inst σ t) (inst τ u))) h => /=;
    try by move=> *; constructor.
  - move=> kn ui args args' u0 a hr σ τ hστ; rw noevar_mkApps inst_mkApps /= => hn.
    apply: (prew_rule _ _ _ _ (map (inst τ) args')).
    + apply: All2_map_prew (All2_forallb_l _ _ _ _ a hn) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
    + by have := hinst Σ τ _ _ hr; rw inst_mkApps /=.
  - by move=> n σ τ hστ.
  - by [].
  - by move=> na A A' B B' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: prew_up_gen].
  - by move=> na A A' b b' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: prew_up_gen].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] σ τ hστ /andP[/andP[h1 h2] h3];
      constructor; [exact: ih1|exact: ih2|apply: ih3 => //; exact: prew_up_gen].
  - by move=> f f' a a' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs σ τ hστ
      /andP[/andP[/andP[/andP[hp _] hr] hc] hb].
    apply: prew_case => /=.
    + apply: All2_map_prew (All2_forallb_l _ _ _ _ hpar hp) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
    + by rw hu.
    + by [].
    + by rw hctx; apply: ihr => //; exact: prew_up_gen.
    + exact: ihc.
    + apply: All2_map_prew (All2_forallb_l _ _ _ _ hbrs hb) _ => x y [[e [_ ih]] /andP[_ hx]] /=.
      by rw e; split; [|apply: ih => //; exact: prew_up_gen].
  - by move=> p c c' [_ ih] σ τ hστ h; constructor; exact: ih.
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_prew (All2_forallb_l _ _ _ _ a hm) _ => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: prew_up_gen|]].
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_prew (All2_forallb_l _ _ _ _ a hm) _ => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: prew_up_gen|]].
  - move=> p p' hp σ τ hστ; case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /= hn.
    1-3: by do 2 constructor.
    move: hn => /andP[/andP[h1 h2] h3]; do 2 constructor => //=.
    + exact: ihd.
    + exact: iht.
    + apply: All2_map_prew (All2_forallb_l _ _ _ _ hv h3) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
Qed.

Lemma prew_subst_gen (Σ : global_env) s s' k t u :
  All2 (prew Σ) s s' -> noevar t -> prew Σ t u -> prew Σ (subst s k t) (subst s' k u).
Proof.
  move=> hs hn h; rw !subst_inst_aux; apply: prew_inst_gen hn h; apply: prew_up_gen => i.
  rw /subst_fn (All2_length hs); case E: (nth_error s i) => [x|].
  - by have [x' [-> hx]] := All2_nth_error_Some _ _ hs E.
  - by rw (All2_nth_error_None _ hs E); exact: prew_refl.
Qed.

End PrewGen.

(** ** Instances of patterns: parallel steps and lifting *)

Section Patterns.
Context `{R : rew_rules}.

Lemma prew_rpat_fill (Σ : global_env) p xs a' : #|xs| = rpat_arity p ->
  prew Σ (rpat_fill p xs) a' ->
  ∑ xs', [× a' = rpat_fill p xs', #|xs'| = rpat_arity p & All2 (prew Σ) xs xs'].
Proof.
  case: p => [|i|f|u n]; case: xs => [|x [|y xs]] //= e.
  - by move=> h; exists [a']; split => //; constructor.
  - move/prew_tPrim_inv => [q [-> o]]; exists []; split => //.
    by move E: (primInt; primIntModel i) o => z o; case: o E => // ? [<-].
  - move/prew_tPrim_inv => [q [-> o]]; exists []; split => //.
    by move E: (primFloat; primFloatModel f) o => z o; case: o E => // ? [<-].
  - move/prew_tPrim_inv => [q [-> o]].
    move E: (primArray; _) o => z o; case: o E => // a1 a2 hu hd ht hv E.
    have {}E : a1 = {| array_universe := u; array_type := x; array_default := y;
      array_value := xs |} by case: E.
    subst a1; case: a2 hu hd ht hv => u2 t2 d2 v2 /= <- hd ht hv.
    exists (t2 :: d2 :: v2); split => //=.
    + by rw -(All2_length hv) e.
    + by apply: All2_cons => //; apply: All2_cons.
Qed.

Lemma All2_prew_rpat_fill (Σ : global_env) ps xss args' : rpat_inst ps xss ->
  All2 (prew Σ) (map2 rpat_fill ps xss) args' ->
  ∑ xss', [× args' = map2 rpat_fill ps xss', rpat_inst ps xss' & All2 (All2 (prew Σ)) xss xss'].
Proof.
  move=> hi; elim: hi args' => [|p ps' xs xss0 e _ ih] args' /= h.
  - by inversion h; subst; exists []; split => //; constructor.
  - inversion h as [|? a' ? l' hp hl]; subst.
    have [xs' [-> e' hxs]] := prew_rpat_fill _ _ _ _ e hp.
    have [xss' [-> hi' hall]] := ih _ hl.
    by exists (xs' :: xss'); split => //; constructor.
Qed.

End Patterns.

Lemma All2_concat_gen {A B} (P : A -> B -> Type) xss xss' :
  All2 (All2 P) xss xss' -> All2 P (concat xss) (concat xss').
Proof. by elim=> [|xs xs' l l' h _ ih] //=; exact: All2_app. Qed.

Lemma lift_rpat_fill n k p xs : #|xs| = rpat_arity p ->
  lift n k (rpat_fill p xs) = rpat_fill p (map (lift n k) xs).
Proof. by case: p => [|i|f|u m] /=; case: xs => [|x [|y xs]] //=. Qed.

Lemma map_lift_rpat_fill n k ps xss : rpat_inst ps xss ->
  map (lift n k) (map2 rpat_fill ps xss) = map2 rpat_fill ps (map (map (lift n k)) xss).
Proof.
  elim=> [|p ps' xs xss' e _ ih] //=.
  by rw ih (lift_rpat_fill _ _ _ _ e).
Qed.

Lemma unlift_rpat_fill n p xs a : #|xs| = rpat_arity p ->
  rpat_fill p xs = lift0 n a ->
  ∑ ys, [× xs = map (lift0 n) ys, a = rpat_fill p ys & #|ys| = rpat_arity p].
Proof.
  case: p => [|i|f|u m]; case: xs => [|x [|y xs]] //= e.
  - by move=> ->; exists [a].
  - case: a => // -[tg md] /= E; exists []; split => //.
    by case: md E => //= ? [->].
  - case: a => // -[tg md] /= E; exists []; split => //.
    by case: md E => //= ? [->].
  - move/lift_tPrim_arr_inv => [a0 [-> E]].
    case: a0 E => u0 t0 d0 v0; rw /map_array_model /= => [[eu et ed ev]]; subst.
    exists (t0 :: d0 :: v0); split => //=.
    by move: e; rw length_map.
Qed.

Lemma unlift_map2_rpat_fill n ps xss args : rpat_inst ps xss ->
  map2 rpat_fill ps xss = map (lift0 n) args ->
  ∑ yss, [× xss = map (map (lift0 n)) yss, args = map2 rpat_fill ps yss & rpat_inst ps yss].
Proof.
  move=> hi; elim: hi args => [|p ps' xs xss0 e _ ih] [|a args] //= E.
  - by exists []; split => //; constructor.
  - case: E => /(unlift_rpat_fill _ _ _ _ e) [ys [-> -> eys]] /ih [yss [-> -> hi']].
    by exists (ys :: yss); split => //; constructor.
Qed.

Lemma rpat_ntrail_split K ps : K <= rpat_ntrail ps -> ∑ ps1, ps = ps1 ++ repeat rp_var K.
Proof.
  rw /rpat_ntrail => h.
  suff [qs e] : ∑ qs, List.rev ps = repeat rp_var K ++ qs.
  { exists (List.rev qs); rw -(rev_involutive ps) e rev_app_distr.
    by rw rev_repeat. }
  elim: K (List.rev ps) h => [|K ih] [|p qs] //= h.
  - by exists [].
  - by exists (p :: qs).
  - lia.
  - case: p h => //= h; [|lia..].
    have [qs' ->] := ih qs ltac:(lia).
    by exists qs'.
Qed.

Lemma rpat_inst_repeat_var K xss : rpat_inst (repeat rp_var K) xss ->
  ∑ ys, xss = map (fun x => [x]) ys × map2 rpat_fill (repeat rp_var K) xss = ys.
Proof.
  elim: K xss => [|K ih] xss /= h.
  - by inversion h; subst; exists [].
  - inversion h as [|? xs ? xss0 e hl]; subst; clear h.
    move: e hl; case: xs => [|x [|? ?]] // _ hl.
    have [ys [-> e]] := ih _ hl.
    by exists (x :: ys); split => //=; rw e.
Qed.

Lemma rpat_inst_repeat_var_map K ys : #|ys| = K ->
  rpat_inst (repeat rp_var K) (map (fun x => [x]) ys).
Proof.
  elim: K ys => [|K ih] [|y ys] //= e; first by constructor.
  by constructor => //; apply: ih; lia.
Qed.

Lemma map2_rpat_fill_var ys : map2 rpat_fill (repeat rp_var #|ys|) (map (fun x => [x]) ys) = ys.
Proof. by elim: ys => //= y ys ->. Qed.

(** ** Iterated lambdas and variables *)

(** [λ^k. t], with erased domains and annotations. *)
Fixpoint lams (k : nat) (t : term) : term :=
  match k with
  | 0 => t
  | S k => tLambda eta_ann eta_dom (lams k t)
  end.

(** [#k-1 … #0]. *)
Fixpoint rels (k : nat) : list term :=
  match k with
  | 0 => []
  | S k => tRel k :: rels k
  end.

Lemma length_rels k : #|rels k| = k.
Proof. by elim: k => //= k ->. Qed.

Lemma erase_dom_lams k t : erase_dom (lams k t) = lams k (erase_dom t).
Proof. by elim: k => //= k ->. Qed.

Lemma map_erase_rels k : map erase_dom (rels k) = rels k.
Proof. by elim: k => //= k ->. Qed.

Lemma inst_up_lift0 k σ t : inst (up k σ) (lift0 k t) = lift0 k (inst σ t).
Proof. by rw !lift0_rename !rename_inst; sigma. Qed.

Lemma in_rels k x : In x (rels k) -> exists i, x = tRel i /\ i < k.
Proof. elim: k => //= k ih [<-|/ih [i [-> h]]]; [exists k|exists i]; split => //; lia. Qed.

Lemma up_lt k σ i : i < k -> up k σ i = tRel i.
Proof. by rw /up => h; case: (Nat.leb_spec k i) => //; lia. Qed.

Lemma map_inst_up_rels k σ : map (inst (up k σ)) (rels k) = rels k.
Proof.
  rw -{2}(map_id (rels k)); apply: map_ext_in => x /in_rels [i [-> h]] /=.
  exact: up_lt.
Qed.

Lemma inst_lams k σ t : inst σ (lams k t) = lams k (inst (up k σ) t).
Proof.
  elim: k σ => [|k ih] σ /=.
  - by sigma.
  - rw ih; congr (tLambda _ _ (lams _ _)); apply: inst_ext => i.
    by rw up_up Nat.add_1_r.
Qed.

Lemma subst_instance_lams u k t : subst_instance u (lams k t) = lams k (subst_instance u t).
Proof. by elim: k => //= k ih; rw -ih. Qed.

Lemma map_subst_instance_rels u k : map (subst_instance u) (rels k) = rels k.
Proof. by elim: k => //= k ->. Qed.

Lemma erase_evars_lams k t : erase_evars (lams k t) = lams k (erase_evars t).
Proof. by elim: k => //= k ->. Qed.

Lemma map_erase_evars_rels k : map erase_evars (rels k) = rels k.
Proof. by elim: k => //= k ->. Qed.

Lemma noevar_lams k t : noevar (lams k t) = noevar t.
Proof. by elim: k => //= k ->. Qed.

Lemma forallb_noevar_rels k : forallb noevar (rels k).
Proof. by elim: k. Qed.

Lemma on_free_vars_lams P k t :
  on_free_vars (shiftnP k P) t -> on_free_vars P (lams k t).
Proof.
  elim: k P => //= [|k ih] P h.
  - by move: h; rw shiftnP0.
  - apply: ih; move: h; apply: on_free_vars_impl => i.
    by rw shiftnP_add Nat.add_1_r.
Qed.

Lemma on_free_vars_rels P k : forallb (on_free_vars (shiftnP k P)) (rels k).
Proof.
  apply/forallb_forall => x /in_rels [i [-> h]] /=; rw /shiftnP.
  by case: (Nat.ltb_spec i k) => //; lia.
Qed.

Lemma mkApps_lift_rels k kn ui args :
  mkApps (lift0 k (mkApps (tConst kn ui) args)) (rels k) =
  mkApps (tConst kn ui) (map (lift0 k) args ++ rels k).
Proof. by rw lift_mkApps mkApps_app. Qed.

(** ** The rules at minimal arity *)

Section Min.
Context `{R : rew_rules} {cf : checker_flags} (HE : rew_rules_eta R) (Σ0 : global_env).

(** The number of trailing pattern variables of the rules of [kn]. *)
Definition ntr (kn : kername) : nat := @re_ntrail R cf HE Σ0 kn.

Definition rmin_step (t u : term) : Type :=
  ∑ kn ui args r, [× t = mkApps (tConst kn ui) args,
    @rew_step R Σ0 (mkApps (lift0 (ntr kn) t) (rels (ntr kn))) r & u = lams (ntr kn) r].

(** The rule set; it is used in [Σ0] only. *)
Definition rules_min : rew_rules :=
  {| rew_step _ t u := rmin_step t u; rew_env Σ := Σ = Σ0 |}.

Context (HR : rew_rules_ok R) (henv : @rew_env R Σ0).

Lemma rmin_head Σ t u : Σ = Σ0 -> rmin_step t u ->
  exists kn ui args cb, [/\ t = mkApps (tConst kn ui) args,
    declared_constant Σ kn cb & cst_body cb = None].
Proof.
  move=> -> [kn [ui [args [r [et hr eu]]]]].
  have [kn' [ui' [args' [cb [e hd hb]]]]] := rr_head HR Σ0 _ _ henv hr.
  move: e; rw et mkApps_lift_rels => /mkApps_tConst_inj [? ? _]; subst kn' ui'.
  by exists kn, ui, args, cb.
Qed.

Lemma rmin_arity kn ui ui' args args' u u' :
  rmin_step (mkApps (tConst kn ui) args) u -> rmin_step (mkApps (tConst kn ui') args') u' ->
  #|args| = #|args'|.
Proof.
  move=> [kn0 [ui0 [args0 [r [/mkApps_tConst_inj [? ? ?] hr _]]]]]; subst.
  move=> [kn1 [ui1 [args1 [r' [/mkApps_tConst_inj [? ? ?] hr' _]]]]]; subst.
  move: hr hr'; rw !mkApps_lift_rels => hr hr'.
  have := rr_arity HR Σ0 _ _ _ _ _ _ _ hr hr'; rw !length_app !length_map; lia.
Qed.

Lemma rmin_det t u u' : rmin_step t u -> rmin_step t u' -> u = u'.
Proof.
  move=> [kn [ui [args [r [et hr ->]]]]] [kn' [ui' [args' [r' [et' hr' ->]]]]].
  move: et'; rw et => /mkApps_tConst_inj [? ? ?]; subst.
  by rw (rr_det HR _ _ _ _ hr hr').
Qed.

Lemma rmin_inst σ t u : rmin_step t u -> rmin_step (inst σ t) (inst σ u).
Proof.
  move=> [kn [ui [args [r [-> hr ->]]]]].
  exists kn, ui, (map (inst σ) args), (inst (up (ntr kn) σ) r); split.
  - by rw inst_mkApps.
  - have := rr_inst HR Σ0 (up (ntr kn) σ) _ _ hr.
    by rw inst_mkApps inst_up_lift0 map_inst_up_rels inst_mkApps.
  - exact: inst_lams.
Qed.

Lemma rmin_subst_instance ui' t u :
  rmin_step t u -> rmin_step (subst_instance ui' t) (subst_instance ui' u).
Proof.
  move=> [kn [ui [args [r [-> hr ->]]]]].
  exists kn, (subst_instance ui' ui), (map (subst_instance ui') args), (subst_instance ui' r).
  split.
  - by rw subst_instance_mkApps.
  - have := rr_subst_instance HR Σ0 ui' _ _ hr.
    by rw subst_instance_mkApps subst_instance_lift map_subst_instance_rels subst_instance_mkApps.
  - exact: subst_instance_lams.
Qed.

Lemma rmin_on_free_vars P t u : rmin_step t u -> on_free_vars P t -> on_free_vars P u.
Proof.
  move=> [kn [ui [args [r [et hr ->]]]]] ht; apply: on_free_vars_lams.
  apply: (rr_on_free_vars HR Σ0 _ _ _ hr).
  rw on_free_vars_mkApps on_free_vars_rels andb_true_r.
  by apply: on_free_vars_lift0; rw addnP_shiftnP.
Qed.

Lemma rmin_noevar t u : rmin_step t u -> noevar t -> noevar u.
Proof.
  move=> [kn [ui [args [r [et hr ->]]]]] ht; rw noevar_lams.
  apply: (rr_noevar HR Σ0 _ _ hr).
  by rw noevar_mkApps noevar_lift ht forallb_noevar_rels.
Qed.

Lemma rmin_erase t u : rmin_step t u -> rmin_step (erase_evars t) (erase_evars u).
Proof.
  move=> [kn [ui [args [r [-> hr ->]]]]].
  exists kn, ui, (map erase_evars args), (erase_evars r); split.
  - by rw erase_evars_mkApps.
  - have := rr_erase HR Σ0 _ _ hr.
    by rw !erase_evars_mkApps erase_evars_lift map_erase_evars_rels erase_evars_mkApps.
  - exact: erase_evars_lams.
Qed.

Definition dctx (k : nat) : context := repeat (vass eta_ann eta_dom) k.

Lemma length_dctx k : #|dctx k| = k.
Proof. exact: repeat_length. Qed.

Lemma dctx_snoc Γ k : (Γ ,, vass eta_ann eta_dom) ,,, dctx k = Γ ,,, dctx (S k).
Proof. by elim: k => //= k; rw /app_context /= => ->. Qed.

Lemma red_lams (Σ : global_env) Γ k t u :
  red Σ (Γ ,,, dctx k) t u -> red Σ Γ (lams k t) (lams k u).
Proof.
  elim: k Γ => //= k ih Γ h; apply: red_abs; first exact: rt_refl.
  by apply: ih; rw dctx_snoc.
Qed.

Lemma on_ctx_free_vars_dctx Γ k :
  on_ctx_free_vars xpredT Γ -> on_ctx_free_vars xpredT (Γ ,,, dctx k).
Proof.
  move=> h; elim: k => //= k ih.
  by have := on_ctx_free_vars_snocS xpredT (Γ ,,, dctx k) (vass eta_ann eta_dom);
    rw !shiftnP_xpredT ih.
Qed.

Lemma OnOne2_red1_lift (Σ : global_env) {wfΣ : wf Σ} Γ k args args' :
  forallb (on_free_vars xpredT) args -> OnOne2 (red1 Σ Γ) args args' ->
  OnOne2 (red1 Σ (Γ ,,, dctx k)) (map (lift0 k) args) (map (lift0 k) args').
Proof.
  move=> hw h; elim: h hw => {args args'} [x y l hxy|x l l' _ ih] /= /andP[hx hl].
  - constructor; have := weakening_red1 Γ [] (dctx k) x y wfΣ hx hxy.
    by rw length_dctx.
  - by constructor; exact: ih.
Qed.

Lemma rmin_red1 {wfΣ0 : wf Σ0} Γ kn ui args args' u :
  on_ctx_free_vars xpredT Γ -> forallb (on_free_vars xpredT) args ->
  rmin_step (mkApps (tConst kn ui) args) u -> OnOne2 (red1 Σ0 Γ) args args' ->
  ∑ u', rmin_step (mkApps (tConst kn ui) args') u' × red Σ0 Γ u u'.
Proof.
  move=> hΓ hw [kn0 [ui0 [args0 [r [/mkApps_tConst_inj [e1 e2 e3] hr ->]]]]] h.
  subst kn0 ui0 args0.
  move: hr; rw mkApps_lift_rels => hr.
  have h1 : OnOne2 (red1 Σ0 (Γ ,,, dctx (ntr kn))) (map (lift0 (ntr kn)) args ++ rels (ntr kn))
      (map (lift0 (ntr kn)) args' ++ rels (ntr kn)).
  { by apply: OnOne2_app_r; exact: OnOne2_red1_lift. }
  have hw1 : forallb (on_free_vars xpredT) (map (lift0 (ntr kn)) args ++ rels (ntr kn)).
  { rw forallb_app forallb_map; apply/andP; split.
    - by move: hw; apply: forallb_impl => x _ hx; apply: on_free_vars_lift0.
    - by have := on_free_vars_rels xpredT (ntr kn); rw shiftnP_xpredT. }
  have [u' [hr' hred]] := rr_red1 HR Σ0 _ _ _ _ _ _ henv (on_ctx_free_vars_dctx _ _ hΓ) hw1 hr h1.
  exists (lams (ntr kn) u'); split; last exact: red_lams.
  exists kn, ui, args', u'; split => //.
  by rw mkApps_lift_rels.
Qed.

Lemma rmin_eq_term (Σ' : global_env) (cu : conv_pb -> Universe.t -> Universe.t -> Prop)
    (cs : conv_pb -> sort -> sort -> Prop) t t' u :
  RelationClasses.Reflexive (cu Conv) -> RelationClasses.Reflexive (cs Conv) ->
  rmin_step t u -> eq_term_upto_univ Σ' cu cs Conv t t' ->
  ∑ u', rmin_step t' u' × eq_term_upto_univ Σ' cu cs Conv u u'.
Proof.
  move=> hcu hcs [kn [ui [args [r [-> hr ->]]]]] /eq_term_upto_univ_mkApps_l_inv
    [f' [args' [[hf ha] ->]]].
  have [ui' ef] : ∑ ui', f' = tConst kn ui'.
  { by move E: (tConst kn ui) hf => f0 hf; case: hf E => // c ui0 ui1 _ [-> _]; exists ui1. }
  subst f'.
  have he : eq_term_upto_univ Σ' cu cs Conv
      (mkApps (lift0 (ntr kn) (mkApps (tConst kn ui) args)) (rels (ntr kn)))
      (mkApps (lift0 (ntr kn) (mkApps (tConst kn ui') args')) (rels (ntr kn))).
  { rw !mkApps_lift_rels; apply: eq_term_upto_univ_mkApps.
    - by inversion hf; constructor.
    - apply: All2_app; last by apply: All2_refl => x; reflexivity.
      solve_all; exact: eq_term_upto_univ_lift. }
  have [u' [hr' hu']] := rr_eq_term HR Σ0 Σ' cu cs _ _ _ hcu hcs hr he.
  exists (lams (ntr kn) u'); split.
  - by exists kn, ui', args', u'.
  - elim: (ntr kn) => //= k ih; constructor => //; reflexivity.
Qed.

Lemma rmin_hinst Σ σ t u :
  @rew_step rules_min Σ t u -> @rew_step rules_min Σ (inst σ t) (inst σ u).
Proof. exact: rmin_inst. Qed.

Lemma prew_lams {R' : rew_rules} (Σ : global_env) k t t' :
  @prew R' Σ t t' -> @prew R' Σ (lams k t) (lams k t').
Proof. by elim: k => //= k ih h; apply: prew_lambda; [exact: prew_refl|exact: ih]. Qed.

Lemma rmin_prew (Σ : global_env) kn ui args args' u :
  rmin_step (mkApps (tConst kn ui) args) u -> All2 (@prew rules_min Σ) args args' ->
  ∑ u', rmin_step (mkApps (tConst kn ui) args') u' × @prew rules_min Σ u u'.
Proof.
  move=> [kn0 [ui0 [args0 [r [/mkApps_tConst_inj [e1 e2 e3] hr ->]]]]] ha.
  subst kn0 ui0 args0.
  move: hr; rw mkApps_lift_rels => hr.
  have [kn1 [ui1 [ps [xss [r0 [E -> hi hn hrule hK]]]]]] := re_ntrail_cover HE Σ0 _ _ henv hr.
  move: E => /mkApps_tConst_inj [e1 e2 E]; subst kn1 ui1.
  have [ps1 eps] := rpat_ntrail_split _ _ hK; subst ps.
  have [xss1 [xss2 [exss [hi1 hi2]]]] := All2_app_inv_l _ _ _ _ _ _ hi; subst xss.
  have [ys [exs2 ef2]] := rpat_inst_repeat_var _ _ hi2; subst xss2.
  change (re_ntrail HE Σ0 kn) with (ntr kn) in *.
  move: E; rw map2_app; [exact: All2_length hi1|exact: All2_length hi2|].
  rw ef2 => /app_inj_length_r [].
  { by have := All2_length hi2; rw repeat_length length_map length_rels => <-. }
  move=> E1 ey; subst ys.
  have [yss [exs1 eargs hiy]] := unlift_map2_rpat_fill _ _ _ _ hi1 (esym E1).
  subst xss1 args.
  have [yss' [eargs' hiy' hall]] := All2_prew_rpat_fill Σ _ _ _ hiy ha; subst args'.
  pose xss' := map (map (lift0 (ntr kn))) yss' ++ map (fun x => [x]) (rels (ntr kn)).
  have hi' : rpat_inst (ps1 ++ repeat rp_var (ntr kn)) xss'.
  { apply: All2_app; first exact: rpat_inst_map.
    by apply: rpat_inst_repeat_var_map; rw length_rels. }
  have hr' := hrule _ hi'.
  exists (lams (ntr kn) (subst0 (concat xss') r0)); split.
  - have l1 : #|ps1| = #|map (map (lift0 (ntr kn))) yss'| by rw length_map (All2_length hiy').
    have l2 : #|repeat rp_var (ntr kn)| = #|map (fun x => [x]) (rels (ntr kn))|.
    { by rw repeat_length length_map length_rels. }
    exists kn, ui, (map2 rpat_fill ps1 yss'), (subst0 (concat xss') r0); split => //.
    move: hr'; rw mkApps_lift_rels /xss' (map2_app _ _ _ _ _ l1 l2).
    by rw ef2 (map_lift_rpat_fill _ _ _ _ hiy').
  - apply: prew_lams; apply: (prew_subst_gen rmin_hinst) => //; last exact: prew_refl.
    apply: All2_concat_gen; apply: All2_app.
    + apply: All2_map; eapply All2_impl; [exact hall|] => xs xs' h.
      apply: All2_map; eapply All2_impl; [exact h|] => x x' hx.
      exact: (prew_lift_gen rmin_hinst).
    + by apply: All2_refl => x; apply: All2_refl => y; exact: prew_refl.
Qed.

Lemma rules_min_ok {wfΣ0 : wf Σ0} : rew_rules_ok rules_min.
Proof.
  constructor.
  - move=> Σ t u /= e h; exact: rmin_head e h.
  - move=> Σ kn ui ui' args args' u u' /= h h'; exact: rmin_arity h h'.
  - move=> Σ t u u' /= h h'; exact: rmin_det h h'.
  - move=> Σ σ t u /= h; exact: rmin_inst h.
  - move=> Σ ui t u /= h; exact: rmin_subst_instance h.
  - move=> Σ Σ' t u _ /= h; exact: h.
  - move=> Σ P t u /= h; exact: rmin_on_free_vars h.
  - move=> Σ Γ kn ui args args' u /= -> hΓ hw h hr; exact: rmin_red1 hΓ hw h hr.
  - move=> Σ kn ui args args' u _ /= h ha; exact: rmin_prew h ha.
  - move=> Σ t u /= h; exact: rmin_noevar h.
  - move=> Σ Σ' cu cs t t' u hcu hcs /= h he; exact: rmin_eq_term hcu hcs h he.
  - move=> Σ t u /= h; exact: rmin_erase h.
Qed.

End Min.
