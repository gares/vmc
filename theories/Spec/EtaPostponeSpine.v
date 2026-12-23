(** * Eta postponement: the spine of an eta-expansion

    Context-free reduction [aredx] (steps valid in every context: rule
    and beta steps), safety of all its reducts ([asafe]), and the spine
    lemma [px_spine]: an eta-expansion [M] of [mkApps h args], [h]
    rigid, beta-reduces to [mkApps h' ms] with related components, or to
    a lambda [λ b] with [px (tApp (lift0 1 k) (tRel 0)) b]; by
    induction on the number of lambdas on [M]'s head spine ([spine_lams]).
    Consequences: a safe expansion of an applied literal does not exist
    ([px_no_lit]), and a rule step at [N] is followed by steps of [M]
    ([px_head_rule]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewMetaCumulWs EtaDefs EtaBasic EtaConfl
     EtaPattern EtaPostponeBase.
Import ListNotations.

Set Default Goal Selector "!".

Section Spine.
Context `{R : rew_rules}.

(** ** Context-free reduction, safety of its reducts *)

Definition aredx (Σ : global_env) (t u : term) : Type := forall Γ, Σ ;;; Γ |- t ⇝x* u.

Lemma aredx_refl Σ t : aredx Σ t t.
Proof. by move=> Γ; exact: rt_refl. Qed.

Lemma aredx_trans Σ t u v : aredx Σ t u -> aredx Σ u v -> aredx Σ t v.
Proof. by move=> h1 h2 Γ; exact: rt_trans (h1 Γ) (h2 Γ). Qed.

Lemma aredx_zipc Σ π t u : aredx Σ t u -> aredx Σ (zipc t π) (zipc u π).
Proof. by move=> h Γ; apply: redx_ctx; exact: h. Qed.

Lemma aredx_fill Σ se t u : aredx Σ t u -> aredx Σ (fill_hole t se) (fill_hole u se).
Proof. by move=> h Γ; apply: redx_ctx1; exact: h. Qed.

Lemma aredx_beta Σ na A b a : aredx Σ (tApp (tLambda na A b) a) (subst10 a b).
Proof. by move=> Γ; apply: rt_step; apply: red1x_red1; constructor. Qed.

Lemma aredx_rew Σ t u : rew_step Σ t u -> aredx Σ t u.
Proof. by move=> h Γ; apply: rt_step; apply: red1x_rew. Qed.

Lemma aredx_app Σ t t' u u' : aredx Σ t t' -> aredx Σ u u' -> aredx Σ (tApp t u) (tApp t' u').
Proof. by move=> h1 h2 Γ; apply: redx_app; [exact: h1|exact: h2]. Qed.

Lemma aredx_lambda Σ na A b b' : aredx Σ b b' -> aredx Σ (tLambda na A b) (tLambda na A b').
Proof. by move=> h Γ; apply: redx_lambda; [exact: rt_refl|exact: h]. Qed.

Lemma aredx_mkApps Σ f f' l l' :
  aredx Σ f f' -> All2 (aredx Σ) l l' -> aredx Σ (mkApps f l) (mkApps f' l').
Proof.
  move=> hf a Γ; apply: redx_mkApps; first exact: hf.
  by apply: All2_mapr a => x y h; exact: h.
Qed.

Definition asafe (Σ : global_env) (t : term) : Prop := forall u, aredx Σ t u -> safe u.

Lemma asafe_safe Σ t : asafe Σ t -> safe t.
Proof. by move=> h; apply: h; exact: aredx_refl. Qed.

Lemma asafe_aredx Σ t u : asafe Σ t -> aredx Σ t u -> asafe Σ u.
Proof. by move=> h hr v hv; apply: h; exact: aredx_trans hr hv. Qed.

Lemma safe_zipc t π : safe (zipc t π) -> safe t.
Proof. by move=> h ρ u e; apply: (h (ρ ++ π)); rw zipc_stack_cat -e. Qed.

Lemma asafe_zipc Σ t π : asafe Σ (zipc t π) -> asafe Σ t.
Proof.
  move=> h u hu; apply: (safe_zipc _ π); apply: h; exact: aredx_zipc.
Qed.

Lemma asafe_fill Σ t se : asafe Σ (fill_hole t se) -> asafe Σ t.
Proof.
  move=> h; exact: (asafe_zipc _ _ [se]).
Qed.

Lemma asafe_app_l Σ f a : asafe Σ (tApp f a) -> asafe Σ f.
Proof. exact: (asafe_fill _ _ (App_l a)). Qed.

Lemma asafe_app_r Σ f a : asafe Σ (tApp f a) -> asafe Σ a.
Proof. exact: (asafe_fill _ _ (App_r f)). Qed.

Lemma asafe_lambda Σ na A b : asafe Σ (tLambda na A b) -> asafe Σ b.
Proof. exact: (asafe_fill _ _ (Lambda_bd na A)). Qed.

Lemma asafe_mkApps Σ f l : asafe Σ (mkApps f l) -> asafe Σ f × All (asafe Σ) l.
Proof.
  elim/(@rev_ind term): l => [|a l ih] /=; first by move=> h; split.
  rw mkApps_app /= => h; have [hf hl] := ih (asafe_app_l _ _ _ h).
  split => //; apply: All_app_inv => //; constructor => //; exact: asafe_app_r h.
Qed.

(** ** Lambdas and head of the spine *)

Definition isRelT (t : term) : bool := if t is tRel _ then true else false.

Fixpoint spine_lams (t : term) : nat :=
  match t with
  | tLambda _ _ b => S (spine_lams b)
  | tApp f _ => spine_lams f
  | _ => 0
  end.

Fixpoint shd (t : term) : term :=
  match t with
  | tLambda _ _ b => shd b
  | tApp f _ => shd f
  | _ => t
  end.

Lemma spine_lams_subst s n t : ~~ isRelT (shd t) -> spine_lams (subst s n t) = spine_lams t.
Proof.
  elim: t n => //=.
  by move=> _ A _ t ih n h; rw ih.
Qed.

Lemma shd_lift n k t : isRelT (shd (lift n k t)) = isRelT (shd t).
Proof. by elim: t k => //= [na A _ b ih|f ih a _] k; rw ih. Qed.

Lemma px_shd k m : px k m -> isRelT (shd m) -> isRelT (shd k).
Proof.
  apply: (px_rect_all (fun k m => isRelT (shd m) -> isRelT (shd k))).
  - by move=> na A k0 b _ /= ih /ih; rw shd_lift.
  - move=> k0 m0 c; case: c => //=.
    + by move=> _ _ _ _ b b' [_ ih].
    + by move=> f f' a a' [_ ih].
Qed.

Definition rigid (h : term) : bool := ~~ isApp h && ~~ isLambda h && ~~ isRelT h.

Lemma shd_mkApps h args : rigid h -> shd (mkApps h args) = h.
Proof.
  move=> hr; elim/(@rev_ind term): args => [|a l ih] /=.
  - by case: h hr.
  - by rw mkApps_app.
Qed.

Lemma subst10_lift_app a f : subst10 a (tApp (lift0 1 f) (tRel 0)) = tApp f a.
Proof.
  rw /subst1 /=; f_equal; [exact: simpl_subst_k [a] f 0 1 erefl|exact: lift0_id].
Qed.

(** ** The spine lemma *)

Definition spine_res (Σ : global_env) (h : term) (args : list term) (m : term) : Type :=
  (∑ h' ms, aredx Σ m (mkApps h' ms) × pxc px h h' × All2 px args ms) +
  (∑ na A b, aredx Σ m (tLambda na A b) ×
     px (tApp (lift0 1 (mkApps h args)) (tRel 0)) b × (spine_lams b < spine_lams m)).

Lemma px_spine_step Σ h n : rigid h ->
  (forall args m, spine_lams m < n -> px (mkApps h args) m -> spine_res Σ h args m) ->
  forall args m, spine_lams m <= n -> px (mkApps h args) m -> spine_res Σ h args m.
Proof.
  move=> hr IH args m hn hp; move E: (mkApps h args) hp => k hp; move: args E hn.
  apply: (px_rect_all (fun k m => forall args, mkApps h args = k -> spine_lams m <= n ->
    spine_res Σ h args m)) hp.
  - move=> na A k0 b hb _ args ek hn; rw /spine_res; right; exists na, A, b.
    rw ek; split; [exact: aredx_refl|split => //=; lia].
  - move=> k0 m0 c args; elim/(@rev_ind term): args => [|a args0 _] /= ek hn.
    + subst k0; rw /spine_res; left; exists m0, []; split; [exact: aredx_refl|split => //].
      exact: (pxc_map (fun x y (p : px x y × _) => p.1) c).
    + rw mkApps_app /= in ek; subst k0; move E: (tApp _ a) c => k1 c.
      case: c E hn => // f f' a0 a' [hf ihf] [ha _] [ef ea] hn; subst f a0.
      case: (ihf args0 erefl hn) => [[h' [ms [r [hh hms]]]]|[na [A [b [r [hb hl]]]]]].
      * rw /spine_res; left; exists h', (ms ++ [a']); split; [|split => //].
        { rw mkApps_app /=; apply: aredx_app => //; exact: aredx_refl. }
        { by apply: All2_app => //; constructor. }
      * have hpx : px (tApp (mkApps h args0) a) (subst10 a' b).
        { rw -subst10_lift_app; exact: px_subst10. }
        have hl' : spine_lams (subst10 a' b) = spine_lams b.
        { apply: spine_lams_subst; apply/negP => /(px_shd _ _ hb) /=.
          rw shd_lift shd_mkApps //; move: hr; rw /rigid; by case: (h). }
        have hr' : aredx Σ (tApp f' a') (subst10 a' b).
        { apply: aredx_trans (aredx_app _ _ _ _ _ r (aredx_refl _ a')) _.
          exact: aredx_beta. }
        have hlt : spine_lams (subst10 a' b) < n by rw hl'; move: hn => /=; lia.
        have hpx' : px (mkApps h (args0 ++ [a])) (subst10 a' b) by rw mkApps_app.
        case: (IH _ _ hlt hpx') => [[h' [ms [r2 [hh hms]]]]|[na2 [A2 [b2 [r2 [hb2 hl2]]]]]].
        { rw /spine_res; left; exists h', ms; split => //; exact: aredx_trans hr' r2. }
        { rw /spine_res; right; exists na2, A2, b2.
          split; [exact: aredx_trans hr' r2|split => //=].
          rw hl' in hl2; lia. }
Qed.

Lemma px_spine Σ h args m : rigid h -> px (mkApps h args) m -> spine_res Σ h args m.
Proof.
  move=> hr; move: {2}(spine_lams m) (le_n (spine_lams m)) => n; elim: n args m => [|n ih] args m hn.
  - by apply: px_spine_step => // ? ? ?; lia.
  - apply: px_spine_step => // args' m' hl; apply: ih; lia.
Qed.

Lemma px_spine_rigid_lift h : rigid h -> rigid (lift0 1 h).
Proof. by case: h. Qed.

Lemma pxc_tPrim_inv p h' : pxc px (tPrim p) h' -> ∑ p', (h' = tPrim p') × onPrims px eq p p'.
Proof.
  move E: (tPrim p) => k c; case: c E => //.
  by move=> p0 p' o [->]; exists p'.
Qed.

Lemma pxc_tConst_inv kn ui h' : pxc px (tConst kn ui) h' -> h' = tConst kn ui.
Proof. by move E: (tConst kn ui) => k c; case: c E => // ?? [-> ->]. Qed.

(** ** No safe expansion of an applied literal *)

Lemma px_no_lit Σ n p args m : spine_lams m <= n -> args <> [] ->
  px (mkApps (tPrim p) args) m -> asafe Σ m -> False.
Proof.
  elim: n p args m => [|n ih] p args m hn ha hp hs;
    case: (px_spine Σ (tPrim p) _ _ isT hp) =>
      [[h' [ms [r [/pxc_tPrim_inv [p' [eh _]] hms]]]]|[na [A [b [r [hb hl]]]]]]; try subst h'.
  1,3: case: ms hms r => [|m0 ms] hms r;
    [by move: (All2_length hms) ha; case: (args) => //|];
    have := asafe_safe _ _ (asafe_mkApps _ (tApp (tPrim p') m0) ms (asafe_aredx _ _ _ hs r)).1;
    move=> /(_ [] (tApp (tPrim p') m0) erefl) //.
  - by lia.
  - have hs' := asafe_lambda _ _ _ _ (asafe_aredx _ _ _ hs r).
    have hb' : px (mkApps (lift0 1 (tPrim p)) (map (lift0 1) args ++ [tRel 0])) b
      by rw mkApps_app -lift_mkApps.
    apply: (ih _ _ _ _ _ hb' hs'); [lia|by case: (map _ _)].
Qed.

(** ** The arguments of a left-hand side *)

Lemma px_mkApps f f' l l' : px f f' -> All2 px l l' -> px (mkApps f l) (mkApps f' l').
Proof.
  move=> hf a; elim: a f f' hf => [|x y l0 l0' r _ ih] f f' hf //=.
  by apply: ih; apply: px_c; apply: pxc_app.
Qed.

Lemma px_prim_safe Σ p m : px (tPrim p) m -> asafe Σ m ->
  ∑ p', aredx Σ m (tPrim p') × onPrims px eq p p'.
Proof.
  move=> hp hs; case: (px_spine Σ (tPrim p) [] _ isT hp) =>
    [[h' [ms [r [/pxc_tPrim_inv [p' [eh o]] hms]]]]|[na [A [b [r [hb hl]]]]]].
  - subst h'; case: ms hms r => [|? ?] hms r; last by depelim hms.
    by exists p'.
  - exfalso; apply: (px_no_lit Σ (spine_lams b) _ [tRel 0] b (le_n _) _ hb) => //.
    exact: asafe_lambda _ _ _ _ (asafe_aredx _ _ _ hs r).
Qed.

Lemma px_rpat Σ p xs m : #|xs| = rpat_arity p -> px (rpat_fill p xs) m -> asafe Σ m ->
  ∑ xs', [× aredx Σ m (rpat_fill p xs'), #|xs'| = rpat_arity p & All2 px xs xs'].
Proof.
  case: p => [|i|f|u n]; case: xs => [|x [|y xs]] //= e hp hs.
  1: by exists [m]; split => //; [exact: aredx_refl|constructor].
  all: have [p' [r o]] := px_prim_safe Σ _ _ hp hs.
  - by exists []; split => //; move: r; depelim o.
  - by exists []; split => //; move: r; depelim o.
  - depelim o; case: a' r e0 p p0 a0 => u' ty' d' v' /= r e0 hd ht hv; subst u'.
    exists (ty' :: d' :: v'); split => //=.
    + by rw -(All2_length hv).
    + by constructor => //; constructor.
Qed.

Lemma All2_px_rpat Σ ps xss ms : rpat_inst ps xss ->
  All2 px (map2 rpat_fill ps xss) ms -> All (asafe Σ) ms ->
  ∑ xss', [× All2 (aredx Σ) ms (map2 rpat_fill ps xss'), rpat_inst ps xss' &
    All2 (All2 px) xss xss'].
Proof.
  move=> hi; elim: hi ms => [|p ps' xs xss0 e _ ih] ms /= h hs.
  - by depelim h; exists []; split => //; constructor.
  - depelim h; depelim hs.
    have [xs' [r1 e1 h1]] := px_rpat Σ _ _ _ e p0 a.
    have [xss' [r2 e2 h2]] := ih _ h hs.
    by exists (xs' :: xss'); split; constructor.
Qed.

Lemma All2_concat_px xss xss' : All2 (All2 px) xss xss' -> All2 px (concat xss) (concat xss').
Proof. by elim=> [|x y l l' r _ ih] //=; apply: All2_app. Qed.

End Spine.

Section HeadRule.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

Lemma rew_step_lift0 Σ t u : rew_step Σ t u -> rew_step Σ (lift0 1 t) (lift0 1 u).
Proof.
  move=> h; have := rr_inst HR Σ (ren (lift_renaming 1 0)) _ _ h.
  move: (rename_inst (lift_renaming 1 0) t) (rename_inst (lift_renaming 1 0) u) => <- <-.
  by rw -!lift_rename.
Qed.

(** A rule step at the reduced term is followed by steps of its safe
    expansion. *)
Lemma px_head_rule (Σ : global_env) n kn ui args extra u m : rew_env Σ -> spine_lams m <= n ->
  rew_step Σ (mkApps (tConst kn ui) args) u ->
  px (mkApps (tConst kn ui) (args ++ extra)) m -> asafe Σ m ->
  ∑ m', aredx Σ m m' × px (mkApps u extra) m'.
Proof.
  move=> henv; elim: n args extra u m => [|n ih] args extra u m hn hst hp hs;
    case: (px_spine Σ (tConst kn ui) _ _ isT hp) =>
      [[h' [ms [r [/pxc_tConst_inv eh hms]]]]|[na [A [b [r [hb hl]]]]]]; try subst h'.
  2: by lia.
  1,2: have [ms1 [ms2 [ems [h1 h2]]]] := All2_app_inv_l _ _ _ _ _ _ hms; subst ms;
    move: r; rw mkApps_app => r;
    have [kn' [ui' [ps [xss [rr [E -> hi hr hall]]]]]] := re_pattern HE Σ _ _ henv hst;
    move/mkApps_eq_inj: E => /(_ erefl erefl) [[ekn eui] eargs]; subst kn' ui' args.
  1,2: have [hsh hsa] := asafe_mkApps _ _ _ (asafe_aredx _ _ _ hs r);
    have [_ hs1] := asafe_mkApps _ _ _ hsh;
    have [xss' [r1 hi' hx]] := All2_px_rpat Σ _ _ _ hi h1 hs1;
    exists (mkApps (subst0 (concat xss') rr) ms2); split;
    [apply: (aredx_trans _ _ _ _ r); apply: aredx_mkApps;
       [apply: aredx_trans (aredx_mkApps _ _ _ _ _ (aredx_refl _ _) r1) _;
        exact: aredx_rew (hall _ hi')
       |by apply: All2_refl => x; exact: aredx_refl]
    |apply: px_mkApps h2; apply: px_subst (All2_concat_px _ _ hx) (px_refl rr)].
  have hs' := asafe_lambda _ _ _ _ (asafe_aredx _ _ _ hs r).
  have hst' := rew_step_lift0 _ _ _ hst; rw lift_mkApps /= in hst'.
  have hb' : px (mkApps (tConst kn ui) (map (lift0 1) args ++ (map (lift0 1) extra ++ [tRel 0]))) b.
  { by rw app_assoc -map_app mkApps_app /= -(lift_mkApps 1 0 (tConst kn ui)). }
  have hlb : spine_lams b <= n by lia.
  have [b' [rb pb]] := ih _ _ _ _ hlb hst' hb' hs'.
  exists (tLambda na A b'); split; first exact: aredx_trans r (aredx_lambda _ _ _ _ _ rb).
  apply: px_eta; by rw lift_mkApps; rw mkApps_app in pb.
Qed.

End HeadRule.
