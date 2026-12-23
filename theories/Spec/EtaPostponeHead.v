(** * Eta postponement: MetaRocq's head steps at an expanded term

    The head redexes of MetaRocq's reduction whose principal argument is
    an application spine (fixpoint, matched or projected constructor or
    cofixpoint) are followed in a safe expansion: the spine lemma
    ([EtaPostponeSpine.px_spine]) reduces the principal argument of the
    expansion to a spine of the same head, and safety excludes the other
    outcome (a lambda at a principal position). A fixpoint redex may be
    eta-expanded as a whole: [px_head_fix] is by induction on the
    lambdas of the head spine, as [EtaPostponeSpine.px_head_rule]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICRenameConv PCUICWeakeningConv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules EtaDefs EtaBasic EtaConfl EtaPostponeBase EtaPostponeSpine.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Lists *)

Lemma All2_set {A B} (P : A -> B -> Type) (Q : B -> B -> Type) l l' k a x' :
  All2 P l l' -> nth_error l k = Some a -> P a x' -> (forall y, Q y y) ->
  (forall x, nth_error l' k = Some x -> Q x x') ->
  ∑ l'', [× All2 P l l'', All2 Q l' l'' & nth_error l'' k = Some x'].
Proof.
  move=> h; elim: h k => [|a0 b0 l0 l0' r rs ih] [|k] //=.
  - move=> [<-] hp hq hk; exists (x' :: l0'); split => //;
      constructor => //; [exact: (hk _ erefl)|exact: All2_refl].
  - move=> e hp hq hk; have [l'' [h1 h2 h3]] := ih k e hp hq hk.
    by exists (b0 :: l''); split => //; constructor.
Qed.

(** ** Fixpoints *)

Definition pxdefs (mfix mfix' : mfixpoint term) : Type :=
  All2 (fun d d' => px d.(dtype) d'.(dtype) × px d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg)))
    mfix mfix'.

Lemma All2_fix_subst_aux (P : term -> term -> Type) f g n :
  (forall i, P (f i) (g i)) -> All2 P (fix_subst_aux f n) (fix_subst_aux g n).
Proof. by move=> h; elim: n => [|n ih] /=; constructor. Qed.

Lemma px_unfold_fix mfix mfix' idx narg fn : pxdefs mfix mfix' ->
  unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × px fn fn'.
Proof.
  move=> a; rw /unfold_fix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [ht [hb er]]]] := All2_nth_error_Some _ _ a E.
  exists (subst0 (fix_subst mfix') (dbody d')); rw er; split => //.
  apply: px_subst hb; rw /fix_subst (All2_length a).
  by apply: All2_fix_subst_aux => i; apply: px_c; constructor.
Qed.

Lemma px_unfold_cofix mfix mfix' idx narg fn : pxdefs mfix mfix' ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × px fn fn'.
Proof.
  move=> a; rw /unfold_cofix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [ht [hb er]]]] := All2_nth_error_Some _ _ a E.
  exists (subst0 (cofix_subst mfix') (dbody d')); rw er; split => //.
  apply: px_subst hb; rw /cofix_subst (All2_length a).
  by apply: All2_fix_subst_aux => i; apply: px_c; constructor.
Qed.

Lemma pxc_tFix_inv mfix idx h' : pxc px (tFix mfix idx) h' ->
  ∑ mfix', (h' = tFix mfix' idx) × pxdefs mfix mfix'.
Proof. by move E: (tFix mfix idx) => k c; case: c E => // ? mfix' ? a [-> ->]; exists mfix'. Qed.

Lemma pxc_tCoFix_inv mfix idx h' : pxc px (tCoFix mfix idx) h' ->
  ∑ mfix', (h' = tCoFix mfix' idx) × pxdefs mfix mfix'.
Proof. by move E: (tCoFix mfix idx) => k c; case: c E => // ? mfix' ? a [-> ->]; exists mfix'. Qed.

Lemma pxc_tConstruct_inv i k ui h' : pxc px (tConstruct i k ui) h' -> h' = tConstruct i k ui.
Proof. by move E: (tConstruct i k ui) => t c; case: c E => // ??? [-> -> ->]. Qed.

(** ** Contexts with related bodies *)

Definition cpx (Γ Γ' : context) : Type :=
  All2 (fun d d' => match decl_body d, decl_body d' with
    | Some b, Some b' => px b b'
    | None, None => True
    | _, _ => False
    end) Γ Γ'.

Lemma cpx_subst_context s s' k Γ : All2 px s s' -> cpx (subst_context s k Γ) (subst_context s' k Γ).
Proof.
  move=> hs; elim: Γ => [|d Γ ih]; first by constructor.
  rw !subst_context_snoc; constructor => //.
  case: d => na [b|] ty //=; apply: px_subst hs (px_refl _).
Qed.

Lemma cpx_inst_case_context pars pars' u ctx : All2 px pars pars' ->
  cpx (inst_case_context pars u ctx) (inst_case_context pars' u ctx).
Proof. by move=> h; apply: cpx_subst_context; apply: All2_rev. Qed.

Lemma cpx_assumptions Γ Γ' : cpx Γ Γ' -> context_assumptions Γ = context_assumptions Γ'.
Proof.
  elim=> [|d d' l l' r _ ih] //=.
  by move: r; case: (decl_body d) => [?|]; case: (decl_body d') => [?|] //= _; rw ih.
Qed.

Lemma cpx_extended_subst Γ Γ' n : cpx Γ Γ' -> All2 px (extended_subst Γ n) (extended_subst Γ' n).
Proof.
  move=> h; elim: h n => [|d d' l l' r rs ih] n /=; first by constructor.
  move: r; case: (decl_body d) => [b|]; case: (decl_body d') => [b'|] //= hb.
  - constructor; last exact: ih.
    rw (cpx_assumptions _ _ rs) !extended_subst_length (All2_length rs).
    by apply: px_subst (ih n) (px_lift _ _ _ _ hb).
  - constructor; [exact: px_refl|exact: ih].
Qed.

Lemma px_expand_lets Γ Γ' t t' : cpx Γ Γ' -> px t t' -> px (expand_lets Γ t) (expand_lets Γ' t').
Proof.
  move=> hc ht; rw /expand_lets /expand_lets_k (cpx_assumptions _ _ hc) (All2_length hc).
  by apply: px_subst (cpx_extended_subst _ _ _ hc) (px_lift _ _ _ _ ht).
Qed.

Lemma px_iota_red npar p p' args args' br br' :
  All2 px p.(pparams) p'.(pparams) -> p.(puinst) = p'.(puinst) ->
  br.(bcontext) = br'.(bcontext) -> px br.(bbody) br'.(bbody) -> All2 px args args' ->
  px (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  move=> hp hu hc hb ha; rw /iota_red /inst_case_branch_context hu hc.
  apply: px_subst; first by apply: All2_rev; apply: All2_skipn.
  by apply: px_expand_lets hb; apply: cpx_inst_case_context.
Qed.

Lemma safe_here_fix mfix idx args : args <> [] ->
  safe_here (mkApps (tFix mfix idx) args) = fix_rec_arg_ok mfix idx args.
Proof.
  elim/(@rev_ind term): args => [//|y args0 _] _.
  rw mkApps_app /=.
  have ed : decompose_app (tApp (mkApps (tFix mfix idx) args0) y) = (tFix mfix idx, args0 ++ [y]).
  { by move: (decompose_app_mkApps (tFix mfix idx) (args0 ++ [y]) erefl); rw mkApps_app. }
  rw ed.
  have : forall p, mkApps (tFix mfix idx) args0 <> tPrim p.
  { move=> p; elim/(@rev_ind term): args0 {ed} => [|z l _] //=; by rw mkApps_app. }
  by case: (mkApps (tFix mfix idx) args0) => // p /(_ p).
Qed.

Lemma safe_fix_arg mfix idx d l1 x l2 : safe (mkApps (tFix mfix idx) (l1 ++ x :: l2)) ->
  nth_error mfix idx = Some d -> rarg d = #|l1| -> ~~ isLambda x.
Proof.
  move=> hs hd hr; have := hs [] _ erefl; rw safe_here_fix; first by case: (l1) => //.
  by rw /fix_rec_arg_ok hd hr nth_error_app2 // Nat.sub_diag.
Qed.

Section Head.
Context `{R : rew_rules}.

(** ** A principal argument *)

Lemma px_discr Σ h args m : rigid h -> px (mkApps h args) m ->
  (forall na A b, aredx Σ m (tLambda na A b) -> False) ->
  ∑ h' ms, [× aredx Σ m (mkApps h' ms), pxc px h h' & All2 px args ms].
Proof.
  move=> hr hp hl; case: (px_spine Σ h args m hr hp) => [[h' [ms [r [hh hms]]]]|[na [A [b [r _]]]]].
  - by exists h', ms.
  - by case: (hl _ _ _ r).
Qed.

Lemma asafe_case_discr Σ ci p c brs na A b :
  asafe Σ (tCase ci p c brs) -> aredx Σ c (tLambda na A b) -> False.
Proof.
  move=> hs r; have := asafe_safe _ _ (asafe_aredx _ _ _ hs (aredx_fill _ (Case_discr ci p brs) _ _ r)).
  by move=> /(_ [] _ erefl).
Qed.

Lemma asafe_proj_discr Σ pr c na A b :
  asafe Σ (tProj pr c) -> aredx Σ c (tLambda na A b) -> False.
Proof.
  move=> hs r; have := asafe_safe _ _ (asafe_aredx _ _ _ hs (aredx_fill _ (Proj pr) _ _ r)).
  by move=> /(_ [] _ erefl).
Qed.

Lemma px_construct_discr Σ i k u args c' : px (mkApps (tConstruct i k u) args) c' ->
  (forall na A b, aredx Σ c' (tLambda na A b) -> False) ->
  ∑ ms, aredx Σ c' (mkApps (tConstruct i k u) ms) × All2 px args ms.
Proof.
  move=> hp hl.
  have [h' [ms [r /pxc_tConstruct_inv eh hms]]] := px_discr Σ _ _ _ (isT : rigid (tConstruct i k u)) hp hl.
  by subst h'; exists ms.
Qed.

Lemma px_cofix_discr Σ mfix idx args narg fn c' : unfold_cofix mfix idx = Some (narg, fn) ->
  px (mkApps (tCoFix mfix idx) args) c' ->
  (forall na A b, aredx Σ c' (tLambda na A b) -> False) ->
  ∑ mfix' ms fn', [× aredx Σ c' (mkApps (tCoFix mfix' idx) ms),
    unfold_cofix mfix' idx = Some (narg, fn') & px (mkApps fn args) (mkApps fn' ms)].
Proof.
  move=> hu hp hl.
  have [h' [ms [r /pxc_tCoFix_inv [mfix' [eh hd]] hms]]] :=
    px_discr Σ _ _ _ (isT : rigid (tCoFix mfix idx)) hp hl.
  subst h'; have [fn' [hu' pf]] := px_unfold_cofix _ _ _ _ _ hd hu.
  by exists mfix', ms, fn'; split => //; apply: px_mkApps.
Qed.

Lemma px_head_iota Σ ci ci' p p' c u args brs br c' brs' :
  erase_ci ci = erase_ci ci' -> All2 px p.(pparams) p'.(pparams) -> p.(puinst) = p'.(puinst) ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × px br.(bbody) br'.(bbody)) brs brs' ->
  px (mkApps (tConstruct ci.(ci_ind) c u) args) c' ->
  nth_error brs c = Some br -> #|args| = ci.(ci_npar) + context_assumptions br.(bcontext) ->
  asafe Σ (tCase ci' p' c' brs') ->
  ∑ m', aredx Σ (tCase ci' p' c' brs') m' × px (iota_red ci.(ci_npar) p args br) m'.
Proof.
  move=> eci hp hu hb hc hn hl hs.
  have [ms [r hms]] := px_construct_discr Σ _ _ _ _ _ hc
    (fun na A b r => asafe_case_discr _ _ _ _ _ _ _ _ hs r).
  have [br' [Ebr' [ebc pb]]] := All2_nth_error_Some _ _ hb hn.
  move: eci; rw /erase_ci => -[ei en].
  exists (iota_red ci'.(ci_npar) p' ms br'); split; last by rw -en; exact: px_iota_red.
  apply: aredx_trans (aredx_fill _ (Case_discr ci' p' brs') _ _ r) _ => Γ /=.
  apply: rt_step; apply: red1x_red1; rw ei; apply: red_iota => //.
  by rw -(All2_length hms) hl en ebc.
Qed.

Lemma px_head_proj Σ pr u args arg c' :
  nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
  px (mkApps (tConstruct pr.(proj_ind) 0 u) args) c' -> asafe Σ (tProj pr c') ->
  ∑ m', aredx Σ (tProj pr c') m' × px arg m'.
Proof.
  move=> hn hc hs.
  have [ms [r hms]] := px_construct_discr Σ _ _ _ _ _ hc
    (fun na A b r => asafe_proj_discr _ _ _ _ _ _ hs r).
  have [x [Ex px']] := All2_nth_error_Some _ _ hms hn.
  exists x; split => //.
  apply: aredx_trans (aredx_fill _ (Proj pr) _ _ r) _ => Γ /=.
  by apply: rt_step; apply: red1x_red1; apply: red_proj.
Qed.

(** ** Beta redexes *)

Lemma subst10_rel0_lift b : subst10 (tRel 0) (lift 1 1 b) = b.
Proof. by rw /subst1 subst_reli_lift_id; [lia|exact: lift0_id]. Qed.

Definition beta_res Σ (b : term) (args : list term) (m : term) : Type :=
  match args with
  | [] => ∑ na' A' B', aredx Σ m (tLambda na' A' B') × px b B'
  | a :: rest => ∑ m', aredx Σ m m' × px (mkApps (subst10 a b) rest) m'
  end.

(** An expansion of a lambda applied to [args] beta-reduces as the
    lambda does. *)
Lemma px_beta Σ na t b args m : px (mkApps (tLambda na t b) args) m -> beta_res Σ b args m.
Proof.
  move E: (mkApps _ args) => k hp; move: na t b args E.
  apply: (px_rect_all (fun k m => forall na t b args, mkApps (tLambda na t b) args = k ->
    beta_res Σ b args m)) hp.
  - move=> na A k0 b0 _ ih na1 t b args ek; subst k0.
    have := ih na1 (lift0 1 t) (lift 1 1 b) (map (lift0 1) args ++ [tRel 0]).
    rw mkApps_app lift_mkApps /=; move=> /(_ erefl) {ih}.
    case: args => [|a rest] /=.
    + move=> [m' [r p]]; exists na, A, m'; split; first exact: aredx_lambda.
      by rw subst10_rel0_lift in p.
    + move=> [m' [r p]]; exists (tLambda na A m'); split; first exact: aredx_lambda.
      apply: px_eta; rw lift_mkApps distr_lift_subst10.
      by rw mkApps_app in p.
  - move=> k0 m0 c na t b; elim/(@rev_ind term) => [|x args0 _] ek.
    + subst k0; move E: (tLambda na t b) c => k1 c.
      rw /= in c; case: c E => // na0 na' A A' b0 b' [hb _] [_ _ eb]; subst b0.
      exists na', A', b'; split => //; exact: aredx_refl.
    + rw mkApps_app /= in ek; subst k0; move E: (tApp _ x) c => k1 c.
      case: c E => // f f' a a' [hf ihf] [ha _] [ef ea]; subst f a.
      move: (ihf _ _ _ _ erefl) => {ihf}.
      case: args0 {hf} => [|a0 rest0] /=.
      * move=> [na' [A' [B' [r p]]]]; exists (subst10 a' B'); split; last exact: px_subst10.
        apply: aredx_trans (aredx_app _ _ _ _ _ r (aredx_refl _ _)) _; exact: aredx_beta.
      * move=> [m' [r p]]; exists (tApp m' a'); split.
        { apply: aredx_app r _; exact: aredx_refl. }
        by rw mkApps_app; apply: px_c; constructor.
Qed.

(** ** Fixpoint redexes *)

Lemma aredx_fix Σ mfix idx args narg fn :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args ->
  aredx Σ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof. by move=> hu hc Γ; apply: rt_step; apply: red1x_red1; exact: red_fix hu hc. Qed.

Lemma isConstruct_app_mkApps_construct i k u l : isConstruct_app (mkApps (tConstruct i k u) l).
Proof. by rw /isConstruct_app decompose_app_mkApps. Qed.

Lemma px_fix_spine Σ mfix mfix' idx args ms narg fn m :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args ->
  aredx Σ m (mkApps (tFix mfix' idx) ms) -> pxdefs mfix mfix' -> All2 px args ms -> asafe Σ m ->
  ∑ m', aredx Σ m m' × px (mkApps fn args) m'.
Proof.
  move=> hu hc r hd hms hs.
  have [fn' [hu' pf]] := px_unfold_fix _ _ _ _ _ hd hu.
  have hs1 := asafe_aredx _ _ _ hs r.
  move: hc; rw /is_constructor; case E: (nth_error args narg) => [a|] // hca.
  have [x [Ex pa]] := All2_nth_error_Some _ _ hms E.
  case Ea: (decompose_app a) hca => [ha la]; rw /isConstruct_app Ea /=.
  case: ha Ea => // i k u /decompose_app_inv ea _; subst a.
  have [h2 [ms2 [rx /pxc_tConstruct_inv eh2 hms2]]] : ∑ h' ms,
      [× aredx Σ x (mkApps h' ms), pxc px (tConstruct i k u) h' & All2 px la ms].
  { apply: px_discr => // na A b rl.
    move: hu'; rw /unfold_fix; case Ed: (nth_error mfix' idx) => [d|] // [ed _].
    case: (nth_error_split _ _ Ex) => l1 [l2 [el hl1]].
    have hr : All2 (aredx Σ) ms (l1 ++ tLambda na A b :: l2).
    { rw el; apply: All2_app; [apply: All2_refl => ?; exact: aredx_refl|].
      constructor => //; apply: All2_refl => ?; exact: aredx_refl. }
    have := asafe_safe _ _ (asafe_aredx _ _ _ hs1 (aredx_mkApps _ _ _ _ _ (aredx_refl _ _) hr)).
    by move=> /safe_fix_arg /(_ Ed); rw ed hl1 => /(_ erefl). }
  subst h2.
  have hq : forall y, nth_error ms narg = Some y -> aredx Σ y (mkApps (tConstruct i k u) ms2).
  { by move=> y; rw Ex => -[<-]. }
  have [ms' [h1 h2 h3]] := All2_set px (aredx Σ) args ms narg _ (mkApps (tConstruct i k u) ms2)
    hms E (px_mkApps _ _ _ _ (px_refl _) hms2) (aredx_refl Σ) hq.
  exists (mkApps fn' ms'); split; last exact: px_mkApps pf h1.
  apply: aredx_trans r _; apply: aredx_trans (aredx_mkApps _ _ _ _ _ (aredx_refl _ _) h2) _.
  by apply: aredx_fix hu' _; rw /is_constructor h3 isConstruct_app_mkApps_construct.
Qed.

(** The recursive argument of a fixpoint redex at an expansion reduces to
    a constructor application ([px_discr]); an eta-expanded fixpoint
    redex reduces by induction on the lambdas of its spine. *)
Lemma px_head_fix Σ n mfix idx args narg fn m : lams m <= n ->
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args ->
  px (mkApps (tFix mfix idx) args) m -> asafe Σ m ->
  ∑ m', aredx Σ m m' × px (mkApps fn args) m'.
Proof.
  elim: n mfix idx args narg fn m => [|n ih] mfix idx args narg fn m hn hu hc hp hs;
    case: (px_spine Σ (tFix mfix idx) args m isT hp) =>
      [[h' [ms [r [/pxc_tFix_inv [mfix' [eh hd]] hms]]]]|[na [A [b [r [hb hl]]]]]]; try subst h'.
  2: by lia.
  1,2: exact: px_fix_spine hu hc r hd hms hs.
  have hs' := asafe_lambda _ _ _ _ (asafe_aredx _ _ _ hs r).
  set f := lift_renaming 1 0.
  have hu2 := rename_unfold_fix _ _ _ _ f hu.
  have hc2 : is_constructor narg (map (rename f) args ++ [tRel 0]).
  { by apply: is_constructor_app_ge; rw -is_constructor_rename. }
  have hb' : px (mkApps (tFix (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix) idx)
    (map (rename f) args ++ [tRel 0])) b.
  { by rw mkApps_app /=; move: hb; rw lift_rename rename_mkApps. }
  have hlb : lams b <= n by lia.
  have [b' [rb pb]] := ih _ _ _ _ _ _ hlb hu2 hc2 hb' hs'.
  exists (tLambda na A b'); split; first exact: aredx_trans r (aredx_lambda _ _ _ _ _ rb).
  apply: px_eta; by rw lift_rename rename_mkApps; rw mkApps_app in pb.
Qed.

End Head.
