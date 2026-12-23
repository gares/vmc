(** * Eta postponement: lifting the steps of the reduced term

    [px N M] ([EtaPostponeBase.px]) says that [M] is an eta-expansion of
    [N] up to the domain erasure. A step [N ⇝x N'] of the rule set [R]
    (not of its auxiliary rules) is followed by steps [M ⇝x* M'] with
    [px N' M'], provided that every reduct of [M] is safe ([hsafe]: no
    lambda at a principal position, no applied literal; typed terms are,
    by [EtaSafe.typing_x_safe_proof] and subject reduction). The contexts are
    related by [crel]: a let of [N]'s context is a let of [M]'s, with
    related bodies.

    Rule steps are lifted as parallel rule steps ([prew], closed under
    renaming in one step), MetaRocq's steps as [red1] steps; both by
    induction on [px]. An eta-expansion [λx. b] of a partial application
    is first beta-reduced along the spine of [M] ([px_spine]); the safety
    of [M] excludes an expansion of a literal, of a matched or projected
    term, or of the recursive argument of a fixpoint. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICWeakeningConv.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewPar RewConfluence RewParConfl RewMetaRename RewMetaCumulWs RewEvar RewMetaInv
     EtaDefs EtaBasic EtaConfl EtaPostponeBase EtaPostponeSpine EtaPostponeHead.
From Equations Require Import Equations.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Related contexts, hereditary safety *)

Definition crel (Γ Δ : context) : Type :=
  All2 (fun d d' => match decl_body d with
    | Some b => ∑ b', (decl_body d' = Some b') × px b b'
    | None => True
    end) Γ Δ.

Lemma crel_snoc_vass Γ Δ na A na' A' :
  crel Γ Δ -> crel (Γ ,, vass na A) (Δ ,, vass na' A').
Proof. by move=> h; constructor. Qed.

Section Lift.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

Definition hsafe (Σ : global_env) (Δ : context) (M : term) : Prop :=
  forall M', Σ ;;; Δ |- M ⇝x* M' -> safe M'.

Lemma hsafe_redx Σ Δ M M' : hsafe Σ Δ M -> Σ ;;; Δ |- M ⇝x* M' -> hsafe Σ Δ M'.
Proof. by move=> h hr M'' hr'; apply: h; exact: rt_trans hr hr'. Qed.

(** ** Lists *)

Lemma All2_trip {A B C D} (P : A -> B -> Type) (Q : A -> C -> Type) (S : B -> Type)
    (T : B -> D -> Type) (U : C -> D -> Type) l l' l2 :
  All2 P l l' -> All2 Q l l2 -> All S l' ->
  (forall a b c, P a b -> Q a c -> S b -> ∑ d, T b d × U c d) ->
  ∑ l3, All2 T l' l3 × All2 U l2 l3.
Proof.
  move=> h; elim: h l2 => [|a b l0 l0' r _ ih] l2 hq hs hf.
  - by depelim hq; exists []; split; constructor.
  - depelim hq; depelim hs.
    have [d [hT hU]] := hf _ _ _ r q s.
    have [l3 [h1 h2]] := ih _ hq hs hf.
    by exists (d :: l3); split; constructor.
Qed.

Lemma asafe_list {A} Σ (F : list A -> term) (g : A -> term) l :
  (forall l1 a l2, l = l1 ++ a :: l2 -> ∑ se, F l = fill_hole (g a) se) ->
  asafe Σ (F l) -> All (fun a => asafe Σ (g a)) l.
Proof.
  move=> hF hs.
  suff H : forall l1 l2, l = l1 ++ l2 -> All (fun a => @asafe R Σ (g a)) l2
    by exact: H [] l erefl.
  move=> l1 l2; elim: l2 l1 => [|a l2 ih] l1 e; constructor.
  - have [se e'] := hF _ _ _ e; apply: (asafe_fill _ _ se); by rw -e'.
  - apply: (ih (l1 ++ [a])); by rw e -app_assoc.
Qed.

Lemma prew_mkApps_congr Σ h h' l l' : prew Σ h h' -> All2 (prew Σ) l l' ->
  prew Σ (mkApps h l) (mkApps h' l').
Proof.
  move=> hh a; elim: a h h' hh => [|x y l0 l0' r _ ih] h h' hh //=.
  by apply: ih; constructor.
Qed.

(** ** The lifting lemmas *)

Lemma px_lift_prew0 (Σ : global_env) N N' M : rew_env Σ ->
  prew Σ N N' -> px N M -> asafe Σ M -> ∑ M', aredx Σ M M' × px N' M'.
Proof.
  move=> henv + h; move: N'; apply: (px_rect_all (fun k m => forall k', prew Σ k k' ->
    @asafe R Σ m -> ∑ m', aredx Σ m m' × px k' m')) h.
  - move=> na A k b _ ih k' hk hs.
    have hk1 : prew Σ (tApp (lift0 1 k) (tRel 0)) (tApp (lift0 1 k') (tRel 0)).
    { constructor; [exact: prew_lift|constructor]. }
    have [b' [rb pb]] := ih _ hk1 (asafe_lambda _ _ _ _ hs).
    by exists (tLambda na A b'); split; [exact: aredx_lambda|exact: px_eta].
  - move=> k m c k' hk hs.
    have hrefl : k' = k -> ∑ m', aredx Σ m m' × px k' m'.
    { move=> ->; exists m; split; [exact: aredx_refl|apply: px_c].
      exact: (pxc_map (fun x y (p : px x y × _) => p.1) c). }
    case: c hk hs hrefl => /=.
    1: by move=> n hk _ hr; apply: hr; exact: (prew_atom_inv _ (tRel n) _ I hk).
    1: by move=> n hk _ hr; apply: hr; exact: (prew_atom_inv _ (tVar n) _ I hk).
    2: by move=> n hk _ hr; apply: hr; exact: (prew_atom_inv _ (tSort n) _ I hk).
    7: by move=> n ui hk _ hr; apply: hr; exact: (prew_atom_inv _ (tInd n ui) _ I hk).
    7: by move=> n i ui hk _ hr; apply: hr; exact: (prew_atom_inv _ (tConstruct n i ui) _ I hk).
    (* evar *)
    + move=> ev l l' a hk _ _; rw (prew_atom_inv _ (tEvar ev l) _ I hk).
      exists (tEvar ev l'); split; first exact: aredx_refl.
      by apply: px_c; constructor; apply: All2_mapr a => x y [].
    (* prod *)
    + move=> na na' A A' B B' [_ ihA] [_ ihB] /prew_tProd_inv [A2 [B2 [-> hA hB]]] hs _.
      have [A3 [rA pA]] := ihA _ hA (asafe_fill _ _ (Prod_l na' B') hs).
      have [B3 [rB pB]] := ihB _ hB (asafe_fill _ _ (Prod_r na' A') hs).
      exists (tProd na' A3 B3); split; last by apply: px_c; constructor.
      by move=> Γ; apply: redx_prod; [exact: rA|exact: rB].
    (* lambda *)
    + move=> na na' A A' b b' [_ ihb] /prew_tLambda_inv [A2 [b2 [-> _ hb]]] hs _.
      have [b3 [rb pb]] := ihb _ hb (asafe_lambda _ _ _ _ hs).
      exists (tLambda na' A' b3); split; first exact: aredx_lambda.
      by apply: px_c; constructor.
    (* letin *)
    + move=> na na' d d' A A' b b' [_ ihd] [_ ihA] [_ ihb]
        /prew_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]] hs _.
      have [d3 [rd pd]] := ihd _ hd (asafe_fill _ _ (LetIn_bd na' A' b') hs).
      have [A3 [rA pA]] := ihA _ hA (asafe_fill _ _ (LetIn_ty na' d' b') hs).
      have [b3 [rb pb]] := ihb _ hb (asafe_fill _ _ (LetIn_in na' d' A') hs).
      exists (tLetIn na' d3 A3 b3); split; last by apply: px_c; constructor.
      move=> Γ; apply: rt_trans (redx_letin_head _ _ _ _ _ _ _ _ (rd Γ) (rA Γ)) _.
      exact: redx_letin_body.
    (* app *)
    + move=> f f' a a' [hf ihf] [ha iha] hk hs _.
      case/prew_tApp_inv: hk => [[f2 [a2 [-> h1 h2]]]|[kn [ui [args [args' [E ha' hr]]]]]].
      * have [f3 [rf pf]] := ihf _ h1 (asafe_app_l _ _ _ hs).
        have [a3 [ra pa]] := iha _ h2 (asafe_app_r _ _ _ hs).
        exists (tApp f3 a3); split; [exact: aredx_app|by apply: px_c; constructor].
      * elim/(@rev_ind term): args E ha' => [|x args0 _] E ha'; first by discriminate E.
        rw mkApps_app /= in E; case: E => ef ex; subst f x.
        have [a0' [a1' [ea [h0 h1]]]] := All2_app_inv_l _ _ _ _ _ _ ha'; subst args'; clear ha'.
        case: a1' h1 hr => [|y l] h1 hr; first by depelim h1.
        have hy : prew Σ a y by depelim h1.
        have el : l = [] by move: (All2_length h1) => /=; case: l {h1 hr}.
        subst l.
        have hf2 : prew Σ (mkApps (tConst kn ui) args0) (mkApps (tConst kn ui) a0').
        { by apply: prew_mkApps_congr => //; constructor. }
        have [f3 [rf pf]] := ihf _ hf2 (asafe_app_l _ _ _ hs).
        have [a3 [ra pa]] := iha _ hy (asafe_app_r _ _ _ hs).
        have r1 := aredx_app _ _ _ _ _ rf ra.
        have hs1 := asafe_aredx _ _ _ hs r1.
        have hp1 : px (mkApps (tConst kn ui) ((a0' ++ [y]) ++ [])) (tApp f3 a3).
        { by rw app_nil_r mkApps_app; apply: px_c; constructor. }
        have [m2 [r2 p2]] := px_head_rule HR HE Σ _ kn ui _ [] k' _ henv (le_n _) hr hp1 hs1.
        by exists m2; split; [exact: aredx_trans r1 r2|exact: p2].
    (* const *)
    + move=> kn ui /prew_tConst_inv [->|hr] hs hrefl; first exact: hrefl.
      have := px_head_rule HR HE Σ (lams (tConst kn ui)) kn ui [] [] k' (tConst kn ui) henv
        (le_n _) hr (px_refl _) hs.
      by apply.
    (* case *)
    + move=> ci ci' p p' c c' brs brs' eci hpar hu hctx [_ ihr] [_ ihc] hbrs hk hs _.
      case/prew_tCase_inv: hk => p2 [c2 [brs2 [-> hpar2 [hu2 hctx2] [hr2 hc2] hbrs2]]].
      case: p' hpar hu hctx ihr hs => pars' u' ctx' ret' /= hpar hu hctx ihr hs.
      have spar : All (asafe Σ) pars'.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate l u' ctx' ret') c' brs') id) hs.
        move=> l1 a0 l2 ->.
        by exists (Case_pred ci' (pred_hole_params l1 l2 u' ctx' ret') c' brs'). }
      have sbrs : All (fun br => asafe Σ (bbody br)) brs'.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate pars' u' ctx' ret') c' l) bbody) hs.
        move=> l1 [bctx bb] l2 ->.
        by exists (Case_branch ci' (mk_predicate pars' u' ctx' ret') c' (l1, branch_hole_body bctx, l2)). }
      have [pars3 [rp pp]] : ∑ l3, All2 (aredx Σ) pars' l3 × All2 px (pparams p2) l3.
      { apply: (All2_trip _ _ _ _ _ _ _ _ hpar hpar2 spar) => a0 b0 c0 [_ ih] h0 s0.
        exact: ih _ h0 s0. }
      have [ret3 [rr pr]] :=
        ihr _ hr2 (asafe_fill _ _ (Case_pred ci' (pred_hole_return pars' u' ctx') c' brs') hs).
      have [c3 [rc pc]] :=
        ihc _ hc2 (asafe_fill _ _ (Case_discr ci' (mk_predicate pars' u' ctx' ret') brs') hs).
      have [brs3 [rb pb]] : ∑ l3,
        All2 (fun br br3 => (bcontext br3 = bcontext br) × aredx Σ (bbody br) (bbody br3)) brs' l3 ×
        All2 (fun br2 br3 => (bcontext br2 = bcontext br3) × px (bbody br2) (bbody br3)) brs2 l3.
      { apply: (All2_trip _ _ _ _ _ _ _ _ hbrs hbrs2 sbrs) => br br' br2 [e [_ ih]] [e2 h] s0.
        have [b3 [r3 p3]] := ih _ h s0.
        exists {| bcontext := bcontext br'; bbody := b3 |}; split => //=; split => //.
        by rw -e2 e. }
      exists (tCase ci' (mk_predicate pars3 u' ctx' ret3) c3 brs3); split.
      * move=> Γ.
        apply: rt_trans (redx_case_heads Σ Γ ci' (mk_predicate pars' u' ctx' ret') c' c3 brs' pars3
          _ (rc Γ)) _.
        { by apply: All2_mapr rp => x y h; exact: h. }
        apply: (redx_case_bodies Σ Γ ci' (mk_predicate pars3 u' ctx' ret') c3 brs' ret3 brs3) => /=.
        { exact: rr. }
        { by apply: All2_mapr rb => x y [e h]; split => //; exact: h. }
      * apply: px_c; apply: pxc_case => //=; [by rw -hu2 hu|by rw -hctx2 hctx].
    (* proj *)
    + move=> pr c c' [_ ihc] /prew_tProj_inv [c2 [-> hc]] hs _.
      have [c3 [rc pc]] := ihc _ hc (asafe_fill _ _ (Proj pr) hs).
      exists (tProj pr c3); split; last by apply: px_c; constructor.
      by move=> Γ; apply: redx_proj; exact: rc.
    (* fix *)
    + move=> mfix mfix' idx a /prew_tFix_inv [m2 [-> hm]] hs _.
      have st : All (fun d => asafe Σ (dtype d)) mfix'.
      { apply: (asafe_list _ (fun l => tFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_type na bd ra, l2) idx). }
      have sb : All (fun d => asafe Σ (dbody d)) mfix'.
      { apply: (asafe_list _ (fun l => tFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_body na ty ra, l2) idx). }
      have [m3 [rm pm]] : ∑ l3,
        All2 (fun d d3 => [× dname d = dname d3, rarg d = rarg d3, aredx Σ (dtype d) (dtype d3) &
          aredx Σ (dbody d) (dbody d3)]) mfix' l3 ×
        All2 (fun d2 d3 => px (dtype d2) (dtype d3) × (px (dbody d2) (dbody d3) × (rarg d2 = rarg d3)))
          m2 l3.
      { apply: (All2_trip _ _ _ _ _ _ _ _ a hm (All_mix st sb)) =>
          d d' d2 [[_ iht] [[_ ihb] er]] [h1 [h2 [_ er2]]] [s1 s2].
        have [t3 [rt pt]] := iht _ h1 s1; have [b3 [rb pb]] := ihb _ h2 s2.
        exists {| dname := dname d'; dtype := t3; dbody := b3; rarg := rarg d' |}.
        by split => //=; split => //; split => //; rw -er2 er. }
      exists (tFix m3 idx); split; last by apply: px_c; constructor.
      move=> Γ; apply: (redx_fix_congr_gen Σ true).
      by apply: All2_mapr rm => x y [e1 e2 h1 h2]; split.
    (* cofix *)
    + move=> mfix mfix' idx a /prew_tCoFix_inv [m2 [-> hm]] hs _.
      have st : All (fun d => asafe Σ (dtype d)) mfix'.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_type na bd ra, l2) idx). }
      have sb : All (fun d => asafe Σ (dbody d)) mfix'.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_body na ty ra, l2) idx). }
      have [m3 [rm pm]] : ∑ l3,
        All2 (fun d d3 => [× dname d = dname d3, rarg d = rarg d3, aredx Σ (dtype d) (dtype d3) &
          aredx Σ (dbody d) (dbody d3)]) mfix' l3 ×
        All2 (fun d2 d3 => px (dtype d2) (dtype d3) × (px (dbody d2) (dbody d3) × (rarg d2 = rarg d3)))
          m2 l3.
      { apply: (All2_trip _ _ _ _ _ _ _ _ a hm (All_mix st sb)) =>
          d d' d2 [[_ iht] [[_ ihb] er]] [h1 [h2 [_ er2]]] [s1 s2].
        have [t3 [rt pt]] := iht _ h1 s1; have [b3 [rb pb]] := ihb _ h2 s2.
        exists {| dname := dname d'; dtype := t3; dbody := b3; rarg := rarg d' |}.
        by split => //=; split => //; split => //; rw -er2 er. }
      exists (tCoFix m3 idx); split; last by apply: px_c; constructor.
      move=> Γ; apply: (redx_fix_congr_gen Σ false).
      by apply: All2_mapr rm => x y [e1 e2 h1 h2]; split.
    (* prim *)
    + move=> p p' o /prew_tPrim_inv [p2 [-> o2]] hs hr.
      case: o o2 hs hr => [i|f|s0|a a' hu [_ ihd] [_ iht] hv] o2 hs hr.
      1-3: by apply: hr; depelim o2.
      move E: (primArray; primArrayModel a) o2 => q o2; case: o2 E => // a1 a2 hu2 hd2 ht2 hv2 E.
      have {}E : a1 = a by case: E.
      subst a1; case: a' hu ihd iht hv hs {hr} => u' ty' d' v' /= hu ihd iht hv hs.
      have [d3 [rd pd]] := ihd _ hd2 (asafe_fill _ _ (PrimArray_def u' v' ty') hs).
      have [t3 [rt pt]] := iht _ ht2 (asafe_fill _ _ (PrimArray_ty u' v' d') hs).
      have sv : All (asafe Σ) v'.
      { apply: (asafe_list _ (fun l => tPrim (primArray; primArrayModel {| array_universe := u';
          array_type := ty'; array_default := d'; array_value := l |})) id) hs => l1 a0 l2 ->.
        by exists (PrimArray_val u' l1 l2 d' ty'). }
      have [v3 [rv pv]] : ∑ l3, All2 (aredx Σ) v' l3 × All2 px (array_value a2) l3.
      { apply: (All2_trip _ _ _ _ _ _ _ _ hv hv2 sv) => a0 b0 c0 [_ ih] h0 s1.
        exact: ih _ h0 s1. }
      exists (tPrim (primArray; primArrayModel {| array_universe := u'; array_type := t3;
        array_default := d3; array_value := v3 |})); split.
      * move=> Γ; apply: redx_array; [exact: rt|exact: rd|].
        by apply: All2_mapr rv => x y h; exact: h.
      * apply: px_c; apply: pxc_prim; constructor => //=; by rw -hu2 hu.
Qed.


(** Parallel rule steps: by induction on [px N M] ([px_lift_prew0], with
    steps valid in every context); at [px_eta] the step is lifted to
    [lift0 1 N] ([prew_lift]); at a rule redex, [px_head_rule]. *)
Lemma px_lift_prew (Σ : global_env_ext) Δ N N' M : rew_env Σ ->
  prew Σ N N' -> px N M -> hsafe Σ Δ M ->
  ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M'.
Proof.
  move=> hΣ hp hx hs.
  have [M' [r p]] := px_lift_prew0 Σ N N' M hΣ hp hx (fun u hu => hs u (hu Δ)).
  by exists M'; split => //; exact: r.
Qed.

(** ** MetaRocq's steps *)

Lemma ofv_shift n t : on_free_vars (shiftnP n xpredT) t = on_free_vars xpredT t.
Proof. exact: on_free_vars_ext (shiftnP_xpredT n). Qed.

Lemma ofv_lift0 t : on_free_vars xpredT t -> on_free_vars xpredT (lift0 1 t).
Proof. by move=> h; apply: on_free_vars_lift0; apply: on_free_vars_impl h. Qed.

Lemma red1_redx (Σ : global_env) Γ t u : red1 Σ Γ t u -> Σ ;;; Γ |- t ⇝x* u.
Proof. by move=> h; apply: rt_step; apply: red1x_red1. Qed.

Lemma OnOne2_px {A} (R1 P T S : A -> A -> Type) (Qa Qb : A -> Type) l1 l1' l2 :
  OnOne2 R1 l1 l1' -> All2 P l1 l2 -> All Qa l1 -> All Qb l2 ->
  (forall x, S x x) -> (forall a b, P a b -> T a b) ->
  (forall a a' b, R1 a a' -> P a b -> Qa a -> Qb b -> ∑ b', S b b' × T a' b') ->
  ∑ l2', All2 S l2 l2' × All2 T l1' l2'.
Proof.
  move=> h; elim: h l2 => [a a' l r|a l l' _ ih] l2 hp ha hb hS hT hst;
    depelim hp; depelim ha; depelim hb.
  - have [b' [h1 h2]] := hst _ _ _ r p q q0.
    exists (b' :: l'); split; constructor => //.
    + exact: All2_refl.
    + exact: All2_mapr hp.
  - have [l2' [h1 h2]] := ih _ hp ha hb hS hT hst.
    by exists (y :: l2'); split; constructor => //; exact: hT.
Qed.

Lemma crel_app_cpx Γ Δ X Y : crel Γ Δ -> cpx X Y -> crel (Γ ,,, X) (Δ ,,, Y).
Proof.
  move=> hc hx; apply: All2_app => //; apply: All2_mapr hx => d d'.
  by case: (decl_body d) => [b|]; case: (decl_body d') => [b'|] //= h; exists b'.
Qed.

Lemma crel_app_vass Γ Δ X Y : crel Γ Δ -> All2 (fun d _ => decl_body d = None) X Y ->
  crel (Γ ,,, X) (Δ ,,, Y).
Proof. by move=> hc hx; apply: All2_app => //; apply: All2_mapr hx => d d' ->. Qed.

Lemma All2_fix_context (mfix mfix' : mfixpoint term) : #|mfix| = #|mfix'| ->
  All2 (fun d (_ : context_decl) => decl_body d = None) (fix_context mfix) (fix_context mfix').
Proof.
  rw /fix_context /mapi => e; apply: All2_rev.
  suff H : forall (f : nat -> def term -> context_decl), (forall i d, decl_body (f i d) = None) ->
    forall n (l l' : mfixpoint term), #|l| = #|l'| ->
    All2 (fun d (_ : context_decl) => decl_body d = None) (mapi_rec f l n) (mapi_rec f l' n)
    by apply: H.
  move=> {e} f hf n l; elim: l n => [|d l ih] n [|d' l'] //= [e]; constructor => //; exact: ih.
Qed.

Lemma crel_fix_context Γ Δ (mfix mfix' : mfixpoint term) : crel Γ Δ -> #|mfix| = #|mfix'| ->
  crel (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix').
Proof. by move=> hc e; apply: crel_app_vass hc (All2_fix_context _ _ e). Qed.

Lemma redx_refl (Σ : global_env) Γ t : Σ ;;; Γ |- t ⇝x* t.
Proof. exact: rt_refl. Qed.

Lemma red1x_noevar (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u : rew_env Σ -> noevar_ctx Γ ->
  noevar t -> Σ ;;; Γ |- t ⇝x u -> noevar u.
Proof.
  move=> hΣ hΓ ht /red1x_red1_rew1 [h|h].
  - exact: red1_noevar (wf_noevar_env (wfΣ := wfΣ)) hΓ ht h.
  - exact: prew_noevar HR _ _ _ ht (rew1_prew HR Σ Γ t u hΣ h).
Qed.

Lemma redx_noevar (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u : rew_env Σ -> noevar_ctx Γ ->
  noevar t -> Σ ;;; Γ |- t ⇝x* u -> noevar u.
Proof.
  move=> hΣ hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: red1x_noevar hΣ hΓ hx h.
  - exact: ih2 (ih1 hx).
Qed.

Lemma px_lift_red1_0 (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ N N' M :
  crel Γ Δ -> on_free_vars xpredT N -> noevar N -> red1 Σ Γ N N' -> px N M -> asafe Σ M ->
  ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M'.
Proof.
  move=> + + + + hp; move: Γ Δ N'.
  apply: (px_rect_all (fun N M => forall Γ Δ N', crel Γ Δ -> on_free_vars xpredT N -> noevar N ->
    red1 Σ Γ N N' -> asafe Σ M -> ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M')) hp.
  - move=> na A k b _ ih Γ Δ N' hc hf hn hr hs.
    have hr' : red1 Σ (Γ ,, vass na A) (tApp (lift0 1 k) (tRel 0)) (tApp (lift0 1 N') (tRel 0)).
    { apply: app_red_l; exact: (weakening_red1 Γ [] [vass na A] k N' wfΣ hf hr). }
    have hf' : on_free_vars xpredT (tApp (lift0 1 k) (tRel 0)) by rw /= ofv_lift0.
    have hn' : noevar (tApp (lift0 1 k) (tRel 0)) by rw /= noevar_lift hn.
    have [b' [rb pb]] := ih _ (Δ ,, vass na A) _ (crel_snoc_vass _ _ _ _ _ _ hc) hf' hn' hr'
      (asafe_lambda _ _ _ _ hs).
    exists (tLambda na A b'); split; last exact: px_eta.
    by apply: redx_lambda => //; exact: rt_refl.
  - move=> k m c Γ Δ N' hc hf hn hr hs.
    have hpx : px k m by apply: px_c; exact: (pxc_map (fun x y (p : px x y × _) => p.1) c).
    case: hr c hf hn hs hpx.
    (* beta *)
    + move=> na t b a _ _ _ hs hpx.
      have [m' [r p]] := px_beta Σ na t b [a] m hpx.
      by exists m'; split; [exact: r Δ|exact: p].
    (* zeta *)
    + move=> na b t b' c _ _ _ _.
      move E: (tLetIn na b t b') c => k1 c; case: c E => // na0 na1 d d1 A A1 b0 b1
        [hd _] _ [hb _] [_ ed _ eb]; subst d b0.
      exists (subst10 d1 b1); split; [apply: red1_redx; exact: red_zeta|exact: px_subst10].
    (* rel *)
    + move=> i body hb c _ _ _ _.
      move E: (tRel i) c => k1 c; case: c E => // n [en]; subst n.
      move: hb; case E2: (nth_error Γ i) => [d|] //= [hdb].
      have [d' [E3 hd]] := All2_nth_error_Some _ _ hc E2.
      move: hd; rw hdb => -[b' [hb' pb]].
      exists (lift0 (S i) b'); split; last exact: px_lift.
      by apply: red1_redx; apply: red_rel; rw E3 /= hb'.
    (* iota *)
    + move=> ci c u args p brs br hnth hl c0 _ _ hs _.
      move E: (tCase _ _ _ brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu hctx _ [hc' _] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      have hpar' : All2 px (pparams p) (pparams p') := All2_mapr (fun x y (h : _ × _) => h.1) hpar.
      have hbrs' : All2 (fun br br' => (bcontext br = bcontext br') × px (bbody br) (bbody br'))
        brs brs' := All2_mapr (fun x y (h : _ × (_ × _)) => (h.1, h.2.1)) hbrs.
      have [m' [r pm]] := px_head_iota Σ ci ci' p p' c u args brs br c' brs' eci hpar' hu hbrs'
        hc' hnth hl hs.
      by exists m'; split; [exact: r Δ|].
    (* fix *)
    + move=> mfix idx args narg fn hu hcn _ _ _ hs hpx.
      have [m' [r pm]] := px_head_fix Σ (lams m) mfix idx args narg fn m (le_n _) hu hcn hpx hs.
      by exists m'; split; [exact: r Δ|].
    (* cofix, case *)
    + move=> ip p mfix idx args narg fn brs hu c0 _ _ hs _.
      move E: (tCase ip p _ brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu' hctx [hret _] [hc' _] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      have [mfix' [ms [fn' [r hu2 pf]]]] := px_cofix_discr Σ _ _ _ _ _ _ hu hc'
        (fun na A b r => asafe_case_discr _ _ _ _ _ _ _ _ hs r).
      exists (tCase ci' p' (mkApps fn' ms) brs'); split.
      * apply: rt_trans ((aredx_fill _ (Case_discr ci' p' brs') _ _ r) Δ) _.
        by apply: red1_redx; apply: red_cofix_case hu2.
      * apply: px_c; exact: (pxc_case px ip ci' p p' (mkApps fn args) (mkApps fn' ms) brs brs' eci
          (All2_mapr (fun x y (h : _ × _) => h.1) hpar) hu' hctx hret pf
          (All2_mapr (fun x y (h : _ × (_ × _)) => (h.1, h.2.1)) hbrs)).
    (* cofix, projection *)
    + move=> pr mfix idx args narg fn hu c0 _ _ hs _.
      move E: (tProj pr _) c0 => k1 c0; case: c0 E hs => // pr0 c1 c' [hc' _] [e1 e2] hs; subst pr0 c1.
      have [mfix' [ms [fn' [r hu2 pf]]]] := px_cofix_discr Σ _ _ _ _ _ _ hu hc'
        (fun na A b r => asafe_proj_discr _ _ _ _ _ _ hs r).
      exists (tProj pr (mkApps fn' ms)); split; last by apply: px_c; constructor.
      apply: rt_trans ((aredx_fill _ (Proj pr) _ _ r) Δ) _.
      by apply: red1_redx; apply: red_cofix_proj hu2.
    (* delta *)
    + move=> cst decl body hd u hb c0 _ _ hs _.
      move E: (tConst cst u) c0 => k1 c0; case: c0 E hs => // kn ui [e1 e2] hs; subst kn ui.
      exists (subst_instance u body); split; last exact: px_refl.
      by apply: red1_redx; exact: (red_delta _ _ cst decl body hd u hb).
    (* projection *)
    + move=> pr args u arg hnth c0 _ _ hs _.
      move E: (tProj pr _) c0 => k1 c0; case: c0 E hs => // pr0 c1 c' [hc' _] [e1 e2] hs; subst pr0 c1.
      have [m' [r pm]] := px_head_proj Σ pr u args arg c' hnth hc' hs.
      by exists m'; split; [exact: r Δ|].
    (* lambda, domain *)
    + move=> na M0 M1 N0 _ c0 _ _ hs _.
      move E: (tLambda na M0 N0) c0 => k1 c0; case: c0 E hs => // na0 na' A A' b b' [hb _] [_ _ eb] hs.
      subst b; by exists (tLambda na' A' b'); split; [exact: rt_refl|apply: px_c; constructor].
    (* lambda, body *)
    + move=> na M0 M1 N0 hr c0 hf hn hs _.
      move E: (tLambda na N0 M0) c0 => k1 c0; case: c0 E hs => // na0 na' A A' b b' [hb ihb] [_ _ eb] hs.
      subst b; move: hf hn => /= /andP [_ hf] /andP [_ hn]; rw ofv_shift in hf.
      have [b2 [rb pb]] := ihb _ (Δ ,, vass na' A') _ (crel_snoc_vass _ _ _ _ _ _ hc) hf hn hr
        (asafe_lambda _ _ _ _ hs).
      exists (tLambda na' A' b2); split; last by apply: px_c; constructor.
      by apply: redx_lambda => //; exact: rt_refl.
    (* let, definition *)
    + move=> na b t b' r hr c0 hf hn hs _.
      move E: (tLetIn na b t b') c0 => k1 c0; case: c0 E hs => // na0 na1 d d1 A A1 b0 b1
        [hd ihd] [hA _] [hb _] [_ e1 e2 e3] hs; subst d A b0.
      move: hf hn => /= /and3P [hf _ _] /andP [/andP [hn _] _].
      have [d2 [rd pd]] := ihd _ Δ _ hc hf hn hr (asafe_fill _ _ (LetIn_bd na1 A1 b1) hs).
      exists (tLetIn na1 d2 A1 b1); split; last by apply: px_c; constructor.
      by apply: redx_letin_head => //; exact: rt_refl.
    (* let, type *)
    + move=> na b t b' r hr c0 hf hn hs _.
      move E: (tLetIn na b t b') c0 => k1 c0; case: c0 E hs => // na0 na1 d d1 A A1 b0 b1
        [hd _] [hA ihA] [hb _] [_ e1 e2 e3] hs; subst d A b0.
      move: hf hn => /= /and3P [_ hf _] /andP [/andP [_ hn] _].
      have [A2 [rA pA]] := ihA _ Δ _ hc hf hn hr (asafe_fill _ _ (LetIn_ty na1 d1 b1) hs).
      exists (tLetIn na1 d1 A2 b1); split; last by apply: px_c; constructor.
      by apply: redx_letin_head => //; exact: rt_refl.
    (* let, body *)
    + move=> na b t b' r hr c0 hf hn hs _.
      move E: (tLetIn na b t b') c0 => k1 c0; case: c0 E hs => // na0 na1 d d1 A A1 b0 b1
        [hd _] [hA _] [hb ihb] [_ e1 e2 e3] hs; subst d A b0.
      move: hf hn => /= /and3P [_ _ hf] /andP [_ hn]; rw ofv_shift in hf.
      have hc' : crel (Γ ,, vdef na b t) (Δ ,, vdef na1 d1 A1) by constructor => //=; exists d1.
      have [b2 [rb pb]] := ihb _ _ _ hc' hf hn hr (asafe_fill _ _ (LetIn_in na1 d1 A1) hs).
      exists (tLetIn na1 d1 A1 b2); split; last by apply: px_c; constructor.
      exact: redx_letin_body.
    (* case, parameters *)
    + move=> ci p params' c brs hr c0 hf hn hs _.
      move E: (tCase ci p c brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu hctx [hret _] [hc' _] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      case: p' hpar hu hctx hret hs => pars' u' ctx' ret' /= hpar hu hctx hret hs.
      move: hf hn => /= /and5P [hf _ _ _ _] /andP [/andP [/andP [/andP [hn _] _] _] _].
      have spar : All (asafe Σ) pars'.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate l u' ctx' ret') c' brs') id) hs.
        move=> l1 a0 l2 ->.
        by exists (Case_pred ci' (pred_hole_params l1 l2 u' ctx' ret') c' brs'). }
      have [l2 [r2 p2]] := OnOne2_px _ _ px (redx Σ Δ) _ _ _ _ _ hr hpar
        (All_mix (forallb_All _ _ hf) (forallb_All _ _ hn)) spar (redx_refl Σ Δ)
        (fun x y h => h.1) (fun a a' b ha hb hq hsb => hb.2 _ Δ _ hc hq.1 hq.2 ha hsb).
      exists (tCase ci' (mk_predicate l2 u' ctx' ret') c' brs'); split.
      * exact: (redx_case_heads Σ Δ ci' (mk_predicate pars' u' ctx' ret') c' c' brs' l2 r2
          (redx_refl _ _ _)).
      * apply: px_c; exact: (pxc_case px ci ci' (PCUICOnOne.set_pparams p params') (mk_predicate l2 u' ctx' ret')
          c c' brs brs' eci p2 hu hctx hret hc' (All2_mapr (fun x y (h : _ × (_ × _)) => (h.1, h.2.1)) hbrs)).
    (* case, return *)
    + move=> ci p preturn' c brs hr c0 hf hn hs _.
      move E: (tCase ci p c brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu hctx [hret ihret] [hc' _] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      case: p' hpar hu hctx hret ihret hs => pars' u' ctx' ret' /= hpar hu hctx hret ihret hs.
      move: hf hn => /= /and5P [_ hf _ _ _] /andP [/andP [/andP [_ hn] _] _].
      rw ofv_shift in hf.
      have hcr : crel (Γ ,,, inst_case_predicate_context p)
        (Δ ,,, inst_case_predicate_context (mk_predicate pars' u' ctx' ret')).
      { apply: crel_app_cpx hc _; rw /inst_case_predicate_context /= -hu -hctx.
        by apply: cpx_inst_case_context; apply: (All2_impl hpar) => x y [h _]. }
      have [r2 [rr pr]] := ihret _ _ _ hcr hf hn hr
        (asafe_fill _ _ (Case_pred ci' (pred_hole_return pars' u' ctx') c' brs') hs).
      exists (tCase ci' (mk_predicate pars' u' ctx' r2) c' brs'); split.
      * exact: (redx_case_bodies Σ Δ ci' (mk_predicate pars' u' ctx' ret') c' brs' r2 brs' rr
          (All2_refl brs' (fun br => (erefl, redx_refl _ _ _)))).
      * apply: px_c; exact: (pxc_case px ci ci' (PCUICOnOne.set_preturn p preturn') (mk_predicate pars' u' ctx' r2)
          c c' brs brs' eci (All2_mapr (fun x y (h : _ × _) => h.1) hpar) hu hctx pr hc'
          (All2_mapr (fun x y (h : _ × (_ × _)) => (h.1, h.2.1)) hbrs)).
    (* case, discriminee *)
    + move=> ci p c c2 brs hr c0 hf hn hs _.
      move E: (tCase ci p c brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu hctx [hret _] [hc' ihc] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      move: hf hn => /= /and5P [_ _ _ hf _] /andP [/andP [_ hn] _].
      have [c3 [rc pc]] := ihc _ Δ _ hc hf hn hr (asafe_fill _ _ (Case_discr ci' p' brs') hs).
      exists (tCase ci' p' c3 brs'); split.
      * exact: (redx_ctx1 Σ Δ (Case_discr ci' p' brs') c' c3 rc).
      * apply: px_c; exact: (pxc_case px ci ci' p p' c2 c3 brs brs' eci
          (All2_mapr (fun x y (h : _ × _) => h.1) hpar) hu hctx hret pc
          (All2_mapr (fun x y (h : _ × (_ × _)) => (h.1, h.2.1)) hbrs)).
    (* case, branches *)
    + move=> ci p c brs brs2 hr c0 hf hn hs _.
      move E: (tCase ci p c brs) c0 => k1 c0; case: c0 E hs => // ci0 ci' p0 p' c1 c' brs0 brs'
        eci hpar hu hctx [hret _] [hc' _] hbrs [e1 e2 e3 e4] hs; subst ci0 p0 c1 brs0.
      case: p' hpar hu hctx hret hs => pars' u' ctx' ret' /= hpar hu hctx hret hs.
      move: hf hn => /= /and5P [_ _ _ _ hf] /andP [_ hn].
      have qa : All (fun br => (on_free_vars xpredT (bbody br) × noevar (bbody br))%type) brs.
      { apply: All_mix.
        - apply: (All_impl (forallb_All _ _ hf)) => br /andP [_]; by rw ofv_shift.
        - by apply: (All_impl (forallb_All _ _ hn)) => br /andP [_]. }
      have sbrs : All (fun br => asafe Σ (bbody br)) brs'.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate pars' u' ctx' ret') c' l) bbody) hs.
        move=> l1 [bctx bb] l2 ->.
        by exists (Case_branch ci' (mk_predicate pars' u' ctx' ret') c' (l1, branch_hole_body bctx, l2)). }
      have [l2 [r2 p2]] : ∑ l2,
        All2 (fun br br1 => (bcontext br1 = bcontext br) × Σ ;;; Δ ,,, inst_case_branch_context
           (mk_predicate pars' u' ctx' ret') br |- bbody br ⇝x* bbody br1) brs' l2 ×
        All2 (fun br br' => (bcontext br = bcontext br') × px (bbody br) (bbody br')) brs2 l2.
      { apply: (OnOne2_px _ _ _ _ _ _ _ _ _ hr hbrs qa sbrs).
        - by move=> br; split => //; exact: rt_refl.
        - by move=> x y [? [? _]]; split.
        - move=> br br2 br' [hrb ebc] [ebc' [hb ihb]] [hfb hnb] hsb.
          have hcr : crel (Γ ,,, inst_case_branch_context p br)
            (Δ ,,, inst_case_branch_context (mk_predicate pars' u' ctx' ret') br').
          { apply: crel_app_cpx hc _; rw /inst_case_branch_context /= -hu -ebc'.
            by apply: cpx_inst_case_context; apply: (All2_impl hpar) => x y [h _]. }
          have [b3 [rb3 pb3]] := ihb _ _ _ hcr hfb hnb hrb hsb.
          exists {| bcontext := bcontext br'; bbody := b3 |}; split => //=.
          by split => //; rw -ebc ebc'. }
      exists (tCase ci' (mk_predicate pars' u' ctx' ret') c' l2); split.
      * exact: (redx_case_bodies Σ Δ ci' (mk_predicate pars' u' ctx' ret') c' brs' ret' l2
          (redx_refl _ _ _) r2).
      * apply: px_c; exact: (pxc_case px ci ci' p (mk_predicate pars' u' ctx' ret')
          c c' brs2 l2 eci (All2_mapr (fun x y (h : _ × _) => h.1) hpar) hu hctx hret hc' p2).
    (* projection, argument *)
    + move=> pr c c2 hr c0 hf hn hs _.
      move E: (tProj pr c) c0 => k1 c0; case: c0 E hs => // pr0 c1 c' [hc' ihc] [e1 e2] hs; subst pr0 c1.
      have [c3 [rc pc]] := ihc _ Δ _ hc hf hn hr (asafe_fill _ _ (Proj pr) hs).
      exists (tProj pr c3); split; last by apply: px_c; constructor.
      exact: redx_proj.
    (* application, function *)
    + move=> M1 N1 M2 hr c0 hf hn hs _.
      move E: (tApp M1 M2) c0 => k1 c0; case: c0 E hs => // f f' a a' [hf' ihf] [ha _] [e1 e2] hs.
      subst f a; move: hf hn => /= /andP [hf _] /andP [hn _].
      have [f2 [rf pf]] := ihf _ Δ _ hc hf hn hr (asafe_app_l _ _ _ hs).
      exists (tApp f2 a'); split; last by apply: px_c; constructor.
      by apply: redx_app => //; exact: rt_refl.
    (* application, argument *)
    + move=> M2 N2 M1 hr c0 hf hn hs _.
      move E: (tApp M1 M2) c0 => k1 c0; case: c0 E hs => // f f' a a' [hf' _] [ha iha] [e1 e2] hs.
      subst f a; move: hf hn => /= /andP [_ hf] /andP [_ hn].
      have [a2 [ra pa]] := iha _ Δ _ hc hf hn hr (asafe_app_r _ _ _ hs).
      exists (tApp f' a2); split; last by apply: px_c; constructor.
      by apply: redx_app => //; exact: rt_refl.
    (* product, domain *)
    + move=> na M1 M2 N1 hr c0 hf hn hs _.
      move E: (tProd na M1 M2) c0 => k1 c0; case: c0 E hs => // na0 na' A A' B B' [hA ihA] [hB _]
        [_ e1 e2] hs; subst A B.
      move: hf hn => /= /andP [hf _] /andP [hn _].
      have [A2 [rA pA]] := ihA _ Δ _ hc hf hn hr (asafe_fill _ _ (Prod_l na' B') hs).
      exists (tProd na' A2 B'); split; last by apply: px_c; constructor.
      by apply: redx_prod => //; exact: rt_refl.
    (* product, codomain *)
    + move=> na M2 N2 M1 hr c0 hf hn hs _.
      move E: (tProd na M1 M2) c0 => k1 c0; case: c0 E hs => // na0 na' A A' B B' [hA _] [hB ihB]
        [_ e1 e2] hs; subst A B.
      move: hf hn => /= /andP [_ hf] /andP [_ hn]; rw ofv_shift in hf.
      have [B2 [rB pB]] := ihB _ (Δ ,, vass na' A') _ (crel_snoc_vass _ _ _ _ _ _ hc) hf hn hr
        (asafe_fill _ _ (Prod_r na' A') hs).
      exists (tProd na' A' B2); split; last by apply: px_c; constructor.
      by apply: redx_prod => //; exact: rt_refl.
    (* existential variable: excluded *)
    + by move=> ev l l' _ _ _.
    (* fixpoint, type *)
    + move=> mfix0 mfix1 idx hr c0 hf hn hs _.
      move E: (tFix mfix0 idx) c0 => k1 c0; case: c0 E hs => // mfix mfix' idx0 a [e1 e2] hs.
      subst mfix idx0.
      have st : All (fun d => asafe Σ (dtype d)) mfix'.
      { apply: (asafe_list _ (fun l => tFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_type na bd ra, l2) idx). }
      have qa : All (fun d => (on_free_vars xpredT (dtype d) × noevar (dtype d))%type) mfix0.
      { move: hf hn => /= hf hn; apply: All_mix.
        - by apply: (All_impl (forallb_All _ _ hf)) => d /andP [].
        - by apply: (All_impl (forallb_All _ _ hn)) => d /andP []. }
      have [l2 [r2 p2]] : ∑ l2,
        All2 (fun d d1 => [× dname d = dname d1, rarg d = rarg d1, Σ ;;; Δ |- dtype d ⇝x* dtype d1 &
          Σ ;;; Δ ,,, fix_context mfix' |- dbody d ⇝x* dbody d1]) mfix' l2 ×
        All2 (fun d d' => px (dtype d) (dtype d') × (px (dbody d) (dbody d') × (rarg d = rarg d')))
          mfix1 l2.
      { apply: (OnOne2_px _ _ _ _ _ _ _ _ _ hr a qa st).
        - by move=> d; split => //; exact: rt_refl.
        - by move=> x y [[? _] [[? _] ?]].
        - move=> d d2 d' [hrd ed] [[ht iht] [[hb _] er]] [hfd hnd] hsd.
          have [t3 [rt pt]] := iht _ Δ _ hc hfd hnd hrd hsd.
          exists {| dname := dname d'; dtype := t3; dbody := dbody d'; rarg := rarg d' |}.
          case: ed => _ eb er2; split; first by split => //=; exact: rt_refl.
          split => //=; split; [by rw -eb|by rw -er2]. }
      exists (tFix l2 idx); split; last by apply: px_c; constructor.
      exact: (redx_fix_congr_gen Σ true Δ mfix' l2 idx r2).
    (* fixpoint, body *)
    + move=> mfix0 mfix1 idx hr c0 hf hn hs _.
      move E: (tFix mfix0 idx) c0 => k1 c0; case: c0 E hs => // mfix mfix' idx0 a [e1 e2] hs.
      subst mfix idx0.
      have sb : All (fun d => asafe Σ (dbody d)) mfix'.
      { apply: (asafe_list _ (fun l => tFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_body na ty ra, l2) idx). }
      have qa : All (fun d => (on_free_vars xpredT (dbody d) × noevar (dbody d))%type) mfix0.
      { move: hf hn => /= hf hn; apply: All_mix.
        - by apply: (All_impl (forallb_All _ _ hf)) => d /andP [_]; rw ofv_shift.
        - by apply: (All_impl (forallb_All _ _ hn)) => d /andP []. }
      have hcr := crel_fix_context Γ Δ mfix0 mfix' hc (All2_length a).
      have [l2 [r2 p2]] : ∑ l2,
        All2 (fun d d1 => [× dname d = dname d1, rarg d = rarg d1, Σ ;;; Δ |- dtype d ⇝x* dtype d1 &
          Σ ;;; Δ ,,, fix_context mfix' |- dbody d ⇝x* dbody d1]) mfix' l2 ×
        All2 (fun d d' => px (dtype d) (dtype d') × (px (dbody d) (dbody d') × (rarg d = rarg d')))
          mfix1 l2.
      { apply: (OnOne2_px _ _ _ _ _ _ _ _ _ hr a qa sb).
        - by move=> d; split => //; exact: rt_refl.
        - by move=> x y [[? _] [[? _] ?]].
        - move=> d d2 d' [hrd ed] [[ht _] [[hb ihb] er]] [hfd hnd] hsd.
          have [b3 [rb pb]] := ihb _ _ _ hcr hfd hnd hrd hsd.
          exists {| dname := dname d'; dtype := dtype d'; dbody := b3; rarg := rarg d' |}.
          case: ed => _ et er2; split; first by split => //=; exact: rt_refl.
          split => /=; first by rw -et.
          by split => //; rw -er2. }
      exists (tFix l2 idx); split; last by apply: px_c; constructor.
      exact: (redx_fix_congr_gen Σ true Δ mfix' l2 idx r2).
    (* cofixpoint, type *)
    + move=> mfix0 mfix1 idx hr c0 hf hn hs _.
      move E: (tCoFix mfix0 idx) c0 => k1 c0; case: c0 E hs => // mfix mfix' idx0 a [e1 e2] hs.
      subst mfix idx0.
      have st : All (fun d => asafe Σ (dtype d)) mfix'.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_type na bd ra, l2) idx). }
      have qa : All (fun d => (on_free_vars xpredT (dtype d) × noevar (dtype d))%type) mfix0.
      { move: hf hn => /= hf hn; apply: All_mix.
        - by apply: (All_impl (forallb_All _ _ hf)) => d /andP [].
        - by apply: (All_impl (forallb_All _ _ hn)) => d /andP []. }
      have [l2 [r2 p2]] : ∑ l2,
        All2 (fun d d1 => [× dname d = dname d1, rarg d = rarg d1, Σ ;;; Δ |- dtype d ⇝x* dtype d1 &
          Σ ;;; Δ ,,, fix_context mfix' |- dbody d ⇝x* dbody d1]) mfix' l2 ×
        All2 (fun d d' => px (dtype d) (dtype d') × (px (dbody d) (dbody d') × (rarg d = rarg d')))
          mfix1 l2.
      { apply: (OnOne2_px _ _ _ _ _ _ _ _ _ hr a qa st).
        - by move=> d; split => //; exact: rt_refl.
        - by move=> x y [[? _] [[? _] ?]].
        - move=> d d2 d' [hrd ed] [[ht iht] [[hb _] er]] [hfd hnd] hsd.
          have [t3 [rt pt]] := iht _ Δ _ hc hfd hnd hrd hsd.
          exists {| dname := dname d'; dtype := t3; dbody := dbody d'; rarg := rarg d' |}.
          case: ed => _ eb er2; split; first by split => //=; exact: rt_refl.
          split => //=; split; [by rw -eb|by rw -er2]. }
      exists (tCoFix l2 idx); split; last by apply: px_c; constructor.
      exact: (redx_fix_congr_gen Σ false Δ mfix' l2 idx r2).
    (* cofixpoint, body *)
    + move=> mfix0 mfix1 idx hr c0 hf hn hs _.
      move E: (tCoFix mfix0 idx) c0 => k1 c0; case: c0 E hs => // mfix mfix' idx0 a [e1 e2] hs.
      subst mfix idx0.
      have sb : All (fun d => asafe Σ (dbody d)) mfix'.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_body na ty ra, l2) idx). }
      have qa : All (fun d => (on_free_vars xpredT (dbody d) × noevar (dbody d))%type) mfix0.
      { move: hf hn => /= hf hn; apply: All_mix.
        - by apply: (All_impl (forallb_All _ _ hf)) => d /andP [_]; rw ofv_shift.
        - by apply: (All_impl (forallb_All _ _ hn)) => d /andP []. }
      have hcr := crel_fix_context Γ Δ mfix0 mfix' hc (All2_length a).
      have [l2 [r2 p2]] : ∑ l2,
        All2 (fun d d1 => [× dname d = dname d1, rarg d = rarg d1, Σ ;;; Δ |- dtype d ⇝x* dtype d1 &
          Σ ;;; Δ ,,, fix_context mfix' |- dbody d ⇝x* dbody d1]) mfix' l2 ×
        All2 (fun d d' => px (dtype d) (dtype d') × (px (dbody d) (dbody d') × (rarg d = rarg d')))
          mfix1 l2.
      { apply: (OnOne2_px _ _ _ _ _ _ _ _ _ hr a qa sb).
        - by move=> d; split => //; exact: rt_refl.
        - by move=> x y [[? _] [[? _] ?]].
        - move=> d d2 d' [hrd ed] [[ht _] [[hb ihb] er]] [hfd hnd] hsd.
          have [b3 [rb pb]] := ihb _ _ _ hcr hfd hnd hrd hsd.
          exists {| dname := dname d'; dtype := dtype d'; dbody := b3; rarg := rarg d' |}.
          case: ed => _ et er2; split; first by split => //=; exact: rt_refl.
          split => /=; first by rw -et.
          by split => //; rw -er2. }
      exists (tCoFix l2 idx); split; last by apply: px_c; constructor.
      exact: (redx_fix_congr_gen Σ false Δ mfix' l2 idx r2).
    (* arrays *)
    + move=> arr value hr c0 hf hn hs _.
      move E: (tPrim _) c0 => k1 c0; case: c0 E hs => // p0 p' o [ep] hs; subst p0.
      move E: (primArray; primArrayModel arr) o => q o; case: o E hs => // a1 a2 hu2 hd2 ht2 hv2 E hs.
      have {}E : a1 = arr by case: E.
      subst a1; case: a2 hu2 hd2 ht2 hv2 hs => u' ty' d' v' /= hu2 hd2 ht2 hv2 hs.
      move: hf hn => /= hf hn; move: hf; simp test_prim => hf.
      move: hf hn => /andP [/andP [hf _] _] /andP [_ hn].
      have sv : All (asafe Σ) v'.
      { apply: (asafe_list _ (fun l => tPrim (primArray; primArrayModel {| array_universe := u';
          array_type := ty'; array_default := d'; array_value := l |})) id) hs => l1 a0 l2 ->.
        by exists (PrimArray_val u' l1 l2 d' ty'). }
      have [l2 [r2 p2]] := OnOne2_px _ _ px (redx Σ Δ) _ _ _ _ _ hr hv2
        (All_mix (forallb_All _ _ hf) (forallb_All _ _ hn)) sv (redx_refl Σ Δ)
        (fun x y (h : _ × _) => h.1) (fun a a' b ha hb hq hsb => hb.2 _ Δ _ hc hq.1 hq.2 ha hsb).
      exists (tPrim (primArray; primArrayModel {| array_universe := u'; array_type := ty';
        array_default := d'; array_value := l2 |})); split.
      * by apply: redx_array; [exact: rt_refl|exact: rt_refl|exact: r2].
      * apply: px_c; apply: pxc_prim.
        exact: (onPrimsArray _ _ (set_array_value arr value) {| array_universe := u'; array_type := ty';
          array_default := d'; array_value := l2 |} hu2 hd2.1 ht2.1 p2).
    + move=> arr def hr c0 hf hn hs _.
      move E: (tPrim _) c0 => k1 c0; case: c0 E hs => // p0 p' o [ep] hs; subst p0.
      move E: (primArray; primArrayModel arr) o => q o; case: o E hs => // a1 a2 hu2 hd2 ht2 hv2 E hs.
      have {}E : a1 = arr by case: E.
      subst a1; case: a2 hu2 hd2 ht2 hv2 hs => u' ty' d' v' /= hu2 hd2 ht2 hv2 hs.
      move: hf hn => /= hf hn; move: hf; simp test_prim => hf.
      move: hf hn => /andP [/andP [_ hf] _] /andP [/andP [_ hn] _].
      have [d3 [rd pd]] := hd2.2 _ Δ _ hc hf hn hr (asafe_fill _ _ (PrimArray_def u' v' ty') hs).
      exists (tPrim (primArray; primArrayModel {| array_universe := u'; array_type := ty';
        array_default := d3; array_value := v' |})); split.
      * apply: redx_array; [exact: rt_refl|exact: rd|apply: All2_refl => x; exact: rt_refl].
      * apply: px_c; apply: pxc_prim.
        exact: (onPrimsArray _ _ (set_array_default arr def) {| array_universe := u'; array_type := ty';
          array_default := d3; array_value := v' |} hu2 pd ht2.1 (All2_mapr (fun x y (h : _ × _) => h.1) hv2)).
    + move=> arr ty hr c0 hf hn hs _.
      move E: (tPrim _) c0 => k1 c0; case: c0 E hs => // p0 p' o [ep] hs; subst p0.
      move E: (primArray; primArrayModel arr) o => q o; case: o E hs => // a1 a2 hu2 hd2 ht2 hv2 E hs.
      have {}E : a1 = arr by case: E.
      subst a1; case: a2 hu2 hd2 ht2 hv2 hs => u' ty' d' v' /= hu2 hd2 ht2 hv2 hs.
      move: hf hn => /= hf hn; move: hf; simp test_prim => hf.
      move: hf hn => /andP [_ hf] /andP [/andP [hn _] _].
      have [t3 [rt pt]] := ht2.2 _ Δ _ hc hf hn hr (asafe_fill _ _ (PrimArray_ty u' v' d') hs).
      exists (tPrim (primArray; primArrayModel {| array_universe := u'; array_type := t3;
        array_default := d'; array_value := v' |})); split.
      * apply: redx_array; [exact: rt|exact: rt_refl|apply: All2_refl => x; exact: rt_refl].
      * apply: px_c; apply: pxc_prim.
        exact: (onPrimsArray _ _ (set_array_type arr ty) {| array_universe := u'; array_type := t3;
          array_default := d'; array_value := v' |} hu2 hd2.1 pt (All2_mapr (fun x y (h : _ × _) => h.1) hv2)).
Qed.

(** MetaRocq's steps: by induction on [px N M] ([px_lift_red1_0]); at
    [px_eta] the step is lifted to [lift0 1 N] ([weakening_red1]); the head
    redexes by [EtaPostponeHead]. *)
Lemma px_lift_red1 (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ N N' M : rew_env Σ ->
  is_closed_context Γ -> is_open_term Γ N -> noevar N -> crel Γ Δ ->
  red1 Σ Γ N N' -> px N M -> hsafe Σ Δ M ->
  ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M'.
Proof.
  move=> _ _ hN hn hc hr hp hs.
  apply: px_lift_red1_0 hc _ hn hr hp (fun u hu => hs u (hu Δ)).
  by apply: on_free_vars_impl hN.
Qed.

Lemma px_lift_red1x (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ N N' M : rew_env Σ ->
  is_closed_context Γ -> is_open_term Γ N -> noevar N -> crel Γ Δ ->
  Σ ;;; Γ |- N ⇝x N' -> px N M -> hsafe Σ Δ M ->
  ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M'.
Proof.
  move=> hΣ hΓ hN hn hc /red1x_red1_rew1 [h|h] hp hs.
  - exact: px_lift_red1 hΣ hΓ hN hn hc h hp hs.
  - exact: px_lift_prew hΣ (rew1_prew HR Σ Γ N N' hΣ h) hp hs.
Qed.

Lemma px_lift_redx (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ N N' M : rew_env Σ ->
  is_closed_context Γ -> noevar_ctx Γ -> is_open_term Γ N -> noevar N -> crel Γ Δ ->
  Σ ;;; Γ |- N ⇝x* N' -> px N M -> hsafe Σ Δ M ->
  ∑ M', (Σ ;;; Δ |- M ⇝x* M') × px N' M'.
Proof.
  move=> hΣ hΓ hΓn + + hc h; elim: h M => [x y h|x|x y z hxy ih1 _ ih2] M hx hn hp hs.
  - exact: px_lift_red1x hΣ hΓ hx hn hc h hp hs.
  - by exists M; split => //; exact: rt_refl.
  - have [M1 [r1 p1]] := ih1 M hx hn hp hs.
    have hy : is_open_term Γ y.
    { apply: (redx_on_free_vars HR Σ _ Γ x y hΣ _ hx hxy).
      exact: on_ctx_free_vars_closed. }
    have [M2 [r2 p2]] := ih2 M1 hy (redx_noevar Σ Γ x y hΣ hΓn hn hxy) p1 (hsafe_redx _ _ _ _ hs r1).
    by exists M2; split => //; exact: rt_trans r1 r2.
Qed.

End Lift.

(** ** At the end: a product *)

Lemma px_tProd_inv na A B M : px (tProd na A B) M -> ~~ isLambda M ->
  ∑ na' A' B', (M = tProd na' A' B') × px A A' × px B B'.
Proof.
  move E: (tProd na A B) => x h; case: h E => [na0 A0 k b _ _ //|k m c].
  case: c => //; try by move=> *; subst.
  by move=> na1 na' A1 A' B1 B' h1 h2 [_ -> ->] _; exists na', A', B'.
Qed.
