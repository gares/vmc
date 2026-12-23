(** * Eta: the erased system against equality up to universes

    [xes_eq_term_proof]: a reduction of the erased system [xes] is
    simulated, step by step, through [compare_eta] (equality up to
    universes in [eta_variance_env Σ], where every inductive type and
    constructor is compared as if fully applied).
    - In [eta_variance_env Σ] the number of arguments at which a term is
      compared does not matter ([eq_napp_eta_irr]): the variance of a
      global reference does not depend on it ([global_variance_eta]).
    - Equality up to universes with a lifted term on one side has a
      lifted term on the other side ([eq_lift_inv]; by the image of a
      renaming, [eq_ren_img], as EtaConfl.v does for parallel eta).
    - A one-step simulation commutes with a stack entry ([sim_fill_hole])
      and so with a stack ([sim_zipc]): the comparison of a frame is a
      frame of the same kind.
    - One step is simulated by exactly one step: a rule step by
      [rr_eq_term], an auxiliary rule step by [rr_eq_term] on
      [(lift0 1 t) (tRel 0)] ([eta_rule_sim]), MetaRocq's steps by
      [red1_eq_term_upto_univ_l], an eta step by [eq_lift_inv] ([eta1_sim]);
      the erasure by [eq_term_erase_dom_proof]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICCases PCUICPosition PCUICSigmaCalculus PCUICRenameConv
     PCUICConfluence.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewConfluence RewParConfl RewMetaRed EtaDefs EtaBasic
     EtaConfl EtaDom.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The number of arguments does not matter in [eta_variance_env Σ] *)

Lemma lookup_global_eta_var l kn :
  lookup_global (map (on_snd eta_var_decl) l) kn = option_map eta_var_decl (lookup_global l kn).
Proof. by elim: l => [|[kn' d] l ih] //=; case: (_ == _). Qed.

Lemma global_variance_eta (Σ : global_env) gr napp :
  global_variance (eta_variance_env Σ) gr napp = global_variance (eta_variance_env Σ) gr 0.
Proof.
  case: gr => //= [ind|ind k];
    rw /lookup_constructor_gen /lookup_inductive_gen /lookup_minductive_gen /lookup_env /=.
  all: rw lookup_global_eta_var; case: lookup_global => [[c|m]|] //=; rw nth_error_map.
  all: case: nth_error => [i|] //=.
  by rw nth_error_map; case: nth_error.
Qed.

Lemma cmp_global_instance_eta (Σ : global_env) cu pb gr napp napp' u u' :
  cmp_global_instance (eta_variance_env Σ) cu pb gr napp u u' ->
  cmp_global_instance (eta_variance_env Σ) cu pb gr napp' u u'.
Proof. by rw /cmp_global_instance_gen global_variance_eta (global_variance_eta _ _ napp'). Qed.

Lemma eq_napp_eta_irr (Σ : global_env) cu cs pb napp napp' t u :
  eq_term_upto_univ_napp (eta_variance_env Σ) cu cs pb napp t u ->
  eq_term_upto_univ_napp (eta_variance_env Σ) cu cs pb napp' t u.
Proof.
  move=> h; elim: h napp' => {pb napp t u}; intros;
    by constructor; eauto using cmp_global_instance_eta.
Qed.

(** ** Strengthening: the terms equal to a lifted term are lifted terms *)

Lemma All2_img_all {A B C : Type} (P : A -> Type) (Q : B -> C -> Type) (F : A -> B)
    (G : C -> C) l l' :
  All P l -> All2 Q (map F l) l' -> (forall a b, P a -> Q (F a) b -> b = G b) ->
  l' = map G l'.
Proof.
  move=> hP; elim: hP l' => {l} [|a l pa _ ih] l' h hG /=; inversion h; subst => //=.
  by rw -(hG _ _ pa X) -ih.
Qed.

Lemma ren_shift k f g u :
  rename (fun x => shiftn k f (shiftn k g x)) u = rename (shiftn k (fun x => f (g x))) u.
Proof. exact: rename_ext (shiftn_compose k f g) u. Qed.

Lemma eq_ren_img (Σ : global_env) cu cs t : forall f g pb napp u, (forall i, g (f i) = i) ->
  eq_term_upto_univ_napp Σ cu cs pb napp (rename f t) u -> u = rename (f ∘ g) u.
Proof.
  elim/term_forall_list_ind: t => /=.
  all: try by move=> *; match goal with h : _ ⊢ _ <==[_,_] _ |- _ => depelim h end.
  - by move=> n f g pb napp u hfg h; depelim h => /=; rw hfg.
  - move=> n l ih f g pb napp u hfg h; depelim h => /=.
    rw -(All2_img_all _ _ _ _ _ _ ih a) // => x y hx hxy; exact: hx _ _ _ _ _ hfg hxy.
  - move=> na A ihA B ihB f g pb napp u hfg h; depelim h => /=.
    rw -(ihA _ _ _ _ _ hfg h1) -ren_shift -(ihB _ _ _ _ _ (shiftn_cancel 1 f g hfg) h2) //.
  - move=> na A ihA B ihB f g pb napp u hfg h; depelim h => /=.
    rw -(ihA _ _ _ _ _ hfg h1) -ren_shift -(ihB _ _ _ _ _ (shiftn_cancel 1 f g hfg) h2) //.
  - move=> na d ihd A ihA B ihB f g pb napp u hfg h; depelim h => /=.
    rw -(ihd _ _ _ _ _ hfg h1) -(ihA _ _ _ _ _ hfg h2) -ren_shift.
    by rw -(ihB _ _ _ _ _ (shiftn_cancel 1 f g hfg) h3).
  - move=> t a iht iha f g pb napp u hfg h; depelim h => /=.
    by rw -(iht _ _ _ _ _ hfg h1) -(iha _ _ _ _ _ hfg h2).
  - move=> ci p [hpar [_ hret]] c ihc brs hbrs f g pb napp u hfg h; depelim h => /=.
    rw -(ihc _ _ _ _ _ hfg h); congr tCase.
    + case: e => [epar [_ [ectx eret]]].
      case: p' epar ectx eret => pars' ui' ctx' ret' /= epar ectx eret.
      rw /rename_predicate /map_predicate_shift /=.
      have hp := All2_img_all _ _ _ (rename (fun x => f (g x))) _ _ hpar epar.
      rw -hp; first by move=> x y hx hxy; exact: hx _ _ _ _ _ hfg hxy.
      by rw -(All2_length ectx) -ren_shift -(hret _ _ _ _ _ (shiftn_cancel _ f g hfg) eret).
    + apply: (All2_img_all _ _ _ _ _ _ hbrs e0).
      move=> [bctx bb] [bctx' bb'] /= [_ ih] [ectx eb].
      rw /map_branch_shift /= -(All2_length ectx) -ren_shift.
      by rw -(ih _ _ _ _ _ (shiftn_cancel _ f g hfg) eb).
  - move=> pr c ihc f g pb napp u hfg h; depelim h => /=.
    by rw -(ihc _ _ _ _ _ hfg h).
  - move=> m n hm f g pb napp u hfg h; depelim h => /=.
    have hl := All2_length e; rw length_map in hl; rw -hl; congr tFix.
    apply: (All2_img_all _ _ _ _ _ _ hm e) => -[na ty bo ra] [na' ty' bo' ra'] /=
      [ih1 ih2] [et [eb _]].
    rw /map_def /= -(ih1 _ _ _ _ _ hfg et) -ren_shift.
    by rw -(ih2 _ _ _ _ _ (shiftn_cancel _ f g hfg) eb).
  - move=> m n hm f g pb napp u hfg h; depelim h => /=.
    have hl := All2_length e; rw length_map in hl; rw -hl; congr tCoFix.
    apply: (All2_img_all _ _ _ _ _ _ hm e) => -[na ty bo ra] [na' ty' bo' ra'] /=
      [ih1 ih2] [et [eb _]].
    rw /map_def /= -(ih1 _ _ _ _ _ hfg et) -ren_shift.
    by rw -(ih2 _ _ _ _ _ (shiftn_cancel _ f g hfg) eb).
  - move=> p hp f g pb napp u hfg h; depelim h => /=.
    case: p hp o => [? []] //= => [i|fl|s|a] hp o; depelim o => //=.
    move: hp => /= [ih1 [ih2 ih3]]; case: a' c e e0 a1 => u' ty' d' v' /= c e e0 a1.
    rw /map_array_model /= -(ih1 _ _ _ _ _ hfg e0) -(ih2 _ _ _ _ _ hfg e).
    rw -(All2_img_all _ _ _ _ _ _ ih3 a1) // => x y hx hxy; exact: hx _ _ _ _ _ hfg hxy.
Qed.

Lemma eq_lift_inv (Σ : global_env) cu cs pb napp n k w v :
  eq_term_upto_univ_napp Σ cu cs pb napp (lift n k w) v ->
  ∑ w', (v = lift n k w') × eq_term_upto_univ_napp Σ cu cs pb napp w w'.
Proof.
  rw lift_rename => h; exists (rename (unlift n k) v); split.
  - rw lift_rename ren_comp; exact: eq_ren_img _ _ _ _ _ _ _ _ _ (unlift_cancel n k) h.
  - have := eq_term_upto_univ_rename _ _ _ _ _ _ _ (unlift n k) h.
    by rw rename_cancel //; exact: unlift_cancel.
Qed.

Lemma All2_split_mid {A B} (P : A -> B -> Type) l1 x l2 l' :
  All2 P (l1 ++ x :: l2) l' ->
  ∑ l1' x' l2', [× l' = l1' ++ x' :: l2', All2 P l1 l1', P x x' & All2 P l2 l2'].
Proof.
  move=> /All2_app_inv_l [r1 [r2 [-> [h1 h2]]]]; depelim h2.
  by do 3 eexists; split; eauto.
Qed.

(** ** One-step simulations under stacks *)

Section Sim.
Context `{R : rew_rules} {cf : checker_flags} (Σ0 : global_env) (φ : UnivConstraintSet.t).

Local Abbreviation eqn n := (eq_term_upto_univ_napp (eta_variance_env Σ0) (compare_universe φ)
  (compare_sort φ) Conv n).
Local Abbreviation eqe := (eqn 0).

Lemma to0 n t u : eqn n t u -> eqe t u.
Proof. exact: eq_napp_eta_irr. Qed.

Lemma toS n t u : eqe t u -> eqn n t u.
Proof. exact: eq_napp_eta_irr. Qed.

(** A step [t ⇝ u] is simulated by one [Rel] step from any term equal
    to [t]. *)
Definition simQ (Rel : term -> term -> Type) (t u : term) : Type :=
  forall t', eqe t t' -> ∑ u', Rel t' u' × eqe u u'.

Lemma simQ_impl (Rel Rel' : term -> term -> Type) t u :
  (forall t u, Rel t u -> Rel' t u) -> simQ Rel t u -> simQ Rel' t u.
Proof. by move=> hR h t' e; have [u' [r e']] := h t' e; exists u'; split => //; exact: hR. Qed.

Section Frame.
Context (Rel : term -> term -> Type)
  (HRel : forall se t u, Rel t u -> Rel (fill_hole t se) (fill_hole u se)).

Lemma sim_fill_hole se t u : simQ Rel t u -> simQ Rel (fill_hole t se) (fill_hole u se).
Proof.
  move=> hQ t'; case: se => /=.
  - move=> v h; have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ (to0 _ _ _ hf).
    exists (tApp u1 a1); split; first exact: (HRel (App_l a1) _ _ r1).
    by constructor => //; exact: toS.
  - move=> f0 h; have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ ha.
    by exists (tApp f1 u1); split; [exact: (HRel (App_r f1) _ _ r1)|constructor].
  - move=> mfix idx args h; have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ ha.
    by exists (tApp f1 u1); split; [exact: (HRel (App_r f1) _ _ r1)|constructor].
  - move=> [[l1 [na b ra|na ty ra]] l2] idx h /=;
      have [m' [-> hm]] := eq_napp_fix_l _ _ _ _ _ _ _ _ h;
      have [l1' [[na' ty' b' ra'] [l2' [-> h1 /= [et [eb [er en]]] h2]]]] :=
        All2_split_mid _ _ _ _ _ hm.
    + have [u1 [r1 e1]] := hQ _ et.
      exists (tFix (l1' ++ {| dname := na'; dtype := u1; dbody := b'; rarg := ra' |} :: l2') idx).
      split; first exact: (HRel (Fix (l1', def_hole_type na' b' ra', l2') idx) _ _ r1).
      by constructor; apply: All2_app => //; constructor.
    + have [u1 [r1 e1]] := hQ _ eb.
      exists (tFix (l1' ++ {| dname := na'; dtype := ty'; dbody := u1; rarg := ra' |} :: l2') idx).
      split; first exact: (HRel (Fix (l1', def_hole_body na' ty' ra', l2') idx) _ _ r1).
      by constructor; apply: All2_app => //; constructor.
  - move=> mfix idx args h; have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ ha.
    by exists (tApp f1 u1); split; [exact: (HRel (App_r f1) _ _ r1)|constructor].
  - move=> [[l1 [na b ra|na ty ra]] l2] idx h /=;
      have [m' [-> hm]] := eq_napp_cofix_l _ _ _ _ _ _ _ _ h;
      have [l1' [[na' ty' b' ra'] [l2' [-> h1 /= [et [eb [er en]]] h2]]]] :=
        All2_split_mid _ _ _ _ _ hm.
    + have [u1 [r1 e1]] := hQ _ et.
      exists (tCoFix (l1' ++ {| dname := na'; dtype := u1; dbody := b'; rarg := ra' |} :: l2') idx).
      split; first exact: (HRel (CoFix (l1', def_hole_type na' b' ra', l2') idx) _ _ r1).
      by constructor; apply: All2_app => //; constructor.
    + have [u1 [r1 e1]] := hQ _ eb.
      exists (tCoFix (l1' ++ {| dname := na'; dtype := ty'; dbody := u1; rarg := ra' |} :: l2') idx).
      split; first exact: (HRel (CoFix (l1', def_hole_body na' ty' ra', l2') idx) _ _ r1).
      by constructor; apply: All2_app => //; constructor.
  - move=> ci [l1 l2 ui pctx pret|pars ui pctx] c brs h /=;
      have [p' [c' [brs' [-> [hpar [hui [hctx hret]]] hc hb]]]] :=
        eq_napp_case_l _ _ _ _ _ _ _ _ _ _ h;
      case: p' hpar hui hctx hret => pars' ui' ctx' ret' /= hpar hui hctx hret.
    + have [l1' [x' [l2' [-> h1 hx h2]]]] := All2_split_mid _ _ _ _ _ hpar.
      have [u1 [r1 e1]] := hQ _ hx.
      exists (tCase ci {| pparams := l1' ++ u1 :: l2'; puinst := ui'; pcontext := ctx';
        preturn := ret' |} c' brs'); split.
      * exact: (HRel (Case_pred ci (pred_hole_params l1' l2' ui' ctx' ret') c' brs') _ _ r1).
      * constructor => //; split; first by apply: All2_app => //; constructor.
        by [].
    + have [u1 [r1 e1]] := hQ _ hret.
      exists (tCase ci {| pparams := pars'; puinst := ui'; pcontext := ctx'; preturn := u1 |}
        c' brs'); split.
      * exact: (HRel (Case_pred ci (pred_hole_return pars' ui' ctx') c' brs') _ _ r1).
      * by constructor => //; repeat split.
  - move=> ci p brs h; have [p' [c' [brs' [-> hp hc hb]]]] := eq_napp_case_l _ _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hc.
    by exists (tCase ci p' u1 brs'); split; [exact: (HRel (Case_discr ci p' brs') _ _ r1)|constructor].
  - move=> ci p c [[l1 [bctx]] l2] h /=.
    have [p' [c' [brs' [-> hp hc hb]]]] := eq_napp_case_l _ _ _ _ _ _ _ _ _ _ h.
    have [l1' [[bctx' bb'] [l2' [-> h1 /= [ectx eb] h2]]]] := All2_split_mid _ _ _ _ _ hb.
    have [u1 [r1 e1]] := hQ _ eb.
    exists (tCase ci p' c' (l1' ++ {| bcontext := bctx'; bbody := u1 |} :: l2')); split.
    + exact: (HRel (Case_branch ci p' c' (l1', branch_hole_body bctx', l2')) _ _ r1).
    + by constructor => //; apply: All2_app => //; constructor.
  - move=> pr h; have [c' [-> hc]] := eq_napp_proj_l _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hc.
    by exists (tProj pr u1); split; [exact: (HRel (Proj pr) _ _ r1)|constructor].
  - move=> na B h; have [na' [A1 [B1 [-> hn hA hB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hA.
    by exists (tProd na' u1 B1); split; [exact: (HRel (Prod_l na' B1) _ _ r1)|constructor].
  - move=> na A h; have [na' [A1 [B1 [-> hn hA hB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hB.
    by exists (tProd na' A1 u1); split; [exact: (HRel (Prod_r na' A1) _ _ r1)|constructor].
  - move=> na b h; have [na' [A1 [b1 [-> hn hA hb]]]] := eq_napp_lambda_l _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hA.
    by exists (tLambda na' u1 b1); split; [exact: (HRel (Lambda_ty na' b1) _ _ r1)|constructor].
  - move=> na A h; have [na' [A1 [b1 [-> hn hA hb]]]] := eq_napp_lambda_l _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hb.
    by exists (tLambda na' A1 u1); split; [exact: (HRel (Lambda_bd na' A1) _ _ r1)|constructor].
  - move=> na B b h.
    have [na' [d1 [A1 [b1 [-> hn hd hA hb]]]]] := eq_napp_letin_l _ _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hd.
    by exists (tLetIn na' u1 A1 b1); split; [exact: (HRel (LetIn_bd na' A1 b1) _ _ r1)|constructor].
  - move=> na d b h.
    have [na' [d1 [A1 [b1 [-> hn hd hA hb]]]]] := eq_napp_letin_l _ _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hA.
    by exists (tLetIn na' d1 u1 b1); split; [exact: (HRel (LetIn_ty na' d1 b1) _ _ r1)|constructor].
  - move=> na d A h.
    have [na' [d1 [A1 [b1 [-> hn hd hA hb]]]]] := eq_napp_letin_l _ _ _ _ _ _ _ _ _ _ h.
    have [u1 [r1 e1]] := hQ _ hb.
    by exists (tLetIn na' d1 A1 u1); split; [exact: (HRel (LetIn_in na' d1 A1) _ _ r1)|constructor].
  - move=> l v d h; have [p' [-> hp]] := eq_napp_prim_l _ _ _ _ _ _ _ h; depelim hp.
    case: a' e e0 e1 a0 => l' ty' d' v' /= e e0 e1 a0.
    have [u1 [r1 e2]] := hQ _ e1.
    exists (tPrim (primArray; primArrayModel {| array_universe := l'; array_type := u1;
      array_default := d'; array_value := v' |})); split.
    + exact: (HRel (PrimArray_ty l' v' d') _ _ r1).
    + by constructor; constructor.
  - move=> l v ty h; have [p' [-> hp]] := eq_napp_prim_l _ _ _ _ _ _ _ h; depelim hp.
    case: a' e e0 e1 a0 => l' ty' d' v' /= e e0 e1 a0.
    have [u1 [r1 e2]] := hQ _ e0.
    exists (tPrim (primArray; primArrayModel {| array_universe := l'; array_type := ty';
      array_default := u1; array_value := v' |})); split.
    + exact: (HRel (PrimArray_def l' v' ty') _ _ r1).
    + by constructor; constructor.
  - move=> l bef aft d ty h; have [p' [-> hp]] := eq_napp_prim_l _ _ _ _ _ _ _ h; depelim hp.
    case: a' e e0 e1 a0 => l' ty' d' v' /= e e0 e1 a0.
    have [l1' [x' [l2' [-> h1 hx h2]]]] := All2_split_mid _ _ _ _ _ a0.
    have [u1 [r1 e2]] := hQ _ hx.
    exists (tPrim (primArray; primArrayModel {| array_universe := l'; array_type := ty';
      array_default := d'; array_value := l1' ++ u1 :: l2' |})); split.
    + exact: (HRel (PrimArray_val l' l1' l2' d' ty') _ _ r1).
    + by constructor; constructor => //=; apply: All2_app => //; constructor.
Qed.

Lemma sim_zipc π t u : simQ Rel t u -> simQ Rel (zipc t π) (zipc u π).
Proof. by elim: π t u => [|se π ih] t u //= h; apply: ih; exact: sim_fill_hole. Qed.

End Frame.

(** ** The steps *)

Section Steps.
Context (HR : rew_rules_ok R) (Σ : global_env).

Lemma rew_step_sim t u t' : rew_step Σ t u -> eqe t t' -> ∑ u', rew_step Σ t' u' × eqe u u'.
Proof. by move=> hr h; apply: (rr_eq_term HR) hr h; tc. Qed.

Lemma app_lift_eq t t' : eqe t t' -> eqe (tApp (lift0 1 t) (tRel 0)) (tApp (lift0 1 t') (tRel 0)).
Proof.
  move=> h; constructor; last by constructor.
  by apply: toS; apply: (eq_term_upto_univ_lift _ _ _ _ 1 0 0).
Qed.

Lemma eta_rule_sim t u t' : @eta_rule R Σ t u -> eqe t t' -> ∑ u', @eta_rule R Σ t' u' × eqe u u'.
Proof.
  move=> hr; elim: hr t' => {t u} [na D t r hr|na D t r _ ih] t' h.
  - have [r' [hr' e]] := rew_step_sim _ _ _ hr (app_lift_eq _ _ h).
    exists (tLambda na D r'); split; first exact: er_rule.
    by constructor => //; reflexivity.
  - have [r' [hr' e]] := ih _ (app_lift_eq _ _ h).
    exists (tLambda na D r'); split; first exact: er_eta.
    by constructor => //; reflexivity.
Qed.

Lemma rewp_head_sim t u :
  @rew_step (rew_rules_plus R) Σ t u -> simQ (@rew_step (rew_rules_plus R) Σ) t u.
Proof.
  move=> /= [h|h] t' e.
  - by have [u' [h' e']] := rew_step_sim _ _ _ h e; exists u'; split => //; left.
  - by have [u' [h' e']] := eta_rule_sim _ _ _ h e; exists u'; split => //; right.
Qed.

Lemma rew1p_sim Γ t u :
  @rew1 (rew_rules_plus R) Σ Γ t u -> simQ (@rew1 (rew_rules_plus R) Σ Γ) t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ π t u _ ih].
  - by apply: simQ_impl (rewp_head_sim _ _ h) => x y r; apply: rew1_head.
  - apply: sim_zipc.
    + by move=> se x y r; apply: (rew1_ctx _ _ [se]); exact: rew1_ctx_irr r.
    + by apply: simQ_impl ih => x y r; exact: rew1_ctx_irr r.
Qed.

Lemma eta1_sim t u : eta1 t u -> simQ eta1 t u.
Proof.
  elim=> {t u} [na A w|π t u _ ih].
  - move=> t' h.
    have [na' [A1 [b1 [-> hn hA hb]]]] := eq_napp_lambda_l _ _ _ _ _ _ _ _ _ h.
    have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ hb.
    have [w' [-> hw]] := eq_lift_inv _ _ _ _ _ _ _ _ _ hf.
    depelim ha.
    by exists w'; split; [exact: eta1_head|exact: to0 _ _ _ hw].
  - by apply: sim_zipc ih => se x y r; exact: (eta1_ctx [se] _ _ r).
Qed.

Lemma red1_sim Γ t u : red1 Σ Γ t u -> simQ (red1 Σ Γ) t u.
Proof.
  move=> r t' h.
  exact: (red1_eq_term_upto_univ_l (Σ := Σ) (Σ' := eta_variance_env Σ0) _ _ Conv 0 Γ t u t'
    _ _ _ _ _ _ _ _ _ h r).
Qed.

Lemma red1xp_sim Γ t u : red1xp Σ Γ t u -> simQ (red1xp Σ Γ) t u.
Proof.
  case/red1x_red1_rew1 => r.
  - by apply: simQ_impl (red1_sim _ _ _ r) => x y; exact: red1x_red1.
  - by apply: simQ_impl (rew1p_sim _ _ _ r) => x y; exact: rew1_red1x.
Qed.

End Steps.

End Sim.

(** ** The simulation *)

Section Main.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma xes_eq_term_proof (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t t' u :
  rew_env Σ -> compare_eta Σ.1 (global_ext_constraints Σ) t t' -> xes Σ Γ t u ->
  ∑ u', xes Σ Γ t' u' × compare_eta Σ.1 (global_ext_constraints Σ) u u'.
Proof.
  move=> hE e h; elim: h t' e => {t u} [x y s|x|x y z _ ih1 _ ih2] t' e.
  - case: x y / s e => [x0 u0 r|x0 u0 r] e.
    + have [u0' [r' e']] := red1xp_sim Σ.1 (global_ext_constraints Σ) HR Σ Γ _ _ r t' e.
      exists (erase_dom u0'); split; first exact: rt_step (xe1_red _ _ _ _ r').
      exact: eq_term_erase_dom_proof.
    + have [u' [r' e']] := eta1_sim Σ.1 (global_ext_constraints Σ) _ _ r t' e.
      by exists u'; split => //; exact: rt_step (xe1_eta _ _ _ _ r').
  - by exists t'; split => //; exact: rt_refl.
  - have [v1 [r1 e1]] := ih1 _ e.
    have [v2 [r2 e2]] := ih2 _ e1.
    by exists v2; split => //; exact: rt_trans r1 r2.
Qed.

End Main.
