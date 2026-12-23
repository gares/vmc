(** * Confluence of the rules alone

    The rule steps alone form an orthogonal system ([rr_head],
    [rr_arity], [rr_det], [rr_prew]): their parallel reduction
    [RewRules.prew] has the diamond property ([prew_diamond], parallel
    moves), and its reflexive transitive closure is [rews] ([rew1_prew],
    [prew_rews], [rews_prews]); hence [rews_confluent]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewPar.
Import ListNotations.

Set Default Goal Selector "!".

Section ParConfl.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** Auxiliary facts *)

Lemma mkApps_tConst_inj kn ui args kn' ui' args' :
  mkApps (tConst kn ui) args = mkApps (tConst kn' ui') args' ->
  [/\ kn = kn', ui = ui' & args = args'].
Proof. by move=> h; have [[-> ->] ->] := mkApps_eq_inj h erefl erefl. Qed.

Lemma All2_snoc_inv_l {A B} (P : A -> B -> Type) l x r :
  All2 P (l ++ [x]) r -> ∑ r' y, [× r = r' ++ [y], All2 P l r' & P x y].
Proof.
  move=> /All2_app_inv_l [r1 [r2 [-> [h1 h2]]]].
  inversion h2 as [|? y ? r3 hxy h3]; subst; inversion h3; subst.
  by exists r1, y.
Qed.

Lemma All2_prew_refl (Σ : global_env) l : All2 (prew Σ) l l.
Proof. by apply: All2_refl => x; exact: prew_refl. Qed.

Lemma prew_mkApps (Σ : global_env) f f' l l' :
  prew Σ f f' -> All2 (prew Σ) l l' -> prew Σ (mkApps f l) (mkApps f' l').
Proof.
  move=> hf hl; elim: hl f f' hf => //= x y l0 l0' hxy _ ih f f' hf.
  by apply: ih; apply: prew_app.
Qed.

(** The left-hand side of a rule, as data. *)
Lemma rew_step_lhs (HR : rew_rules_ok R) (Σ : global_env) t u :
  rew_env Σ -> rew_step Σ t u -> ∑ kn ui args, t = mkApps (tConst kn ui) args.
Proof.
  move=> hΣ hr.
  case E: (decompose_app t) => [hd args].
  have et := decompose_app_inv E.
  have hd_const : exists kn ui, hd = tConst kn ui.
  { case: (rr_head HR Σ t u hΣ hr) => kn [ui [args' [cb [ht _ _]]]].
    move: E; rw ht decompose_app_mkApps // => - [<- _]; by exists kn, ui. }
  destruct hd; try by exfalso; case: hd_const => ? [? ?].
  by do 3 eexists; exact: et.
Qed.

(** ** Parallel moves *)

Definition prew_dia (Σ : global_env) t t1 :=
  forall t2, prew Σ t t2 -> ∑ v, prew Σ t1 v × prew Σ t2 v.

Lemma All2_diamond {A} (Rel : A -> A -> Type) l l1 l2 :
  All2 (fun x x1 => forall x2, Rel x x2 -> ∑ x3, Rel x1 x3 × Rel x2 x3) l l1 ->
  All2 Rel l l2 -> ∑ l3, All2 Rel l1 l3 × All2 Rel l2 l3.
Proof.
  move=> h; elim: h l2 => [|x x1 l0 l1' hx _ ih] l2 h2.
  - by inversion h2; exists []; split; constructor.
  - inversion h2 as [|? x2 ? l2' hx2 hl2]; subst.
    have [x3 [h13 h23]] := hx _ hx2.
    have [l3 [h13' h23']] := ih _ hl2.
    by exists (x3 :: l3); split; constructor.
Qed.

Lemma prew_dia_All2 (Σ : global_env) l l1 l2 :
  All2 (fun x y => prew Σ x y × prew_dia Σ x y) l l1 -> All2 (prew Σ) l l2 ->
  ∑ l3, All2 (prew Σ) l1 l3 × All2 (prew Σ) l2 l3.
Proof. by move=> h; apply: All2_diamond; apply: (All2_impl h) => x y []. Qed.

Lemma prew_dia_brs (Σ : global_env) brs brs1 brs2 :
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) ×
    (prew Σ br.(bbody) br'.(bbody) × prew_dia Σ br.(bbody) br'.(bbody))) brs brs1 ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
    brs brs2 ->
  ∑ brs3,
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
      brs1 brs3 ×
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
      brs2 brs3.
Proof.
  move=> h; apply: All2_diamond; apply: (All2_impl h).
  move=> br br1 [e1 [_ d]] br2 [e2 h2].
  have [v [h1v h2v]] := d _ h2.
  by exists {| bcontext := bcontext br; bbody := v |}.
Qed.

Lemma prew_dia_mfix (Σ : global_env) mfix mfix1 mfix2 :
  All2 (fun d d' => (prew Σ d.(dtype) d'.(dtype) × prew_dia Σ d.(dtype) d'.(dtype)) ×
    (prew Σ d.(dbody) d'.(dbody) × prew_dia Σ d.(dbody) d'.(dbody)) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix1 ->
  All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix2 ->
  ∑ mfix3,
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix1 mfix3 ×
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix2 mfix3.
Proof.
  move=> h; apply: All2_diamond; apply: (All2_impl h).
  move=> d d1 [[_ dt] [[_ db] [en er]]] d2 [ht [hb [en2 er2]]].
  have [t3 [ht1 ht2]] := dt _ ht; have [b3 [hb1 hb2]] := db _ hb.
  exists {| dname := dname d; dtype := t3; dbody := b3; rarg := rarg d |}.
  by rw -en -er -en2 -er2.
Qed.

Lemma prew_dia_prim (Σ : global_env) p p1 p2 :
  onPrims (fun x y => prew Σ x y × prew_dia Σ x y) eq p p1 -> onPrims (prew Σ) eq p p2 ->
  ∑ p3, onPrims (prew Σ) eq p1 p3 × onPrims (prew Σ) eq p2 p3.
Proof.
  case=> [i|f|s|a a1 hu [_ dd] [_ dt] hv] h2; depelim h2.
  - by exists (primInt; primIntModel i); split; constructor.
  - by exists (primFloat; primFloatModel f); split; constructor.
  - by exists (primString; primStringModel s); split; constructor.
  - match goal with
    | hd : prew _ (array_default a) _, ht : prew _ (array_type a) _,
      hv2 : All2 (prew _) (array_value a) _ |- _ =>
      have [d3 [hd1 hd2]] := dd _ hd; have [t3 [ht1 ht2]] := dt _ ht;
      have [v3 [hv1 hv2']] := prew_dia_All2 _ _ _ _ hv hv2
    end.
    exists (primArray; primArrayModel {| array_universe := array_universe a;
      array_type := t3; array_default := d3; array_value := v3 |}).
    by split; constructor.
Qed.

(** A symbol applied to as many arguments as its rules take: its
    parallel reducts are congruences or rule steps. *)
Lemma prew_symb_inv (HR : rew_rules_ok R) (Σ : global_env) kn ui args args1 u1 t :
  rew_step Σ (mkApps (tConst kn ui) args1) u1 -> #|args| = #|args1| ->
  prew Σ (mkApps (tConst kn ui) args) t ->
  ∑ args2, All2 (prew Σ) args args2 ×
    ((t = mkApps (tConst kn ui) args2) + rew_step Σ (mkApps (tConst kn ui) args2) t).
Proof.
  move=> hr; elim/(@rev_case term): args => [|args a] hlen /=.
  - move=> /prew_tConst_inv [->|h].
    + by exists []; split; [exact: All2_nil|left].
    + by exists []; split; [exact: All2_nil|right].
  - rw mkApps_app /= => /prew_tApp_inv
      [[f' [a' [-> hf ha]]]|[kn' [ui' [args' [args2 [e h2 hr2]]]]]].
    + have [|args0' [-> h0]] := prew_mkApps_tConst_inv HR Σ _ _ _ _ _ _ _ hr _ hf.
      { move: hlen; rw length_app /=; lia. }
      exists (args0' ++ [a']); split; first by apply: All2_app => //; constructor.
      by left; rw mkApps_app.
    + have e' : mkApps (tConst kn ui) (args ++ [a]) = mkApps (tConst kn' ui') args'.
      { by rw mkApps_app. }
      have [? ? ?] := mkApps_tConst_inj _ _ _ _ _ _ e'; subst.
      by exists args2; split => //; right.
Qed.

Lemma prew_dia_rule (HR : rew_rules_ok R) (Σ : global_env) kn ui args args1 t1 :
  rew_env Σ ->
  All2 (fun x y => prew Σ x y × prew_dia Σ x y) args args1 ->
  rew_step Σ (mkApps (tConst kn ui) args1) t1 ->
  prew_dia Σ (mkApps (tConst kn ui) args) t1.
Proof.
  move=> hΣ hargs hr t2 h2.
  have hlen := All2_length hargs.
  have [args2 [h12 hor]] := prew_symb_inv HR Σ kn ui args args1 t1 t2 hr hlen h2.
  have [args3 [h13 h23]] := prew_dia_All2 _ _ _ _ hargs h12.
  have [u1 [hr1 hu1]] := rr_prew HR Σ kn ui args1 args3 t1 hΣ hr h13.
  exists u1; split => //.
  case: hor => [->|hr2]; first exact: prew_rule h23 hr1.
  have [u2 [hr2' hu2]] := rr_prew HR Σ kn ui args2 args3 t2 hΣ hr2 h23.
  by rw (rr_det HR _ _ _ _ hr1 hr2').
Qed.

(** Congruence at an application against a rule step at the same
    application. *)
Lemma prew_dia_app_rule (HR : rew_rules_ok R) (Σ : global_env) f f1 a a1 kn ui args
    args2 t2 :
  rew_env Σ ->
  prew Σ f f1 -> prew_dia Σ f f1 -> prew_dia Σ a a1 ->
  tApp f a = mkApps (tConst kn ui) args -> All2 (prew Σ) args args2 ->
  rew_step Σ (mkApps (tConst kn ui) args2) t2 ->
  ∑ v, prew Σ (tApp f1 a1) v × prew Σ t2 v.
Proof.
  move=> hΣ hf1 iF iA + h2 hr2.
  elim/(@rev_case term): args h2 hr2 => [|args0 a0] h2 hr2 e; first by [].
  rw mkApps_app /= in e; case: e => ef ea; subst f a0.
  have [args20 [a2 [e2 h20 ha2]]] := All2_snoc_inv_l _ _ _ _ h2; subst args2.
  have hl20 := All2_length h20.
  have hlt : #|args0| < #|args20 ++ [a2]| by rw length_app /=; lia.
  have [args1 [ef1 h01]] := prew_mkApps_tConst_inv HR Σ _ _ _ _ _ _ _ hr2 hlt hf1.
  subst f1.
  have h0v : prew Σ (mkApps (tConst kn ui) args0) (mkApps (tConst kn ui) args20).
  { by apply: prew_mkApps => //; apply: prew_const. }
  have [v [hv1 hv2]] := iF _ h0v.
  have hlt1 : #|args1| < #|args20 ++ [a2]| by rw -(All2_length h01).
  have [args3 [ev h13]] := prew_mkApps_tConst_inv HR Σ _ _ _ _ _ _ _ hr2 hlt1 hv1.
  subst v.
  have hlt2 : #|args20| < #|args20 ++ [a2]| by rw length_app /=; lia.
  have [args3' [ev h23]] := prew_mkApps_tConst_inv HR Σ _ _ _ _ _ _ _ hr2 hlt2 hv2.
  have [_ _ e3] := mkApps_tConst_inj _ _ _ _ _ _ ev; subst args3'.
  have [a3 [ha13 ha23]] := iA _ ha2.
  have h3 : All2 (prew Σ) (args20 ++ [a2]) (args3 ++ [a3]).
  { by apply: All2_app => //; constructor. }
  have [u [hru hu]] := rr_prew HR Σ kn ui _ _ t2 hΣ hr2 h3.
  exists u; split => //.
  have -> : tApp (mkApps (tConst kn ui) args1) a1 = mkApps (tConst kn ui) (args1 ++ [a1]).
  { by rw mkApps_app. }
  by apply: prew_rule hru; apply: All2_app => //; constructor.
Qed.

(** Parallel moves. *)
Lemma prew_diamond (HR : rew_rules_ok R) (Σ : global_env) t t1 t2 :
  rew_env Σ -> prew Σ t t1 -> prew Σ t t2 -> ∑ v, prew Σ t1 v × prew Σ t2 v.
Proof.
  move=> hΣ h1; move: t t1 h1 t2; apply: (prew_rect_all Σ (prew_dia Σ)).
  - by move=> kn ui args args1 t1 hargs hr; exact: (prew_dia_rule HR Σ _ _ _ _ _ hΣ hargs hr).
  - move=> n t2 h2; rw (prew_atom_inv Σ (tRel n) t2 I h2).
    by exists (tRel n); split; apply: prew_refl.
  - move=> i t2 h2; rw (prew_atom_inv Σ (tVar i) t2 I h2).
    by exists (tVar i); split; apply: prew_refl.
  - move=> ev l t2 h2; rw (prew_atom_inv Σ (tEvar ev l) t2 I h2).
    by exists (tEvar ev l); split; apply: prew_refl.
  - move=> s t2 h2; rw (prew_atom_inv Σ (tSort s) t2 I h2).
    by exists (tSort s); split; apply: prew_refl.
  - move=> na A A' B B' [_ iA] [_ iB] t2 /prew_tProd_inv [A2 [B2 [-> hA hB]]].
    have [A3 [? ?]] := iA _ hA; have [B3 [? ?]] := iB _ hB.
    by exists (tProd na A3 B3); split; apply: prew_prod.
  - move=> na A A' b b' [_ iA] [_ ib] t2 /prew_tLambda_inv [A2 [b2 [-> hA hb]]].
    have [A3 [? ?]] := iA _ hA; have [b3 [? ?]] := ib _ hb.
    by exists (tLambda na A3 b3); split; apply: prew_lambda.
  - move=> na d d' A A' b b' [_ id] [_ iA] [_ ib] t2
      /prew_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
    have [d3 [? ?]] := id _ hd; have [A3 [? ?]] := iA _ hA; have [b3 [? ?]] := ib _ hb.
    by exists (tLetIn na d3 A3 b3); split; apply: prew_letin.
  - move=> f f1 a a1 [hf1 iF] [_ iA] t2 /prew_tApp_inv
      [[f2 [a2 [-> hf2 ha2]]]|[kn [ui [args [args2 [e h2 hr2]]]]]].
    + have [f3 [? ?]] := iF _ hf2; have [a3 [? ?]] := iA _ ha2.
      by exists (tApp f3 a3); split; apply: prew_app.
    + exact: prew_dia_app_rule hΣ hf1 iF iA e h2 hr2.
  - move=> kn ui t2 /prew_tConst_inv [->|hr].
    + by exists (tConst kn ui); split; apply: prew_const.
    + exists t2; split; last exact: prew_refl.
      exact: (prew_rule Σ kn ui [] [] t2 (All2_nil) hr).
  - move=> i ui t2 h2; rw (prew_atom_inv Σ (tInd i ui) t2 I h2).
    by exists (tInd i ui); split; apply: prew_refl.
  - move=> i k ui t2 h2; rw (prew_atom_inv Σ (tConstruct i k ui) t2 I h2).
    by exists (tConstruct i k ui); split; apply: prew_refl.
  - move=> ci p p1 c c1 brs brs1 hpar hu hctx [_ iret] [_ ic] hbrs t2
      /prew_tCase_inv [p2 [c2 [brs2 [-> hpar2 [hu2 hctx2] [hret2 hc2] hbrs2]]]].
    have [pars3 [h13 h23]] := prew_dia_All2 _ _ _ _ hpar hpar2.
    have [ret3 [hr13 hr23]] := iret _ hret2.
    have [c3 [hc13 hc23]] := ic _ hc2.
    have [brs3 [hb13 hb23]] := prew_dia_brs _ _ _ _ hbrs hbrs2.
    exists (tCase ci {| pparams := pars3; puinst := puinst p; pcontext := pcontext p;
      preturn := ret3 |} c3 brs3).
    by split; apply: prew_case.
  - move=> p c c1 [_ ic] t2 /prew_tProj_inv [c2 [-> hc]].
    have [c3 [? ?]] := ic _ hc.
    by exists (tProj p c3); split; apply: prew_proj.
  - move=> mfix mfix1 idx h t2 /prew_tFix_inv [mfix2 [-> h2]].
    have [mfix3 [? ?]] := prew_dia_mfix _ _ _ _ h h2.
    by exists (tFix mfix3 idx); split; apply: prew_fix.
  - move=> mfix mfix1 idx h t2 /prew_tCoFix_inv [mfix2 [-> h2]].
    have [mfix3 [? ?]] := prew_dia_mfix _ _ _ _ h h2.
    by exists (tCoFix mfix3 idx); split; apply: prew_cofix.
  - move=> p p1 h t2 /prew_tPrim_inv [p2 [-> h2]].
    have [p3 [? ?]] := prew_dia_prim _ _ _ _ h h2.
    by exists (tPrim p3); split; apply: prew_prim.
Qed.

(** ** One rule step is a parallel step *)

Lemma All2_brs_refl (Σ : global_env) brs :
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
    brs brs.
Proof. by apply: All2_refl => br; split => //; apply: prew_refl. Qed.

Lemma All2_mfix_refl (Σ : global_env) mfix :
  All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix.
Proof. by apply: All2_refl => d; split; [|split]; try apply: prew_refl. Qed.

Lemma prew_fill_hole (Σ : global_env) e t u :
  prew Σ t u -> prew Σ (fill_hole t e) (fill_hole u e).
Proof.
  move=> h; have hr := prew_refl Σ; have hl := All2_prew_refl Σ.
  have hb := All2_brs_refl Σ; have hm := All2_mfix_refl Σ.
  case: e => /=.
  - by move=> v; apply: prew_app.
  - by move=> v; apply: prew_app.
  - by move=> *; apply: prew_app.
  - move=> [[m1 []] m2] * /=; apply: prew_fix; apply: All2_app => //;
      by constructor => //; split => //; split.
  - by move=> *; apply: prew_app.
  - move=> [[m1 []] m2] * /=; apply: prew_cofix; apply: All2_app => //;
      by constructor => //; split => //; split.
  - move=> ci [] * /=; apply: prew_case => //=.
    by apply: All2_app => //; constructor.
  - move=> ci p brs; apply: (prew_case Σ ci p p t u brs brs) => //.
  - move=> ci p c [[b1 [bctx]] b2] /=; apply: prew_case => //.
    by apply: All2_app => //; constructor.
  - by move=> *; apply: prew_proj.
  - by move=> *; apply: prew_prod.
  - by move=> *; apply: prew_prod.
  - by move=> *; apply: prew_lambda.
  - by move=> *; apply: prew_lambda.
  - by move=> *; apply: prew_letin.
  - by move=> *; apply: prew_letin.
  - by move=> *; apply: prew_letin.
  - by move=> *; apply: prew_prim; constructor.
  - by move=> *; apply: prew_prim; constructor.
  - move=> *; apply: prew_prim; constructor => //=.
    by apply: All2_app => //; constructor.
Qed.

Lemma prew_zipc (Σ : global_env) π t u :
  prew Σ t u -> prew Σ (zipc t π) (zipc u π).
Proof. by elim: π t u => //= e π ih t u h; apply: ih; apply: prew_fill_hole. Qed.

(** One rule step under a context is a parallel step. *)
Lemma rew1_prew (HR : rew_rules_ok R) (Σ : global_env) Γ t u :
  rew_env Σ -> rew1 Σ Γ t u -> prew Σ t u.
Proof.
  move=> hΣ; elim=> {Γ t u} [Γ t u hr|Γ π t u _ ih].
  - have [kn [ui [args e]]] := rew_step_lhs HR Σ t u hΣ hr; subst t.
    exact: prew_rule (All2_prew_refl _ _) hr.
  - exact: prew_zipc.
Qed.

(** ** A parallel step is a sequence of rule steps *)

(** [rew1] does not read its context. *)
Lemma rew1_ctx_irr (Σ : global_env) Γ Γ' t u : rew1 Σ Γ t u -> rew1 Σ Γ' t u.
Proof.
  move=> h; elim: h Γ' => {Γ t u} [Γ t u hr|Γ π t u _ ih] Γ'.
  - exact: rew1_head.
  - exact: rew1_ctx (ih _).
Qed.

Lemma rews_fill (Σ : global_env) Γ e t u :
  rews Σ Γ t u -> rews Σ Γ (fill_hole t e) (fill_hole u e).
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - apply: rt_step; apply: (rew1_ctx _ _ [e]); exact: rew1_ctx_irr h.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma rews_list {A} (Σ : global_env) Γ (C : list A -> term) (Rel : A -> A -> Type) l l' :
  (forall bef aft x y, Rel x y -> rews Σ Γ (C (bef ++ x :: aft)) (C (bef ++ y :: aft))) ->
  All2 Rel l l' -> rews Σ Γ (C l) (C l').
Proof.
  move=> hC h.
  suff: forall bef, @rews R Σ Γ (C (bef ++ l)) (C (bef ++ l')) by move/(_ []).
  elim: h => [|x y l0 l0' hxy _ ih] bef; first exact: rt_refl.
  apply: rt_trans (hC bef l0 x y hxy) _.
  have h := ih (bef ++ [y]); rw -!app_assoc /= in h; exact: h.
Qed.

Lemma rews_mkApps_head (Σ : global_env) Γ f f' l :
  rews Σ Γ f f' -> rews Σ Γ (mkApps f l) (mkApps f' l).
Proof.
  elim: l f f' => //= a l ih f f' h; apply: ih.
  exact: (rews_fill _ _ (App_l a) _ _ h).
Qed.

Lemma rews_mkApps_args (Σ : global_env) Γ f l l' :
  All2 (rews Σ Γ) l l' -> rews Σ Γ (mkApps f l) (mkApps f l').
Proof.
  apply: (rews_list _ _ (mkApps f)) => bef aft x y h.
  rw !mkApps_app /=; apply: rews_mkApps_head.
  exact: (rews_fill _ _ (App_r (mkApps f bef)) _ _ h).
Qed.

Lemma prew_rews_case (Σ : global_env) Γ ci p p' c c' brs brs' :
  All2 (rews Σ Γ) p.(pparams) p'.(pparams) ->
  p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
  rews Σ Γ p.(preturn) p'.(preturn) -> rews Σ Γ c c' ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × rews Σ Γ br.(bbody) br'.(bbody))
    brs brs' ->
  rews Σ Γ (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  case: p => pars ui ctx ret; case: p' => pars' ui' ctx' ret' /= hpar <- <- hret hc hbrs.
  apply: rt_trans.
  { apply: (rews_list _ _ (fun l => tCase ci {| pparams := l; puinst := ui;
      pcontext := ctx; preturn := ret |} c brs)) hpar => bef aft x y h.
    exact: (rews_fill _ _ (Case_pred ci (pred_hole_params bef aft ui ctx ret) c brs) _ _ h). }
  apply: rt_trans.
  { exact: (rews_fill _ _ (Case_pred ci (pred_hole_return pars' ui ctx) c brs) _ _ hret). }
  apply: rt_trans.
  { exact: (rews_fill _ _ (Case_discr ci {| pparams := pars'; puinst := ui;
      pcontext := ctx; preturn := ret' |} brs) _ _ hc). }
  apply: (rews_list _ _ (fun l => tCase ci {| pparams := pars'; puinst := ui;
    pcontext := ctx; preturn := ret' |} c' l)) hbrs => bef aft [bctx b] [bctx' b'] /= [<- h].
  exact: (rews_fill _ _ (Case_branch ci _ c' (bef, branch_hole_body bctx, aft)) _ _ h).
Qed.

Lemma prew_rews_mfix (Σ : global_env) Γ (F : mfixpoint term -> term)
    (E : mfix_hole -> stack_entry) mfix mfix' :
  (forall m t, fill_hole t (E m) = F (fill_mfix_hole m t)) ->
  All2 (fun d d' => rews Σ Γ d.(dtype) d'.(dtype) × rews Σ Γ d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  rews Σ Γ (F mfix) (F mfix').
Proof.
  move=> hE; apply: rews_list => bef aft [na ty bo ra] [na' ty' bo' ra'] /=.
  move=> [hty [hbo [<- <-]]].
  have h1 := rews_fill _ _ (E (bef, def_hole_type na bo ra, aft)) _ _ hty.
  have h2 := rews_fill _ _ (E (bef, def_hole_body na ty' ra, aft)) _ _ hbo.
  rw !hE /= in h1 h2; exact: rt_trans h1 h2.
Qed.

(** A parallel step is a sequence of rule steps under contexts. *)
Lemma prew_rews (Σ : global_env) Γ t u : prew Σ t u -> rews Σ Γ t u.
Proof.
  have snd2 (P Q : term -> term -> Type) l l' :
    All2 (fun x y => (P x y × Q x y)%type) l l' -> All2 Q l l'.
  { by move=> h; apply: (All2_impl h) => x y []. }
  move: t u; apply: (prew_rect_all Σ (rews Σ Γ)); try by move=> *; apply: rt_refl.
  - move=> kn ui args args' u hargs hr.
    apply: rt_trans (rews_mkApps_args _ _ _ _ _ (snd2 _ _ _ _ hargs)) _.
    by apply: rt_step; apply: rew1_head.
  - move=> na A A' B B' [_ hA] [_ hB].
    apply: rt_trans (rews_fill _ _ (Prod_l na B) _ _ hA) _.
    exact: (rews_fill _ _ (Prod_r na A') _ _ hB).
  - move=> na A A' b b' [_ hA] [_ hb].
    apply: rt_trans (rews_fill _ _ (Lambda_ty na b) _ _ hA) _.
    exact: (rews_fill _ _ (Lambda_bd na A') _ _ hb).
  - move=> na d d' A A' b b' [_ hd] [_ hA] [_ hb].
    apply: rt_trans (rews_fill _ _ (LetIn_bd na A b) _ _ hd) _.
    apply: rt_trans (rews_fill _ _ (LetIn_ty na d' b) _ _ hA) _.
    exact: (rews_fill _ _ (LetIn_in na d' A') _ _ hb).
  - move=> f f' a a' [_ hf] [_ ha].
    apply: rt_trans (rews_fill _ _ (App_l a) _ _ hf) _.
    exact: (rews_fill _ _ (App_r f') _ _ ha).
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ hret] [_ hc] hbrs.
    apply: prew_rews_case => //; first exact: snd2 hpar.
    by apply: (All2_impl hbrs) => br br' [e [_ h]].
  - by move=> p c c' [_ hc]; exact: (rews_fill _ _ (Proj p) _ _ hc).
  - move=> mfix mfix' idx h.
    apply: (prew_rews_mfix _ _ (fun m => tFix m idx) (fun m => Fix m idx)) => //.
    by apply: (All2_impl h) => d d' [[_ ?] [[_ ?] ?]].
  - move=> mfix mfix' idx h.
    apply: (prew_rews_mfix _ _ (fun m => tCoFix m idx) (fun m => CoFix m idx)) => //.
    by apply: (All2_impl h) => d d' [[_ ?] [[_ ?] ?]].
  - move=> p p' []; try by move=> *; apply: rt_refl.
    move=> [u ty d v] [u' ty' d' v'] /= <- [_ hd] [_ hty] hv.
    apply: rt_trans.
    { exact: (rews_fill _ _ (PrimArray_def u v ty) _ _ hd). }
    apply: rt_trans.
    { exact: (rews_fill _ _ (PrimArray_ty u v d') _ _ hty). }
    apply: (rews_list _ _ (fun l => tPrim (primArray; primArrayModel
      {| array_universe := u; array_type := ty'; array_default := d'; array_value := l |})))
      (snd2 _ _ _ _ hv) => bef aft x y h.
    exact: (rews_fill _ _ (PrimArray_val u bef aft d' ty') _ _ h).
Qed.

Lemma rews_prews (HR : rew_rules_ok R) (Σ : global_env) Γ t u :
  rew_env Σ -> rews Σ Γ t u -> clos_refl_trans (prew Σ) t u.
Proof.
  move=> hΣ; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: rew1_prew h.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma prews_rews (Σ : global_env) Γ t u :
  clos_refl_trans (prew Σ) t u -> rews Σ Γ t u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - exact: prew_rews.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

(** ** Confluence *)

Section Diamond.
Context {A : Type} (Rel : A -> A -> Type).
Hypothesis dia : forall t t1 t2, Rel t t1 -> Rel t t2 -> ∑ v, Rel t1 v × Rel t2 v.

Lemma diamond_strip t t1 t2 :
  Rel t t1 -> clos_refl_trans Rel t t2 -> ∑ v, clos_refl_trans Rel t1 v × Rel t2 v.
Proof.
  move=> h1 h2; elim: h2 t1 h1 => [x y h|x|x y z _ ih1 _ ih2] t1 h1.
  - have [v [? ?]] := dia _ _ _ h1 h; by exists v; split => //; apply: rt_step.
  - by exists t1; split => //; apply: rt_refl.
  - have [v1 [h1v1 hyv1]] := ih1 _ h1.
    have [v2 [hv1v2 hzv2]] := ih2 _ hyv1.
    by exists v2; split => //; apply: rt_trans h1v1 hv1v2.
Qed.

Lemma diamond_confl t u v :
  clos_refl_trans Rel t u -> clos_refl_trans Rel t v ->
  ∑ w, clos_refl_trans Rel u w × clos_refl_trans Rel v w.
Proof.
  move=> h; elim: h v => [x y h|x|x y z _ ih1 _ ih2] v hv.
  - have [w [? ?]] := diamond_strip _ _ _ h hv; by exists w; split => //; apply: rt_step.
  - by exists v; split => //; apply: rt_refl.
  - have [w1 [hyw1 hvw1]] := ih1 _ hv.
    have [w2 [hzw2 hw1w2]] := ih2 _ hyw1.
    by exists w2; split => //; apply: rt_trans hvw1 hw1w2.
Qed.
End Diamond.

(** The rules alone are confluent. *)
Lemma rews_confluent (HR : rew_rules_ok R) (Σ : global_env) Γ t u v :
  rew_env Σ -> rews Σ Γ t u -> rews Σ Γ t v -> ∑ w, rews Σ Γ u w × rews Σ Γ v w.
Proof.
  move=> hΣ /(rews_prews HR _ _ _ _ hΣ) hu /(rews_prews HR _ _ _ _ hΣ) hv.
  have [w [huw hvw]] := diamond_confl _ (fun t t1 t2 => prew_diamond HR Σ t t1 t2 hΣ) _ _ _
    hu hv.
  by exists w; split; apply: prews_rews.
Qed.

End ParConfl.
