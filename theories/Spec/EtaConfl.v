(** * Eta: parallel eta and the confluence of eta

    Parallel eta [EtaDefs.peta] has the diamond property
    ([peta_diamond_proof], Takahashi style), and its reflexive transitive
    closure is [etas] ([eta1_peta_proof], [peta_etas_proof]); hence eta is
    confluent ([etas_confluent_proof]). The critical pair is a congruence
    step inside an eta-redex [λx:A. (lift0 1 t) x] against the eta step:
    the parallel reducts of a renamed term are renamed terms
    ([peta_rename_img], [peta_lift_inv]), so the congruence step leaves an
    eta-redex. Also: [peta] is stable under renaming, lifting and
    substitution, and keeps scoping and the absence of existential
    variables. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInduction PCUICOnFreeVarsConv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewEvar RewParConfl EtaDefs EtaBasic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Induction with hypotheses on the nested lists *)

Section Ind.
Context (P : term -> term -> Type).
Let P' t u := (peta t u × P t u)%type.
Hypothesis Heta : forall na A t t', P' t t' ->
  P (tLambda na A (tApp (lift0 1 t) (tRel 0))) t'.
Hypothesis Hrel : forall n, P (tRel n) (tRel n).
Hypothesis Hvar : forall i, P (tVar i) (tVar i).
Hypothesis Hevar : forall ev l, P (tEvar ev l) (tEvar ev l).
Hypothesis Hsort : forall s, P (tSort s) (tSort s).
Hypothesis Hprod : forall na A A' B B',
  P' A A' -> P' B B' -> P (tProd na A B) (tProd na A' B').
Hypothesis Hlambda : forall na A A' b b',
  P' A A' -> P' b b' -> P (tLambda na A b) (tLambda na A' b').
Hypothesis Hletin : forall na d d' A A' b b',
  P' d d' -> P' A A' -> P' b b' -> P (tLetIn na d A b) (tLetIn na d' A' b').
Hypothesis Happ : forall f f' a a', P' f f' -> P' a a' -> P (tApp f a) (tApp f' a').
Hypothesis Hconst : forall kn ui, P (tConst kn ui) (tConst kn ui).
Hypothesis Hind : forall i ui, P (tInd i ui) (tInd i ui).
Hypothesis Hconstruct : forall i k ui, P (tConstruct i k ui) (tConstruct i k ui).
Hypothesis Hcase : forall ci p p' c c' brs brs',
  All2 P' p.(pparams) p'.(pparams) ->
  p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
  P' p.(preturn) p'.(preturn) -> P' c c' ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × P' br.(bbody) br'.(bbody)) brs brs' ->
  P (tCase ci p c brs) (tCase ci p' c' brs').
Hypothesis Hproj : forall p c c', P' c c' -> P (tProj p c) (tProj p c').
Hypothesis Hfix : forall mfix mfix' idx,
  All2 (fun d d' => P' d.(dtype) d'.(dtype) × P' d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  P (tFix mfix idx) (tFix mfix' idx).
Hypothesis Hcofix : forall mfix mfix' idx,
  All2 (fun d d' => P' d.(dtype) d'.(dtype) × P' d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  P (tCoFix mfix idx) (tCoFix mfix' idx).
Hypothesis Hprim : forall p p', onPrims P' eq p p' -> P (tPrim p) (tPrim p').

Lemma peta_rect_all t u : peta t u -> P t u.
Proof.
  move: t u; fix aux 3 => t u [].
  - by move=> na A t0 t' h; apply: Heta; split => //; exact: aux.
  - exact: Hrel.
  - exact: Hvar.
  - exact: Hevar.
  - exact: Hsort.
  - by move=> na A A' B B' h1 h2; apply: Hprod; split => //; exact: aux.
  - by move=> na A A' b b' h1 h2; apply: Hlambda; split => //; exact: aux.
  - by move=> na d d' A A' b b' h1 h2 h3; apply: Hletin; split => //; exact: aux.
  - by move=> f f' a a' h1 h2; apply: Happ; split => //; exact: aux.
  - exact: Hconst.
  - exact: Hind.
  - exact: Hconstruct.
  - move=> ci p p' c c' brs brs' hpar hu hctx hret hc hbrs.
    apply: Hcase => //; try (split => //; exact: aux).
    + elim: hpar => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
    + elim: hbrs => [|x y l l' [e r] rs ih]; constructor => //.
      by split => //; split => //; exact: aux.
  - by move=> p c c' h; apply: Hproj; split => //; exact: aux.
  - move=> mfix mfix' idx a; apply: Hfix.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> mfix mfix' idx a; apply: Hcofix.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> p p' h; apply: Hprim.
    case: h => [i|f|s|a a' hu hd ht hv]; constructor => //; try (split => //; exact: aux).
    elim: hv => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
Qed.

End Ind.

(** ** Renaming and lifting *)

Lemma All2_map_peta {A B C D : Type} (P : A -> B -> Type) (Q : C -> D -> Type)
  (g : A -> C) (h : B -> D) l l' :
  All2 P l l' -> (forall x y, P x y -> Q (g x) (h y)) -> All2 Q (map g l) (map h l').
Proof. by move=> a hgh; elim: a => [|x y l0 l0' r _ ih] /=; constructor => //; exact: hgh. Qed.

Lemma onPrims_map_peta (P : term -> term -> Type) g h p p' :
  onPrims P eq p p' -> (forall x y, P x y -> peta (g x) (h y)) ->
  onPrims peta eq (map_prim g p) (map_prim h p').
Proof.
  case=> [i|f|s|a a' hu hd ht hv] hgh /=; constructor => //=; try exact: hgh.
  all: try by rw hu.
  all: exact: All2_map_peta hv hgh.
Qed.

Lemma peta_rename f t u : peta t u -> peta (rename f t) (rename f u).
Proof.
  move=> h; move: f; apply: (peta_rect_all (fun t u => forall f,
    peta (rename f t) (rename f u))) h => /=; try by move=> *; constructor.
  - move=> na A t0 t' [_ ih] f; rw rename_shiftn; constructor; exact: ih.
  - by move=> na A A' B B' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na A A' b b' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] f; constructor;
      [exact: ih1|exact: ih2|exact: ih3].
  - by move=> f f' a a' [_ ih1] [_ ih2] g; constructor; [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs f.
    apply: peta_case => /=.
    + by apply: All2_map_peta hpar _ => x y [_ ih]; exact: ih.
    + by rw hu.
    + by [].
    + by rw hctx; exact: ihr.
    + exact: ihc.
    + apply: All2_map_peta hbrs _ => x y [e [_ ih]] /=; rw e.
      by split; [|exact: ih].
  - by move=> p c c' [_ ih] f; constructor; exact: ih.
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_peta a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_peta a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> p p' hp f; constructor.
    by apply: onPrims_map_peta hp _ => x y [_ ih]; exact: ih.
Qed.

Lemma peta_lift_proof n k t u : peta t u -> peta (lift n k t) (lift n k u).
Proof. by move=> h; rw !lift_rename; exact: peta_rename. Qed.


(** ** The parallel reducts of a renamed term are renamed terms *)

Lemma ren_comp f g t : rename f (rename g t) = rename (f ∘ g) t.
Proof. exact: rename_compose. Qed.

Lemma rename_cancel f g t : (forall i, g (f i) = i) -> rename g (rename f t) = t.
Proof.
  move=> h; rw ren_comp (rename_ext (g ∘ f) ren_id) //; exact: rename_ren_id.
Qed.

Lemma rename_img f g t : (forall i, g (f i) = i) ->
  rename (f ∘ g) (rename f t) = rename f t.
Proof. by move=> h; rw ren_comp; apply: rename_ext => i /=; rw h. Qed.

Lemma shiftn_cancel k f g : (forall i, g (f i) = i) -> forall i, shiftn k g (shiftn k f i) = i.
Proof.
  move=> h i; have := shiftn_compose k g f i; rw /= => ->.
  rw (shiftn_ext k (g ∘ f) id) //; exact: shiftn_id.
Qed.

Lemma rename_shiftn_comp k f g u :
  rename (shiftn k f ∘ shiftn k g) u = rename (shiftn k (f ∘ g)) u.
Proof. exact: rename_ext (shiftn_compose k f g) u. Qed.

Lemma lift0_inj x y : lift0 1 x = lift0 1 y -> x = y.
Proof.
  move=> e; rw -(rename_cancel (lift_renaming 1 0) Nat.pred x) //.
  rw -(rename_cancel (lift_renaming 1 0) Nat.pred y) //.
  by rw -!lift_rename e.
Qed.

Lemma All2_img {A B C : Type} (P : B -> C -> Type) (F : A -> B) (G : C -> C) l l' :
  All2 P (map F l) l' -> (forall a b, P (F a) b -> b = G b) -> l' = map G l'.
Proof.
  move=> h hG; elim: l l' h => [|a l ih] l' h /=; inversion h; subst => //=.
  by rw -(hG _ _ X) -ih.
Qed.

Definition ren_img (x u : term) : Type :=
  forall f g t, (forall i, g (f i) = i) -> x = rename f t -> u = rename (f ∘ g) u.

Lemma peta_rename_img x u : peta x u -> ren_img x u.
Proof.
  apply: (peta_rect_all ren_img).
  - move=> na A s s' [_ ih] f g [] //= na0 A0 [] //= c0 r0 hfg [ena eA ec er].
    apply: (ih f g (rename g s) hfg); apply: lift0_inj.
    rw -(rename_shiftn f 1 (rename g s)) -(rename_shiftn g 1 s) ec.
    rw (rename_cancel (shiftn 1 f) (shiftn 1 g) c0) //; exact: shiftn_cancel.
  - by move=> n f g t hfg ->; rw rename_img.
  - by move=> n f g t hfg ->; rw rename_img.
  - by move=> n l f g t hfg ->; rw rename_img.
  - by move=> n f g t hfg ->; rw rename_img.
  - move=> na A A' B B' [_ ih1] [_ ih2] f g [] //= na0 A0 B0 hfg [-> eA eB].
    rw -(ih1 _ _ _ hfg eA) -rename_shiftn_comp -(ih2 _ _ _ (shiftn_cancel 1 f g hfg) eB) //.
  - move=> na A A' B B' [_ ih1] [_ ih2] f g [] //= na0 A0 B0 hfg [-> eA eB].
    rw -(ih1 _ _ _ hfg eA) -rename_shiftn_comp -(ih2 _ _ _ (shiftn_cancel 1 f g hfg) eB) //.
  - move=> na d d' A A' B B' [_ ih0] [_ ih1] [_ ih2] f g [] //= na0 d0 A0 B0 hfg [-> ed eA eB].
    rw -(ih0 _ _ _ hfg ed) -(ih1 _ _ _ hfg eA) -rename_shiftn_comp.
    by rw -(ih2 _ _ _ (shiftn_cancel 1 f g hfg) eB).
  - move=> f0 f' a a' [_ ih1] [_ ih2] f g [] //= f1 a1 hfg [ef ea].
    by rw -(ih1 _ _ _ hfg ef) -(ih2 _ _ _ hfg ea).
  - by move=> n ui f g t hfg ->; rw rename_img.
  - by move=> n ui f g t hfg ->; rw rename_img.
  - by move=> n k ui f g t hfg ->; rw rename_img.
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs f g [] //= ci0 p0 c0 brs0
      hfg [eci ep ec ebrs].
    subst p brs; rw -(ihc _ _ _ hfg ec); congr tCase.
    + case: p' hu hctx ihr hpar => pars' ui' ctx' ret' /= hu hctx ihr hpar.
      rw /map_predicate_shift /=; f_equal.
      * apply: (All2_img _ _ _ _ _ hpar) => a b [_ ih]; exact: ih _ _ _ hfg erefl.
      * rw -rename_shiftn_comp -hctx; apply: ihr; [exact: shiftn_cancel|by []].
    + apply: (All2_img _ _ _ _ _ hbrs) => -[bctx0 bb0] [bctx bb] /= [<- [_ ih]].
      rw /map_branch_shift /= -rename_shiftn_comp -(ih _ (shiftn #|bctx0| g) bb0) //.
      exact: shiftn_cancel.
  - move=> p c c' [_ ih] f g [] //= p0 c0 hfg [-> ec].
    by rw -(ih _ _ _ hfg ec).
  - move=> mfix mfix' idx a f g [] //= mfix0 idx0 hfg [em ei].
    subst mfix; have hl := All2_length a; rw length_map in hl; rw -hl; congr tFix.
    apply: (All2_img _ _ _ _ _ a) => -[na0 ty0 bo0 ra0] [na ty bo ra] /=
      [[_ ih1] [[_ ih2] [e1 e2]]].
    rw /map_def /= -rename_shiftn_comp -(ih1 _ _ ty0 hfg) //.
    rw -(ih2 _ (shiftn #|mfix0| g) bo0) //; exact: shiftn_cancel.
  - move=> mfix mfix' idx a f g [] //= mfix0 idx0 hfg [em ei].
    subst mfix; have hl := All2_length a; rw length_map in hl; rw -hl; congr tCoFix.
    apply: (All2_img _ _ _ _ _ a) => -[na0 ty0 bo0 ra0] [na ty bo ra] /=
      [[_ ih1] [[_ ih2] [e1 e2]]].
    rw /map_def /= -rename_shiftn_comp -(ih1 _ _ ty0 hfg) //.
    rw -(ih2 _ (shiftn #|mfix0| g) bo0) //; exact: shiftn_cancel.
  - move=> p p' hp f g [] //= p0 hfg [ep]; subst p.
    move: hp; move E: (map_prim (rename f) p0) => q hp; case: hp E => //.
    move=> a a' hu [_ ihd] [_ iht] hv; case: p0 => [? []] //= a0 E.
    depelim E; simpl; case: a' hu ihd iht hv => u' ty' d' v' /= hu ihd iht hv.
    rw /map_array_model /= -(ihd _ _ _ hfg erefl) -(iht _ _ _ hfg erefl).
    rw -(All2_img _ _ _ _ _ hv) // => a b [_ ih]; exact: ih _ _ _ hfg erefl.
Qed.

(** Strengthening: a parallel reduct of a renamed term is the renaming of
    a parallel reduct. *)
Lemma peta_rename_inv f g t u : (forall i, g (f i) = i) -> peta (rename f t) u ->
  (u = rename f (rename g u)) × peta t (rename g u).
Proof.
  move=> hfg h; split.
  - by rw ren_comp; exact: peta_rename_img h f g t hfg erefl.
  - by have := peta_rename g _ _ h; rw rename_cancel.
Qed.

Definition unlift (n k i : nat) : nat := if i <? k then i else i - n.

Lemma unlift_cancel n k i : unlift n k (lift_renaming n k i) = i.
Proof.
  rw /unlift /lift_renaming; case: (Nat.leb_spec k i) => h.
  - case: (Nat.ltb_spec (n + i) k) => h'; lia.
  - case: (Nat.ltb_spec i k) => h'; lia.
Qed.

Lemma peta_lift_inv n k t u : peta (lift n k t) u ->
  ∑ u', (u = lift n k u') × peta t u'.
Proof.
  rw lift_rename => h; have [e h'] := peta_rename_inv _ _ _ _ (unlift_cancel n k) h.
  by exists (rename (unlift n k) u); rw lift_rename.
Qed.

Lemma lift_inj n k x y : lift n k x = lift n k y -> x = y.
Proof.
  rw !lift_rename => e.
  rw -(rename_cancel _ _ x (unlift_cancel n k)) -(rename_cancel _ _ y (unlift_cancel n k)).
  by rw e.
Qed.

(** ** Inversion *)

Definition peta_atom (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tEvar _ _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ => true
  | _ => false
  end.

Lemma peta_atom_inv t u : peta t u -> peta_atom t -> u = t.
Proof. by case. Qed.

Lemma peta_tLambda_inv na A b u : peta (tLambda na A b) u ->
  (∑ A' b', [× u = tLambda na A' b', peta A A' & peta b b']) +
  (∑ s, (b = tApp (lift0 1 s) (tRel 0)) × peta s u).
Proof.
  move E: (tLambda na A b) => x h; case: h E => //.
  - by move=> na0 A0 s s' h [_ _ e]; right; exists s.
  - by move=> na0 A0 A' b0 b' h1 h2 [-> -> ->]; left; exists A', b'.
Qed.

Lemma peta_tProd_inv na A B u : peta (tProd na A B) u ->
  ∑ A' B', [× u = tProd na A' B', peta A A' & peta B B'].
Proof.
  move E: (tProd na A B) => x h; case: h E => //.
  by move=> na0 A0 A' B0 B' h1 h2 [-> -> ->]; exists A', B'.
Qed.

Lemma peta_tLetIn_inv na d A b u : peta (tLetIn na d A b) u ->
  ∑ d' A' b', [× u = tLetIn na d' A' b', peta d d', peta A A' & peta b b'].
Proof.
  move E: (tLetIn na d A b) => x h; case: h E => //.
  by move=> na0 d0 d' A0 A' b0 b' h1 h2 h3 [-> -> -> ->]; exists d', A', b'.
Qed.

Lemma peta_tApp_inv f a u : peta (tApp f a) u ->
  ∑ f' a', [× u = tApp f' a', peta f f' & peta a a'].
Proof.
  move E: (tApp f a) => x h; case: h E => //.
  by move=> f0 f' a0 a' h1 h2 [-> ->]; exists f', a'.
Qed.

Lemma peta_tCase_inv ci p c brs u : peta (tCase ci p c brs) u ->
  ∑ p' c' brs', [× u = tCase ci p' c' brs',
    All2 peta p.(pparams) p'.(pparams),
    (p.(puinst) = p'.(puinst)) × (p.(pcontext) = p'.(pcontext)),
    peta p.(preturn) p'.(preturn) × peta c c' &
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody))
      brs brs'].
Proof.
  move E: (tCase ci p c brs) => x h; case: h E => //.
  move=> ci0 p0 p' c0 c' brs0 brs' h1 h2 h3 h4 h5 h6 [-> -> -> ->].
  by exists p', c', brs'.
Qed.

Lemma peta_tProj_inv pr c u : peta (tProj pr c) u -> ∑ c', (u = tProj pr c') × peta c c'.
Proof.
  move E: (tProj pr c) => x h; case: h E => //.
  by move=> p0 c0 c' h [-> ->]; exists c'.
Qed.

Lemma peta_tFix_inv mfix idx u : peta (tFix mfix idx) u ->
  ∑ mfix', (u = tFix mfix' idx) ×
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix'.
Proof.
  move E: (tFix mfix idx) => x h; case: h E => //.
  by move=> m m' i h [-> ->]; exists m'.
Qed.

Lemma peta_tCoFix_inv mfix idx u : peta (tCoFix mfix idx) u ->
  ∑ mfix', (u = tCoFix mfix' idx) ×
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix'.
Proof.
  move E: (tCoFix mfix idx) => x h; case: h E => //.
  by move=> m m' i h [-> ->]; exists m'.
Qed.

Lemma peta_tPrim_inv p u : peta (tPrim p) u -> ∑ p', (u = tPrim p') × onPrims peta eq p p'.
Proof.
  move E: (tPrim p) => x h; case: h E => //.
  by move=> p0 p' h [->]; exists p'.
Qed.

(** ** Parallel moves *)

Definition peta_dia t t1 := forall t2, peta t t2 -> ∑ v, peta t1 v × peta t2 v.

Lemma peta_dia_All2 l l1 l2 :
  All2 (fun x y => peta x y × peta_dia x y) l l1 -> All2 peta l l2 ->
  ∑ l3, All2 peta l1 l3 × All2 peta l2 l3.
Proof. by move=> h; apply: All2_diamond; apply: (All2_impl h) => x y []. Qed.

Lemma peta_dia_brs brs brs1 brs2 :
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) ×
    (peta br.(bbody) br'.(bbody) × peta_dia br.(bbody) br'.(bbody))) brs brs1 ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody))
    brs brs2 ->
  ∑ brs3,
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody))
      brs1 brs3 ×
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody))
      brs2 brs3.
Proof.
  move=> h; apply: All2_diamond; apply: (All2_impl h).
  move=> br br1 [e1 [_ d]] br2 [e2 h2].
  have [v [h1v h2v]] := d _ h2.
  by exists {| bcontext := bcontext br; bbody := v |}.
Qed.

Lemma peta_dia_mfix mfix mfix1 mfix2 :
  All2 (fun d d' => (peta d.(dtype) d'.(dtype) × peta_dia d.(dtype) d'.(dtype)) ×
    (peta d.(dbody) d'.(dbody) × peta_dia d.(dbody) d'.(dbody)) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix1 ->
  All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix2 ->
  ∑ mfix3,
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix1 mfix3 ×
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix2 mfix3.
Proof.
  move=> h; apply: All2_diamond; apply: (All2_impl h).
  move=> d d1 [[_ dt] [[_ db] [en er]]] d2 [ht [hb [en2 er2]]].
  have [t3 [ht1 ht2]] := dt _ ht; have [b3 [hb1 hb2]] := db _ hb.
  exists {| dname := dname d; dtype := t3; dbody := b3; rarg := rarg d |}.
  by rw -en -er -en2 -er2.
Qed.

Lemma peta_dia_prim p p1 p2 :
  onPrims (fun x y => peta x y × peta_dia x y) eq p p1 -> onPrims peta eq p p2 ->
  ∑ p3, onPrims peta eq p1 p3 × onPrims peta eq p2 p3.
Proof.
  case=> [i|f|s|a a1 hu [_ dd] [_ dt] hv] h2; depelim h2.
  - by exists (primInt; primIntModel i); split; constructor.
  - by exists (primFloat; primFloatModel f); split; constructor.
  - by exists (primString; primStringModel s); split; constructor.
  - match goal with
    | hd : peta (array_default a) _, ht : peta (array_type a) _,
      hv2 : All2 peta (array_value a) _ |- _ =>
      have [d3 [hd1 hd2]] := dd _ hd; have [t3 [ht1 ht2]] := dt _ ht;
      have [v3 [hv1 hv2']] := peta_dia_All2 _ _ _ hv hv2
    end.
    exists (primArray; primArrayModel {| array_universe := array_universe a;
      array_type := t3; array_default := d3; array_value := v3 |}).
    by split; constructor.
Qed.

(** The congruence reducts of an eta-redex are eta-redexes. *)
Lemma peta_redex_inv s b : peta (tApp (lift0 1 s) (tRel 0)) b ->
  ∑ s', (b = tApp (lift0 1 s') (tRel 0)) × peta s s'.
Proof.
  move=> /peta_tApp_inv [f' [a' [-> hf ha]]].
  rw (peta_atom_inv _ _ ha isT).
  have [s' [-> hs]] := peta_lift_inv _ _ _ _ hf.
  by exists s'.
Qed.

Lemma peta_diamond_proof t u v : peta t u -> peta t v -> ∑ w, peta u w × peta v w.
Proof.
  move=> h1; move: t u h1 v; apply: (peta_rect_all peta_dia).
  - move=> na A s s1 [hs1 ih] t2 /peta_tLambda_inv [[A2 [b2 [-> hA hb]]]|[s' [e hs2]]].
    + have [s2 [-> hs2]] := peta_redex_inv _ _ hb.
      have [v [h1 h2]] := ih _ hs2.
      by exists v; split => //; apply: peta_eta.
    + case: e => /lift_inj e; subst s'; exact: ih.
  - move=> n t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tRel n); split; apply: peta_refl.
  - move=> i t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tVar i); split; apply: peta_refl.
  - move=> ev l t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tEvar ev l); split; apply: peta_refl.
  - move=> s t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tSort s); split; apply: peta_refl.
  - move=> na A A' B B' [_ iA] [_ iB] t2 /peta_tProd_inv [A2 [B2 [-> hA hB]]].
    have [A3 [? ?]] := iA _ hA; have [B3 [? ?]] := iB _ hB.
    by exists (tProd na A3 B3); split; apply: peta_prod.
  - move=> na A A1 b b1 [_ iA] [hb1 ib] t2
      /peta_tLambda_inv [[A2 [b2 [-> hA hb]]]|[s [e hs2]]].
    + have [A3 [? ?]] := iA _ hA; have [b3 [? ?]] := ib _ hb.
      by exists (tLambda na A3 b3); split; apply: peta_lambda.
    + subst b; have [s1 [e1 hs1]] := peta_redex_inv _ _ hb1; subst b1.
      have hb2 : peta (tApp (lift0 1 s) (tRel 0)) (tApp (lift0 1 t2) (tRel 0)).
      { by apply: peta_app; [exact: peta_lift_proof|exact: peta_refl]. }
      have [w [hw1 hw2]] := ib _ hb2.
      have [w' [ew hw']] := peta_redex_inv _ _ hw2; subst w.
      have [w'' [ew' hw'']] := peta_redex_inv _ _ hw1.
      case: ew' => /lift_inj ew'; subst w''.
      by exists w'; split => //; apply: peta_eta.
  - move=> na d d' A A' b b' [_ id] [_ iA] [_ ib] t2
      /peta_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
    have [d3 [? ?]] := id _ hd; have [A3 [? ?]] := iA _ hA; have [b3 [? ?]] := ib _ hb.
    by exists (tLetIn na d3 A3 b3); split; apply: peta_letin.
  - move=> f f1 a a1 [_ iF] [_ iA] t2 /peta_tApp_inv [f2 [a2 [-> hf2 ha2]]].
    have [f3 [? ?]] := iF _ hf2; have [a3 [? ?]] := iA _ ha2.
    by exists (tApp f3 a3); split; apply: peta_app.
  - move=> kn ui t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tConst kn ui); split; apply: peta_refl.
  - move=> i ui t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tInd i ui); split; apply: peta_refl.
  - move=> i k ui t2 h2; rw (peta_atom_inv _ _ h2 isT).
    by exists (tConstruct i k ui); split; apply: peta_refl.
  - move=> ci p p1 c c1 brs brs1 hpar hu hctx [_ iret] [_ ic] hbrs t2
      /peta_tCase_inv [p2 [c2 [brs2 [-> hpar2 [hu2 hctx2] [hret2 hc2] hbrs2]]]].
    have [pars3 [h13 h23]] := peta_dia_All2 _ _ _ hpar hpar2.
    have [ret3 [hr13 hr23]] := iret _ hret2.
    have [c3 [hc13 hc23]] := ic _ hc2.
    have [brs3 [hb13 hb23]] := peta_dia_brs _ _ _ hbrs hbrs2.
    exists (tCase ci {| pparams := pars3; puinst := puinst p; pcontext := pcontext p;
      preturn := ret3 |} c3 brs3).
    by split; apply: peta_case.
  - move=> p c c1 [_ ic] t2 /peta_tProj_inv [c2 [-> hc]].
    have [c3 [? ?]] := ic _ hc.
    by exists (tProj p c3); split; apply: peta_proj.
  - move=> mfix mfix1 idx h t2 /peta_tFix_inv [mfix2 [-> h2]].
    have [mfix3 [? ?]] := peta_dia_mfix _ _ _ h h2.
    by exists (tFix mfix3 idx); split; apply: peta_fix.
  - move=> mfix mfix1 idx h t2 /peta_tCoFix_inv [mfix2 [-> h2]].
    have [mfix3 [? ?]] := peta_dia_mfix _ _ _ h h2.
    by exists (tCoFix mfix3 idx); split; apply: peta_cofix.
  - move=> p p1 h t2 /peta_tPrim_inv [p2 [-> h2]].
    have [p3 [? ?]] := peta_dia_prim _ _ _ h h2.
    by exists (tPrim p3); split; apply: peta_prim.
Qed.

(** ** One eta step is a parallel step *)

Lemma All2_peta_refl l : All2 peta l l.
Proof. by apply: All2_refl => x; exact: peta_refl. Qed.

Lemma All2_peta_brs_refl brs :
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody)) brs brs.
Proof. by apply: All2_refl => br; split => //; apply: peta_refl. Qed.

Lemma All2_peta_mfix_refl mfix :
  All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix.
Proof. by apply: All2_refl => d; split; [|split]; try apply: peta_refl. Qed.

Lemma peta_fill_hole e t u : peta t u -> peta (fill_hole t e) (fill_hole u e).
Proof.
  move=> h; have hr := peta_refl; have hl := All2_peta_refl.
  have hb := All2_peta_brs_refl; have hm := All2_peta_mfix_refl.
  case: e => /=.
  - by move=> v; apply: peta_app.
  - by move=> v; apply: peta_app.
  - by move=> *; apply: peta_app.
  - move=> [[m1 []] m2] * /=; apply: peta_fix; apply: All2_app => //;
      by constructor => //; split => //; split.
  - by move=> *; apply: peta_app.
  - move=> [[m1 []] m2] * /=; apply: peta_cofix; apply: All2_app => //;
      by constructor => //; split => //; split.
  - move=> ci [] * /=; apply: peta_case => //=.
    by apply: All2_app => //; constructor.
  - move=> ci p brs; apply: (peta_case ci p p t u brs brs) => //.
  - move=> ci p c [[b1 [bctx]] b2] /=; apply: peta_case => //.
    by apply: All2_app => //; constructor.
  - by move=> *; apply: peta_proj.
  - by move=> *; apply: peta_prod.
  - by move=> *; apply: peta_prod.
  - by move=> *; apply: peta_lambda.
  - by move=> *; apply: peta_lambda.
  - by move=> *; apply: peta_letin.
  - by move=> *; apply: peta_letin.
  - by move=> *; apply: peta_letin.
  - by move=> *; apply: peta_prim; constructor.
  - by move=> *; apply: peta_prim; constructor.
  - move=> *; apply: peta_prim; constructor => //=.
    by apply: All2_app => //; constructor.
Qed.

Lemma peta_zipc π t u : peta t u -> peta (zipc t π) (zipc u π).
Proof. by elim: π t u => //= e π ih t u h; apply: ih; apply: peta_fill_hole. Qed.

Lemma eta1_peta_proof t u : eta1 t u -> peta t u.
Proof.
  elim=> {t u} [na A t|π t u _ ih].
  - by apply: peta_eta; exact: peta_refl.
  - exact: peta_zipc.
Qed.

(** ** A parallel step is a sequence of eta steps *)

Lemma etas_fill e t u : etas t u -> etas (fill_hole t e) (fill_hole u e).
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: (eta1_ctx [e]).
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma etas_list {A} (C : list A -> term) (Rel : A -> A -> Type) l l' :
  (forall bef aft x y, Rel x y -> etas (C (bef ++ x :: aft)) (C (bef ++ y :: aft))) ->
  All2 Rel l l' -> etas (C l) (C l').
Proof.
  move=> hC h.
  suff: forall bef, etas (C (bef ++ l)) (C (bef ++ l')) by move/(_ []).
  elim: h => [|x y l0 l0' hxy _ ih] bef; first exact: rt_refl.
  apply: rt_trans (hC bef l0 x y hxy) _.
  have h := ih (bef ++ [y]); rw -!app_assoc /= in h; exact: h.
Qed.

Lemma peta_etas_case ci p p' c c' brs brs' :
  All2 etas p.(pparams) p'.(pparams) ->
  p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
  etas p.(preturn) p'.(preturn) -> etas c c' ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × etas br.(bbody) br'.(bbody))
    brs brs' ->
  etas (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  case: p => pars ui ctx ret; case: p' => pars' ui' ctx' ret' /= hpar <- <- hret hc hbrs.
  apply: rt_trans.
  { apply: (etas_list (fun l => tCase ci {| pparams := l; puinst := ui;
      pcontext := ctx; preturn := ret |} c brs)) hpar => bef aft x y h.
    exact: (etas_fill (Case_pred ci (pred_hole_params bef aft ui ctx ret) c brs) _ _ h). }
  apply: rt_trans.
  { exact: (etas_fill (Case_pred ci (pred_hole_return pars' ui ctx) c brs) _ _ hret). }
  apply: rt_trans.
  { exact: (etas_fill (Case_discr ci {| pparams := pars'; puinst := ui;
      pcontext := ctx; preturn := ret' |} brs) _ _ hc). }
  apply: (etas_list (fun l => tCase ci {| pparams := pars'; puinst := ui;
    pcontext := ctx; preturn := ret' |} c' l)) hbrs => bef aft [bctx b] [bctx' b'] /= [<- h].
  exact: (etas_fill (Case_branch ci _ c' (bef, branch_hole_body bctx, aft)) _ _ h).
Qed.

Lemma peta_etas_mfix (F : mfixpoint term -> term) (E : mfix_hole -> stack_entry) mfix mfix' :
  (forall m t, fill_hole t (E m) = F (fill_mfix_hole m t)) ->
  All2 (fun d d' => etas d.(dtype) d'.(dtype) × etas d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  etas (F mfix) (F mfix').
Proof.
  move=> hE; apply: etas_list => bef aft [na ty bo ra] [na' ty' bo' ra'] /=.
  move=> [hty [hbo [<- <-]]].
  have h1 := etas_fill (E (bef, def_hole_type na bo ra, aft)) _ _ hty.
  have h2 := etas_fill (E (bef, def_hole_body na ty' ra, aft)) _ _ hbo.
  rw !hE /= in h1 h2; exact: rt_trans h1 h2.
Qed.

Lemma peta_etas_proof t u : peta t u -> etas t u.
Proof.
  have snd2 (P Q : term -> term -> Type) l l' :
    All2 (fun x y => (P x y × Q x y)%type) l l' -> All2 Q l l'.
  { by move=> h; apply: (All2_impl h) => x y []. }
  move: t u; apply: (peta_rect_all etas); try by move=> *; apply: rt_refl.
  - move=> na A t t' [_ ih]; apply: rt_trans ih.
    by apply: rt_step; apply: eta1_head.
  - move=> na A A' B B' [_ hA] [_ hB].
    apply: rt_trans (etas_fill (Prod_l na B) _ _ hA) _.
    exact: (etas_fill (Prod_r na A') _ _ hB).
  - move=> na A A' b b' [_ hA] [_ hb].
    apply: rt_trans (etas_fill (Lambda_ty na b) _ _ hA) _.
    exact: (etas_fill (Lambda_bd na A') _ _ hb).
  - move=> na d d' A A' b b' [_ hd] [_ hA] [_ hb].
    apply: rt_trans (etas_fill (LetIn_bd na A b) _ _ hd) _.
    apply: rt_trans (etas_fill (LetIn_ty na d' b) _ _ hA) _.
    exact: (etas_fill (LetIn_in na d' A') _ _ hb).
  - move=> f f' a a' [_ hf] [_ ha].
    apply: rt_trans (etas_fill (App_l a) _ _ hf) _.
    exact: (etas_fill (App_r f') _ _ ha).
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ hret] [_ hc] hbrs.
    apply: peta_etas_case => //; first exact: snd2 hpar.
    by apply: (All2_impl hbrs) => br br' [e [_ h]].
  - by move=> p c c' [_ hc]; exact: (etas_fill (Proj p) _ _ hc).
  - move=> mfix mfix' idx h.
    apply: (peta_etas_mfix (fun m => tFix m idx) (fun m => Fix m idx)) => //.
    by apply: (All2_impl h) => d d' [[_ ?] [[_ ?] ?]].
  - move=> mfix mfix' idx h.
    apply: (peta_etas_mfix (fun m => tCoFix m idx) (fun m => CoFix m idx)) => //.
    by apply: (All2_impl h) => d d' [[_ ?] [[_ ?] ?]].
  - move=> p p' []; try by move=> *; apply: rt_refl.
    move=> [u ty d v] [u' ty' d' v'] /= <- [_ hd] [_ hty] hv.
    apply: rt_trans.
    { exact: (etas_fill (PrimArray_def u v ty) _ _ hd). }
    apply: rt_trans.
    { exact: (etas_fill (PrimArray_ty u v d') _ _ hty). }
    apply: (etas_list (fun l => tPrim (primArray; primArrayModel
      {| array_universe := u; array_type := ty'; array_default := d'; array_value := l |})))
      (snd2 _ _ _ _ hv) => bef aft x y h.
    exact: (etas_fill (PrimArray_val u bef aft d' ty') _ _ h).
Qed.

(** ** Confluence of eta *)

Lemma etas_petas t u : etas t u -> clos_refl_trans peta t u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: eta1_peta_proof.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma petas_etas t u : clos_refl_trans peta t u -> etas t u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - exact: peta_etas_proof.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma etas_confluent_proof t u v : etas t u -> etas t v -> ∑ w, etas u w × etas v w.
Proof.
  move=> /etas_petas hu /etas_petas hv.
  have [w [huw hvw]] := diamond_confl _ peta_diamond_proof _ _ _ hu hv.
  by exists w; split; apply: petas_etas.
Qed.

(** ** Existential variables and scoping *)

Lemma All2_forallb_impl {A B} (P : A -> B -> Type) (p : A -> bool) (q : B -> bool) l l' :
  All2 P l l' -> (forall x y, P x y -> p x -> q y) -> forallb p l -> forallb q l'.
Proof.
  move=> h hpq; elim: h => [|x y l0 l0' r _ ih] //= /andP[h1 h2].
  by rw (hpq _ _ r h1) ih.
Qed.

Lemma peta_noevar_proof t u : peta t u -> noevar t -> noevar u.
Proof.
  move: t u; apply: (peta_rect_all (fun t u => noevar t -> noevar u)) => //=.
  - by move=> na A t t' [_ ih] /andP[_ /andP[]]; rw noevar_lift => /ih.
  - by move=> na A A' B B' [_ ih1] [_ ih2] /andP[/ih1 -> /ih2 ->].
  - by move=> na A A' B B' [_ ih1] [_ ih2] /andP[/ih1 -> /ih2 ->].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] /andP[/andP[/ih1 -> /ih2 ->] /ih3 ->].
  - by move=> f f' a a' [_ ih1] [_ ih2] /andP[/ih1 -> /ih2 ->].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs
      /andP[/andP[/andP[/andP[hp hcx] hr] hc] hb].
    rw -hctx hcx ihr // ihc // andbT /=; apply/andP; split.
    + have -> // : forallb noevar (pparams p').
      by apply: (All2_forallb_impl _ _ _ _ _ hpar _ hp) => x y [_ ih].
    + apply: (All2_forallb_impl _ _ _ _ _ hbrs _ hb) => x y [e [_ ih]] /andP[h1 h2].
      by rw -e h1 ih.
  - by move=> p c c' [_ ih].
  - move=> mfix mfix' idx h; apply: (All2_forallb_impl _ _ _ _ _ h).
    by move=> x y [[_ ih1] [[_ ih2] _]]; rw /test_def => /andP[/ih1 -> /ih2 ->].
  - move=> mfix mfix' idx h; apply: (All2_forallb_impl _ _ _ _ _ h).
    by move=> x y [[_ ih1] [[_ ih2] _]]; rw /test_def => /andP[/ih1 -> /ih2 ->].
  - move=> p p' []; try done.
    move=> a a' _ [_ ihd] [_ iht] hv /= /andP[/andP[/iht h1 /ihd h2] h3].
    rw h1 h2 /=.
    by apply: (All2_forallb_impl _ _ _ _ _ hv _ h3) => x y [_ ih].
Qed.

Lemma on_free_vars_lift01 P t : on_free_vars (shiftnP 1 P) (lift0 1 t) -> on_free_vars P t.
Proof.
  rw lift_rename on_free_vars_rename; apply: on_free_vars_impl => i /=.
  by rw /shiftnP /lift_renaming /= Nat.sub_0_r.
Qed.

Lemma peta_on_free_vars_proof P t u : peta t u -> on_free_vars P t -> on_free_vars P u.
Proof.
  move=> h; move: P; apply: (peta_rect_all (fun t u => forall P,
    on_free_vars P t -> on_free_vars P u)) h => //=.
  - by move=> na A t0 t' [_ ih] P /andP[_ /andP[/on_free_vars_lift01 /ih]].
  - by move=> na A A' B B' [_ ih1] [_ ih2] P /andP[/ih1 -> /ih2 ->].
  - by move=> na A A' B B' [_ ih1] [_ ih2] P /andP[/ih1 -> /ih2 ->].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] P /and3P[/ih1 -> /ih2 -> /ih3 ->].
  - by move=> f f' a a' [_ ih1] [_ ih2] P /andP[/ih1 -> /ih2 ->].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs P
      /and5P[hp hr hcx hc hb].
    have hl := All2_length hpar.
    apply/and5P; split.
    + by apply: (All2_forallb_impl _ _ _ _ _ hpar _ hp) => x y [_ ih]; exact: ih.
    + by rw -hctx; exact: ihr.
    + by rw -hctx -hl.
    + exact: ihc.
    + apply: (All2_forallb_impl _ _ _ _ _ hbrs _ hb) => x y [e [_ ih]] /andP[h1 h2].
      by rw -e -hl h1 /=; exact: ih.
  - by move=> p c c' [_ ih] P /ih.
  - move=> mfix mfix' idx h P; rw -(All2_length h).
    apply: (All2_forallb_impl _ _ _ _ _ h).
    by move=> x y [[_ ih1] [[_ ih2] _]]; rw /test_def => /andP[/ih1 -> /ih2 ->].
  - move=> mfix mfix' idx h P; rw -(All2_length h).
    apply: (All2_forallb_impl _ _ _ _ _ h).
    by move=> x y [[_ ih1] [[_ ih2] _]]; rw /test_def => /andP[/ih1 -> /ih2 ->].
  - move=> p p' []; try done.
    move=> a a' _ [_ ihd] [_ iht] hv P; rw /test_prim /=.
    move=> /andP[/andP[h3 /ihd ->] /iht ->].
    have -> // : forallb (on_free_vars P) (array_value a').
    by apply: (All2_forallb_impl _ _ _ _ _ hv _ h3) => x y [_ ih]; exact: ih.
Qed.

(** ** Substitution *)

Lemma inst_up1_lift0 σ t : inst (up 1 σ) (lift0 1 t) = lift0 1 (inst σ t).
Proof. by rw !lift0_rename !rename_inst; sigma. Qed.

Lemma peta_up k σ τ :
  (forall i, peta (σ i) (τ i)) -> forall i, peta (up k σ i) (up k τ i).
Proof.
  move=> h i; rw /up; case: (k <=? i); last exact: peta_refl.
  exact: peta_rename.
Qed.

Lemma All2_forallb_l {A B} (P : A -> B -> Type) (p : A -> bool) l l' :
  All2 P l l' -> forallb p l -> All2 (fun x y => P x y × p x) l l'.
Proof. by elim=> [|x y l0 l0' r _ ih] //= /andP[h1 h2]; constructor => //; exact: ih. Qed.

(** On terms without existential variables: [peta] does not reduce under
    [tEvar], so [inst σ] and [inst τ] of an existential variable would not
    be related. *)
Lemma peta_inst σ τ t u :
  (forall i, peta (σ i) (τ i)) -> noevar t -> peta t u -> peta (inst σ t) (inst τ u).
Proof.
  move=> + + h; move: σ τ; apply: (peta_rect_all (fun t u => forall σ τ,
    (forall i, peta (σ i) (τ i)) -> noevar t -> peta (inst σ t) (inst τ u))) h => /=;
    try by move=> *; constructor.
  - move=> na A t0 t' [_ ih] σ τ hστ /andP[_ /andP[]]; rw noevar_lift => hn _.
    rw inst_up1_lift0; constructor; exact: ih.
  - by move=> n σ τ hστ.
  - by [].
  - by move=> na A A' B B' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: peta_up].
  - by move=> na A A' b b' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: peta_up].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] σ τ hστ /andP[/andP[h1 h2] h3];
      constructor; [exact: ih1|exact: ih2|apply: ih3 => //; exact: peta_up].
  - by move=> f f' a a' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs σ τ hστ
      /andP[/andP[/andP[/andP[hp _] hr] hc] hb].
    apply: peta_case => /=.
    + apply: All2_map_peta (All2_forallb_l _ _ _ _ hpar hp) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
    + by rw hu.
    + by [].
    + by rw hctx; apply: ihr => //; exact: peta_up.
    + exact: ihc.
    + apply: All2_map_peta (All2_forallb_l _ _ _ _ hbrs hb) _ => x y [[e [_ ih]] /andP[_ hx]] /=.
      by rw e; split; [|apply: ih => //; exact: peta_up].
  - by move=> p c c' [_ ih] σ τ hστ h; constructor; exact: ih.
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_peta (All2_forallb_l _ _ _ _ a hm) _ => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: peta_up|]].
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_peta (All2_forallb_l _ _ _ _ a hm) _ => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: peta_up|]].
  - move=> p p' hp σ τ hστ; case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /= hn.
    1-3: by do 2 constructor.
    move: hn => /andP[/andP[h1 h2] h3]; do 2 constructor => //=.
    + exact: ihd.
    + exact: iht.
    + apply: All2_map_peta (All2_forallb_l _ _ _ _ hv h3) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
Qed.

(** Parallel eta under substitution, with the hypothesis [noevar t], without which
    it is false ([peta_subst_evar]). *)
Lemma peta_subst_proof s s' k t u :
  All2 peta s s' -> noevar t -> peta t u -> peta (subst s k t) (subst s' k u).
Proof.
  move=> hs hn h; rw !subst_inst_aux; apply: peta_inst hn h; apply: peta_up => i.
  rw /subst_fn (All2_length hs); case E: (nth_error s i) => [x|].
  - by have [x' [-> hx]] := All2_nth_error_Some _ _ hs E.
  - by rw (All2_nth_error_None _ hs E); exact: peta_refl.
Qed.

(** Without [noevar t], substitution does not preserve [peta]: [peta]
    relates an existential variable only to itself. *)
Lemma peta_subst_evar :
  (forall s s' k t u, All2 peta s s' -> peta t u -> peta (subst s k t) (subst s' k u)) ->
  False.
Proof.
  set f := tVar "f"%bs.
  set a := tLambda eta_ann eta_dom (tApp (lift0 1 f) (tRel 0)).
  move=> /(_ [a] [f] 0 (tEvar 0 [tRel 0]) (tEvar 0 [tRel 0])) h.
  have := h (All2_cons (peta_eta _ _ _ _ (peta_refl f)) All2_nil) (peta_refl _).
  by rw /= => /peta_atom_inv /(_ isT).
Qed.
