(** * Eta postponement: eta-expansions up to the domain erasure

    [px k m]: [m] is, up to the domain erasure ([erase_dom]: lambda
    domains, binder annotations, [ci_relevance]; the contexts of a match
    are equal), an eta-expansion of [k]: [px_eta] expands
    [k] into [λx. b] where [b] expands [(lift0 1 k) x]; the other cases
    are a congruence layer [pxc]. The proof of [postpone_prod_gen_proof]
    (EtaPostponeGenFinal.v) keeps a virtual reduct [M] of [T] with [px N M]
    for the current term [N] of the erased reduction: eta steps of [N]
    keep [px] ([px_eta1]), the other steps are lifted to [M]
    (EtaPostponeLift.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules EtaDefs EtaBasic EtaConfl.
Import ListNotations.

Set Default Goal Selector "!".

(** ** One congruence layer, up to the domain erasure *)

Inductive pxc (P : term -> term -> Type) : term -> term -> Type :=
| pxc_rel n : pxc P (tRel n) (tRel n)
| pxc_var i : pxc P (tVar i) (tVar i)
| pxc_evar ev l l' : All2 P l l' -> pxc P (tEvar ev l) (tEvar ev l')
| pxc_sort s : pxc P (tSort s) (tSort s)
| pxc_prod na na' A A' B B' : P A A' -> P B B' -> pxc P (tProd na A B) (tProd na' A' B')
| pxc_lambda na na' A A' b b' : P b b' -> pxc P (tLambda na A b) (tLambda na' A' b')
| pxc_letin na na' d d' A A' b b' :
    P d d' -> P A A' -> P b b' -> pxc P (tLetIn na d A b) (tLetIn na' d' A' b')
| pxc_app f f' a a' : P f f' -> P a a' -> pxc P (tApp f a) (tApp f' a')
| pxc_const kn ui : pxc P (tConst kn ui) (tConst kn ui)
| pxc_indc i ui : pxc P (tInd i ui) (tInd i ui)
| pxc_construct i k ui : pxc P (tConstruct i k ui) (tConstruct i k ui)
| pxc_case ci ci' p p' c c' brs brs' :
    erase_ci ci = erase_ci ci' ->
    All2 P p.(pparams) p'.(pparams) -> p.(puinst) = p'.(puinst) ->
    p.(pcontext) = p'.(pcontext) ->
    P p.(preturn) p'.(preturn) -> P c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × P br.(bbody) br'.(bbody))
      brs brs' ->
    pxc P (tCase ci p c brs) (tCase ci' p' c' brs')
| pxc_proj pr c c' : P c c' -> pxc P (tProj pr c) (tProj pr c')
| pxc_fix mfix mfix' idx :
    All2 (fun d d' => P d.(dtype) d'.(dtype) × P d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg)))
      mfix mfix' ->
    pxc P (tFix mfix idx) (tFix mfix' idx)
| pxc_cofix mfix mfix' idx :
    All2 (fun d d' => P d.(dtype) d'.(dtype) × P d.(dbody) d'.(dbody) × (d.(rarg) = d'.(rarg)))
      mfix mfix' ->
    pxc P (tCoFix mfix idx) (tCoFix mfix' idx)
| pxc_prim p p' : onPrims P eq p p' -> pxc P (tPrim p) (tPrim p').

Inductive px : term -> term -> Type :=
| px_eta na A k b : px (tApp (lift0 1 k) (tRel 0)) b -> px k (tLambda na A b)
| px_c k m : pxc px k m -> px k m.


(** ** Maps and induction *)

Fixpoint All2_mapr {A B} {P Q : A -> B -> Type} (h : forall x y, P x y -> Q x y)
    {l l'} (a : All2 P l l') : All2 Q l l' :=
  match a with
  | All2_nil => All2_nil
  | All2_cons x y l l' r rs => All2_cons (h x y r) (All2_mapr h rs)
  end.

Definition onPrims_mapr {P Q : term -> term -> Type} (h : forall x y, P x y -> Q x y)
    {p p'} (o : onPrims P eq p p') : onPrims Q eq p p' :=
  match o with
  | onPrimsInt i => onPrimsInt _ _ i
  | onPrimsFloat f => onPrimsFloat _ _ f
  | onPrimsString s => onPrimsString _ _ s
  | onPrimsArray a a' hu hd ht hv => onPrimsArray _ _ a a' hu (h _ _ hd) (h _ _ ht) (All2_mapr h hv)
  end.

Definition pxc_map {P Q : term -> term -> Type} (h : forall x y, P x y -> Q x y)
    {k m} (c : pxc P k m) : pxc Q k m :=
  match c with
  | pxc_rel n => pxc_rel _ n
  | pxc_var i => pxc_var _ i
  | pxc_evar ev l l' a => pxc_evar _ ev l l' (All2_mapr h a)
  | pxc_sort s => pxc_sort _ s
  | pxc_prod na na' A A' B B' h1 h2 => pxc_prod _ na na' A A' B B' (h _ _ h1) (h _ _ h2)
  | pxc_lambda na na' A A' b b' h1 => pxc_lambda _ na na' A A' b b' (h _ _ h1)
  | pxc_letin na na' d d' A A' b b' h1 h2 h3 =>
      pxc_letin _ na na' d d' A A' b b' (h _ _ h1) (h _ _ h2) (h _ _ h3)
  | pxc_app f f' a a' h1 h2 => pxc_app _ f f' a a' (h _ _ h1) (h _ _ h2)
  | pxc_const kn ui => pxc_const _ kn ui
  | pxc_indc i ui => pxc_indc _ i ui
  | pxc_construct i k ui => pxc_construct _ i k ui
  | pxc_case ci ci' p p' c c' brs brs' eci hpar hu hctx hret hc hbrs =>
      pxc_case _ ci ci' p p' c c' brs brs' eci (All2_mapr h hpar) hu hctx (h _ _ hret) (h _ _ hc)
        (All2_mapr (fun br br' (x : _ × _) => (x.1, h _ _ x.2)) hbrs)
  | pxc_proj pr c c' h1 => pxc_proj _ pr c c' (h _ _ h1)
  | pxc_fix mfix mfix' idx a =>
      pxc_fix _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) => (h _ _ x.1, (h _ _ x.2.1, x.2.2))) a)
  | pxc_cofix mfix mfix' idx a =>
      pxc_cofix _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) => (h _ _ x.1, (h _ _ x.2.1, x.2.2))) a)
  | pxc_prim p p' o => pxc_prim _ p p' (onPrims_mapr h o)
  end.

Section Ind.
Context (Q : term -> term -> Type).
Hypothesis Heta : forall na A k b, px (tApp (lift0 1 k) (tRel 0)) b ->
  Q (tApp (lift0 1 k) (tRel 0)) b -> Q k (tLambda na A b).
Hypothesis Hc : forall k m, pxc (fun x y => px x y × Q x y) k m -> Q k m.

Fixpoint px_rect_all k m (h : px k m) {struct h} : Q k m :=
  match h with
  | px_eta na A k b h1 => Heta na A k b h1 (px_rect_all _ _ h1)
  | px_c k m c => Hc k m (pxc_map (fun x y h => (h, px_rect_all x y h)) c)
  end.

End Ind.

(** ** Reflexivity, erasure *)

Lemma px_refl t : px t t.
Proof.
  elim/term_forall_list_ind: t => /=; try by move=> *; apply: px_c; constructor.
  - move=> n l h; apply: px_c; constructor; by elim: h => *; constructor.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs; apply: px_c; apply: pxc_case => //.
    + by elim: hpar => *; constructor.
    + by elim: hbrs => // br brs' [_ h] _ ih; constructor.
  - move=> m n h; apply: px_c; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> m n h; apply: px_c; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> [? []] /= x h; apply: px_c; constructor; try by constructor.
    move: h => [h1 [h2 h3]]; constructor => //.
    by elim: h3 => *; constructor.
Qed.

Lemma All2_forallb_r {A B} (P : A -> B -> Type) (q : B -> bool) l l' :
  All2 P l l' -> forallb q l' -> All2 (fun x y => P x y × q y) l l'.
Proof. by elim=> [|x y l0 l0' r _ ih] //= /andP[h1 h2]; constructor => //; exact: ih. Qed.

Lemma px_erase_l k m : px k m -> px (erase_dom k) m.
Proof.
  apply: (px_rect_all (fun k m => px (erase_dom k) m)).
  - move=> na A k0 b _; rw /= erase_dom_lift => ih; exact: px_eta.
  - move=> k0 m0 c; apply: px_c; case: c => /=; try by move=> *; constructor.
    + move=> ev l l' a; apply: pxc_evar; rw -[l']map_id.
      by apply: All2_map_peta a _ => x y [_ h].
    + by move=> _ na' A A' B B' [_ h1] [_ h2]; apply: pxc_prod.
    + by move=> _ na' _ A' b b' [_ h1]; apply: pxc_lambda.
    + by move=> _ na' d d' A A' b b' [_ h1] [_ h2] [_ h3]; apply: pxc_letin.
    + by move=> f f' a a' [_ h1] [_ h2]; apply: pxc_app.
    + move=> ci ci' p p' c c' brs brs' eci hpar hu hctx [_ hret] [_ hc] hbrs.
      apply: pxc_case => //=.
      * rw -[pparams p']map_id; apply: All2_map_peta hpar _ => x y [_ h]; exact: h.
      * rw -[brs']map_id; apply: All2_map_peta hbrs _ => x y [e [_ h]] /=.
        by [].
    + by move=> pr c c' [_ h]; apply: pxc_proj.
    + move=> mfix mfix' idx a; apply: pxc_fix; rw -[mfix']map_id.
      by apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]].
    + move=> mfix mfix' idx a; apply: pxc_cofix; rw -[mfix']map_id.
      by apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]].
    + move=> p p' o; apply: pxc_prim.
      case: o => [i|f|s|a a' hu [_ hd] [_ ht] hv] /=; try by constructor.
      constructor => //=; rw -[array_value a']map_id.
      by apply: All2_map_peta hv _ => x y [_ h].
Qed.

Lemma px_erase_dom t : px (erase_dom t) t.
Proof. exact: px_erase_l (px_refl t). Qed.

(** ** Renaming, lifting, substitution *)

Lemma px_rename f k m : px k m -> px (rename f k) (rename f m).
Proof.
  move=> h; move: f; apply: (px_rect_all (fun k m => forall f, px (rename f k) (rename f m))) h.
  - move=> na A k0 b _ ih f /=; apply: px_eta; have := ih (shiftn 1 f).
    by rw /= rename_shiftn.
  - move=> k0 m0 c f; apply: px_c; case: c => /=; try by move=> *; constructor.
    + move=> ev l l' a; apply: pxc_evar.
      by apply: All2_map_peta a _ => x y [_ h].
    + by move=> na na' A A' B B' [_ h1] [_ h2]; apply: pxc_prod.
    + by move=> na na' A A' b b' [_ h1]; apply: pxc_lambda.
    + by move=> na na' d d' A A' b b' [_ h1] [_ h2] [_ h3]; apply: pxc_letin.
    + by move=> f0 f' a a' [_ h1] [_ h2]; apply: pxc_app.
    + move=> ci ci' p p' c c' brs brs' eci hpar hu hctx [_ hret] [_ hc] hbrs.
      apply: pxc_case => //=.
      * rw /rename_predicate /map_predicate_shift /=.
        by apply: All2_map_peta hpar _ => x y [_ h]; exact: h.
      * rw hctx; exact: hret.
      * apply: All2_map_peta hbrs _ => x y [e [_ h]] /=; split => //.
        rw /map_branch_shift /= e; exact: h.
    + by move=> pr c c' [_ h]; apply: pxc_proj.
    + move=> mfix mfix' idx a; apply: pxc_fix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2|]].
    + move=> mfix mfix' idx a; apply: pxc_cofix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2|]].
    + move=> p p' o; apply: pxc_prim.
      case: o => [i|f0|s|a a' hu [_ hd] [_ ht] hv] /=; try by constructor.
      by constructor => //=; apply: All2_map_peta hv _ => x y [_ h]; exact: h.
Qed.

Lemma px_lift n k t u : px t u -> px (lift n k t) (lift n k u).
Proof. by move=> h; rw !lift_rename; apply: px_rename. Qed.

(** Substitution: [σ] and [τ] are pointwise related. *)
Lemma px_up n σ τ : (forall i, px (σ i) (τ i)) -> forall i, px (up n σ i) (up n τ i).
Proof.
  move=> h i; rw /up; case: (n <=? i); last exact: px_refl.
  exact: px_rename.
Qed.

Lemma px_inst σ τ k m : (forall i, px (σ i) (τ i)) -> px k m -> px k.[σ] m.[τ].
Proof.
  move=> + h; move: σ τ; apply: (px_rect_all (fun k m => forall σ τ,
    (forall i, px (σ i) (τ i)) -> px k.[σ] m.[τ])) h => /=.
  - move=> na A k0 b _ ih σ τ hστ; apply: px_eta; rw -inst_up1_lift0.
    exact: ih _ _ (px_up 1 _ _ hστ).
  - move=> k0 m0 c σ τ hστ; case: c => /=; try by move=> *; apply: px_c; constructor.
    + by [].
    + move=> ev l l' a; apply: px_c; apply: pxc_evar.
      by apply: All2_map_peta a _ => x y [_ h]; exact: h.
    + by move=> na na' A A' B B' [_ h1] [_ h2]; apply: px_c; apply: pxc_prod;
        [exact: h1|exact: h2 _ _ (px_up 1 _ _ hστ)].
    + by move=> na na' A A' b b' [_ h1]; apply: px_c; apply: pxc_lambda;
        exact: h1 _ _ (px_up 1 _ _ hστ).
    + by move=> na na' d d' A A' b b' [_ h1] [_ h2] [_ h3]; apply: px_c; apply: pxc_letin;
        [exact: h1|exact: h2|exact: h3 _ _ (px_up 1 _ _ hστ)].
    + by move=> f f' a a' [_ h1] [_ h2]; apply: px_c; apply: pxc_app; [exact: h1|exact: h2].
    + move=> ci ci' p p' c c' brs brs' eci hpar hu hctx [_ hret] [_ hc] hbrs.
      apply: px_c; apply: pxc_case => //=.
      * by apply: All2_map_peta hpar _ => x y [_ h]; exact: h.
      * rw hctx; exact: hret _ _ (px_up _ _ _ hστ).
      * exact: hc.
      * apply: All2_map_peta hbrs _ => x y [e [_ h]] /=; split => //.
        rw e; exact: h _ _ (px_up _ _ _ hστ).
    + by move=> pr c c' [_ h]; apply: px_c; apply: pxc_proj; exact: h.
    + move=> mfix mfix' idx a; apply: px_c; apply: pxc_fix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2 _ _ (px_up _ _ _ hστ)|]].
    + move=> mfix mfix' idx a; apply: px_c; apply: pxc_cofix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2 _ _ (px_up _ _ _ hστ)|]].
    + move=> p p' o; apply: px_c; apply: pxc_prim.
      case: o => [i|f0|s|a a' hu [_ hd] [_ ht] hv] /=; try by constructor.
      constructor => //=; [exact: hd|exact: ht|].
      by apply: All2_map_peta hv _ => x y [_ h]; exact: h.
Qed.

Lemma px_subst s s' n k m : All2 px s s' -> px k m -> px (subst s n k) (subst s' n m).
Proof.
  move=> hs h; rw !subst_inst_aux; apply: px_inst h; apply: px_up => i.
  rw /subst_fn (All2_length hs); case E: (nth_error s i) => [x|].
  - by have [x' [-> hx]] := All2_nth_error_Some _ _ hs E.
  - by rw (All2_nth_error_None _ hs E); exact: px_refl.
Qed.

Lemma px_subst10 a a' k m : px a a' -> px k m -> px (subst10 a k) (subst10 a' m).
Proof. by move=> ha; apply: px_subst; constructor. Qed.

(** ** Eta steps of the expanded term keep [px] *)

Lemma All2_join {A B C : Type} (P : A -> B -> Type) (Q : A -> C -> Type) (S : C -> B -> Type)
    l l' l2 :
  All2 P l l' -> All2 Q l l2 -> (forall x y z, P x y -> Q x z -> S z y) -> All2 S l2 l'.
Proof.
  move=> h; elim: h l2 => [|x y l0 l0' r _ ih] l2 h2 hS; inversion h2; subst; constructor.
  - exact: hS r X.
  - exact: ih.
Qed.

Lemma px_peta k m k' : px k m -> peta k k' -> px k' m.
Proof.
  move=> h; move: k'; apply: (px_rect_all (fun k m => forall k', peta k k' -> px k' m)) h.
  - move=> na A k0 b _ ih k' hk; apply: px_eta; apply: ih.
    by constructor; [exact: peta_lift_proof|exact: peta_rel].
  - move=> k0 m0 c k' hk; case: c hk => /=.
    all: try by intros; match goal with hp : peta _ _ |- _ =>
      rw (peta_atom_inv _ _ hp isT); apply: px_c; constructor end.
    + move=> ev l l' a hp; rw (peta_atom_inv _ _ hp isT); apply: px_c; constructor.
      by apply: All2_mapr a => x y [].
    + move=> na na' A A' B B' [_ h1] [_ h2] /peta_tProd_inv [A2 [B2 [-> hA hB]]].
      by apply: px_c; constructor; [exact: h1|exact: h2].
    + move=> na na' A A' b b' [_ h1]
        /peta_tLambda_inv [[A2 [b2 [-> hA hb]]]|[s [eb hs]]].
      * by apply: px_c; constructor; exact: h1.
      * subst b; apply: px_eta; apply: h1.
        by constructor; [exact: peta_lift_proof|exact: peta_rel].
    + move=> na na' d d' A A' b b' [_ h1] [_ h2] [_ h3]
        /peta_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
      by apply: px_c; constructor; [exact: h1|exact: h2|exact: h3].
    + move=> f f' a a' [_ h1] [_ h2] /peta_tApp_inv [f2 [a2 [-> hf ha]]].
      by apply: px_c; constructor; [exact: h1|exact: h2].
    + move=> ci ci' p p' c c' brs brs' eci hpar hu hctx [_ hret] [_ hc] hbrs
        /peta_tCase_inv [p2 [c2 [brs2 [-> hpar2 [hu2 hctx2] [hr2 hc2] hbrs2]]]].
      apply: px_c; apply: pxc_case => //.
      * by apply: All2_join hpar hpar2 _ => x y z [_ ih] hz; exact: ih.
      * by rw -hu2.
      * by rw -hctx2.
      * exact: hret.
      * exact: hc.
      * apply: All2_join hbrs hbrs2 _ => x y z [e [_ ih]] [ez hz].
        by rw -ez; split => //; exact: ih.
    + move=> pr c c' [_ h] /peta_tProj_inv [c2 [-> hc]]; apply: px_c; constructor.
      exact: h.
    + move=> mfix mfix' idx a /peta_tFix_inv [m2 [-> hm]]; apply: px_c; constructor.
      apply: All2_join a hm _ => x y z [[_ ih1] [[_ ih2] e]] [h1 [h2 [_ e2]]].
      by split; [exact: ih1|split; [exact: ih2|rw -e2]].
    + move=> mfix mfix' idx a /peta_tCoFix_inv [m2 [-> hm]]; apply: px_c; constructor.
      apply: All2_join a hm _ => x y z [[_ ih1] [[_ ih2] e]] [h1 [h2 [_ e2]]].
      by split; [exact: ih1|split; [exact: ih2|rw -e2]].
    + move=> p p' o /peta_tPrim_inv [p2 [-> o2]]; apply: px_c; constructor.
      case: o o2 => [i|f|s|a a' hu [_ hd] [_ ht] hv] o2; depelim o2; try constructor.
      * by rw -e.
      * exact: hd.
      * exact: ht.
      * by apply: All2_join hv a1 _ => x y z [_ ih] hz; exact: ih.
Qed.

Lemma px_eta1 k m k' : px k m -> eta1 k k' -> px k' m.
Proof. by move=> h /eta1_peta_proof; apply: px_peta. Qed.

Lemma px_etas k m k' : px k m -> etas k k' -> px k' m.
Proof.
  move=> h hs; elim: hs m h => [x y /eta1_peta_proof h|x|x y z _ ih1 _ ih2] m hm.
  - exact: px_peta hm h.
  - exact: hm.
  - exact: ih2 _ (ih1 _ hm).
Qed.
