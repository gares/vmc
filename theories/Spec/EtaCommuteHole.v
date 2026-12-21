(** * Stack entries, parallel eta and the domain erasure

    The facts about one stack entry ([PCUICPosition.stack_entry]) used by
    the commutation of the extended reduction with parallel eta: a hole is
    smaller than its frame ([size_fill_hole]); the frames of an erased term
    are erased, except a lambda domain ([erase_fill_hole], [erased_fill_hole]);
    the parallel reducts of a frame are frames, unless it is the body of an
    eta-redex ([peta_fill_hole_inv]); the erased system is a congruence for
    erased frames ([xers_fill_hole]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICCases PCUICSize
     PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewEvar EtaDefs EtaBasic EtaConfl EtaCommutePeta.
Import ListNotations.

Set Default Goal Selector "!".

Lemma map_app_cons_id {A} (f : A -> A) l1 x l2 :
  map f (l1 ++ x :: l2) = l1 ++ x :: l2 -> [× map f l1 = l1, f x = x & map f l2 = l2].
Proof. by elim: l1 => [|y l1 ih] /= [e1 e2]; [|case: (ih e2) => -> -> ->]; rw ?e1. Qed.

Definition get_arr (t : term) : option (array_model term) :=
  match t with
  | tPrim (existT _ (primArrayModel a)) => Some a
  | _ => None
  end.

(** The stack entry of a lambda domain. *)
Definition is_lam_ty (se : stack_entry) : bool :=
  match se with Lambda_ty _ _ => true | _ => false end.

Lemma erase_fill_hole x se y : erased (fill_hole x se) -> is_lam_ty se = false ->
  erase_dom (fill_hole y se) = fill_hole (erase_dom y) se.
Proof.
  rw /erased; case: se => //=.
  all: try by intros; match goal with H : _ = _ |- _ => injection H end; intros; congruence.
  1,2: move=> [[m1 [na b ra|na ty ra]] m2] idx /= [] /(map_app_cons_id _ m1) [e1 ed e2] _;
    rw map_app /= e1 e2; move: ed; rw /erase_def /= => -[]; intros; congruence.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs; rw /map_predicate /= => -[].
    + move=> eci /(map_app_cons_id _ p1) [e1 _ e2] eret ec ebrs _.
      rw map_app /= e1 e2; congruence.
    + intros; congruence.
  - move=> ci p c [[b1 [bc]] b2]; rw /map_branches /=.
    move=> -[eci ep ec /(map_app_cons_id _ b1) [e1 eb e2]] _.
    rw map_app /= e1 e2; move: eb; rw /map_branch /= => -[]; intros; congruence.
  - cbn; move=> l l0 d /(f_equal get_arr) /= -[]; rw /map_array_model /=.
    by move=> _ -> ->.
  - cbn; move=> l l0 d /(f_equal get_arr) /= -[]; rw /map_array_model /=.
    by move=> -> _ ->.
  - cbn; move=> l bef aft d ty /(f_equal get_arr) /= -[]; rw /map_array_model /=.
    by move=> -> -> /(map_app_cons_id _ bef) [e1 _ e2] _; rw map_app /= e1 e2.
Qed.

Lemma fill_hole_inj a b se : fill_hole a se = fill_hole b se -> a = b.
Proof.
  case: se => /=; try by move=> *; congruence.
  1,2: by move=> [[m1 [na bo ra|na ty ra]] m2] idx /= [] /app_inv_head [].
  - by move=> ci [p1 p2 u ctx ret|pars u ctx] c brs /= [] // /app_inv_head [].
  - by move=> ci p c [[b1 [bc]] b2] /= [] /app_inv_head [].
  - by move=> l l0 d /(f_equal get_arr) [].
  - by move=> l l0 d /(f_equal get_arr) [].
  - by move=> l bef aft d ty /(f_equal get_arr) [] /app_inv_head [].
Qed.

Lemma erased_fill_hole x se : erased (fill_hole x se) -> is_lam_ty se = false -> erased x.
Proof.
  move=> h hl; have := erase_fill_hole _ _ x h hl; rw h => /esym; exact: fill_hole_inj.
Qed.

(** ** Sizes *)

Lemma size_fill_hole t se : size t < size (fill_hole t se).
Proof.
  case: se => /=; try lia.
  1,2: move=> [[m1 [na bo ra|na ty ra]] m2] _ /=;
    by rw /mfixpoint_size list_size_app /= /def_size /=; lia.
  - move=> _ [p1 p2 u ctx ret|pars u ctx] c brs; rw /predicate_size /= ?list_size_app /=; lia.
  - move=> _ p c [[b1 [bc]] b2]; rw list_size_app /= /branch_size /=; lia.
  - by move=> *; cbn; lia.
  - by move=> *; cbn; lia.
  - by move=> *; cbn; rw list_size_app /=; lia.
Qed.

(** ** The parallel reducts of a frame *)

Lemma All2_app_cons_inv {A B} (P : A -> B -> Type) l1 x l2 l' :
  All2 P (l1 ++ x :: l2) l' ->
  ∑ l1' x' l2', [× l' = l1' ++ x' :: l2', All2 P l1 l1', P x x' & All2 P l2 l2'].
Proof.
  elim: l1 l' => [|y l1 ih] l' /= h.
  - inversion h as [|? x' ? l2' hx hl]; subst.
    by exists [], x', l2'.
  - inversion h as [|? y' ? l'' hy hl]; subst.
    have [l1' [x' [l2' [-> h1 hx h2]]]] := ih _ hl.
    by exists (y' :: l1'), x', l2'; split => //; constructor.
Qed.

Lemma peta_array_inv arr t :
  peta (tPrim (primArray; primArrayModel arr)) t ->
  ∑ arr', (t = tPrim (primArray; primArrayModel arr')) ×
    [× arr.(array_universe) = arr'.(array_universe),
       peta arr.(array_default) arr'.(array_default),
       peta arr.(array_type) arr'.(array_type) &
       All2 peta arr.(array_value) arr'.(array_value)].
Proof.
  move=> /peta_tPrim_inv [p' [-> h]].
  depelim h.
  by exists a'; split.
Qed.

(** A parallel reduct of a frame is a frame, unless the frame is the
    body of an eta-redex, contracted. Not for a lambda domain: the domain
    of a contracted eta-redex disappears. *)
Lemma peta_fill_hole_inv t1 se v :
  noevar (fill_hole t1 se) -> is_lam_ty se = false -> peta (fill_hole t1 se) v ->
  (∑ na A g, [× se = Lambda_bd na A, t1 = tApp (lift0 1 g) (tRel 0) & peta g v]) +
  ∑ v1 se', [× v = fill_hole v1 se', peta t1 v1,
    (forall x y, peta x y -> peta (fill_hole x se) (fill_hole y se')),
    peta_ctx (stack_entry_context se) (stack_entry_context se') &
    is_lam_ty se' = false].
Proof.
  have hr := peta_refl.
  case: se => /=.
  - move=> a _ _ /peta_tApp_inv [f' [a' [-> hf ha]]].
    right; exists f', (App_l a'); split => //=.
    by move=> x y h; apply: peta_app.
  - move=> f _ _ /peta_tApp_inv [f' [a' [-> hf ha]]].
    right; exists a', (App_r f'); split => //=.
    by move=> x y h; apply: peta_app.
  - move=> mfix idx args _ _ /peta_tApp_inv [f' [a' [-> hf ha]]].
    right; exists a', (App_r f'); split => //=.
    by move=> x y h; apply: peta_app.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx /= _ _ /peta_tFix_inv [mfix' [-> a]].
    all: have [m1' [[na' ty' bo' ra'] [m2' [-> h1 [h [hb [/= e1 e2]]] h3]]]] :=
      All2_app_cons_inv _ _ _ _ _ a; subst na' ra'.
    + right; exists ty', (Fix (m1', def_hole_type na bo' ra, m2') idx); split => //=.
      move=> x y hxy; apply: peta_fix; apply: All2_app => //.
      by constructor => //; split => //; split.
    + right; exists bo', (Fix (m1', def_hole_body na ty' ra, m2') idx); split => //=.
      * move=> x y hxy; apply: peta_fix; apply: All2_app => //.
        by constructor => //; split => //; split.
      * apply: peta_ctx_fix_context_alt.
        by rw !length_app /= !length_map (All2_length h1) (All2_length h3).
  - move=> mfix idx args _ _ /peta_tApp_inv [f' [a' [-> hf ha]]].
    right; exists a', (App_r f'); split => //=.
    by move=> x y h; apply: peta_app.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx /= _ _ /peta_tCoFix_inv [mfix' [-> a]].
    all: have [m1' [[na' ty' bo' ra'] [m2' [-> h1 [h [hb [/= e1 e2]]] h3]]]] :=
      All2_app_cons_inv _ _ _ _ _ a; subst na' ra'.
    + right; exists ty', (CoFix (m1', def_hole_type na bo' ra, m2') idx); split => //=.
      move=> x y hxy; apply: peta_cofix; apply: All2_app => //.
      by constructor => //; split => //; split.
    + right; exists bo', (CoFix (m1', def_hole_body na ty' ra, m2') idx); split => //=.
      * move=> x y hxy; apply: peta_cofix; apply: All2_app => //.
        by constructor => //; split => //; split.
      * apply: peta_ctx_fix_context_alt.
        by rw !length_app /= !length_map (All2_length h1) (All2_length h3).
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs hn _
      /peta_tCase_inv [[pars' u' ctx' ret'] [c' [brs' [-> /= hp [eu ectx] [hret hc] hbrs]]]].
    all: subst u' ctx'.
    + have [p1' [x' [p2' [-> h1 hx h2]]]] := All2_app_cons_inv _ _ _ _ _ hp.
      right; exists x', (Case_pred ci (pred_hole_params p1' p2' u ctx ret') c' brs').
      split => //=.
      move=> x y hxy; apply: peta_case => //=.
      by apply: All2_app => //; constructor.
    + right; exists ret', (Case_pred ci (pred_hole_return pars' u ctx) c' brs').
      split => //=.
      * by move=> x y hxy; apply: peta_case.
      * apply: peta_ctx_inst_case_context => //.
        by move: hn => /andP[/andP[/andP[/andP[_ h] _] _] _].
  - move=> ci p brs _ _ /peta_tCase_inv [p' [c' [brs' [-> hp [eu ectx] [hret hc] hbrs]]]].
    right; exists c', (Case_discr ci p' brs'); split => //=.
    by move=> x y hxy; apply: peta_case.
  - move=> ci p c [[b1 [bc]] b2] hn _
      /peta_tCase_inv [p' [c' [brs' [-> hp [eu ectx] [hret hc] hbrs]]]].
    have [b1' [[bc' bb'] [b2' [-> h1 [/= ebc hb] h2]]]] := All2_app_cons_inv _ _ _ _ _ hbrs.
    subst bc'.
    right; exists bb', (Case_branch ci p' c' (b1', branch_hole_body bc, b2')); split => //=.
    + move=> x y hxy; apply: peta_case => //=.
      by apply: All2_app => //; constructor.
    + rw -eu; apply: peta_ctx_inst_case_context => //.
      move: hn => /= /andP[_]; rw forallb_app /= => /andP[_ /andP[/andP[h _] _]]; exact: h.
  - move=> p _ _ /peta_tProj_inv [c' [-> h]].
    right; exists c', (Proj p); split => //=.
    by move=> x y hxy; apply: peta_proj.
  - move=> na B _ _ /peta_tProd_inv [A' [B' [-> hA hB]]].
    right; exists A', (Prod_l na B'); split => //=.
    by move=> x y hxy; apply: peta_prod.
  - move=> na A _ _ /peta_tProd_inv [A' [B' [-> hA hB]]].
    right; exists B', (Prod_r na A'); split => //=.
    + by move=> x y hxy; apply: peta_prod.
    + by repeat constructor.
  - by [].
  - move=> na A _ _ /peta_tLambda_inv [[A' [b' [-> hA hb]]]|[g [-> hg]]].
    + right; exists b', (Lambda_bd na A'); split => //=.
      * by move=> x y hxy; apply: peta_lambda.
      * by repeat constructor.
    + by left; exists na, A, g.
  - move=> na B u _ _ /peta_tLetIn_inv [d' [B' [u' [-> hd hB hu]]]].
    right; exists d', (LetIn_bd na B' u'); split => //=.
    by move=> x y hxy; apply: peta_letin.
  - move=> na b u _ _ /peta_tLetIn_inv [d' [B' [u' [-> hd hB hu]]]].
    right; exists B', (LetIn_ty na d' u'); split => //=.
    by move=> x y hxy; apply: peta_letin.
  - move=> na b B _ _ /peta_tLetIn_inv [d' [B' [u' [-> hd hB hu]]]].
    right; exists u', (LetIn_in na d' B'); split => //=.
    + by move=> x y hxy; apply: peta_letin.
    + by repeat constructor.
  - move=> l l0 def _ _ /peta_array_inv [[l' ty' def' l0'] [-> /= [<- hd ht hv]]].
    right; exists ty', (PrimArray_ty l l0' def'); split => //=.
    by move=> x y hxy; apply: peta_prim; constructor.
  - move=> l l0 ty _ _ /peta_array_inv [[l' ty' def' l0'] [-> /= [<- hd ht hv]]].
    right; exists def', (PrimArray_def l l0' ty'); split => //=.
    by move=> x y hxy; apply: peta_prim; constructor.
  - move=> l bef aft def ty _ _ /peta_array_inv [[l' ty' def' l0'] [-> /= [<- hd ht hv]]].
    have [bef' [x' [aft' [-> h1 hx h2]]]] := All2_app_cons_inv _ _ _ _ _ hv.
    right; exists x', (PrimArray_val l bef' aft' def' ty'); split => //=.
    move=> x y hxy; apply: peta_prim; constructor => //=.
    by apply: All2_app => //; constructor.
Qed.

(** ** The erased system under a frame *)

Section Xers.
Context {R : rew_rules}.

Lemma xers_fill_hole (Σ : global_env) Δ se x y :
  (forall z, erase_dom (fill_hole z se) = fill_hole (erase_dom z) se) ->
  xers Σ (Δ ,,, stack_entry_context se) x y -> xers Σ Δ (fill_hole x se) (fill_hole y se).
Proof.
  move=> he; elim=> [a b [u0 [hr ->]]|a|a b c _ ih1 _ ih2].
  - apply: rt_step; exists (fill_hole u0 se); split; last by rw he.
    apply: (@red1x_ctx (rew_rules_plus R) Σ Δ [se]).
    by rw /stack_context /= app_nil_r.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

End Xers.
