(** * Eta commutation (2): strengthening of the extended reduction

    A step of the extended reduction with the auxiliary rules
    ([EtaDefs.red1xp]) from a lifted term is, up to the domain erasure,
    the lift of a step of the term ([red1xp_strengthen]). Up to the
    erasure only: an auxiliary rule [t ⇝ λy:D. r] has an arbitrary
    domain [D], which may use the variables removed by the
    strengthening. The terms are scoped as far as [on_free_vars xpredT]
    goes (the contexts of a [tCase] are closed by its parameters):
    otherwise [lift], which leaves these contexts unchanged, does not
    commute with the reduction in a return clause or a branch.

    The proof is by induction on the step ([EtaCommuteView.red1x_rect_se]):
    - MetaRocq's head steps: by MetaRocq's [red1_rename] with
      [unlift_renaming] (BDStrengthening.v), the reduct being free of the
      removed variables ([red1_on_free_vars]); a variable by hand;
    - rule steps: [rr_inst] and [rr_on_free_vars]; auxiliary rules by
      induction on [eta_rule];
    - a step under a stack frame: the frame of a lifted term is a lifted
      frame ([lift_fill_hole_inv], [ConvEtaWeak.lift_stack_entry]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICSigmaCalculus PCUICRenameDef PCUICRenameConv PCUICOnFreeVars PCUICOnFreeVarsConv
     PCUICClosedTyp PCUICTyping PCUICReduction PCUICPosition PCUICCases PCUICWeakeningConv
     BDStrengthening.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar ConvEtaWeak EtaDefs EtaBasic EtaCommuteView.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Frames of lifted terms *)

Lemma map_eq_split {A B} (f : A -> B) l l1 x l2 :
  map f l = l1 ++ x :: l2 ->
  ∑ l1' x' l2', [× l = l1' ++ x' :: l2', l1 = map f l1', x = f x' & l2 = map f l2'].
Proof.
  elim: l1 l => [|y l1 ih] [|z l] //= [e1 e2].
  - by exists [], z, l; subst.
  - have [l1' [x' [l2' [-> -> -> ->]]]] := ih _ e2.
    by exists (z :: l1'), x', l2'; subst.
Qed.

Definition get_arr (t : term) : option (array_model term) :=
  match t with
  | tPrim (existT _ (primArrayModel a)) => Some a
  | _ => None
  end.

Lemma lift_tPrim_arr_inv n k a s :
  tPrim (primArray; primArrayModel a) = lift n k s ->
  ∑ a0, (s = tPrim (primArray; primArrayModel a0)) × (a = map_array_model (lift n k) a0).
Proof.
  case: s => // -[tg m] /= e.
  have := f_equal get_arr e; case: m e => //= a0 e [->].
  by exists a0.
Qed.

Lemma lift_mfix_hole_inv n k mh t0 m :
  fill_mfix_hole mh t0 = map (map_def (lift n k) (lift n (#|m| + k))) m ->
  ∑ mh0 s0, [× m = fill_mfix_hole mh0 s0,
    t0 = lift n (#|mfix_hole_context mh0| + k) s0 & mh = lift_mfix_hole n k mh0].
Proof.
  case: mh => [[m1 dh] m2] /= e.
  have [m1' [d' [m2' [em e1 ed e2]]]] := map_eq_split _ _ _ _ _ (esym e); clear e.
  subst m1 m2 m; rw length_app /=.
  case: d' ed => [na ty b ra]; case: dh => [na0 b0 ra0|na0 ty0 ra0] /= [-> -> -> ->].
  - exists (m1', def_hole_type na b ra, m2'), ty; split => //=.
    by rw length_app.
  - exists (m1', def_hole_body na ty ra, m2'), b; split => //=.
    by rw length_fix_context_alt !length_app /= !length_map.
Qed.

Lemma lift_fill_hole_inv n k t0 se s :
  fill_hole t0 se = lift n k s ->
  ∑ se0 s0, [× s = fill_hole s0 se0, t0 = lift n (#|stack_entry_context se0| + k) s0,
    stack_entry_context se = stack_entry_context (lift_stack_entry n k se0) &
    forall x, fill_hole x se = fill_hole x (lift_stack_entry n k se0)].
Proof.
  case: se => [v|u|mfix idx args|mh idx|mfix idx args|mh idx|ci ph c brs|ci p brs|ci p c bh|pr
    |na B|na A|na b|na A|na B t|na b t|na b B|l v def|l v ty|l bef aft def ty] /=.
  - by case: s => //= f a [-> ->]; exists (App_l a), f.
  - by case: s => //= f a [-> ->]; exists (App_r f), a.
  - case: s => //= f a [ef ->]; exists (App_r f), a; split => //= x; by rw ef.
  - case: s => //= m idx0 [e ->].
    have [mh0 [s0 [-> -> ->]]] := lift_mfix_hole_inv _ _ _ _ _ e.
    by exists (Fix mh0 idx0), s0.
  - case: s => //= f a [ef ->]; exists (App_r f), a; split => //= x; by rw ef.
  - case: s => //= m idx0 [e ->].
    have [mh0 [s0 [-> -> ->]]] := lift_mfix_hole_inv _ _ _ _ _ e.
    by exists (CoFix mh0 idx0), s0.
  - case: s => //= ci0 [pars0 u0 ctx0 ret0] c0 brs0 [<- ep -> ->].
    case: ph ep => [p1 p2 u ctx ret|pars u ctx] /= [e1 -> -> ->].
    + have [l1 [x [l2 [-> -> -> ->]]]] := map_eq_split _ _ _ _ _ (esym e1).
      by exists (Case_pred ci (pred_hole_params l1 l2 u0 ctx0 ret0) c0 brs0), x.
    + subst pars.
      exists (Case_pred ci (pred_hole_return pars0 u0 ctx0) c0 brs0), ret0; split => //=.
      by rw inst_case_context_length.
  - by case: s => //= ci0 p0 c0 brs0 [-> -> -> ->]; exists (Case_discr ci0 p0 brs0), c0.
  - case: s => //= ci0 p0 c0 brs0 [-> -> -> e].
    case: bh e => [[b1 [bctx]] b2] /= e.
    have [l1 [[bc0 bb0] [l2 [-> -> ex ->]]]] := map_eq_split _ _ _ _ _ (esym e).
    move: ex; rw /map_branch_k /= => -[-> ->].
    exists (Case_branch ci0 p0 c0 (l1, branch_hole_body bc0, l2)), bb0; split => //=.
    by rw inst_case_context_length.
  - by case: s => //= pr0 c0 [-> ->]; exists (Proj pr0), c0.
  - by case: s => //= na0 A0 B0 [-> -> ->]; exists (Prod_l na0 B0), A0.
  - by case: s => //= na0 A0 B0 [-> -> ->]; exists (Prod_r na0 A0), B0.
  - by case: s => //= na0 A0 B0 [-> -> ->]; exists (Lambda_ty na0 B0), A0.
  - by case: s => //= na0 A0 B0 [-> -> ->]; exists (Lambda_bd na0 A0), B0.
  - by case: s => //= na0 d0 A0 B0 [-> -> -> ->]; exists (LetIn_bd na0 A0 B0), d0.
  - by case: s => //= na0 d0 A0 B0 [-> -> -> ->]; exists (LetIn_ty na0 d0 B0), A0.
  - by case: s => //= na0 d0 A0 B0 [-> -> -> ->]; exists (LetIn_in na0 d0 A0), B0.
  - move=> /lift_tPrim_arr_inv [[u0 ty0 d0 v0] [-> /= [-> -> -> ->]]].
    by exists (PrimArray_ty u0 v0 d0), ty0.
  - move=> /lift_tPrim_arr_inv [[u0 ty0 d0 v0] [-> /= [-> -> -> ->]]].
    by exists (PrimArray_def u0 v0 ty0), d0.
  - move=> /lift_tPrim_arr_inv [[u0 ty0 d0 v0] [-> /= [-> -> -> e]]].
    have [l1 [x [l2 [-> -> -> ->]]]] := map_eq_split _ _ _ _ _ (esym e).
    by exists (PrimArray_val u0 l1 l2 d0 ty0), x.
Qed.


(** ** Erasure and frames *)

Lemma erase_fill_hole_idem x se :
  erase_dom (fill_hole (erase_dom x) se) = erase_dom (fill_hole x se).
Proof.
  case: se => /=; intros; rw ?erase_dom_idem //.
  all: try by case: mfix => [[m1 [na b ra|na ty ra]] m2]; rw /= !map_app /= /erase_def /=
    erase_dom_idem.
  all: cbn; rw ?map_app /= ?erase_dom_idem //.
  1: by case: p => [p1 p2 u ctx ret|pars u ctx]; rw /map_predicate /= ?map_app /= ?erase_dom_idem.
  1: case: brs => [[b1 [bc]] b2]; rw /map_branches /fill_branches_hole !map_app /=.
  1: by rw /map_branch /= erase_dom_idem.
  all: rw /map_array_model /mapu_array_model /= ?map_app /= ?erase_dom_idem //.
Qed.

Lemma noevar_fill_hole t se : noevar (fill_hole t se) -> noevar t.
Proof.
  case: se => /=; intros; rw ?noevar_mkApps /= in H; rtoProp => //.
  1,2: case: mfix H => [[m1 [na b ra|na ty ra]] m2] /=; rw forallb_app /= /test_def /= => H;
    rtoProp => //.
  - by case: p H H2 H3 => [p1 p2 u ctx ret|pars u ctx] /=; rw ?forallb_app /= => H H2 _; rtoProp.
  - by case: brs H0 => [[b1 [bc]] b2] /=; rw forallb_app /= => H0; rtoProp.
  - by move: H0; rw forallb_app /= => /andP[_ /andP[]].
Qed.

(** ** Free variables *)

Lemma lift_unlift_id n k u :
  on_free_vars (strengthenP k n xpredT) u -> lift n k (unlift n k u) = u.
Proof.
  move=> h; rw lift_rename /unlift rename_compose (rename_ext_cond _ _ id _ _ h).
  - move=> i; rw /strengthenP /lift_renaming /unlift_renaming /=.
    case: (Nat.ltb_spec i k) => hi /=.
    + by move=> _; case: (Nat.leb_spec k i) => //; lia.
    + case: (Nat.ltb_spec i (k + n)) => // h1 _; case: (Nat.leb_spec k (i - n)) => h2; lia.
  - exact: rename_ren_id.
Qed.

Lemma on_free_vars_xpredT_lift n k t :
  on_free_vars xpredT t -> on_free_vars xpredT (lift n k t).
Proof.
  move=> h; apply: on_free_vars_impl (_ : on_free_vars (strengthenP k n xpredT) _).
  - by [].
  - by rw on_free_vars_lift.
Qed.

Section Str.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

(** ** Rule steps *)

Lemma rew_step_lift_inv (Σ : global_env) n k t u :
  rew_step Σ (lift n k t) u -> on_free_vars xpredT t ->
  ∑ u', rew_step Σ t u' × u = lift n k u'.
Proof.
  move=> h ht.
  have hu : on_free_vars (strengthenP k n xpredT) u.
  { by apply: (rr_on_free_vars HR _ _ _ _ h); rw on_free_vars_lift. }
  exists (unlift n k u); split; last by rw lift_unlift_id.
  have := rr_inst HR _ (ren (unlift_renaming n k)) _ _ h.
  rw -(rename_inst (unlift_renaming n k) (lift n k t)) -(rename_inst (unlift_renaming n k) u).
  by rw -/(unlift n k (lift n k t)) lift_unlift_term.
Qed.

Lemma eta_rule_lift_inv (Σ : global_env) n k t r :
  eta_rule Σ (lift n k t) r -> on_free_vars xpredT t ->
  ∑ r', eta_rule Σ t r' × erase_dom r = lift n k (erase_dom r').
Proof.
  have e k' t' :
    tApp (lift0 1 (lift n k' t')) (tRel 0) = lift n (S k') (tApp (lift0 1 t') (tRel 0)).
  { rw (permute_lift t' n k' 1 0); [lia|by rw Nat.add_1_r]. }
  have ho t' : on_free_vars xpredT t' -> on_free_vars xpredT (tApp (lift0 1 t') (tRel 0)).
  { by move=> h /=; rw (on_free_vars_xpredT_lift _ _ _ h). }
  move E: (lift n k t) => s h; elim: h t k E => {s r} [na D s r hr|na D s r _ ih] t k E ht.
  all: subst s.
  - move: hr; rw e => /rew_step_lift_inv /(_ (ho _ ht)) [r' [hr ->]].
    exists (tLambda na eta_dom r'); split; first exact: er_rule.
    by rw /= erase_dom_lift.
  - move: ih; rw e => /(_ _ _ erefl (ho _ ht)) [r' [hr er]].
    exists (tLambda na eta_dom r'); split; first exact: er_eta.
    by rw /= er.
Qed.

(** ** Head steps *)

Lemma head1_ctx (Σ : global_env) Γ Δ t u :
  head1 Σ Γ t u -> (∑ i, t = tRel i) + head1 Σ Δ t u.
Proof.
  case=> *; try by right; econstructor; eauto.
  by left; eexists.
Qed.

Lemma head1_strengthen (Σ : global_env) {wfΣ : wf Σ} Γ Γ' Γ'' t u :
  head1 Σ (Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Γ'') (lift #|Γ'| #|Γ''| t) u ->
  on_free_vars xpredT t ->
  ∑ u', red1 Σ (Γ ,,, Γ'') t u' × u = lift #|Γ'| #|Γ''| u'.
Proof.
  move=> h ht.
  case: (head1_ctx _ _ [] _ _ h) => [[i ei]|h0].
  2: { have hu : on_free_vars (strengthenP #|Γ''| #|Γ'| xpredT) u.
       { apply: (red1_on_free_vars (Σ := (Σ, Monomorphic_ctx)) (head1_red1 _ _ _ _ h0)) => //.
         by rw on_free_vars_lift. }
       exists (unlift #|Γ'| #|Γ''| u); split; last by rw lift_unlift_id.
       have := red1_rename _ Σ _ _ _ _ _ wfΣ (urenaming_strengthen xpredT Γ Γ' Γ'') _
         (head1_red1 _ _ _ _ h).
       rw -/(unlift _ _ (lift _ _ t)) lift_unlift_term; apply.
       by rw on_free_vars_lift. }
  (* a variable: by hand *)
  case: t ei h ht => // j /= [ei] h _.
  move E: (tRel _) h => t0 h; case: h E => // [i0 body hb [ei0]|mfix idx args narg fn _ _ E];
    last by move: E => /(f_equal decompose_app); rw decompose_app_mkApps.
  subst i0; clear ei.
  case hj: (#|Γ''| <=? j) hb => hb.
  - move/Nat.leb_le: hj => hj.
    rw nth_error_app_context_ge in hb; first by rw lift_context_length; lia.
    rw lift_context_length nth_error_app_context_ge in hb; first lia.
    have e : (#|Γ'| + j - #|Γ''| - #|Γ'| = j - #|Γ''|)%nat by lia.
    rw e in hb; exists (lift0 (S j) body); split.
    + by apply: red_rel; rw nth_error_app_context_ge.
    + rw simpl_lift; [lia|lia|].
      by have -> : (#|Γ'| + S j = S (#|Γ'| + j))%nat by lia.
  - move/Nat.leb_gt: hj => hj.
    rw nth_error_app_context_lt ?lift_context_length // nth_error_lift_context_eq in hb.
    case E: (nth_error Γ'' j) hb => [[na [b|] ty]|] //= [<-].
    exists (lift0 (S j) b); split.
    + by apply: red_rel; rw nth_error_app_context_lt // E.
    + rw (permute_lift b _ _ _ 0); first lia.
      congr lift; lia.
Qed.

(** ** The strengthening *)

Lemma red1xp_strengthen (Σ : global_env) {wfΣ : wf Σ} Γf s u :
  red1xp Σ Γf s u -> forall Γ Γ' Γ'' t,
  Γf = Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Γ'' -> s = lift #|Γ'| #|Γ''| t ->
  on_free_vars xpredT t -> noevar t ->
  ∑ u', red1xp Σ (Γ ,,, Γ'') t u' × erase_dom u = lift #|Γ'| #|Γ''| (erase_dom u').
Proof.
  move=> h; move: Γf s u h.
  apply: (red1x_rect_se (R := rew_rules_plus R) Σ (fun Γf s u => forall Γ Γ' Γ'' t,
    Γf = Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Γ'' -> s = lift #|Γ'| #|Γ''| t ->
    on_free_vars xpredT t -> noevar t ->
    ∑ u', red1xp Σ (Γ ,,, Γ'') t u' × erase_dom u = lift #|Γ'| #|Γ''| (erase_dom u'))).
  - move=> Γf s u h Γ Γ' Γ'' t e1 e2 ht _; subst Γf s.
    have [u' [hr ->]] := head1_strengthen (wfΣ := wfΣ) Σ Γ Γ' Γ'' t u h ht.
    exists u'; split; first exact: red1x_red1.
    exact: erase_dom_lift.
  - move=> Γf s u [hr|hr] Γ Γ' Γ'' t _ e2 ht _; subst s.
    + have [u' [hr' ->]] := rew_step_lift_inv _ _ _ _ _ hr ht.
      exists u'; split; first by apply: red1x_rew; left.
      exact: erase_dom_lift.
    + have [u' [hr' ->]] := eta_rule_lift_inv _ _ _ _ _ hr ht.
      by exists u'; split; first by apply: red1x_rew; right.
  - by move=> Γf ev l l' _ Γ Γ' Γ'' [] //.
  - move=> Γf se t0 u0 _ ih Γ Γ' Γ'' t e1 e2 ht hn; subst Γf.
    have [se0 [s0 [e3 e4 ectx efill]]] := lift_fill_hole_inv _ _ _ _ _ e2; subst t.
    have [hs0 _ hlc] := on_free_vars_fill_hole _ _ _ ht.
    have hs0' : on_free_vars xpredT s0 by move: hs0; apply: on_free_vars_impl.
    have ec : Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Γ'' ,,, stack_entry_context se =
      Γ ,,, Γ' ,,, lift_context #|Γ'| 0 (Γ'' ,,, stack_entry_context se0).
    { by rw ectx hlc lift_context_app app_context_assoc Nat.add_0_r. }
    have e5 : t0 = lift #|Γ'| #|Γ'' ,,, stack_entry_context se0| s0
      by rw e4 app_context_length.
    have [u0' [hr eu]] := ih _ _ _ s0 ec e5 hs0' (noevar_fill_hole _ _ hn).
    exists (fill_hole u0' se0); split.
    + apply: (@red1x_ctx (rew_rules_plus R) Σ _ [se0]).
      by move: hr; rw /stack_context /= app_nil_r app_context_assoc.
    + rw -erase_fill_hole_idem eu efill app_context_length -lift_fill_hole.
      by rw erase_dom_lift erase_fill_hole_idem.
Qed.

End Str.
