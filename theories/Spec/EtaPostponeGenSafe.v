(** * Eta postponement with auxiliary rules: virtual reducts are safe

    [vr_safe_all_proof]: a
    virtual reduct [M̃] of a term [M] typed in a context [Δ'] with the
    let-bodies of [Δ] is [safe_all]. By induction on [vr]
    ([vr_safe_gen]): the reduct [M0] of a node is typed (subject
    reduction), so are its children ([EtaSafeTyped.welltyped_x_fill]). A
    lambda of [M̃] at a principal position comes from a lambda or a term
    with an auxiliary rule, whose types reduce to products
    ([vr_lambda_prod]); an application node is gathered as a spine of
    [M0] ([vr_gather]). Inside a region [λy. r̃] of [m], [m] has a
    product type [Π y:D. B] ([re_aux_prod]), so [r'], a reduct of [m y],
    is typed in [Δ' ,, vass y D]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICReduction PCUICPosition PCUICCases PCUICRedTypeIrrelevance.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaProved RewMetaSRAll EtaDefs EtaSafe
     EtaSafeTyped EtaPostponeGen.
Import ListNotations.

Set Default Goal Selector "!".

Abbreviation pres := (All2_fold (fun _ _ => pres_let_bodies)).

Lemma pres_app Δ Δ' X : pres Δ Δ' -> pres (Δ ,,, X) (Δ' ,,, X).
Proof.
move=> h; elim: X => [|[na [b|] ty] X ih] //=; constructor => //.
Qed.

Lemma All2_forallb_split {A B} (P : A -> B -> Type) (f : B -> bool) l l' :
  All2 P l l' -> (forall l1 x l2 y, l = l1 ++ x :: l2 -> P x y -> f y) -> forallb f l'.
Proof.
elim=> [|x y l0 l0' hxy _ ih] //= h.
rw (h [] x l0 y erefl hxy) /=; apply: ih => l1 x' l2 y' e.
exact: h (x :: l1) x' l2 y' (f_equal _ e).
Qed.

Section Gather.
Context `{R : rew_rules}.

Lemma redx_mkApps_l (Σ : global_env) Γ h h' args :
  Σ ;;; Γ |- h ⇝x* h' -> Σ ;;; Γ |- mkApps h args ⇝x* mkApps h' args.
Proof.
elim: args h h' => [|a args ih] h h' hr //=.
apply: ih; exact: (redx_ctx Σ Γ [App_l a] h h' hr).
Qed.

Lemma vr_c_inv Σ Δ M M1 : vr Σ Δ M M1 -> ~~ isLambda M1 ->
  ∑ M0, Σ ;;; Δ |- M ⇝x* M0 × vrc (vr Σ) Δ M0 M1.
Proof. by case=> [*|Δ0 M0 M2 M3 hM c _]; [|exists M2]. Qed.

Lemma vr_app_inv Σ Δ M f a : vr Σ Δ M (tApp f a) ->
  ∑ f0 a0, [× Σ ;;; Δ |- M ⇝x* tApp f0 a0, vr Σ Δ f0 f & vr Σ Δ a0 a].
Proof.
move=> /vr_c_inv /(_ erefl) [M0 [hM c]].
move E: (tApp f a) c => t c; case: c E hM => // f0 f' a0 a' h1 h2 [ef ea] hM; subst.
by exists f0, a0.
Qed.

Lemma vr_prim_inv Σ Δ M p' : vr Σ Δ M (tPrim p') -> ∑ p, Σ ;;; Δ |- M ⇝x* tPrim p.
Proof.
move=> /vr_c_inv /(_ erefl) [M0 [hM c]].
move E: (tPrim p') c => t c; case: c E hM => // p p0 _ _ hM.
by exists p.
Qed.

Lemma vr_fix_inv Σ Δ M mfix' idx : vr Σ Δ M (tFix mfix' idx) ->
  ∑ mfix, Σ ;;; Δ |- M ⇝x* tFix mfix idx × All2 (fun d d' => d.(rarg) = d'.(rarg)) mfix mfix'.
Proof.
move=> /vr_c_inv /(_ erefl) [M0 [hM c]].
move E: (tFix mfix' idx) c => t c; case: c E hM => // mfix mfix1 idx' a [ef ei] hM; subst.
exists mfix; split => //.
exact: (All2_impl a (fun d d' x => x.2.2.2)).
Qed.

(** The reductions recorded along an application spine of [M̃], gathered. *)
Lemma vr_gather Σ Δ M h args : vr Σ Δ M (mkApps h args) ->
  ∑ h0 args0, [× Σ ;;; Δ |- M ⇝x* mkApps h0 args0, vr Σ Δ h0 h & All2 (vr Σ Δ) args0 args].
Proof.
elim: args h M => [|a args ih] h M /=.
- by move=> hv; exists M, []; split => //; exact: rt_refl.
- move=> /ih [h1 [args1 [hr hv ha]]].
  have [f0 [a0 [hr' hf ha']]] := vr_app_inv _ _ _ _ _ hv.
  exists f0, (a0 :: args1); split => //; last by constructor.
  apply: rt_trans hr _; exact: redx_mkApps_l hr'.
Qed.

End Gather.

Section Safe.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HT : rew_rules_typed R)
  (HE : rew_rules_eta R).

Let SR : rew_sr R := rew_sr_proof MB HT.

(** A lambda of [M̃] comes from a term whose types all reduce to
    products. *)
Lemma vr_lambda_prod (Σ : global_env_ext) {wfΣ : wf Σ} Δ Δ' c c' : rew_env Σ -> pres Δ Δ' ->
  vr Σ Δ c c' -> isLambda c' ->
  forall C, Σ ;;; Δ' |-x c : C -> ∑ na A B, Σ ;;; Δ' |- C ⇝x* tProd na A B.
Proof.
move=> hE hp hv hl C hc.
case: hv hl hc hp => {Δ c c'}.
- move=> Δ M m u r' r hM ha _ _ _ hc hp.
  have hm := rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE hc
    (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp hM).
  exact: re_aux_prod HE Σ _ _ _ _ wfΣ hE hm ha.
- move=> Δ M M0 M1 hM c hl hc hp.
  have hm := rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE hc
    (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp hM).
  case: c hl hm => // na A A' b b' _ _ _ hm.
  have [B [_ _ hcum]] := rmb_inversion_Lambda MB Σ _ _ _ _ _ hE hm.
  have [na' [A1 [B1 [hr _ _ _]]]] := rmb_Prod_l_inv MB Σ _ _ _ _ _ _ hE hcum.
  by exists na', A1, B1.
Qed.

(** An application node of [M̃]: no applied literal, no lambda as the
    recursive argument of a fixpoint. *)
Lemma vr_app_safe_here (Σ : global_env_ext) {wfΣ : wf Σ} Δ Δ' M T f a : rew_env Σ ->
  pres Δ Δ' -> Σ ;;; Δ' |-x M : T -> vr Σ Δ M (tApp f a) -> safe_here (tApp f a).
Proof.
move=> hE hp hM hv.
have red : forall M', Σ ;;; Δ |- M ⇝x* M' -> Σ ;;; Δ' |-x M' : T.
{ move=> M' hr; apply: (rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE hM).
  exact: rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp hr. }
have hprim : forall p, f <> tPrim p.
{ move=> p' ef; subst f.
  have [f0 [a0 [hr hf _]]] := vr_app_inv _ _ _ _ _ hv.
  have [p hp0] := vr_prim_inv _ _ _ _ hf.
  have ht := red _ (rt_trans _ _ _ _ hr (redx_mkApps_l Σ Δ _ _ [a0] hp0)).
  have := typed_app_safe_here MB HE Σ (wfΣ := wfΣ) _ (tPrim p) a0 _ hE ht.
  by rw /safe_here. }
have hfix : forall mfix idx args,
    decompose_app (tApp f a) = (tFix mfix idx, args) -> fix_rec_arg_ok mfix idx args.
{ move=> mfix idx args /decompose_app_inv e; rw e in hv.
  have [h0 [args0 [hr hh ha]]] := vr_gather _ _ _ _ _ hv.
  have [mfix0 [hr' hm]] := vr_fix_inv _ _ _ _ _ hh.
  have ht := red _ (rt_trans _ _ _ _ hr (redx_mkApps_l Σ Δ _ _ args0 hr')).
  rw /fix_rec_arg_ok; case ed: (nth_error mfix idx) => [d|] //.
  case ea: (nth_error args (rarg d)) => [a'|] //; apply/negP => hl.
  have [d0 [ed0 er]] := All2_nth_error_Some_r _ _ hm ed.
  have [a0 [ea0 hva]] := All2_nth_error_Some_r _ _ ha ea.
  rw -er in ea0.
  apply: (typing_x_fix_arg_not_prod_all MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ hE ht ed0 ea0).
  exact: vr_lambda_prod hE hp hva hl. }
move: hfix hprim; rw /safe_here; case: (decompose_app (tApp f a)) => h args.
clear hv hM red => hfix hp'.
case: f hp' => *; first [
    by match goal with H : forall p, _ <> tPrim p |- _ => case: (H _ erefl) end
  | by case: h hfix => // m0 i0 /(_ m0 i0 args erefl)].
Qed.

Lemma vr_safe_gen (Σ : global_env_ext) {wfΣ : wf Σ} Δ M M1 : rew_env Σ -> vr Σ Δ M M1 ->
  forall Δ', pres Δ Δ' -> welltyped_x Σ Δ' M -> safe_all M1.
Proof.
move=> hE h.
refine (vr_rect_all Σ (fun Δ M M1 =>
  forall Δ', pres Δ Δ' -> welltyped_x Σ Δ' M -> safe_all M1) _ _ Δ M M1 h); clear Δ M M1 h.
- move=> Δ M m u r' r hM ha hr _ ih Δ' hp [T hT] /=.
  have hm := rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE hT
    (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp hM).
  have [na [D [B hTp]]] := re_aux_prod HE Σ _ _ _ _ wfΣ hE hm ha.
  have hm' := type_reduction_x (MB := MB) (SR := SR) Σ (wfΣ := wfΣ) _ _ _ _ hE hm hTp.
  have [_ [s [hs _]]] := rmb_validity MB Σ _ _ _ hE hm'.
  have [s1 [s2 [_ hB _]]] := rmb_inversion_Prod MB Σ _ _ _ _ _ hE hs.
  have hwf : wf_local_x Σ (Δ' ,, vass na D) :=
    rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ hE hB.
  have hlm := rmb_weakening MB Σ (wfΣ := wfΣ) Δ' [vass na D] m _ hE hwf hm'.
  have h0 : Σ ;;; Δ' ,, vass na D |-x tRel 0 : lift0 1 D.
  { exact: (typeg_Rel _ _ _ 0 (vass na D) hwf erefl). }
  have happ := type_App'_x (MB := MB) Σ (wfΣ := wfΣ) hE (Δ' ,, vass na D) (lift0 1 m) na
    (lift0 1 D) (lift 1 1 B) _ hlm h0.
  have hp' : pres (Δ ,, vdom) (Δ' ,, vass na D) by constructor.
  have hr' := rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE happ
    (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp' hr).
  apply: (ih _ hp'); econstructor; exact hr'.
- move=> Δ M M0 M1 hM c Δ' hp [T hT].
  have hT0 := rsr_subject_reduction SR Σ wfΣ _ _ _ _ hE hT
    (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ hp hM).
  have hv : vr Σ Δ M0 M1 := vr_c _ _ _ _ _ (rt_refl _ _) (vrc_map (fun _ _ _ x => x.1) c).
  have wt : forall se t, M0 = fill_hole t se -> welltyped_x Σ (Δ' ,,, stack_entry_context se) t.
  { by move=> se t e; apply: welltyped_x_fill; rw -e; exists T. }
  have child : forall X x y, (vr Σ (Δ ,,, X) x y × (forall Δ'', pres (Δ ,,, X) Δ'' ->
      welltyped_x Σ Δ'' x -> safe_all y)) -> welltyped_x Σ (Δ' ,,, X) x -> safe_all y.
  { by move=> X x y [_ q] w; apply: q (pres_app _ _ _ hp) w. }
  clear hM hT.
  case: c hT0 hv wt; try by [].
  + move=> na A A' B B' h1 h2 _ _ wt /=; apply/andP; split.
    * exact: (child [] _ _ h1 (wt (Prod_l na B) A erefl)).
    * exact: (child [vass na A] _ _ h2 (wt (Prod_r na A) B erefl)).
  + move=> na A A' b b' h1 h2 _ _ wt /=; apply/andP; split.
    * exact: (child [] _ _ h1 (wt (Lambda_ty na b) A erefl)).
    * exact: (child [vass na A] _ _ h2 (wt (Lambda_bd na A) b erefl)).
  + move=> na d d' A A' b b' h1 h2 h3 _ _ wt /=; apply/andP; split; first (apply/andP; split).
    * exact: (child [] _ _ h1 (wt (LetIn_bd na A b) d erefl)).
    * exact: (child [] _ _ h2 (wt (LetIn_ty na d b) A erefl)).
    * exact: (child [vdef na d A] _ _ h3 (wt (LetIn_in na d A) b erefl)).
  + move=> f f' a a' h1 h2 hT0 hv wt.
    change (safe_here (tApp f' a') && (safe_all f' && safe_all a')).
    rw (vr_app_safe_here Σ (wfΣ := wfΣ) _ _ _ _ _ _ hE hp hT0 hv) /=; apply/andP; split.
    * exact: (child [] _ _ h1 (wt (App_l a) f erefl)).
    * exact: (child [] _ _ h2 (wt (App_r f) a erefl)).
  + move=> ci p p' c c' brs brs' hpar _ _ hret hc hbrs hT0 _ wt.
    have hl : ~~ isLambda c'.
    { apply/negP => hl.
      apply: (typing_x_case_not_prod_all MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ hE hT0).
      exact: vr_lambda_prod hE hp hc.1 hl. }
    rw /= hl /=.
    apply/andP; split; first (apply/andP; split; first (apply/andP; split)).
    * apply: (All2_forallb_split _ _ _ _ hpar) => l1 x l2 y e h.
      apply: (child [] _ _ h).
      apply: (wt (Case_pred ci (pred_hole_params l1 l2 (puinst p) (pcontext p) (preturn p)) c brs) x).
      by move: e; destruct p => /= ->.
    * apply: (child _ _ _ hret).
      apply: (wt (Case_pred ci (pred_hole_return (pparams p) (puinst p) (pcontext p)) c brs)).
      by destruct p.
    * exact: (child [] _ _ hc (wt (Case_discr ci p brs) c erefl)).
    * apply: (All2_forallb_split _ (fun br => safe_all (bbody br)) _ _ hbrs) => l1 x l2 y e [_ h].
      apply: (child _ _ _ h).
      apply: (wt (Case_branch ci p c (l1, branch_hole_body (bcontext x), l2))).
      by rw e; destruct x.
  + move=> pr c c' hc hT0 _ wt.
    have hl : ~~ isLambda c'.
    { apply/negP => hl.
      apply: (typing_x_proj_not_prod_all MB Σ (wfΣ := wfΣ) _ _ _ _ hE hT0).
      exact: vr_lambda_prod hE hp hc.1 hl. }
    rw /= hl /=; exact: (child [] _ _ hc (wt (Proj pr) c erefl)).
  + move=> mfix mfix' idx a _ _ wt /=.
    apply: (All2_forallb_split _ (fun d => safe_all (dtype d) && safe_all (dbody d)) _ _ a)
      => l1 x l2 y e [h1 [h2 _]].
    apply/andP; split.
    * apply: (child [] _ _ h1).
      apply: (wt (Fix (l1, def_hole_type (dname x) (dbody x) (rarg x), l2) idx)).
      by rw e; destruct x.
    * have ec : fix_context_alt (map def_sig l1 ++ (dname x, dtype x) :: map def_sig l2) =
        fix_context mfix by rw e fix_context_fix_context_alt map_app.
      apply: (child _ _ _ h2); rw -ec.
      apply: (wt (Fix (l1, def_hole_body (dname x) (dtype x) (rarg x), l2) idx)).
      by rw e; destruct x.
  + move=> mfix mfix' idx a _ _ wt /=.
    apply: (All2_forallb_split _ (fun d => safe_all (dtype d) && safe_all (dbody d)) _ _ a)
      => l1 x l2 y e [h1 [h2 _]].
    apply/andP; split.
    * apply: (child [] _ _ h1).
      apply: (wt (CoFix (l1, def_hole_type (dname x) (dbody x) (rarg x), l2) idx)).
      by rw e; destruct x.
    * have ec : fix_context_alt (map def_sig l1 ++ (dname x, dtype x) :: map def_sig l2) =
        fix_context mfix by rw e fix_context_fix_context_alt map_app.
      apply: (child _ _ _ h2); rw -ec.
      apply: (wt (CoFix (l1, def_hole_body (dname x) (dtype x) (rarg x), l2) idx)).
      by rw e; destruct x.
  + move=> p p' o _ _ wt.
    case: o wt => //= a a' _ hdef hty hval wt.
    apply/andP; split; first (apply/andP; split).
    * apply: (child [] _ _ hty).
      apply: (wt (PrimArray_ty (array_universe a) (array_value a) (array_default a))).
      by destruct a.
    * apply: (child [] _ _ hdef).
      apply: (wt (PrimArray_def (array_universe a) (array_value a) (array_type a))).
      by destruct a.
    * apply: (All2_forallb_split _ _ _ _ hval) => l1 x l2 y e h.
      apply: (child [] _ _ h).
      apply: (wt (PrimArray_val (array_universe a) l1 l2 (array_default a) (array_type a))).
      by move: e; destruct a => /= ->.
Qed.

Lemma vr_safe_all_proof (Σ : global_env_ext) {wfΣ : wf Σ} Δ Δ' M M1 T : rew_env Σ ->
  All2_fold (fun _ _ => pres_let_bodies) Δ Δ' -> Σ ;;; Δ' |-x M : T ->
  vr Σ Δ M M1 -> safe_all M1.
Proof.
move=> hE hp hM hv.
apply: (vr_safe_gen Σ (wfΣ := wfΣ) _ _ _ hE hv _ hp); econstructor; exact hM.
Qed.

End Safe.
