(** * Inversion of the typing judgment generic in its conversion

    The inversion lemmas of MetaRocq (PCUICInversion.v) for
    [RewTyping.typing_gen cmp], for any conversion [cmp], and their
    instances for the extended judgment [typing_x].

    - Generic: the conclusion [Σ ;;; Γ ⊢ A ≤ T] (MetaRocq's well-scoped
      cumulativity) becomes [Rc Γ A T] for any relation [Rc] that is
      reflexive on the types of typed terms ([Rc_refl]) and absorbs one
      step of the typing's conversion between typed types ([Rc_step]); the
      proofs are MetaRocq's ([invtac]: the last rule, or the
      cumulativity rule).
    - [typing_x]: [Rc := ws_cumul_pb_x Cumul Σ] ([inversion_*_x]); [Rc_refl]
      comes from the scoping of typed terms, [Rc_step] from the inclusion of
      [cumulSpecx] in [ws_cumul_pb_x] between well-scoped terms and its
      transitivity through a type of a typed term: these three facts are
      the hypotheses [HC], [HW], [HT] of the section
      ([RewTypingClosed.typing_x_closed], [RewMetaProved.rmb_cumul_ws],
      and [RewMetaRed.ws_x_trans], whose [noevar] premises a typed term
      gives: [RewMetaInv.typing_x_noevar]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICOnFreeVars.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping.

Derive Signature for typing_gen.

Section Inversion.
  Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type).
  Context (Σ : global_env_ext) (Rc : context -> term -> term -> Type).
  Context (Rc_refl : forall Γ t T, Σ ;;; Γ |-[cmp] t : T -> Rc Γ T T).
  Context (Rc_step : forall Γ t A B s X, cmp Σ Γ A B -> Rc Γ X A ->
    Σ ;;; Γ |-[cmp] t : A -> Σ ;;; Γ |-[cmp] B : tSort s -> Rc Γ X B).

  Local Abbreviation wfl Σ Γ := (All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ).

  Ltac insum :=
    match goal with
    | |- ∑ x : _, _ =>
      eexists
    end.

  Ltac intimes :=
    match goal with
    | |- _ × _ =>
      split
    end.

  Ltac outsum :=
    match goal with
    | ih : ∑ x : _, _ |- _ =>
      destruct ih as [? ?]
    end.

  Ltac outtimes :=
    match goal with
    | ih : _ × _ |- _ =>
      destruct ih as [? ?]
    end.

  Ltac rstep := eapply Rc_step; eassumption.

  Ltac invtac h :=
    dependent induction h ; [
      repeat insum ;
      repeat intimes ;
      [ try first [ eassumption | try reflexivity ] .. | try solve [eapply Rc_refl; econstructor; eauto] ]
    | repeat outsum ;
      repeat outtimes ;
      repeat insum ;
      repeat intimes ;
      [ try first [ eassumption | reflexivity ] ..
      | try solve [rstep] ]
    ].

  Lemma inversion_Rel :
    forall {Γ n T},
      Σ ;;; Γ |-[cmp] tRel n : T ->
      ∑ decl,
        wfl Σ Γ ×
        (nth_error Γ n = Some decl) ×
        Rc Γ (lift0 (S n) (decl_type decl)) T.
  Proof.
    intros Γ n T h. invtac h.
  Qed.

  Lemma inversion_Var :
    forall {Γ i T},
      Σ ;;; Γ |-[cmp] tVar i : T -> False.
  Proof.
    intros Γ i T h. dependent induction h. assumption.
  Qed.

  Lemma inversion_Evar :
    forall {Γ n l T},
      Σ ;;; Γ |-[cmp] tEvar n l : T -> False.
  Proof.
    intros Γ n l T h. dependent induction h. assumption.
  Qed.

  Lemma inversion_Sort :
    forall {Γ s T},
      Σ ;;; Γ |-[cmp] tSort s : T ->
      wfl Σ Γ ×
      wf_sort Σ s ×
      Rc Γ (tSort (Sort.super s)) T.
  Proof.
    intros Γ s T h. invtac h.
  Qed.

  Lemma inversion_Prod :
    forall {Γ na A B T},
      Σ ;;; Γ |-[cmp] tProd na A B : T ->
      ∑ s1 s2,
        lift_typing (typing_gen cmp) Σ Γ (j_vass_s na A s1) ×
        Σ ;;; Γ ,, vass na A |-[cmp] B : tSort s2 ×
        Rc Γ (tSort (Sort.sort_of_product s1 s2)) T.
  Proof.
    intros Γ na A B T h. invtac h.
  Qed.



  Lemma inversion_Lambda :
    forall {Γ na A t T},
      Σ ;;; Γ |-[cmp] tLambda na A t : T ->
      ∑ B,
        lift_typing (typing_gen cmp) Σ Γ (j_vass na A) ×
        Σ ;;; Γ ,, vass na A |-[cmp] t : B ×
        Rc Γ (tProd na A B) T.
  Proof.
    intros Γ na A t T h. invtac h.
  Qed.

  Lemma inversion_LetIn :
    forall {Γ na b B t T},
      Σ ;;; Γ |-[cmp] tLetIn na b B t : T ->
      ∑ A,
        lift_typing (typing_gen cmp) Σ Γ (j_vdef na b B) ×
        Σ ;;; Γ ,, vdef na b B |-[cmp] t : A ×
        Rc Γ (tLetIn na b B A) T.
  Proof.
    intros Γ na b B t T h. invtac h.
  Qed.

  Lemma inversion_App :
    forall {Γ u v T},
      Σ ;;; Γ |-[cmp] tApp u v : T ->
      ∑ na A B,
        Σ ;;; Γ |-[cmp] u : tProd na A B ×
        Σ ;;; Γ |-[cmp] v : A ×
        Rc Γ (B{ 0 := v }) T.
  Proof.
    intros Γ u v T h. invtac h.
  Qed.



  Lemma inversion_Const :
    forall {Γ c u T},
      Σ ;;; Γ |-[cmp] tConst c u : T ->
      ∑ decl,
        wfl Σ Γ ×
        declared_constant Σ c decl ×
        (consistent_instance_ext Σ decl.(cst_universes) u) ×
        Rc Γ (subst_instance u (cst_type decl)) T.
  Proof.
    intros Γ c u T h. invtac h.
  Qed.

  Lemma inversion_Ind :
    forall {Γ ind u T},
      Σ ;;; Γ |-[cmp] tInd ind u : T ->
      ∑ mdecl idecl,
        wfl Σ Γ ×
        declared_inductive Σ ind mdecl idecl ×
        consistent_instance_ext Σ (ind_universes mdecl) u ×
        Rc Γ (subst_instance u idecl.(ind_type)) T.
  Proof.
    intros Γ ind u T h. invtac h.
  Qed.

  Lemma inversion_Construct :
    forall {Γ ind i u T},
      Σ ;;; Γ |-[cmp] tConstruct ind i u : T ->
      ∑ mdecl idecl cdecl,
        wfl Σ Γ ×
        declared_constructor (fst Σ) (ind, i) mdecl idecl cdecl ×
        consistent_instance_ext Σ (ind_universes mdecl) u ×
        Rc Γ (type_of_constructor mdecl cdecl (ind, i) u) T.
  Proof.
    intros Γ ind i u T h. invtac h.
  Qed.
  Import PCUICEquality.
  Variant case_inversion_data Γ ci p c brs mdecl idecl indices :=
   | case_inv
       (ps : sort)
       (eq_npars : mdecl.(ind_npars) = ci.(ci_npar))
       (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
       (wf_pred : wf_predicate mdecl idecl p)
       (cons : consistent_instance_ext Σ (ind_universes mdecl) p.(puinst))
       (wf_pctx : wfl Σ (Γ ,,, predctx))
       (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl))
       (pret_ty : Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps)
       (allowed_elim : is_allowed_elimination Σ idecl.(ind_kelim) ps)
       (elim_relevance : isSortRel ps ci.(ci_relevance))
       (ind_inst : ctx_inst (typing_gen cmp Σ) Γ (p.(pparams) ++ indices)
                            (List.rev (subst_instance p.(puinst)
                                                      (ind_params mdecl ,,, ind_indices idecl : context))))
       (scrut_ty : Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
       (not_cofinite : isCoFinite mdecl.(ind_finite) = false)
       (ptm := it_mkLambda_or_LetIn predctx p.(preturn))
       (wf_brs : wf_branches idecl brs)
       (brs_ty :
          All2i (fun i cdecl br =>
                   eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ×
                   let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
                   (wfl Σ (Γ ,,, brctxty.1) ×
                   ((Σ ;;; Γ ,,, brctxty.1 |-[cmp] br.(bbody) : brctxty.2) ×
                    (Σ ;;; Γ ,,, brctxty.1 |-[cmp] brctxty.2 : tSort ps))))
                0 idecl.(ind_ctors) brs).

  Lemma inversion_Case :
    forall {Γ ci p c brs T},
      Σ ;;; Γ |-[cmp] tCase ci p c brs : T ->
      ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        case_inversion_data Γ ci p c brs mdecl idecl indices ×
        Rc Γ (mkApps ptm (indices ++ [c])) T.
  Proof.
    intros Γ ci p c brs T h.
    dependent induction h.
    { remember c0; remember c1. destruct c0, c1. repeat insum; repeat intimes; try eapply case_inv ;
        [ try first [ eassumption | reflexivity ].. | try solve [eapply Rc_refl; econstructor; eauto] ]. }
    repeat outsum; repeat outtimes; repeat insum; repeat intimes; tea;
      [ try first [ eassumption | reflexivity ]..
      | try solve [rstep] ].
  Qed.

  Lemma inversion_Proj :
    forall {Γ p c T},
      Σ ;;; Γ |-[cmp] tProj p c : T ->
      ∑ u mdecl idecl cdecl pdecl args,
        declared_projection Σ p mdecl idecl cdecl pdecl ×
        Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ×
        #|args| = ind_npars mdecl ×
        Rc Γ ((subst0 (c :: List.rev args)) pdecl.(proj_type)@[u]) T.
  Proof.
    intros Γ p c T h. invtac h.
  Qed.

  Lemma inversion_Fix :
    forall {Γ mfix n T},
      Σ ;;; Γ |-[cmp] tFix mfix n : T ->
      ∑ decl,
        let types := fix_context mfix in
        fix_guard Σ Γ mfix ×
        nth_error mfix n = Some decl ×
        All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ×
        All (on_def_body (lift_typing (typing_gen cmp) Σ) (fix_context mfix) Γ) mfix ×
        wf_fixpoint Σ mfix ×
        Rc Γ (dtype decl) T.
  Proof.
    intros Γ mfix n T h. invtac h.
  Qed.

  Lemma inversion_CoFix :
    forall {Γ mfix idx T},
      Σ ;;; Γ |-[cmp] tCoFix mfix idx : T ->
      ∑ decl,
        cofix_guard Σ Γ mfix ×
        let types := fix_context mfix in
        nth_error mfix idx = Some decl ×
        All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ×
        All (on_def_body (lift_typing (typing_gen cmp) Σ) (fix_context mfix) Γ) mfix ×
        wf_cofixpoint Σ mfix ×
        Rc Γ (decl.(dtype)) T.
  Proof.
    intros Γ mfix idx T h. invtac h.
  Qed.

  Lemma inversion_Prim :
    forall {Γ p T},
    Σ ;;; Γ |-[cmp] tPrim p : T ->
    ∑ prim_ty cdecl,
      [× wfl Σ Γ,
        primitive_constant Σ (prim_val_tag p) = Some prim_ty,
        declared_constant Σ prim_ty cdecl,
        primitive_invariants (prim_val_tag p) cdecl,
        primitive_typing_hyps (typing_gen cmp Σ) Σ Γ p &
        Rc Γ (prim_type p prim_ty) T].
  Proof.
    intros Γ p T h. depind h.
    - exists prim_ty, cdecl; split => //.
      eapply Rc_refl; econstructor; eauto.
    - destruct IHh1 as [prim_ty [cdecl []]].
      exists prim_ty, cdecl. split => //.
      eapply Rc_step; eassumption.
  Qed.

End Inversion.

(** ** The extended judgment

    [Rc := ws_cumul_pb_x Cumul Σ], given the scoping of typed terms
    ([HC], proved: [RewTypingClosed.typing_x_closed]), the inclusion of
    the extended cumulativity between well-scoped terms ([HW]) and the
    transitivity ([HT]) of [ws_cumul_pb_x] through the type [u] of a typed
    term (the middle term has no existential variable, which the
    transitivity needs: RewMetaRed.v), for one environment. [inversion_App_x], [inversion_Lambda_x] and
    [inversion_Const_x] are stated as [rmb_inversion_App],
    [rmb_inversion_Lambda] and [rmb_inversion_Const]. *)

Section InversionX.
  Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).
  Context (HC : forall Γ t T, Σ ;;; Γ |-x t : T ->
    [× is_closed_context Γ, is_open_term Γ t & is_open_term Γ T]).
  Context (HW : forall Γ pb t u x s, Σ ;;; Γ |-x x : t -> Σ ;;; Γ |-x u : tSort s ->
    Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
  Context (HT : forall Γ pb t u v x, Σ ;;; Γ |-x x : u ->
    ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v).

  Lemma wsx_refl Γ t T : Σ ;;; Γ |-x t : T -> ws_cumul_pb_x Cumul Σ Γ T T.
  Proof. by move/HC => [hΓ _ hT]; apply: wsx_compare => //; reflexivity. Qed.

  Lemma wsx_step Γ t A B s X : cumulx Σ Γ A B -> ws_cumul_pb_x Cumul Σ Γ X A ->
    Σ ;;; Γ |-x t : A -> Σ ;;; Γ |-x B : tSort s -> ws_cumul_pb_x Cumul Σ Γ X B.
  Proof.
    move=> c hXA ht hB.
    by apply: (HT _ _ _ _ _ _ ht hXA); exact: HW ht hB c.
  Qed.

  Lemma inversion_App_x Γ t u T :
    Σ ;;; Γ |-x tApp t u : T ->
    ∑ na A B, [× Σ ;;; Γ |-x t : tProd na A B, Σ ;;; Γ |-x u : A &
      ws_cumul_pb_x Cumul Σ Γ (B {0 := u}) T].
  Proof.
    move/(inversion_App cumulx Σ _ wsx_refl wsx_step) => [na [A [B [ht [hu hc]]]]].
    by exists na, A, B.
  Qed.

  Lemma inversion_Lambda_x Γ na A t T :
    Σ ;;; Γ |-x tLambda na A t : T ->
    ∑ B, [× lift_typing typing_x Σ Γ (j_vass na A), Σ ;;; Γ ,, vass na A |-x t : B &
      ws_cumul_pb_x Cumul Σ Γ (tProd na A B) T].
  Proof.
    move/(inversion_Lambda cumulx Σ _ wsx_refl wsx_step) => [B [hA [ht hc]]].
    by exists B.
  Qed.

  Lemma inversion_Const_x Γ c u T :
    Σ ;;; Γ |-x tConst c u : T ->
    ∑ decl, [× wf_local_x Σ Γ, declared_constant Σ c decl,
      consistent_instance_ext Σ decl.(cst_universes) u &
      ws_cumul_pb_x Cumul Σ Γ (subst_instance u (cst_type decl)) T].
  Proof.
    move/(inversion_Const cumulx Σ _ wsx_refl wsx_step) => [decl [hΓ [hd [hu hc]]]].
    by exists decl.
  Qed.

  Lemma inversion_Rel_x :
    forall {Γ n T},
      Σ ;;; Γ |-x tRel n : T ->
      ∑ decl,
        wf_local_x Σ Γ ×
        (nth_error Γ n = Some decl) ×
        ws_cumul_pb_x Cumul Σ Γ (lift0 (S n) (decl_type decl)) T.
  Proof. intros *; exact: (inversion_Rel cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Sort_x :
    forall {Γ s T},
      Σ ;;; Γ |-x tSort s : T ->
      wf_local_x Σ Γ ×
      wf_sort Σ s ×
      ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.super s)) T.
  Proof. intros *; exact: (inversion_Sort cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Prod_x :
    forall {Γ na A B T},
      Σ ;;; Γ |-x tProd na A B : T ->
      ∑ s1 s2,
        lift_typing typing_x Σ Γ (j_vass_s na A s1) ×
        Σ ;;; Γ ,, vass na A |-x B : tSort s2 ×
        ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.sort_of_product s1 s2)) T.
  Proof. intros *; exact: (inversion_Prod cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_LetIn_x :
    forall {Γ na b B t T},
      Σ ;;; Γ |-x tLetIn na b B t : T ->
      ∑ A,
        lift_typing typing_x Σ Γ (j_vdef na b B) ×
        Σ ;;; Γ ,, vdef na b B |-x t : A ×
        ws_cumul_pb_x Cumul Σ Γ (tLetIn na b B A) T.
  Proof. intros *; exact: (inversion_LetIn cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Ind_x :
    forall {Γ ind u T},
      Σ ;;; Γ |-x tInd ind u : T ->
      ∑ mdecl idecl,
        wf_local_x Σ Γ ×
        declared_inductive Σ ind mdecl idecl ×
        consistent_instance_ext Σ (ind_universes mdecl) u ×
        ws_cumul_pb_x Cumul Σ Γ (subst_instance u idecl.(ind_type)) T.
  Proof. intros *; exact: (inversion_Ind cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Construct_x :
    forall {Γ ind i u T},
      Σ ;;; Γ |-x tConstruct ind i u : T ->
      ∑ mdecl idecl cdecl,
        wf_local_x Σ Γ ×
        declared_constructor (fst Σ) (ind, i) mdecl idecl cdecl ×
        consistent_instance_ext Σ (ind_universes mdecl) u ×
        ws_cumul_pb_x Cumul Σ Γ (type_of_constructor mdecl cdecl (ind, i) u) T.
  Proof. intros *; exact: (inversion_Construct cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Case_x :
    forall {Γ ci p c brs T},
      Σ ;;; Γ |-x tCase ci p c brs : T ->
      ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        case_inversion_data cumulx Σ Γ ci p c brs mdecl idecl indices ×
        ws_cumul_pb_x Cumul Σ Γ (mkApps ptm (indices ++ [c])) T.
  Proof. intros *; exact: (inversion_Case cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Proj_x :
    forall {Γ p c T},
      Σ ;;; Γ |-x tProj p c : T ->
      ∑ u mdecl idecl cdecl pdecl args,
        declared_projection Σ p mdecl idecl cdecl pdecl ×
        Σ ;;; Γ |-x c : mkApps (tInd p.(proj_ind) u) args ×
        #|args| = ind_npars mdecl ×
        ws_cumul_pb_x Cumul Σ Γ ((subst0 (c :: List.rev args)) pdecl.(proj_type)@[u]) T.
  Proof. intros *; exact: (inversion_Proj cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Fix_x :
    forall {Γ mfix n T},
      Σ ;;; Γ |-x tFix mfix n : T ->
      ∑ decl,
        let types := fix_context mfix in
        fix_guard Σ Γ mfix ×
        nth_error mfix n = Some decl ×
        All (on_def_type (lift_typing typing_x Σ) Γ) mfix ×
        All (on_def_body (lift_typing typing_x Σ) (fix_context mfix) Γ) mfix ×
        wf_fixpoint Σ mfix ×
        ws_cumul_pb_x Cumul Σ Γ (dtype decl) T.
  Proof. intros *; exact: (inversion_Fix cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_CoFix_x :
    forall {Γ mfix idx T},
      Σ ;;; Γ |-x tCoFix mfix idx : T ->
      ∑ decl,
        cofix_guard Σ Γ mfix ×
        let types := fix_context mfix in
        nth_error mfix idx = Some decl ×
        All (on_def_type (lift_typing typing_x Σ) Γ) mfix ×
        All (on_def_body (lift_typing typing_x Σ) (fix_context mfix) Γ) mfix ×
        wf_cofixpoint Σ mfix ×
        ws_cumul_pb_x Cumul Σ Γ (decl.(dtype)) T.
  Proof. intros *; exact: (inversion_CoFix cumulx Σ _ wsx_refl wsx_step). Qed.

  Lemma inversion_Prim_x :
    forall {Γ p T},
    Σ ;;; Γ |-x tPrim p : T ->
    ∑ prim_ty cdecl,
      [× wf_local_x Σ Γ,
        primitive_constant Σ (prim_val_tag p) = Some prim_ty,
        declared_constant Σ prim_ty cdecl,
        primitive_invariants (prim_val_tag p) cdecl,
        primitive_typing_hyps (typing_x Σ) Σ Γ p &
        ws_cumul_pb_x Cumul Σ Γ (prim_type p prim_ty) T].
  Proof. intros *; exact: (inversion_Prim cumulx Σ _ wsx_refl wsx_step). Qed.

End InversionX.
