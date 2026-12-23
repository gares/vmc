(** * Validity for the extended typing (replay of PCUICValidity)

    [validity_x]: the type of a term typed by [RewTyping.typing_x] is a
    type ([isType_x]), given the rule conditions, the guard axioms and,
    for the [tCase] and [tProj] cases, the hypotheses [validity_case_hyp]
    and [validity_proj_hyp] (the conclusion of the two rules is a type,
    given their premises and the validity of the type of the scrutinee;
    proved in RewMetaValidityCase.v and RewMetaValidityProj.v, which use
    this file's lemmas; RewMetaProved.rmb_validity combines them).

    MetaRocq's [PCUICValidity.validity_env], by the structural induction
    [RewTypingInd.typing_gen_ind_fixed] on one environment. The property
    proved is a little stronger: the type has a well-formed sort
    ([isType_wf_x]). MetaRocq gets the well-formedness of the sort of a
    typed type from [PCUICWfUniverses.typing_wf_sort] (all the universes
    of a typed term are well formed), not replayed here; it is needed in
    the [tLetIn] case (to type [tSort s], into which [tLetIn .. (tSort s)]
    is converted) and the application case (to type the sort of the
    product). The cases:
    - [tRel]: the type of the declaration in the context, weakened
      ([RewMetaWeak.weakening_x]);
    - [tSort], [tProd]: typed by [typeg_Sort]; the sorts are well formed by
      the inversion of [tSort] ([RewTypingInv.inversion_Sort]);
    - [tLambda]: [typeg_Prod]; [tLetIn]: [typeg_LetIn] then the
      cumulativity rule with a zeta step ([cumulx_zeta]);
    - [tApp]: inversion of the product's typing ([RewTypingInv.inversion_Prod],
      with the extended cumulativity as relation), substitution
      ([RewMetaSubstTyp.substitution0_x]) and cumulativity of the sorts
      ([leq_sort_product]);
    - [tConst], [tInd], [tConstruct], [tPrim]: the term is typed by
      MetaRocq's [typing] in the empty context ([Σ] is MetaRocq-[wf]), so
      MetaRocq's [validity] and [typing_wf_sort] give its type a
      well-formed sort; carried to [typing_x] by
      [RewTyping.typing_typing_x] and weakened to the context (closed
      terms: [PCUICClosedTyp.subject_closed]); for a primitive array, the
      array type constant is typed in the empty context as in MetaRocq
      and applied to the element type in the context;
    - [tFix], [tCoFix]: the type of the definition; cumulativity: the
      premise on the target type. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICClosedTyp PCUICWfUniverses
     PCUICUnivSubstitutionConv PCUICValidity.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewTypingInv RewMeta
     RewMetaWeak RewMetaSubstTyp.
Import ListNotations.

Set Default Goal Selector "!".

Section Validity.
Context `{R : rew_rules} {cf : checker_flags}.

(** The property of the judgments of the local contexts. *)
Definition isType_wf_judgment (Σ : global_env_ext) Γ j : Type :=
  lift_sorting (fun _ T => isType_wf_x Σ Γ T) (fun T s => (Σ ;;; Γ |-x T : tSort s) × wf_sort Σ s) j.

Lemma isType_wf_x_isType_x Σ Γ T : isType_wf_x Σ Γ T -> isType_x Σ Γ T.
Proof. by move=> [s [h _]]; split => //; exists s; split. Qed.

Section Fixed.
Context (HR : rew_rules_ok R) (RG : rew_guard R) (HCase : validity_case_hyp) (HProj : validity_proj_hyp).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

(** The sort of a typed [tSort] is well formed. *)
Lemma typing_x_sort_wf Γ s X : Σ ;;; Γ |-x tSort s : X -> wf_sort Σ s.
Proof.
  move=> h.
  exact: (RewTypingInv.inversion_Sort cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt)
    (fun _ _ _ _ _ _ _ _ _ _ => tt) h).2.1.
Qed.

(** Inversion of a product with the extended cumulativity as relation. *)
Lemma inversion_Prod_cumulx Γ na A B T :
  Σ ;;; Γ |-x tProd na A B : T ->
  ∑ s1 s2, (Σ ;;; Γ ,, vass na A |-x B : tSort s2) ×
    cumulx Σ Γ (tSort (Sort.sort_of_product s1 s2)) T.
Proof.
  have Rrefl : forall Γ t T, Σ ;;; Γ |-x t : T -> cumulx Σ Γ T T.
  { by move=> *; exact: cumulx_Refl. }
  have Rstep : forall Γ t A B s X, cumulx Σ Γ A B -> cumulx Σ Γ X A ->
      Σ ;;; Γ |-x t : A -> Σ ;;; Γ |-x B : tSort s -> cumulx Σ Γ X B.
  { move=> Γ' t A' B' s X hAB hXA ht _.
    have [hΓ _ hA] := typing_x_closed Σ Γ' t A' HE ht.
    exact: cumulx_Trans hΓ hA hXA hAB. }
  move=> h.
  have [s1 [s2 [_ [hB hc]]]] := RewTypingInv.inversion_Prod cumulx Σ (cumulx Σ) Rrefl Rstep h.
  by exists s1, s2.
Qed.

(** A MetaRocq-typed closed term, in any well-formed context. *)
Lemma closed_typing_x Γ t T : wf_local_x Σ Γ -> Σ ;;; [] |- t : T -> Σ ;;; Γ |-x t : T.
Proof.
  move=> wfΓ h.
  have ct := subject_closed (wfΣ := wfΣ) h; have cT := type_closed (wfΣ := wfΣ) h.
  have wfΓ' : wf_local_x Σ ([] ,,, Γ) by rw app_context_nil_l.
  have := weakening_x HR Σ (wfΣ := wfΣ) [] Γ t T HE wfΓ' (typing_typing_x Σ (wfΣ := wfΣ) _ _ _ h).
  by rw app_context_nil_l (lift_closed _ _ _ ct) (lift_closed _ _ _ cT).
Qed.

(** A MetaRocq-typed closed term: its type has a well-formed sort in any
    well-formed context (MetaRocq's [validity] and [typing_wf_sort]). *)
Lemma closed_isType_wf_x Γ t T : wf_local_x Σ Γ -> Σ ;;; [] |- t : T -> isType_wf_x Σ Γ T.
Proof.
  move=> wfΓ h.
  have [_ [s [hs _]]] := @validity _ Σ wfΣ _ _ _ h.
  exists s; split; first exact: closed_typing_x hs.
  exact: typing_wf_sort wfΣ hs.
Qed.

(** The universe instance of the array type (PCUICValidity, primitive
    case, as there). *)
Set Default Goal Selector "1".
Lemma array_instance_consistent cdecl u :
  wf_universe Σ u -> cst_universes cdecl = Polymorphic_ctx array_uctx ->
  consistent_instance_ext Σ (cst_universes cdecl) [u].
Proof.
  intros wfl huniv.
  red. rw huniv. simpl. rtoProp; intuition eauto. eapply LevelSet.subset_spec, subset_levels. eapply wfl.
  cbn. red. destruct check_univs => //. red. red. intros v H c. ucsets.
Qed.
Set Default Goal Selector "!".

Lemma validity_wf_x Γ t T : Σ ;;; Γ |-x t : T -> isType_wf_x Σ Γ T.
Proof.
  move=> d.
  pose Pj := isType_wf_judgment Σ.
  refine (snd (typing_gen_ind_fixed cumulx Σ (fun Γ _ T => isType_wf_x Σ Γ T) Pj
    (All_local_env Pj) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ t T d)).
  - (* judgments *)
    move=> Γ' j h; apply: (lift_sorting_impl h).
    + by move=> t' T' [_ ih].
    + move=> T' s [hT [s' [hs _]]]; split => //; exact: typing_x_sort_wf hs.
  - (* local contexts *)
    by move=> Γ' _ h.
  - (* Rel *)
    move=> Γ' wfΓ n decl hn hΓ.
    move: (All_local_env_nth_error hΓ hn) => -[_ [s [[hs ws] _]]].
    exists s; split => //.
    have hl : #|firstn (S n) Γ'| = S n.
    { by apply: firstn_length_le; move/nth_error_Some_length: hn. }
    have e : skipn (S n) Γ' ,,, firstn (S n) Γ' = Γ' by rw /app_context firstn_skipn.
    have wf' : wf_local_x Σ (skipn (S n) Γ' ,,, firstn (S n) Γ') by rw e.
    have := weakening_x HR Σ (wfΣ := wfΣ) _ _ _ _ HE wf' hs.
    rw e hl => H; exact H.
  - (* Sort *)
    move=> Γ' wfΓ u _ wu.
    exists (Sort.super (Sort.super u)); split; last exact: wf_sort_super (wf_sort_super wu).
    eapply typeg_Sort; [exact wfΓ | exact: wf_sort_super wu].
  - (* Prod *)
    move=> Γ' wfΓ na A B s1 s2 _ _ pj _ [s' [hs _]].
    have w := wf_sort_product (unlift_TypUniv pj).2 (typing_x_sort_wf _ _ _ hs).
    exists (Sort.super (Sort.sort_of_product s1 s2)); split; last exact: wf_sort_super w.
    eapply typeg_Sort; [exact wfΓ | exact w].
  - (* Lambda *)
    move=> Γ' wfΓ na A b bty _ _ [_ [s1 [[hA w1] [_ hr]]]] _ [s2 [hb w2]].
    exists (Sort.sort_of_product s1 s2); split; last exact: wf_sort_product w1 w2.
    eapply typeg_Prod; last exact hb.
    split; first exact tt.
    exists s1; split; first exact hA.
    split; [reflexivity | exact hr].
  - (* LetIn *)
    move=> Γ' wfΓ na b B b' B' _ l _ _ [s [hs ws]].
    exists s; split => //.
    eapply typeg_Cumul with (A := tLetIn na b B (tSort s)) (s := Sort.super s).
    + eapply typeg_LetIn; [exact l | exact hs].
    + eapply typeg_Sort; [exact wfΓ | exact ws].
    + rw /cumulx; apply: cumulx_zeta.
  - (* App *)
    move=> Γ' wfΓ t0 na A B u s _ _ _ dt [s' [hP ws']] du _.
    have [s1 [s2 [hB hc]]] := inversion_Prod_cumulx _ _ _ _ _ hP.
    have hBu := substitution0_x HR RG Σ (wfΣ := wfΣ) HE hB du.
    exists s'; split => //.
    eapply typeg_Cumul with (A := tSort s2) (s := Sort.super s').
    + exact hBu.
    + eapply typeg_Sort; [exact wfΓ | exact ws'].
    + have [hΓ _ _] := typing_x_closed Σ Γ' _ _ HE dt.
      eapply cumulx_Trans with (u := tSort (Sort.sort_of_product s1 s2)).
      * exact hΓ.
      * by [].
      * apply: cumulx_Sort; exact: leq_sort_product.
      * exact hc.
  - (* Const *)
    move=> Γ' wfΓ cst u decl _ hd hc.
    apply: (closed_isType_wf_x Γ' (tConst cst u) _ wfΓ).
    eapply type_Const; [constructor | exact hd | exact hc].
  - (* Ind *)
    move=> Γ' wfΓ ind u mdecl idecl hd _ hc.
    apply: (closed_isType_wf_x Γ' (tInd ind u) _ wfΓ).
    eapply type_Ind; [constructor | exact hd | exact hc].
  - (* Construct *)
    move=> Γ' wfΓ ind i u mdecl idecl cdecl hd _ hc.
    apply: (closed_isType_wf_x Γ' (tConstruct ind i u) _ wfΓ).
    eapply type_Construct; [constructor | exact hd | exact hc].
  - (* Case *)
    move=> Γ' wfΓ ci p c brs indices ps mdecl idecl isdecl _ enp conv predctx wfp cons wfpc pret
      [s' [hps _]] _ allowed rel ii dc ihc notcof ptm _ _.
    exists ps; split; last exact: typing_x_sort_wf hps.
    apply: (HCase Σ wfΣ Γ' ci p c indices ps mdecl idecl HE isdecl pret dc
      (isType_wf_x_isType_x _ _ _ ihc)).
    constructor => //.
    exact: ctx_inst_map Γ' (fun t T h => h.1) _ _ ii.
  - (* Proj *)
    move=> Γ' wfΓ p c u mdecl idecl cdecl pdecl isdecl args _ dc ihc hl.
    exact: (HProj Σ wfΣ Γ' p c u mdecl idecl cdecl pdecl args HE isdecl dc
      (isType_wf_x_isType_x _ _ _ ihc) hl).
  - (* Fix *)
    move=> Γ' wfΓ mfix n decl types _ _ hn _ hPj _ _ _.
    move: (nth_error_all hn hPj); rw /on_def_type => -[_ [s [[hs ws] _]]].
    by exists s.
  - (* CoFix *)
    move=> Γ' wfΓ mfix n decl types _ _ hn _ hPj _ _ _.
    move: (nth_error_all hn hPj); rw /on_def_type => -[_ [s [[hs ws] _]]].
    by exists s.
  - (* Prim *)
    move=> Γ' wfΓ p prim_ty cdecl _ hpc hd hinv hh _.
    case: hh hpc hinv => [i|f|str|a wfl hty hdef hvalue] hpc hinv.
    + apply: (closed_isType_wf_x Γ' (tPrim _) _ wfΓ).
      eapply type_Prim; [constructor | exact hpc | exact hd | exact hinv | constructor].
    + apply: (closed_isType_wf_x Γ' (tPrim _) _ wfΓ).
      eapply type_Prim; [constructor | exact hpc | exact hd | exact hinv | constructor].
    + apply: (closed_isType_wf_x Γ' (tPrim _) _ wfΓ).
      eapply type_Prim; [constructor | exact hpc | exact hd | exact hinv | constructor].
    + move: hinv => /= [hty' _ huniv].
      set s := sType (array_universe a).
      have h := type_Const Σ [] prim_ty [array_universe a] cdecl localenv_nil hd
        (array_instance_consistent cdecl _ wfl huniv).
      rw hty' in h; cbn in h; rw subst_instance_level_expr_0 in h.
      have [_ [s'' [hP _]]] := @validity _ Σ wfΣ _ _ _ h.
      exists s; split; last exact wfl.
      change (Σ ;;; Γ' |-x tApp (tConst prim_ty [array_universe a]) (array_type a) : tSort s).
      eapply typeg_App with (A := tSort s) (B := tSort s).
      * exact: closed_typing_x wfΓ hP.
      * exact: closed_typing_x wfΓ h.
      * exact hty.
  - (* Cumul *)
    move=> Γ' wfΓ t0 A B s _ _ _ dB [s' [hs _]] _.
    by exists s; split => //; exact: typing_x_sort_wf hs.
Qed.

End Fixed.

(** Validity, except for [tCase] and [tProj] ([rmb_validity] of
    [RewMetaProved], with the two hypotheses). *)
Lemma validity_x (HR : rew_rules_ok R) (RG : rew_guard R) (HCase : validity_case_hyp) (HProj : validity_proj_hyp)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  rew_env Σ -> Σ ;;; Γ |-x t : T -> isType_x Σ Γ T.
Proof.
  move=> HE h.
  exact: isType_wf_x_isType_x (validity_wf_x HR RG HCase HProj Σ (wfΣ := wfΣ) HE _ _ _ h).
Qed.
End Validity.
