(** * Context conversion for the extended typing

    The replay of MetaRocq's [PCUICContextConversion] and
    [PCUICContextConversionTyp] for the extended system: a judgment of
    [RewTyping.typing_x] in [Γ] holds in any well-formed [Γ'] whose
    declarations are smaller ([context_cumulativity_x]) or convertible
    ([context_conversion_x]); the same for [cumulSpecx]
    ([cumulSpecx_cumul_ctx]), [wf_local_x] ([wf_local_x_cumul_ctx_app])
    and, given [rmb_cumul_ws], [ws_cumul_pb_x] ([ws_cumul_pb_x_cumul_ctx]).

    ** The context relation

    MetaRocq relates contexts by its algorithmic conversion
    ([cumul_context cumulAlgo_gen], [ws_cumul_ctx_pb]), and proves
    [ws_cumul_pb] under converted contexts (PCUICContextConversion, about
    1300 lines) with confluence: a let-body of the context unfolds to two
    convertible terms, which must be joined. Here the typing's conversion
    is the declarative [cumulSpecx], where transitivity is a rule: the
    contexts are related by [cumulSpecx] itself ([cumul_ctx_x pb Σ Γ' Γ],
    MetaRocq's [cumul_pb_context] for [cumulSpecx], comparisons in the
    prefixes of [Γ'], as MetaRocq's), and the unfolding of a let-bound
    variable in [Γ'] is followed by the conversion of its body to the one
    of [Γ] ([cumulx_rel], weakening, [cumulx_Trans]). So [cumulSpecx]
    under related contexts is a plain induction ([cumulSpecx_cumul_ctx]),
    without confluence. Conversion of contexts ([cumul_ctx_x Conv Σ Γ Γ'],
    comparisons in [Γ]) gives cumulativity in the other direction
    ([conv_cumul_ctx_x_sym]). The relation for [ws_cumul_pb_x] is
    [ws_cumul_ctx_pb_x] (MetaRocq's [ws_cumul_ctx_pb]); it is turned into
    [cumul_ctx_x] by [RewMetaCumul.ws_x_cumulSpecx], and back by the
    assumed [rmb_cumul_ws], which needs [noevar] premises.

    ** The guard condition

    The fixpoint cases need the guard condition stable under context
    cumulativity: MetaRocq's axiom [guard_context_cumulativity]
    ([PCUICGuardCondition.GuardCheckerCorrect]) is stated with
    [cumulSpec0]; [guard_context_cumulativity_x] restates it with
    [cumulSpecx] (defined in RewMeta.v), a section hypothesis here; it is
    the field [rg_guard_context_cumulativity] of [RewMeta.rew_guard]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardCondition
  PCUICClosed PCUICClosedTyp PCUICContextConversionTyp PCUICRenameDef PCUICWeakeningConv.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewMetaRename RewMetaSubst
  RewMetaRenameTyp RewMetaWeak RewMetaCumul RewMeta RewMetaProved.

Set Default Goal Selector "!".

Section CtxConv.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

(** [Γ'] is smaller than [Γ] (comparisons in the prefixes of [Γ']). *)
Definition cumul_ctx_x (pb : conv_pb) (Σ : global_env_ext) : context -> context -> Type :=
  cumul_pb_context cumulSpecx pb Σ.

Lemma All2_fb {A : Type} (p q : A -> bool) (Q S : A -> A -> Type) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  (forall x y, Q x y -> p x -> q y -> S x y) -> All2 S l l'.
Proof.
  move=> a; elim: a => //= x y l0 l0' r _ ih /andP[h1 h2] /andP[h3 h4] h.
  by constructor; [exact: h|exact: ih].
Qed.

Lemma cumul_decls_x_refl pb (Σ : global_env_ext) Γ Γ' d :
  cumul_pb_decls cumulSpecx pb Σ Γ Γ' d d.
Proof.
  case: d => na [b|] ty; constructor; try reflexivity; exact: cumulx_Refl.
Qed.

(** As MetaRocq's [cumul_context_app_same]. *)
Lemma cumul_ctx_x_app_same pb Σ Γ' Γ Δ :
  cumul_ctx_x pb Σ Γ' Γ -> cumul_ctx_x pb Σ (Γ' ,,, Δ) (Γ ,,, Δ).
Proof.
  move=> h; apply: All2_fold_app => //.
  by apply: All2_fold_refl => Δ0 d; exact: cumul_decls_x_refl.
Qed.

Lemma cumul_ctx_x_refl pb Σ Γ : cumul_ctx_x pb Σ Γ Γ.
Proof. by apply: All2_fold_refl => Δ0 d; exact: cumul_decls_x_refl. Qed.

Lemma convx_pb (Σ : global_env_ext) Γ pb t u :
  Σ ;;; Γ ⊢ t ≤x[Conv] u -> Σ ;;; Γ ⊢ t ≤x[pb] u.
Proof. by move=> h; apply: cumulx_Sym; apply: cumulx_Sym. Qed.

Lemma is_open_term_length {Γ Γ' : context} {t} :
  #|Γ| = #|Γ'| -> is_open_term Γ t -> is_open_term Γ' t.
Proof. by move=> e; rw e. Qed.

Lemma closed_context_snoc_vass Γ na t :
  is_closed_context Γ -> is_open_term Γ t -> is_closed_context (Γ ,, vass na t).
Proof. by move=> hΓ ht; rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= ht. Qed.

(** Weakening from the suffix [skipn (S n) Γ'] to [Γ']. *)
Lemma cumulx_weaken_nth (Σ : global_env_ext) {wfΣ : wf Σ} pb Γ' n A B :
  is_closed_context Γ' -> S n <= #|Γ'| ->
  is_open_term (skipn (S n) Γ') A -> is_open_term (skipn (S n) Γ') B ->
  Σ ;;; skipn (S n) Γ' ⊢ A ≤x[pb] B -> Σ ;;; Γ' ⊢ lift0 (S n) A ≤x[pb] lift0 (S n) B.
Proof.
  move=> hΓ' hi hA hB h.
  set Γs' := skipn (S n) Γ' in hA hB h; set Γf := firstn (S n) Γ'.
  have eΓ' : Γ' = Γs' ,,, Γf by rw /Γs' /Γf /app_context firstn_skipn.
  have hlf : #|Γf| = S n by rw /Γf length_firstn; lia.
  have hΓs' : is_closed_context Γs'.
  { by move: hΓ'; rw eΓ' on_free_vars_ctx_app => /andP[]. }
  have hw := @weakening_cumulSpecx R cf HR Σ wfΣ pb Γs' [] Γf A B hΓs'.
  rw -eΓ' in hw; have := hw hΓ' hA hB h.
  change (lift_context #|Γf| 0 []) with (@nil context_decl).
  change (Γ' ,,, []) with Γ'; change #|@nil context_decl| with 0.
  by rw hlf.
Qed.

Lemma typing_x_weaken_nth (Σ : global_env_ext) {wfΣ : wf Σ} Γ' n t T :
  wf_local_x Σ Γ' -> S n <= #|Γ'| -> Σ ;;; skipn (S n) Γ' |-x t : T ->
  Σ ;;; Γ' |-x lift0 (S n) t : lift0 (S n) T.
Proof.
  move=> hw hn ht.
  set Γs := skipn (S n) Γ' in ht; set Γf := firstn (S n) Γ'.
  have eΓ : Γ' = Γs ,,, Γf by rw /Γs /Γf /app_context firstn_skipn.
  have hlf : #|Γf| = S n by rw /Γf length_firstn; lia.
  rw -hlf !lift_rename.
  apply: (typing_rename_x HR wfΣ hw _ ht).
  have := weakening_renaming (closedP #|Γs| xpredT) Γs [] Γf.
  change (Γs ,,, []) with Γs; change (lift_context #|Γf| 0 []) with (@nil context_decl).
  change (Γs ,,, Γf ,,, []) with (Γs ,,, Γf); change #|@nil context_decl| with 0.
  by rw -eΓ.
Qed.

(** The let-bodies of [Γ'] unfold to terms convertible to those of [Γ]. *)
Lemma cumulx_rel_ctx (Σ : global_env_ext) {wfΣ : wf Σ} pb pb' Γ Γ' i body :
  cumul_ctx_x pb' Σ Γ' Γ -> is_closed_context Γ -> is_closed_context Γ' ->
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  Σ ;;; Γ' ⊢ tRel i ≤x[pb] lift0 (S i) body.
Proof.
  move=> hc hΓ hΓ'.
  case E: (nth_error Γ i) => [d|] //= [hbd].
  have [d' [hnth' [_ hrel]]] := All2_fold_nth_r hc E.
  have hi : S i <= #|Γ'| by have := nth_error_Some_length hnth'; lia.
  have el := esym (All2_fold_length hc).
  have [b0 [hb0d eqb]] : ∑ b0, (decl_body d' = Some b0) ×
      Σ ;;; skipn (S i) Γ' ⊢ b0 ≤x[Conv] body.
  { rw /cumul_pb_decls in hrel; destruct hrel; cbn in hbd |- *; first discriminate.
    by case: hbd => <-; exists b. }
  have hb0 : is_open_term (skipn (S i) Γ') b0.
  { have := PCUICContextConversionTyp.nth_error_closed_context hΓ' hnth'.
    by rw /on_free_vars_decl /test_decl hb0d /= => /andP[]. }
  have hbody : is_open_term (skipn (S i) Γ') body.
  { have := PCUICContextConversionTyp.nth_error_closed_context hΓ E.
    rw /on_free_vars_decl /test_decl hbd /= => /andP[h _].
    by apply: (is_open_term_length _ h); rw !length_skipn el. }
  have hl0 : is_open_term Γ' (lift0 (S i) b0).
  { rw -(firstn_skipn (S i) Γ'); apply: on_free_vars_lift0.
    rw length_app -shiftnP_add length_firstn.
    have -> : Nat.min (S i) #|Γ'| = S i by lia.
    by rw addnP_shiftnP. }
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ' hl0).
  - by apply: cumulx_rel; rw hnth' /= hb0d.
  - by apply: convx_pb; exact: cumulx_weaken_nth.
Qed.

(** [cumulSpecx] under cumulative contexts. *)
Lemma cumulSpecx_cumul_ctx (Σ : global_env_ext) {wfΣ : wf Σ} pb' Γ Γ' pb t u :
  cumul_ctx_x pb' Σ Γ' Γ -> is_closed_context Γ -> is_closed_context Γ' ->
  is_open_term Γ t -> is_open_term Γ u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> Σ ;;; Γ' ⊢ t ≤x[pb] u.
Proof.
  move=> hc hΓ hΓ' ht hu h; move: Γ' hc hΓ hΓ' ht hu.
  apply: (cumulSpecx_rect_all Σ (fun Γ pb t u => forall Γ', cumul_ctx_x pb' Σ Γ' Γ ->
    is_closed_context Γ -> is_closed_context Γ' -> is_open_term Γ t -> is_open_term Γ u ->
    Σ ;;; Γ' ⊢ t ≤x[pb] u)) h => {Γ pb t u}.
  - (* Trans *)
    move=> Γ pb t u v hcl hu [_ ih1] [_ ih2] Γ' hc hΓ hΓ' ht hv.
    apply: (cumulx_Trans _ _ _ _ u _ hΓ').
    + exact: is_open_term_length (esym (All2_fold_length hc)) hu.
    + exact: ih1.
    + exact: ih2.
  - (* Sym *)
    by move=> Γ pb t u [_ ih] Γ' hc hΓ hΓ' hu ht; apply: cumulx_Sym; exact: ih.
  - by move=> *; exact: cumulx_Refl.
  - (* Ind *)
    move=> Γ pb i u u' args args' hu a Γ' hc hΓ hΓ'.
    rw !on_free_vars_mkApps /= => hA hB.
    apply: cumulx_Ind => //.
    by apply: All2_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - (* Construct *)
    move=> Γ pb i k u u' args args' hu a Γ' hc hΓ hΓ'.
    rw !on_free_vars_mkApps /= => hA hB.
    apply: cumulx_Construct => //.
    by apply: All2_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - by move=> Γ pb s s' h *; exact: cumulx_Sort.
  - by move=> Γ pb c u u' h *; exact: cumulx_Const.
  - (* Evar *)
    move=> Γ pb e args args' a Γ' hc hΓ hΓ' /= hA hB; apply: cumulx_Evar.
    by apply: All2_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
  - (* App *)
    move=> Γ pb t t' u u' [_ ih1] [_ ih2] Γ' hc hΓ hΓ' /= /andP[h1 h2] /andP[h1' h2'].
    by apply: cumulx_App; [exact: ih1|exact: ih2].
  - (* Lambda *)
    move=> Γ pb na na' ty ty' t t' e [_ ih1] [_ ih2] Γ' hc hΓ hΓ' /= /andP[hty ht] /andP[hty' ht'].
    have el := esym (All2_fold_length hc).
    apply: cumulx_Lambda => //; first exact: ih1.
    apply: ih2 => //.
    + by constructor => //; exact: cumul_decls_x_refl.
    + exact: closed_context_snoc_vass.
    + by apply: closed_context_snoc_vass => //; exact: is_open_term_length el hty.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* Prod *)
    move=> Γ pb na na' a a' b b' e [_ ih1] [_ ih2] Γ' hc hΓ hΓ' /= /andP[ha hb] /andP[ha' hb'].
    have el := esym (All2_fold_length hc).
    apply: cumulx_Prod => //; first exact: ih1.
    apply: ih2 => //.
    + by constructor => //; exact: cumul_decls_x_refl.
    + exact: closed_context_snoc_vass.
    + by apply: closed_context_snoc_vass => //; exact: is_open_term_length el ha.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* LetIn *)
    move=> Γ pb na na' t t' ty ty' u u' e [_ ih1] [_ ih2] [_ ih3] Γ' hc hΓ hΓ'
      /= /and3P[ht hty hu] /and3P[ht' hty' hu'].
    have el := esym (All2_fold_length hc).
    apply: cumulx_LetIn => //; [exact: ih1|exact: ih2|].
    apply: ih3 => //.
    + by constructor => //; exact: cumul_decls_x_refl.
    + exact: on_free_vars_ctx_snoc_def hΓ ht hty.
    + by apply: on_free_vars_ctx_snoc_def hΓ' _ _; rw -el.
    + by rw is_open_term_snoc.
    + by rw is_open_term_snoc.
  - (* Case *)
    move=> Γ pb indn p p' c c' brs brs' [hpar [hu [hctx [_ ihret]]]] [_ ihc] hbrs Γ' hc hΓ hΓ'
      /= /and5P[hpA hretA hctxA hcA hbrsA] /and5P[hpB hretB hctxB hcB hbrsB].
    have el := esym (All2_fold_length hc).
    rw test_context_k_closed_on_free_vars_ctx in hctxA hctxB.
    have elc := All2_length hctx.
    have hpA' : forallb (is_open_term Γ') (pparams p).
    { by apply: forallb_impl hpA => x _; exact: is_open_term_length el. }
    have hctxs (Δ : context) (pars : list term) (Ξ : context) :
      forallb (is_open_term Δ) pars -> on_free_vars_ctx (closedP #|pars| xpredT) Ξ ->
      is_closed_context Δ -> is_closed_context (Δ ,,, inst_case_context pars (puinst p) Ξ).
    { move=> h1 h2 h3; exact: on_free_vars_ctx_inst_case_context. }
    apply: cumulx_Case; last first.
    + (* branches *)
      rw /cumul_branches; apply: All2_fb hbrs hbrsA hbrsB _.
      move=> br br' [e [_ ihb]] /andP[hbc hbb] /andP[_ hbb'].
      have el' := All2_length e.
      rw test_context_k_closed_on_free_vars_ctx in hbc.
      split => //; apply: ihb.
      * exact: cumul_ctx_x_app_same.
      * exact: hctxs.
      * exact: hctxs.
      * by rw is_open_term_app inst_case_branch_context_length.
      * by rw is_open_term_app inst_case_branch_context_length el'.
    + exact: ihc.
    + split; [|split; [exact: hu|split; [exact: hctx|]]].
      * by apply: All2_fb hpar hpA hpB _ => x y [_ ih] hx hy; exact: ih.
      * apply: ihret.
        -- exact: cumul_ctx_x_app_same.
        -- exact: hctxs.
        -- exact: hctxs.
        -- by rw is_open_term_app inst_case_predicate_context_length.
        -- by rw is_open_term_app inst_case_predicate_context_length elc.
  - (* Proj *)
    by move=> Γ pb p c c' [_ ih] Γ' hc hΓ hΓ' /= hA hB; apply: cumulx_Proj; exact: ih.
  - (* Fix *)
    move=> Γ pb mfix mfix' idx hm Γ' hc hΓ hΓ' /= hA hB.
    have el := esym (All2_fold_length hc).
    have elm := All2_length hm; rw -elm in hB.
    have hfix (Δ : context) : #|Δ| = #|Γ| -> is_closed_context Δ ->
      is_closed_context (Δ ,,, fix_context mfix).
    { move=> hl hΔ; rw on_free_vars_ctx_app hΔ /=; apply: on_free_vars_fix_context.
      apply: forallb_All; apply: forallb_impl hA => d _; rw /test_def hl; exact: id. }
    apply: cumulx_Fix; rw /cumul_mfixpoint.
    apply: All2_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
    split; first exact: ih1.
    split => //; apply: ih2.
    + exact: cumul_ctx_x_app_same.
    + exact: hfix.
    + exact: (hfix Γ' (esym el) hΓ').
    + by rw is_open_term_app fix_context_length.
    + by rw is_open_term_app fix_context_length.
  - (* CoFix *)
    move=> Γ pb mfix mfix' idx hm Γ' hc hΓ hΓ' /= hA hB.
    have el := esym (All2_fold_length hc).
    have elm := All2_length hm; rw -elm in hB.
    have hfix (Δ : context) : #|Δ| = #|Γ| -> is_closed_context Δ ->
      is_closed_context (Δ ,,, fix_context mfix).
    { move=> hl hΔ; rw on_free_vars_ctx_app hΔ /=; apply: on_free_vars_fix_context.
      apply: forallb_All; apply: forallb_impl hA => d _; rw /test_def hl; exact: id. }
    apply: cumulx_CoFix; rw /cumul_mfixpoint.
    apply: All2_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
    split; first exact: ih1.
    split => //; apply: ih2.
    + exact: cumul_ctx_x_app_same.
    + exact: hfix.
    + exact: (hfix Γ' (esym el) hΓ').
    + by rw is_open_term_app fix_context_length.
    + by rw is_open_term_app fix_context_length.
  - (* Prim *)
    move=> Γ pb p p' hp Γ' hc hΓ hΓ' /= hA hB; apply: cumulx_Prim.
    case: hp hA hB => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /=; try by constructor.
    rw /test_prim /= => /andP[/andP[hv1 hd1] ht1] /andP[/andP[hv2 hd2] ht2].
    constructor => //=; [exact: ihd|exact: iht|].
    by apply: All2_fb hv hv1 hv2 _ => x y [_ ih] hx hy; exact: ih.
  - by move=> *; exact: cumulx_beta.
  - by move=> *; exact: cumulx_zeta.
  - (* rel *)
    move=> Γ pb i body hb Γ' hc hΓ hΓ' _ _.
    exact: cumulx_rel_ctx hc hΓ hΓ' hb.
  - by move=> Γ pb ci c u args p brs br h1 h2 *; exact: cumulx_iota h1 h2.
  - by move=> Γ pb mfix idx args narg fn h1 h2 *; exact: cumulx_fix h1 h2.
  - by move=> Γ pb ip p mfix idx args narg fn brs h1 *; exact: cumulx_cofix_case h1.
  - by move=> Γ pb p mfix idx args narg fn h1 *; exact: cumulx_cofix_proj h1.
  - by move=> Γ pb c decl body hd u hb *; exact: (cumulx_delta _ _ _ _ _ _ hd _ hb).
  - by move=> Γ pb p args u arg h *; exact: cumulx_proj h.
  - by move=> Γ pb t u h *; exact: cumulx_rew h.
Qed.


(** ** Typing under cumulative contexts *)

(** The property of a judgment ([PCUICContextConversionTyp.context_cumulativity_prop]). *)
Definition ctx_cumul_judg (Σ : global_env_ext) Γ j :=
  forall Γ', cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ Γ' -> lift_typing0 (typing_x Σ Γ') j.

(** As [PCUICContextConversionTyp.context_cumulativity_wf_app]. *)
Lemma wf_local_x_cumul_ctx_app (Σ : global_env_ext) Γ Γ' Δ :
  cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ Γ' ->
  All_local_env (ctx_cumul_judg Σ) (Γ ,,, Δ) -> wf_local_x Σ (Γ' ,,, Δ).
Proof.
  intros hc hΓ' X.
  eapply All_local_env_app => //.
  eapply All_local_env_app_inv in X as [].
  eapply All_local_env_impl_ind; tea => /=.
  intros Γ'' j H HT.
  eapply HT. 1: now apply cumul_ctx_x_app_same.
  eapply All_local_env_app; auto.
Qed.

Section Typing.
(** The guard axiom, restated for the extended conversion. *)
Context (rg_guard_context_cumulativity : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ}.

Lemma context_cumulativity_prop_x Γ t T :
  Σ ;;; Γ |-x t : T ->
  All_local_env (ctx_cumul_judg Σ) Γ ×
  (forall Γ', cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ Γ' -> Σ ;;; Γ' |-x t : T).
Proof.
  move: Γ t T; apply: (typing_gen_ind_fixed2 cumulx Σ
    (fun Γ t T => forall Γ', cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ Γ' -> Σ ;;; Γ' |-x t : T)
    (ctx_cumul_judg Σ) (fun Γ => All_local_env (ctx_cumul_judg Σ) Γ)).
  - intros Γ j H Γ' hc hΓ'.
    apply lift_typing_impl with (1 := H) => ?? [_ IH].
    now apply IH.
  - by move=> Γ _ HΓ.
  - (* Rel *)
    move=> Γ wfΓ n decl isdecl ihΓ Γ' hcc hΓ'.
    have [d' [hnth' [hcs hrel]]] := All2_fold_nth_r hcc isdecl.
    have hn : S n <= #|Γ'| by have := nth_error_Some_length hnth'; lia.
    have hj := All_local_env_nth_error ihΓ isdecl.
    have hwfs : wf_local_x Σ (skipn (S n) Γ') := All_local_env_skipn _ hΓ'.
    have [_ [s [hs _]]] := hj _ hcs hwfs.
    have hT : Σ ;;; Γ' |-x lift0 (S n) (decl_type decl) : tSort s.
    { exact: (typing_x_weaken_nth Σ Γ' n _ (tSort s) hΓ' hn hs). }
    apply: (@typeg_Cumul _ cumulx Σ Γ' _ _ _ s (@typeg_Rel _ cumulx Σ Γ' n d' hΓ' hnth') hT).
    have ht : Σ ;;; skipn (S n) Γ' ⊢ decl_type d' ≤x[Cumul] decl_type decl.
    { by rw /cumul_pb_decls in hrel; destruct hrel. }
    have hΓ'c := (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ hΓ').
    have hΓc := (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ wfΓ).
    apply: cumulx_weaken_nth => //.
    + have := PCUICContextConversionTyp.nth_error_closed_context hΓ'c hnth'.
      by rw /on_free_vars_decl /test_decl => /andP[].
    + have := PCUICContextConversionTyp.nth_error_closed_context hΓc isdecl.
      rw /on_free_vars_decl /test_decl => /andP[_ h].
      by apply: (is_open_term_length _ h); rw !length_skipn (All2_fold_length hcc).
  - (* Sort *)
    by move=> Γ wfΓ u ihΓ hu Γ' hcc hΓ'; exact: (@typeg_Sort _ cumulx Σ Γ' u hΓ' hu).
  - (* Prod *)
    move=> Γ wfΓ na A B s1 s2 ihΓ hA ihA hB ihB Γ' hcc hΓ'.
    have hA' : lift_typing0 (typing_x Σ Γ') (j_vass_s na A s1) := ihA _ hcc hΓ'.
    apply: (@typeg_Prod _ cumulx Σ Γ' na A B s1 s2 hA').
    apply: ihB.
    + by constructor => //; exact: cumul_decls_x_refl.
    + by constructor => //; exact: lift_sorting_forget_univ hA'.
  - (* Lambda *)
    move=> Γ wfΓ na A t B ihΓ hA ihA ht iht Γ' hcc hΓ'.
    have hA' : lift_typing0 (typing_x Σ Γ') (j_vass na A) := ihA _ hcc hΓ'.
    apply: (@typeg_Lambda _ cumulx Σ Γ' na A t B hA').
    apply: iht.
    + by constructor => //; exact: cumul_decls_x_refl.
    + by constructor.
  - (* LetIn *)
    move=> Γ wfΓ na b B t A ihΓ hb ihb ht iht Γ' hcc hΓ'.
    have hb' : lift_typing0 (typing_x Σ Γ') (j_vdef na b B) := ihb _ hcc hΓ'.
    apply: (@typeg_LetIn _ cumulx Σ Γ' na b B t A hb').
    apply: iht.
    + by constructor => //; exact: cumul_decls_x_refl.
    + by constructor.
  - (* App *)
    move=> Γ wfΓ t na A B u s ihΓ hP ihP ht iht hu ihu Γ' hcc hΓ'.
    exact: (@typeg_App _ cumulx Σ Γ' t na A B s u (ihP _ hcc hΓ') (iht _ hcc hΓ') (ihu _ hcc hΓ')).
  - by move=> Γ wfΓ cst u decl ihΓ hd hc Γ' hcc hΓ'; exact: (@typeg_Const _ cumulx Σ Γ' cst u decl hΓ' hd hc).
  - by move=> Γ wfΓ ind u mdecl idecl hd ihΓ hc Γ' hcc hΓ';
      exact: (@typeg_Ind _ cumulx Σ Γ' ind u mdecl idecl hΓ' hd hc).
  - by move=> Γ wfΓ ind i u mdecl idecl cdecl hd ihΓ hc Γ' hcc hΓ';
      exact: (@typeg_Construct _ cumulx Σ Γ' ind i u mdecl idecl cdecl hΓ' hd hc).
  - (* Case *)
    move=> Γ wfΓ ci p c brs indices ps mdecl idecl isdecl ihΓ eq_npars conv_pctx predctx wf_pred
      cons wf_pctx pret ihpret ihpctx allowed elimrel ind_inst hc ihc notcof ptm wf_brs hbrs
      Γ' hcc hΓ'.
    have wf' : wf_local_x Σ (Γ' ,,, predctx) := wf_local_x_cumul_ctx_app _ _ _ _ hcc hΓ' ihpctx.
    have ci' : forall inst Δ, ctx_inst (Prop_local_conj (typing_x Σ)
        (fun Γ t T => forall Γ', cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ Γ' -> Σ ;;; Γ' |-x t : T))
        Γ inst Δ -> ctx_inst (typing_x Σ) Γ' inst Δ.
    { move=> inst Δ; elim => [|na t i inst0 Δ0 [_ h] _ ih|na b t inst0 Δ0 _ ih]; constructor => //.
      exact: h hcc hΓ'. }
    eapply typeg_Case.
    + exact: isdecl.
    + by apply: ihpret => //; exact: cumul_ctx_x_app_same.
    + exact: ihc hcc hΓ'.
    + by constructor => //; exact: ci'.
    + constructor => //.
      refine (All2i_mapT _ _ _ _ hbrs) => i cdecl br [e hbr].
      split; first exact: e.
      move: hbr; set brctxty := case_branch_type _ _ _ _ _ _ _ _ => - [ihbr [[_ ihb] [_ iht]]].
      have wfb := wf_local_x_cumul_ctx_app _ _ _ _ hcc hΓ' ihbr.
      split => //; split.
      * by apply: ihb => //; exact: cumul_ctx_x_app_same.
      * by apply: iht => //; exact: cumul_ctx_x_app_same.
  - (* Proj *)
    move=> Γ wfΓ p c u mdecl idecl cdecl pdecl isdecl args ihΓ hc ihc hl Γ' hcc hΓ'.
    exact: (@typeg_Proj _ cumulx Σ Γ' p c u mdecl idecl cdecl pdecl args isdecl (ihc _ hcc hΓ') hl).
  - (* Fix *)
    move=> Γ wfΓ mfix n decl types hg hn ihtypes ht iht hb ihb hwf Γ' hcc hΓ'.
    have wf' := wf_local_x_cumul_ctx_app _ _ _ _ hcc hΓ' ihtypes.
    apply: (@typeg_Fix _ cumulx Σ Γ' mfix n decl hΓ' _ hn) => //.
    + exact: (rg_guard_context_cumulativity Fix Σ Γ Γ' mfix hcc hg).
    + eapply (All_impl iht); intros d h; now apply h.
    + eapply (All_impl ihb); intros d h; apply h => //; exact: cumul_ctx_x_app_same.
  - (* CoFix *)
    move=> Γ wfΓ mfix n decl types hg hn ihtypes ht iht hb ihb hwf Γ' hcc hΓ'.
    have wf' := wf_local_x_cumul_ctx_app _ _ _ _ hcc hΓ' ihtypes.
    apply: (@typeg_CoFix _ cumulx Σ Γ' mfix n decl hΓ' _ hn) => //.
    + exact: (rg_guard_context_cumulativity CoFix Σ Γ Γ' mfix hcc hg).
    + eapply (All_impl iht); intros d h; now apply h.
    + eapply (All_impl ihb); intros d h; apply h => //; exact: cumul_ctx_x_app_same.
  - (* Prim *)
    move=> Γ wfΓ p prim_ty cdecl ihΓ hp hd hi hh ih Γ' hcc hΓ'.
    apply: (@typeg_Prim _ cumulx Σ Γ' p prim_ty cdecl hΓ' hp hd hi).
    case: ih => [i|f|s|a wfl hty hdef hvalue]; constructor => //.
    + exact: hty _ hcc hΓ'.
    + exact: hdef _ hcc hΓ'.
    + eapply (All_impl hvalue); intros x h; now apply h.
  - (* Cumul *)
    move=> Γ wfΓ t A B s ihΓ ht iht hB ihB hAB Γ' hcc hΓ'.
    apply: (@typeg_Cumul _ cumulx Σ Γ' t A B s (iht _ hcc hΓ') (ihB _ hcc hΓ')).
    have [_ /andP[_ hA]] := typing_gen_closed cumulx Σ Γ t A ht.
    have [_ /andP[hBo _]] := typing_gen_closed cumulx Σ Γ B _ hB.
    apply: (cumulSpecx_cumul_ctx Σ Cumul Γ Γ' Cumul A B hcc).
    + exact: (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ wfΓ).
    + exact: (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ hΓ').
    + exact: closedn_on_free_vars hA.
    + exact: closedn_on_free_vars hBo.
    + exact: hAB.
Qed.

(** As [PCUICContextConversionTyp.context_cumulativity]. *)
Lemma context_cumulativity_x Γ t T Γ' :
  Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ' -> cumul_ctx_x Cumul Σ Γ' Γ -> Σ ;;; Γ' |-x t : T.
Proof. by move=> h hΓ' hc; exact: (context_cumulativity_prop_x Γ t T h).2 _ hc hΓ'. Qed.

(** As [PCUICContextConversionTyp.context_cumulativity_prop]'s local part:
    a well-formed context stays well formed when a prefix is replaced by
    a smaller one. *)
Lemma wf_local_x_cumul_ctx Γ Γ' Δ :
  wf_local_x Σ (Γ ,,, Δ) -> wf_local_x Σ Γ' -> cumul_ctx_x Cumul Σ Γ' Γ -> wf_local_x Σ (Γ' ,,, Δ).
Proof.
  move=> h hΓ' hc; apply: (wf_local_x_cumul_ctx_app _ _ _ _ hc hΓ').
  exact: (context_cumulativity_prop_x _ _ _ (@typeg_Sort _ cumulx Σ _ sProp h I)).1.
Qed.

End Typing.

(** ** Conversion of contexts *)

Lemma cumulx_pb_cumul (Σ : global_env_ext) Γ pb t u :
  Σ ;;; Γ ⊢ t ≤x[pb] u -> Σ ;;; Γ ⊢ t ≤x[Cumul] u.
Proof. by case: pb => // h; exact: convx_pb. Qed.

(** A cumulativity at [pb] is one at [Cumul]. *)
Lemma cumul_ctx_x_cumul pb Σ Γ' Γ : cumul_ctx_x pb Σ Γ' Γ -> cumul_ctx_x Cumul Σ Γ' Γ.
Proof.
  move=> hc; eapply (All2_fold_impl hc) => Δ Δ' d d'; rw /cumul_pb_decls => h.
  destruct h; constructor => //; exact: cumulx_pb_cumul eqt.
Qed.

(** Conversion of contexts is symmetric (comparisons move from the
    prefixes of [Γ] to those of [Γ']), as MetaRocq's [conv_context_sym]. *)
Lemma conv_ctx_x_sym (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' :
  is_closed_context Γ -> is_closed_context Γ' ->
  cumul_ctx_x Conv Σ Γ Γ' -> cumul_ctx_x Conv Σ Γ' Γ.
Proof.
  move=> hΓ hΓ' h; elim: h hΓ hΓ' => [|d d' Δ Δ' _ ih hd]; first by constructor.
  rw !on_free_vars_ctx_snoc => /andP[hΔ hdo] /andP[hΔ' hdo'].
  have IH := ih hΔ hΔ'; constructor => //.
  have el := All2_fold_length IH.
  have hconv t t' : is_open_term Δ t -> is_open_term Δ' t' ->
    Σ ;;; Δ ⊢ t ≤x[Conv] t' -> Σ ;;; Δ' ⊢ t' ≤x[Conv] t.
  { move=> ht ht' htt; apply: (cumulSpecx_cumul_ctx Σ Conv Δ Δ' Conv t' t IH hΔ hΔ').
    - by rw -el.
    - exact: ht.
    - exact: cumulx_Sym htt. }
  move: hdo hdo'; rw /cumul_pb_decls in hd |- *; destruct hd;
    rw /on_free_vars_decl /test_decl /=.
  - by move=> ht ht'; constructor; [symmetry|exact: hconv].
  - by move=> /andP[hb ht] /andP[hb' ht']; constructor; [symmetry|exact: hconv|exact: hconv].
Qed.

(** As [PCUICContextConversionTyp.context_conversion]. *)
Lemma context_conversion_x (HG : guard_context_cumulativity_x) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ t T Γ' :
  Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ' -> cumul_ctx_x Conv Σ Γ Γ' -> Σ ;;; Γ' |-x t : T.
Proof.
  move=> h hΓ' hc; apply: (context_cumulativity_x HG Σ Γ t T Γ' h hΓ').
  apply: cumul_ctx_x_cumul; apply: conv_ctx_x_sym => //.
  - exact: (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ (typing_gen_wf_local _ h)).
  - exact: (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ hΓ').
Qed.

(** ** The reduction-based relation on contexts *)

(** MetaRocq's [ws_cumul_ctx_pb] for [ws_cumul_pb_x]. *)
Definition ws_cumul_ctx_pb_x (pb : conv_pb) (Σ : global_env_ext) : context -> context -> Type :=
  All2_fold (fun Γ _ => All_decls_alpha_pb pb (fun pb t u => ws_cumul_pb_x pb Σ Γ t u)).

Lemma ws_cumul_ctx_pb_x_cumul_ctx_x pb Σ Γ Γ' :
  ws_cumul_ctx_pb_x pb Σ Γ Γ' -> cumul_ctx_x pb Σ Γ Γ'.
Proof.
  move=> hc; eapply (All2_fold_impl hc) => Δ Δ' d d' h; rw /cumul_pb_decls.
  destruct h; constructor => //; exact: ws_x_cumulSpecx.
Qed.

(** As [PCUICContextConversion.ws_cumul_pb_ws_cumul_ctx], through the
    declarative relation and the assumed [rmb_cumul_ws] (hence the
    [noevar] premises, which typing provides). *)
Lemma ws_cumul_pb_x_cumul_ctx (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} pb pb' Γ Γ' t u :
  rew_env Σ -> ws_cumul_ctx_pb_x pb' Σ Γ' Γ -> is_closed_context Γ' ->
  noevar_ctx Γ' -> noevar t -> noevar u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ' t u.
Proof.
  move=> HE hc hΓ' n1 n2 n3 h.
  have [hΓ ht hu] := ws_x_open _ _ _ _ h.
  have el := All2_fold_length hc.
  apply: (rmb_cumul_ws MB Σ (wfΣ := wfΣ)) => //; try by rw el.
  apply: (cumulSpecx_cumul_ctx Σ pb' Γ Γ') => //.
  - exact: ws_cumul_ctx_pb_x_cumul_ctx_x.
  - exact: ws_x_cumulSpecx.
Qed.

(** As [PCUICContextConversionTyp.closed_context_cumulativity]. *)
Lemma closed_context_cumulativity_x (HG : guard_context_cumulativity_x) (Σ : global_env_ext)
    {wfΣ : wf Σ} pb Γ t T Γ' :
  Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ' -> ws_cumul_ctx_pb_x pb Σ Γ' Γ -> Σ ;;; Γ' |-x t : T.
Proof.
  move=> h hΓ' hc; apply: (context_cumulativity_x HG Σ Γ t T Γ' h hΓ').
  exact: cumul_ctx_x_cumul (ws_cumul_ctx_pb_x_cumul_ctx_x _ _ _ _ hc).
Qed.

End CtxConv.
