(** * Subject reduction for the extended system: the congruences of a match

    The fields [srr_case_brs] ([sr_case_brs_x]) and [srr_case_return]
    ([sr_case_return_x]) of [RewMetaSR.sr_residue], proved under the
    hypotheses of RewMetaSR.v's section (only [MB : rew_meta R] is used).
    MetaRocq's [PCUICSR.sr_red1], cases "Case congruence on branches" and
    "on the return clause".

    - Branches: the context of a branch in the typing rule
      ([case_branch_type]) is [inst_case_branch_context]
      ([PCUICCasesContexts.inst_case_branch_context_eq]), so the step is a
      plain congruence.
    - Return type: the new branch types are typed without MetaRocq's
      [wf_case_branches_types'] (which rebuilds them from the
      declaration): an applied predicate [mkApps (it_mkLambda_or_LetIn Δ t)
      args] of sort [s] stays of sort [s] with any other body of sort [s]
      ([type_mkApps_it_mkLambda_sort]), since only the instance of [Δ] by
      [args] matters (inversion of the abstraction,
      [inversion_it_mkLambda_x], then [RewMetaCtxInst]'s spines). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosedTyp PCUICOnOne
  PCUICCasesContexts PCUICCasesHelper.
From Equations.Type Require Import Relation Relation_Properties.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaValidity RewMetaProved
  RewMetaCtxConv RewMetaSR RewMetaSpine RewMetaCtxInst RewMetaWfUniv.

Set Default Goal Selector "!".

Section SRCase.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

(** ** Branches *)

(** As [PCUICSR.OnOne2_All2i_All2i]. *)
Lemma OnOne2_All2i_All2i_x {A B : Type} {l1 l2 : list A} {l3 : list B} {R1 : A -> A -> Type}
    {R2 R3 : nat -> B -> A -> Type} {n} :
  OnOne2 R1 l1 l2 -> All2i R2 n l3 l1 ->
  (forall n x y, R2 n x y -> R3 n x y) ->
  (forall n x y z, R1 x y -> R2 n z x -> R3 n z y) ->
  All2i R3 n l3 l2.
Proof.
  move=> o; elim: o n l3 => [x y l r|x l l' _ ih] n l3 a h1 h2; depelim a; constructor.
  - by apply: (h2 _ _ _ _ r); assumption.
  - exact: All2i_impl a h1.
  - by apply: h1; assumption.
  - by apply: ih.
Qed.

Lemma OnOne2_Forall2_x {A B : Type} {l1 l2 : list A} {l3 : list B} {R1 : A -> A -> Type}
    {P : B -> A -> Prop} :
  OnOne2 R1 l1 l2 -> Forall2 P l3 l1 ->
  (forall x y z, R1 x y -> P z x -> P z y) -> Forall2 P l3 l2.
Proof.
  move=> o; elim: o l3 => [x y l r|x l l' _ ih] l3 a h; inversion a; subst; constructor => //.
  - by apply: (h _ _ _ r); assumption.
  - by apply: ih.
Qed.

Lemma sr_case_brs_x : sr_case_brs_hyp Σ.
Proof.
  move=> Γ ci p c brs brs' hred T h.
  have [mdecl [idecl [isdecl [indices [data hc]]]]] :=
    inversion_Case cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  destruct data.
  apply: (retype MB Σ HE h _ hc).
  eapply (@typeg_Case _ cumulx Σ Γ ci p c brs' indices ps mdecl idecl isdecl pret_ty scrut_ty).
  - by constructor.
  - constructor.
    + apply: (OnOne2_Forall2_x hred wf_brs) => br br' cdecl [_ e].
      by rw /wf_branch e.
    + apply: (OnOne2_All2i_All2i_x hred brs_ty) => // n br br' cdecl [[r ih] e] [eqc hbr].
      have E : case_branch_type ci mdecl idecl p br' ptm n cdecl =
        case_branch_type ci mdecl idecl p br ptm n cdecl by rw /case_branch_type e.
      rw /ptm in E hbr; rw E -e; split => //.
      move: hbr => /= [hw [hb hs]]; split => //; split => //.
      (* The branch context of the typing rule is [inst_case_branch_context]. *)
      have ec : case_branch_context_gen ci mdecl (pparams p) (puinst p)
        (forget_types (bcontext br)) cdecl = inst_case_branch_context p br :=
        inst_case_branch_context_eq eqc.
      by move: hb; rw ec => hb; have := ih _ hb; rw -ec.
Qed.

(** ** The return type *)

(** The hypotheses of RewMetaCtxInst.v's lemmas. *)
Let CW := fun Σ wfΣ => @rmb_cumul_ws R cf MB Σ wfΣ.
Let RG := rm_guard MB.
Let WS := @typing_x_wf_sort R cf.

(** Cumulativity under a let-in (MetaRocq's [cumulSpec] has the
    congruence for conversion only), by [zeta] on both sides. *)
Lemma cumulx_letin_body Γ na b B X Y :
  is_closed_context (Γ ,, vdef na b B) -> is_open_term (Γ ,, vdef na b B) X ->
  is_open_term (Γ ,, vdef na b B) Y ->
  Σ ;;; Γ ,, vdef na b B ⊢ X ≤x[Cumul] Y ->
  Σ ;;; Γ ⊢ tLetIn na b B X ≤x[Cumul] tLetIn na b B Y.
Proof.
  move=> hc hX hY h.
  move: (hc); rw on_free_vars_ctx_snoc => /andP[hΓ hd].
  move: hd; rw /on_free_vars_decl /test_decl /= => /andP[hb hB].
  have hLX := open_letin _ _ _ _ _ hb hB hX.
  have hLY := open_letin _ _ _ _ _ hb hB hY.
  have hX' := zeta_open Σ (wfΣ := wfΣ) _ _ _ _ _ hΓ hLX.
  have hY' := zeta_open Σ (wfΣ := wfΣ) _ _ _ _ _ hΓ hLY.
  apply: (cumulx_Trans _ _ _ _ (X {0 := b}) _ hΓ hX'); first exact: cumulx_zeta.
  apply: (cumulx_Trans _ _ _ _ (Y {0 := b}) _ hΓ hY'); last by apply: cumulx_Sym; exact: cumulx_zeta.
  have hs : PCUICSubstitution.untyped_subslet Γ [b] [vdef na b B].
  { have := PCUICSubstitution.untyped_cons_let_def Γ [] [] na b B
      (PCUICSubstitution.untyped_emptyslet _).
    by rw subst_empty. }
  have := substitution_cumulSpecx HR Σ Cumul Γ [vdef na b B] [] [b] X Y hs.
  by rw /= hb /=; apply.
Qed.

(** Cumulativity under [it_mkProd_or_LetIn]. *)
Lemma cumulx_it_mkProd Γ Δ X Y :
  is_closed_context (Γ ,,, Δ) -> is_open_term (Γ ,,, Δ) X -> is_open_term (Γ ,,, Δ) Y ->
  Σ ;;; Γ ,,, Δ ⊢ X ≤x[Cumul] Y ->
  Σ ;;; Γ ⊢ it_mkProd_or_LetIn Δ X ≤x[Cumul] it_mkProd_or_LetIn Δ Y.
Proof.
  elim: Δ X Y => [|d Δ IH] X Y //= hc hX hY h.
  move: (hc); rw on_free_vars_ctx_snoc => /andP[hΓ hd].
  case: d hc hd hX hY h => na [b|] B /= hc hd hX hY h; apply: IH => //.
  - move: hd; rw /on_free_vars_decl /test_decl /= => /andP[hb hB].
    exact: (open_letin _ na).
  - move: hd; rw /on_free_vars_decl /test_decl /= => /andP[hb hB].
    exact: (open_letin _ na).
  - exact: cumulx_letin_body.
  - by move: hd; rw /on_free_vars_decl /test_decl /= => hB; exact: (open_prod _ na).
  - by move: hd; rw /on_free_vars_decl /test_decl /= => hB; exact: (open_prod _ na).
  - by apply: cumulx_Prod; [reflexivity|exact: cumulx_Refl|exact: h].
Qed.

(** Inversion of [it_mkLambda_or_LetIn] (MetaRocq's
    [PCUICGeneration.inversion_it_mkLambda_or_LetIn]). *)
Lemma inversion_it_mkLambda_x Γ Δ t A :
  Σ ;;; Γ |-x it_mkLambda_or_LetIn Δ t : A ->
  ∑ B, (Σ ;;; Γ ,,, Δ |-x t : B) × (Σ ;;; Γ ⊢ it_mkProd_or_LetIn Δ B ≤x[Cumul] A).
Proof.
  elim: Δ t A => [|d Δ IH] t A /= h.
  - by exists A; split => //; exact: cumulx_Refl.
  - have [B0 [hb0 c0]] := IH _ _ h.
    have [hΓ _ hB0] := tyx_closed Σ HE (type_it_mkLambda_or_LetIn_x Σ _ _ _ _ hb0).
    have [hΓΔ _ hB0o] := tyx_closed Σ HE hb0.
    clear h; case: d hb0 => na [b|] B /= hb0.
    + have [A' [hb [ht hc]]] :=
        inversion_LetIn cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) hb0.
      exists A'; split => //.
      apply: (cumulx_Trans _ _ _ _ _ _ hΓ hB0 _ c0).
      apply: cumulx_it_mkProd => //.
      exact: (letin_type_open Σ HE _ _ _ _ _ _ hb ht).
    + have [A' [hA [ht hc]]] :=
        inversion_Lambda cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) hb0.
      exists A'; split => //.
      apply: (cumulx_Trans _ _ _ _ _ _ hΓ hB0 _ c0).
      apply: cumulx_it_mkProd => //.
      have [_ [s [hs _]]] := hA.
      apply: (open_prod _ na); first by have [] := tyx_closed Σ HE hs.
      by have [] := tyx_closed Σ HE ht.
Qed.

(** A predicate applied to the arguments of its context has the sort of
    any other body: only the context instance of the arguments matters. *)
Lemma type_mkApps_it_mkLambda_sort Γ Δ t t' args T s :
  #|args| = context_assumptions Δ ->
  Σ ;;; Γ |-x mkApps (it_mkLambda_or_LetIn Δ t) args : T ->
  (wf_local_x Σ (Γ ,,, Δ) -> Σ ;;; Γ ,,, Δ |-x t' : tSort s) ->
  Σ ;;; Γ |-x mkApps (it_mkLambda_or_LetIn Δ t') args : tSort s.
Proof.
  move=> hl h ht'.
  have [A [hf sp]] := rmb_inversion_mkApps MB Σ Γ _ _ _ HE h.
  have [B [hb c]] := inversion_it_mkLambda_x _ _ _ _ hf.
  move: {ht'} (ht' (typing_x_wf_local Σ (wfΣ := wfΣ) _ _ _ HE hb)) => ht'.
  have hlam := type_it_mkLambda_or_LetIn_x Σ _ _ _ _ hb.
  have [_ [sA [hA _]]] := rmb_validity MB Σ _ _ _ HE hf.
  have ws := rmb_cumul_ws_typed MB Σ (wfΣ := wfΣ) Γ Cumul _ _ _ sA HE hlam hA c.
  have isB := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hlam.
  have sp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) Γ _ _ _ _ HE sp isB ws.
  have sp'' : typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ B) (args ++ []) T by rw app_nil_r.
  have ci := typing_spine_ctx_inst_x CW HR RG WS Σ (wfΣ := wfΣ) HE Γ Δ B args [] T hl sp''.
  apply: (type_mkApps_x Σ _ _ _ _ _ (type_it_mkLambda_or_LetIn_x Σ _ _ _ _ ht')).
  apply: (wf_arity_spine_typing_spine_x CW HR RG WS Σ (wfΣ := wfΣ) HE).
  - exact: (isType_it_mkProd_or_LetIn_sort_x WS Σ (wfΣ := wfΣ) Γ Δ s
      (typing_x_wf_local Σ (wfΣ := wfΣ) _ _ _ HE ht') (WS _ _ _ _ _ ht')).
  - have := arity_spine_ctx_inst_x Σ ci (tSort s) [] (tSort s) (arity_spine_x_nil _ _ _).
    by rw List.rev_involutive app_nil_r.
Qed.

(** Reduction under [it_mkLambda_or_LetIn]. *)
Lemma redx_it_mkLambda Γ Δ t t' :
  Σ ;;; Γ ,,, Δ |- t ⇝x* t' -> Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t ⇝x* it_mkLambda_or_LetIn Δ t'.
Proof.
  elim: Δ t t' => [|[na [b|] B] Δ IH] t t' //= h; apply: IH.
  - exact: (redx_ctx Σ _ [LetIn_in na b B]).
  - exact: (redx_ctx Σ _ [Lambda_bd na B]).
Qed.

(** Cumulativity of the heads of applications. *)
Lemma cumulx_mkApps_l Γ pb f f' l :
  Σ ;;; Γ ⊢ f ≤x[pb] f' -> Σ ;;; Γ ⊢ mkApps f l ≤x[pb] mkApps f' l.
Proof.
  elim: l f f' => [|a l IH] f f' //= h; apply: IH.
  by apply: cumulx_App => //; exact: cumulx_Refl.
Qed.

Lemma sr_case_return_x : sr_case_return_hyp Σ.
Proof.
  move=> Γ ci p preturn' c brs [r ih] T h.
  have [mdecl [idecl [isdecl [indices [data hc]]]]] :=
    inversion_Case cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  destruct data.
  (* The predicate context of the typing rule is [inst_case_predicate_context]. *)
  have epc : predctx = inst_case_predicate_context p :=
    PCUICCasesContexts.inst_case_predicate_context_eq conv_pctx.
  have pret' : Σ ;;; Γ ,,, predctx |-x preturn' : tSort ps by rw epc; apply: ih; rw -epc.
  have r' : Σ ;;; Γ ,,, predctx |- preturn p ⇝x preturn' by rw epc.
  have hptm := type_it_mkLambda_or_LetIn_x Σ _ _ _ _ pret_ty.
  have hptm' := type_it_mkLambda_or_LetIn_x Σ _ _ _ _ pret'.
  have [hΓ hptmo _] := tyx_closed Σ HE hptm.
  have [_ hptmo' _] := tyx_closed Σ HE hptm'.
  have cv : Σ ;;; Γ ⊢ ptm ≤x[Conv] it_mkLambda_or_LetIn predctx preturn'.
  { apply: ws_x_cumulSpecx; apply: (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) Γ Conv _ _ HE hΓ hptmo).
    apply: redx_it_mkLambda; exact: rt_step r'. }
  have hca : context_assumptions predctx = S (context_assumptions (ind_indices idecl)).
  { rw epc /inst_case_predicate_context /inst_case_context context_assumptions_subst_context
      context_assumptions_subst_instance (PCUICCasesContexts.alpha_eq_context_assumptions _ _ conv_pctx)
      /ind_predicate_context /=.
    by len. }
  have hsc : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci p ps mdecl idecl
    indices predctx by constructor.
  have hbrs : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci p ps mdecl idecl ptm brs
    by constructor.
  have hto := @typeg_Case _ cumulx Σ Γ ci p c brs indices ps mdecl idecl isdecl pret_ty scrut_ty hsc hbrs.
  have [_ _ hto'] := tyx_closed Σ HE hto.
  have hsc' : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci
    (set_preturn p preturn') ps mdecl idecl indices predctx by constructor.
  have hbrs' : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci (set_preturn p preturn')
    ps mdecl idecl (it_mkLambda_or_LetIn predctx preturn') brs.
  { constructor => //.
    move: (All2i_nth_hyp _ _ _ brs_ty) => a.
    apply: (All2i_impl a) => n cdecl br [hnth [eqc hbr]]; split => //.
    move: hbr; rw /case_branch_type /case_branch_type_gen /ptm /= => -[hw [hb hs]].
    have hlen := @cstr_indices_length _ Σ.1 wfΣ (ci.(ci_ind), n) mdecl idecl cdecl (conj isdecl hnth).
    set brctx := case_branch_context_gen _ _ _ _ _ _ in hw hb hs |- *.
    have hbl : #|brctx| = #|cstr_args cdecl|.
    { rw /brctx /case_branch_context_gen /pre_case_branch_context_gen /inst_case_context map2_length;
      len; rw (All2_length eqc); len; lia. }
    move: hs; rw !lift_it_mkLambda_or_LetIn => hs.
    (* The new branch type has the sort of the old one. *)
    have hs' := type_mkApps_it_mkLambda_sort _ _ _
      (lift #|cstr_args cdecl| (#|predctx| + 0) preturn') _ _ ps _ hs.
    have {}hs' := hs'
      ltac:(by rw length_app !length_map /= context_assumptions_lift_context hca hlen Nat.add_1_r)
      (fun _ => ltac:(rw Nat.add_0_r -hbl; exact: (rmb_weakening_typing MB Σ (wfΣ := wfΣ)
        Γ predctx brctx preturn' (tSort ps) HE hw pret'))).
    split => //; split => //.
    apply: (@typeg_Cumul _ cumulx Σ _ _ _ _ _ hb hs').
    rw -lift_it_mkLambda_or_LetIn.
    apply: cumulx_mkApps_l; apply: convx_pb.
    have [hbc _ _] := tyx_closed Σ HE hb.
    rw -hbl.
    exact: (weakening_cumulSpecx HR Σ (wfΣ := wfΣ) Conv Γ [] brctx _ _ hΓ hbc hptmo hptmo' cv). }
  have hnew := @typeg_Case _ cumulx Σ Γ ci (set_preturn p preturn') c brs indices ps mdecl idecl isdecl
    pret' scrut_ty hsc' hbrs'.
  apply: (retype MB Σ HE h hnew).
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hto' _ hc).
  apply: cumulx_mkApps_l; apply: cumulx_Sym; exact: cv.
Qed.

End SRCase.
