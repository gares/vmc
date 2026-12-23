(** * Renaming for the extended typing (replay of PCUICRenameTyp)

    [typing_rename_x]: the extended typing [RewTyping.typing_x] is stable
    under renaming, MetaRocq's [PCUICRenameTyp.typing_rename] for
    [typing_x]. The proof replays MetaRocq's [typing_rename_prop] case by
    case; [renaming_x] is MetaRocq's [renaming] ([PCUICRenameDef]) with
    [wf_local_x] for [wf_local].

    ** What is reused, what is restated

    - Everything syntactic is MetaRocq's, unchanged: [urenaming] and its
      lemmas ([PCUICRenameConv]), the renaming of case contexts, branch
      types and fixpoint checks ([PCUICRenameTyp]:
      [rename_case_predicate_context], [rename_case_branch_type],
      [rename_wf_fixpoint], ...), the closedness of declarations from
      MetaRocq's [wf] ([declared_constant_closed_type], ...), the guard
      axiom [fix_guard_rename] (stated on [urenaming] only).
    - The scoping of typed terms is [RewTypingClosed.typing_gen_closed].
    - The conversion rule needs the renaming of the extended cumulativity
      ([cumulSpecx]): [RewMetaSubst.cumulSpecx_renameP], MetaRocq's
      [PCUICRenameTyp.cumulSpec_renameP] with [cumulSpecx] for
      [cumulSpec0]; it needs the rule conditions ([rew_rules_ok R], a
      section variable).
    - The induction is on one derivation in a fixed environment, well
      formed for MetaRocq ([wf Σ]): [typing_gen_ind_fixed2], the structural
      principle [RewTypingInd.typing_gen_ind_fixed] in which the case of
      a fixpoint also gives the property of the context of its bodies
      ([PΓ (Γ ,,, fix_context mfix)], as MetaRocq's [typing_ind_env]):
      the derivation of a body contains one of that context, and the
      fixpoint is not empty. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst PCUICPrimitive
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed PCUICEquality PCUICRenameDef
  PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardCondition
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp PCUICRenameConv
  PCUICRenameTyp PCUICCumulativitySpec.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewMetaSubst.
Import ListNotations.

Set Equations With UIP.
Set Default Goal Selector "!".

(** ** The structural principle, with the context of the fixpoint bodies *)

Section Fixed2.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext).
Context (P : context -> term -> term -> Type) (Pj : context -> judgment -> Type)
  (PΓ : context -> Type).

Local Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ).
Local Abbreviation TP := (Prop_local_conj (typing_gen cmp Σ) P).

Context (Xj : forall Γ j, lift_typing_conj (typing_gen cmp Σ) P Γ j -> Pj Γ j).
Context (XΓ : forall Γ (wfΓ : wfl Γ), All_local_env Pj Γ -> PΓ Γ).
Context (XRel : forall Γ (wfΓ : wfl Γ) n decl,
  nth_error Γ n = Some decl -> PΓ Γ -> P Γ (tRel n) (lift0 (S n) decl.(decl_type))).
Context (XSort : forall Γ (wfΓ : wfl Γ) u,
  PΓ Γ -> wf_sort Σ u -> P Γ (tSort u) (tSort (Sort.super u))).
Context (XProd : forall Γ (wfΓ : wfl Γ) na t b s1 s2,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vass_s na t s1) -> Pj Γ (j_vass_s na t s1) ->
  Σ ;;; Γ ,, vass na t |-[cmp] b : tSort s2 -> P (Γ ,, vass na t) b (tSort s2) ->
  P Γ (tProd na t b) (tSort (Sort.sort_of_product s1 s2))).
Context (XLambda : forall Γ (wfΓ : wfl Γ) na t b bty,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vass na t) -> Pj Γ (j_vass na t) ->
  Σ ;;; Γ ,, vass na t |-[cmp] b : bty -> P (Γ ,, vass na t) b bty ->
  P Γ (tLambda na t b) (tProd na t bty)).
Context (XLetIn : forall Γ (wfΓ : wfl Γ) na b b_ty b' b'_ty,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vdef na b b_ty) -> Pj Γ (j_vdef na b b_ty) ->
  Σ ;;; Γ ,, vdef na b b_ty |-[cmp] b' : b'_ty -> P (Γ ,, vdef na b b_ty) b' b'_ty ->
  P Γ (tLetIn na b b_ty b') (tLetIn na b b_ty b'_ty)).
Context (XApp : forall Γ (wfΓ : wfl Γ) t na A B u s,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] tProd na A B : tSort s -> P Γ (tProd na A B) (tSort s) ->
  Σ ;;; Γ |-[cmp] t : tProd na A B -> P Γ t (tProd na A B) ->
  Σ ;;; Γ |-[cmp] u : A -> P Γ u A ->
  P Γ (tApp t u) (B {0 := u})).
Context (XConst : forall Γ (wfΓ : wfl Γ) cst u (decl : constant_body),
  PΓ Γ -> declared_constant Σ.1 cst decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  P Γ (tConst cst u) (subst_instance u (cst_type decl))).
Context (XInd : forall Γ (wfΓ : wfl Γ) ind u mdecl idecl,
  declared_inductive Σ.1 ind mdecl idecl -> PΓ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  P Γ (tInd ind u) (subst_instance u (ind_type idecl))).
Context (XConstruct : forall Γ (wfΓ : wfl Γ) ind i u mdecl idecl cdecl,
  declared_constructor Σ.1 (ind, i) mdecl idecl cdecl -> PΓ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  P Γ (tConstruct ind i u) (type_of_constructor mdecl cdecl (ind, i) u)).
Context (XCase : forall Γ (wfΓ : wfl Γ) ci p c brs indices ps mdecl idecl
  (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
  PΓ Γ ->
  mdecl.(ind_npars) = ci.(ci_npar) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
  wfl (Γ ,,, predctx) ->
  forall pret : Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps,
  P (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  PΓ (Γ ,,, predctx) ->
  is_allowed_elimination Σ idecl.(ind_kelim) ps ->
  isSortRel ps ci.(ci_relevance) ->
  ctx_inst TP Γ (p.(pparams) ++ indices)
    (List.rev (subst_instance p.(puinst) (mdecl.(ind_params) ,,, idecl.(ind_indices) : context))) ->
  Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  P Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  isCoFinite mdecl.(ind_finite) = false ->
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  wf_branches idecl brs ->
  All2i (fun i cdecl br =>
    (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
    (PΓ (Γ ,,, brctxty.1) ×
      TP (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
      TP (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) 0 idecl.(ind_ctors) brs ->
  P Γ (tCase ci p c brs) (mkApps ptm (indices ++ [c]))).
Context (XProj : forall Γ (wfΓ : wfl Γ) (p : projection) c u mdecl idecl cdecl pdecl
  (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ->
  P Γ c (mkApps (tInd p.(proj_ind) u) args) ->
  #|args| = ind_npars mdecl ->
  P Γ (tProj p c) (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type)))).
Context (XFix : forall Γ (wfΓ : wfl Γ) mfix n decl,
  let types := fix_context mfix in
  fix_guard Σ Γ mfix ->
  nth_error mfix n = Some decl ->
  PΓ (Γ ,,, types) ->
  All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
  All (on_def_type Pj Γ) mfix ->
  All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
  All (on_def_body Pj types Γ) mfix ->
  wf_fixpoint Σ mfix ->
  P Γ (tFix mfix n) decl.(dtype)).
Context (XCoFix : forall Γ (wfΓ : wfl Γ) mfix n decl,
  let types := fix_context mfix in
  cofix_guard Σ Γ mfix ->
  nth_error mfix n = Some decl ->
  PΓ (Γ ,,, types) ->
  All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
  All (on_def_type Pj Γ) mfix ->
  All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
  All (on_def_body Pj types Γ) mfix ->
  wf_cofixpoint Σ mfix ->
  P Γ (tCoFix mfix n) decl.(dtype)).
Context (XPrim : forall Γ (wfΓ : wfl Γ) (p : prim_val term) prim_ty cdecl,
  PΓ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps (typing_gen cmp Σ) Σ Γ p ->
  primitive_typing_hyps (fun Γ t T => P Γ t T) Σ Γ p ->
  P Γ (tPrim p) (prim_type p prim_ty)).
Context (XCumul : forall Γ (wfΓ : wfl Γ) t A B s,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] t : A -> P Γ t A ->
  Σ ;;; Γ |-[cmp] B : tSort s -> P Γ B (tSort s) ->
  cmp Σ Γ A B ->
  P Γ t B).

Fixpoint typing_gen_ind_fixed2 Γ t T (d : Σ ;;; Γ |-[cmp] t : T) {struct d} : PΓ Γ × P Γ t T.
Proof.
  pose LJ := fun Γ j (l : lift_typing0 (typing_gen cmp Σ Γ) j) =>
    Xj Γ j (lift_typing_map (fun t T d => (d, (typing_gen_ind_fixed2 Γ t T d).2)) j l).
  pose WL := fun Γ (a : wfl Γ) => XΓ Γ a (All_local_env_map LJ Γ a).
  pose IH := fun Γ t T (d : Σ ;;; Γ |-[cmp] t : T) => (typing_gen_ind_fixed2 Γ t T d).2.
  pose IHΓ := fun Γ t T (d : Σ ;;; Γ |-[cmp] t : T) => (typing_gen_ind_fixed2 Γ t T d).1.
  case: d.
  - move=> n decl a e; exact (WL _ a, XRel _ a _ _ e (WL _ a)).
  - move=> s a hs; exact (WL _ a, XSort _ a _ (WL _ a) hs).
  - move=> na A B s1 s2 l d.
    exact (IHΓ _ _ _ l.2.π2.1, XProd _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> na A t0 B l d.
    exact (IHΓ _ _ _ l.2.π2.1, XLambda _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> na b B t0 A l d.
    exact (IHΓ _ _ _ l.2.π2.1, XLetIn _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> t0 na A B s u d1 d2 d3.
    exact (IHΓ _ _ _ d1, XApp _ (typing_gen_wf_local cmp d1) _ _ _ _ _ _ (IHΓ _ _ _ d1)
      d1 (IH _ _ _ d1) d2 (IH _ _ _ d2) d3 (IH _ _ _ d3)).
  - move=> cst u decl a hd hc; exact (WL _ a, XConst _ a _ _ _ (WL _ a) hd hc).
  - move=> ind u mdecl idecl a hd hc; exact (WL _ a, XInd _ a _ _ _ _ hd (WL _ a) hc).
  - move=> ind i u mdecl idecl cdecl a hd hc;
      exact (WL _ a, XConstruct _ a _ _ _ _ _ _ hd (WL _ a) hc).
  - move=> ci p c brs indices ps mdecl idecl predctx ptm hd hp hc
      [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance ind_inst not_cofinite]
      [wf_brs brs_ty].
    split; first exact (IHΓ _ _ _ hc).
    apply: (XCase _ (typing_gen_wf_local cmp hc) ci p c brs indices ps mdecl idecl hd
      (IHΓ _ _ _ hc) eq_npars conv_pctx wf_pred cons wf_pctx hp (IH _ _ _ hp) (IHΓ _ _ _ hp)
      allowed_elim elim_relevance
      (ctx_inst_map _ (fun t T d => (d, IH _ _ _ d)) _ _ ind_inst)
      hc (IH _ _ _ hc) not_cofinite wf_brs).
    refine (All2i_mapT _ _ _ _ brs_ty) => i cdecl br [e [w [h1 h2]]].
    exact (e, (IHΓ _ _ _ h1, ((h1, IH _ _ _ h1), (h2, IH _ _ _ h2)))).
  - move=> p c u mdecl idecl cdecl pdecl args hd hc hl.
    exact (IHΓ _ _ _ hc, XProj _ (typing_gen_wf_local cmp hc) _ _ _ _ _ _ _ hd _ (IHΓ _ _ _ hc)
      hc (IH _ _ _ hc) hl).
  - move=> mfix n decl a hg hn ht hb hw.
    exact (WL _ a, XFix _ a _ _ _ hg hn
      (All_nth_error _ _ _ _ _
        (All_mapT (Q := fun _ => PΓ (Γ ,,, fix_context mfix)) (fun d h => IHΓ _ _ _ h.1) _ hb) hn)
      ht (All_mapT (fun d h => LJ _ _ h) _ ht)
      hb (All_mapT (fun d h => LJ _ _ h) _ hb) hw).
  - move=> mfix n decl a hg hn ht hb hw.
    exact (WL _ a, XCoFix _ a _ _ _ hg hn
      (All_nth_error _ _ _ _ _
        (All_mapT (Q := fun _ => PΓ (Γ ,,, fix_context mfix)) (fun d h => IHΓ _ _ _ h.1) _ hb) hn)
      ht (All_mapT (fun d h => LJ _ _ h) _ ht)
      hb (All_mapT (fun d h => LJ _ _ h) _ hb) hw).
  - move=> p prim_ty cdecl a hp hd hi hh.
    exact (WL _ a, XPrim _ a _ _ _ (WL _ a) hp hd hi hh
      (primitive_typing_hyps_map _ _ (fun t T d => IH _ _ _ d) _ hh)).
  - move=> t0 A B s d1 d2 hc.
    exact (IHΓ _ _ _ d1, XCumul _ (typing_gen_wf_local cmp d1) _ _ _ _ (IHΓ _ _ _ d1)
      d1 (IH _ _ _ d1) d2 (IH _ _ _ d2) hc).
Defined.

End Fixed2.

(** ** Renaming *)

Open Scope sigma_scope.
Set Keyed Unification.

Section Renaming.
Context `{R : rew_rules} {cf : checker_flags}.

(** The rule conditions: the renaming of the extended cumulativity
    ([RewMetaSubst.cumulSpecx_renameP], MetaRocq's
    [PCUICRenameTyp.cumulSpec_renameP] with [cumulSpecx] for
    [cumulSpec0]) needs them. *)
Context (HR : rew_rules_ok R).

(** MetaRocq's [PCUICRenameDef.renaming], for [wf_local_x]. *)
Definition renaming_x P Σ Γ Δ f := wf_local_x Σ Δ × urenaming P Γ Δ f.

Lemma renaming_x_extP P P' Σ Γ Δ f :
  P ≐1 P' -> renaming_x P Σ Γ Δ f -> renaming_x P' Σ Γ Δ f.
Proof. by move=> hP [h1 h2]; split => //; apply: urenaming_ext h2. Qed.

Lemma renaming_x_vass P Σ Γ Δ na A f :
  wf_local_x Σ (Δ ,, vass na (rename f A)) ->
  renaming_x P Σ Γ Δ f ->
  renaming_x (shiftnP 1 P) Σ (Γ ,, vass na A) (Δ ,, vass na (rename f A)) (shiftn 1 f).
Proof. by move=> hΓ [_ h]; split => //; exact: urenaming_vass. Qed.

Lemma renaming_x_vdef P Σ Γ Δ na b B f :
  wf_local_x Σ (Δ ,, vdef na (rename f b) (rename f B)) ->
  renaming_x P Σ Γ Δ f ->
  renaming_x (shiftnP 1 P) Σ (Γ ,, vdef na b B) (Δ ,, vdef na (rename f b) (rename f B)) (shiftn 1 f).
Proof. by move=> hΓ [_ h]; split => //; exact: urenaming_vdef. Qed.

Lemma meta_conv_x {Σ Γ t A B} : Σ ;;; Γ |-x t : A -> A = B -> Σ ;;; Γ |-x t : B.
Proof. by move=> h <-. Qed.

(** The property of a judgment. *)
Definition rename_judg_x (Σ : global_env_ext) Γ j :=
  forall P Δ f, renaming_x (shiftnP #|Γ| P) Σ Γ Δ f ->
    lift_typing0 (fun t T => Σ ;;; Δ |-x rename f t : rename f T) j.

(** MetaRocq's [wf_local_app_renaming]. *)
Lemma wf_local_x_app_renaming P Σ Γ Δ :
  All_local_rel (rename_judg_x Σ) Γ Δ ->
  forall Δ' f,
  renaming_x (shiftnP #|Γ| P) Σ Γ Δ' f ->
  wf_local_x Σ (Δ' ,,, rename_context f Δ).
Proof.
  intros. destruct X0 as [a u].
  induction X using All_local_rel_ind1.
  1: now apply a.
  rw rename_context_snoc /=. apply All_local_env_snoc; auto.
  eapply PCUICEnvTyping.lift_typing_map with (j := j_decl _) => //.
  eapply X.
  split; auto.
  eapply urenaming_ext.
  { now rw length_app -shiftnP_add. }
  { reflexivity. } now eapply urenaming_context.
Qed.

Lemma wf_local_x_closed_context Σ {wfΣ : wf Σ.1} Γ : wf_local_x Σ Γ -> is_closed_context Γ.
Proof.
  move=> h.
  have [hc _] := typing_gen_closed cumulx Σ (wfΣ := wfΣ) Γ (tSort sProp) _
    (typeg_Sort _ _ _ sProp h I).
  exact: closed_ctx_on_free_vars.
Qed.

Hint Rewrite <- Upn_ren : sigma.

Section Fixed.
Context (Σ : global_env_ext) {wfΣ : wf Σ.1}.

Lemma typing_rename_prop_x Γ t T :
  Σ ;;; Γ |-x t : T ->
  All_local_env (rename_judg_x Σ) Γ ×
  (forall P Δ f, renaming_x (shiftnP #|Γ| P) Σ Γ Δ f ->
    Σ ;;; Δ |-x rename f t : rename f T).
Proof.
  move: Γ t T; apply: (typing_gen_ind_fixed2 cumulx Σ
    (fun Γ t T => forall P Δ f, renaming_x (shiftnP #|Γ| P) Σ Γ Δ f ->
       Σ ;;; Δ |-x rename f t : rename f T)
    (rename_judg_x Σ) (fun Γ => All_local_env (rename_judg_x Σ) Γ)).

  - intros Γ j H P Δ f Hr.
    apply lift_typing_impl with (1 := H) => t T [_ IH].
    now eapply IH.

  - intros Γ _ HΓ. assumption.

  - intros Γ wfΓ n decl isdecl ihΓ P Δ f hf.
    simpl in *.
    eapply hf in isdecl as h => //.
    2:{ rw /shiftnP. eapply nth_error_Some_length in isdecl. now nat_compare_specs. }
    destruct h as [decl' [isdecl' [? [h1 h2]]]].
    rw lift0_rename rename_compose h1 -lift0_rename.
    econstructor. all: auto. apply hf.

  - intros Γ wfΓ l X H0 P Δ f [hΔ hf].
    simpl. constructor. all: auto.

  - intros Γ wfΓ na A B s1 s2 X hA ihA hB ihB P Δ f hf.
    assert (lift_typing0 (typing_x Σ Δ) (j_vass_s na (rename f A) s1)).
    + eapply ihA; eauto.
    + rw /=. econstructor; tas.
      eapply ihB; eauto.
      simpl.
      cbn [snoc List.length] in *. eapply renaming_x_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_x_vass. 2: eauto.
      constructor.
      * destruct hf as [hΔ hf]. assumption.
      * eapply lift_sorting_forget_univ, X0.
  - intros Γ wfΓ na A t B X hA ihA ht iht P Δ f hf.
    assert (lift_typing0 (typing_x Σ Δ) (j_vass na (rename f A))).
    + eapply ihA; eauto.
    + simpl. econstructor; tas.
      eapply iht; eauto; simpl.
      cbn [snoc List.length] in *. eapply renaming_x_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_x_vass. 2: eauto.
      constructor; tas.
      destruct hf as [hΔ hf]. assumption.
  - intros Γ wfΓ na b B t A X hbB ihbB ht iht P Δ f hf.
    assert (lift_typing0 (typing_x Σ Δ) (j_vdef na (rename f b) (rename f B))).
    + eapply ihbB; tea.
    + simpl. econstructor; tas.
      eapply iht; tea.
      cbn [snoc List.length] in *. eapply renaming_x_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_x_vdef. 2: eauto.
      constructor; tas.
      destruct hf as [hΔ hf]. assumption.
  - intros Γ wfΓ t na A B u s X hty ihty ht iht hu ihu P Δ f hf.
    simpl. eapply meta_conv_x.
    + eapply typeg_App.
      * simpl in ihty. eapply ihty; tea.
      * simpl in iht. eapply iht. eassumption.
      * eapply ihu. eassumption.
    + autorewrite with sigma. rw !subst1_inst. sigma.
      eapply inst_ext => i.
      unfold subst_cons, ren, shiftn, subst_compose. simpl.
      destruct i.
      * simpl. reflexivity.
      * simpl. replace (i - 0) with i by lia.
        reflexivity.
  - intros Γ wfΓ cst u decl X0 isdecl hconst P Δ f hf.
    simpl. eapply meta_conv_x.
    + eapply typeg_Const. all: eauto. apply hf.
    + rw rename_subst_instance. f_equal.
      rw rename_closed. 2: auto.
      eapply declared_constant_closed_type. all: eauto.
  - intros Γ wfΓ ind u mdecl idecl isdecl X0 hconst P Δ σ hf.
    simpl. eapply meta_conv_x.
    + eapply typeg_Ind. all: eauto. apply hf.
    + rw rename_subst_instance. f_equal.
      rw rename_closed. 2: auto.
      eapply declared_inductive_closed_type. all: eauto.
  - intros Γ wfΓ ind i u mdecl idecl cdecl isdecl X0 hconst P Δ f hf.
    simpl. eapply meta_conv_x.
    + eapply typeg_Construct. all: eauto. apply hf.
    + rw rename_closed. 2: reflexivity.
      eapply declared_constructor_closed_type. all: eauto.
  - intros Γ wfΓ ci p c brs indices ps mdecl idecl isdecl.
    intros IHΔ ci_npar eqpctx predctx wfp cup wfpctx Hpret IHpret IHpredctx isallowed Her.
    intros IHctxi Hc IHc iscof ptm wfbrs Hbrs P Δ f Hf.
    simpl.
    rw rename_mkApps.
    rw map_app. simpl.
    rw /ptm. rw rename_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    * erewrite rename_predicate_preturn.
      rw rename_case_predicate_context //.
      eapply typeg_Case; eauto; tea; rw - ?rename_case_predicate_context.
      7,10: constructor; eauto; tea; rw - ?rename_case_predicate_context.
      all:tea.
      + simpl. eapply IHpret.
        split.
        ++ apply All_local_env_app_inv in IHpredctx as [].
          eapply wf_local_x_app_renaming; eauto.
        ++ rw /predctx length_app.
           eapply urenaming_ext.
           { now rw -shiftnP_add. }
           { reflexivity. }
          relativize #|pcontext p|; [eapply urenaming_context|].
          { apply Hf. }
          now rw case_predicate_context_length.
      + simpl. unfold Datatypes.id.
        specialize (IHc _ _ _ Hf).
        now rw rename_mkApps map_app in IHc.
      + now eapply rename_wf_predicate.
      + simpl. eauto.
        apply All_local_env_app_inv in IHpredctx as [].
        eapply wf_local_x_app_renaming; eauto.
      + revert IHctxi.
        rw /= /Datatypes.id -map_app.
        rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
        { pose proof (declared_inductive_closed_pars_indices isdecl).
          now rw closedn_subst_instance_context. }
        rw rename_context_telescope.
        rw rename_telescope_shiftn0.
        clear -P Δ f Hf.
        induction 1.
        { constructor; auto. }
        { destruct t0; simpl. rw rename_telescope_cons.
          constructor; cbn; [eapply t1; exact Hf|].
          now rw rename_subst_telescope /= in IHIHctxi. }
        { simpl. rw rename_telescope_cons.
          constructor; cbn; eauto.
          now rw rename_subst_telescope /= in IHIHctxi. }
      + now eapply rename_wf_branches.
      + eapply Forall2_All2 in wfbrs.
        eapply All2i_All2_mix_left in Hbrs; eauto.
        eapply All2i_nth_hyp in Hbrs.
        eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
        set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
        intros (Hnth & wfbr & eqbctx & IHbctx & (Hbod & IHbod) & Hbty & IHbty).
        rw -(rename_closed_constructor_body mdecl cdecl f).
        { eapply (declared_constructor_closed (c:=(ci.(ci_ind),i))); eauto.
          split; eauto. }
        split; auto.
        { simpl. rw -rename_cstr_branch_context //.
          1:eapply (declared_inductive_closed_params isdecl).
          rw rename_closedn_ctx //.
          eapply closed_cstr_branch_context. split; tea. }
        cbn -[case_branch_type].
        rw case_branch_type_fst.
        rw -rename_case_branch_context_gen //.
        2-3:len.
        1:exact (declared_inductive_closed_params isdecl).
        1:rw (wf_branch_length wfbr) //.
        1:rw (wf_predicate_length_pars wfp).
        1:now rw (declared_minductive_ind_npars isdecl).
        set (brctx' := rename_context f _).
        assert (wf_local_x Σ (Δ ,,, brctx')).
        { apply All_local_env_app_inv in IHbctx as [].
          eapply wf_local_x_app_renaming; tea. }
        split => //.
        rw rename_case_predicate_context // rename_case_branch_type //.
        split.
        { eapply IHbod => //.
          split => //.
          * eapply urenaming_ext.
          { now rw app_context_length -shiftnP_add. }
          { reflexivity. }
          relativize #|bcontext br|; [eapply urenaming_context|].
          1:apply Hf. rw case_branch_context_length //. }
        { eapply IHbty. split=> //.
          rw /brctx' case_branch_type_fst.
          rw (wf_branch_length wfbr).
          eapply urenaming_ext.
          { now rw app_context_length -shiftnP_add. }
          { reflexivity. }
          rw -(wf_branch_length wfbr).
          rw -/(rename_context f _).
          relativize #|bcontext br|; [eapply urenaming_context, Hf|len].
          now rw case_branch_context_length. }
    * rw /predctx case_predicate_context_length //.
  - intros Γ wfΓ p c u mdecl idecl cdecl pdecl isdecl args X0 hc ihc e
           P Δ f hf.
    simpl. eapply meta_conv_x.
    + eapply typeg_Proj.
      * eassumption.
      * eapply meta_conv_x.
        -- eapply ihc; tea.
        -- rw rename_mkApps. simpl. reflexivity.
      * rw length_map. assumption.
    + rw rename_subst0. simpl. rw map_rev. f_equal.
      rw rename_subst_instance. f_equal.
      rw rename_closedn. 2: reflexivity.
      eapply declared_projection_closed_type in isdecl.
      rw List.length_rev. rw e. assumption.
  - intros Γ wfΓ mfix n decl types H1 hdecl X hmfixt ihmfixt hmfixb ihmfixb wffix P Δ f hf.
    apply All_local_env_app_inv in X as [_ X].
    eapply wf_local_x_app_renaming in X; tea.
    simpl. eapply meta_conv_x.
    + eapply typeg_Fix.
      * apply hf.
      * destruct hf; eapply fix_guard_rename; eauto.
      * rw nth_error_map. rw hdecl. simpl. reflexivity.
      * apply All_map, (All_impl ihmfixt).
        intros x t. eapply t. eauto.
      * apply All_map, (All_impl ihmfixb).
        unfold on_def_body. rw fix_context_length length_map {2}/map_def /=.
        intros x t.
        relativize (lift0 _ _).
        1: eapply t; eauto.
        2: len; now sigma.
        rw rename_fix_context.
        split; auto.
        subst types. rw -(fix_context_length mfix).
        eapply urenaming_ext.
        { now rw app_context_length -shiftnP_add. }
        { reflexivity. }
        apply urenaming_context; auto. apply hf.
      * now eapply rename_wf_fixpoint.
    + reflexivity.
  - intros Γ wfΓ mfix n decl types guard hdecl X hmfixt ihmfixt hmfixb ihmfixb wfcofix P Δ f hf.
    apply All_local_env_app_inv in X as [_ X].
    eapply wf_local_x_app_renaming in X; eauto.
    simpl. eapply meta_conv_x.
    + eapply typeg_CoFix; auto.
      * apply hf.
      * destruct hf; eapply cofix_guard_rename; eauto.
      * rw nth_error_map. rw hdecl. simpl. reflexivity.
      * apply All_map, (All_impl ihmfixt).
        intros x t. eapply t. eauto.
      * apply All_map, (All_impl ihmfixb).
        unfold on_def_body. rw fix_context_length length_map {2}/map_def /=.
        intros x t.
        relativize (lift0 _ _).
        1: eapply t; eauto.
        2: len; now sigma.
        rw rename_fix_context.
        split; auto.
        subst types. rw -(fix_context_length mfix).
        eapply urenaming_ext.
        { now rw app_context_length -shiftnP_add. }
        { reflexivity. }
        apply urenaming_context; auto. apply hf.
      * now eapply rename_wf_cofixpoint.
    + reflexivity.
  - intros Γ wfΓ p pty cdecl _ hp hdecl pinv ptyp IH P Δ f hf.
    cbn. rw rename_prim_type /=. econstructor; tea.
    * apply hf.
    * rw prim_val_tag_map //.
    * rw prim_val_tag_map //.
    * depelim IH; eauto; cbn; constructor; cbn; eauto.
      + exact (hty _ _ _ hf).
      + exact (hdef _ _ _ hf).
      + apply All_map; apply: (All_impl hvalue) => x h; exact (h _ _ _ hf).
  - intros Γ wfΓ t A B X hwf ht iht htB ihB cum P Δ f hf.
    eapply typeg_Cumul.
    + eapply iht; tea.
    + eapply ihB; tea.
    + eapply (RewMetaSubst.cumulSpecx_renameP HR).  all: try eassumption.
      * apply hf.
      * exact: wf_local_x_closed_context wfΓ.
      * have [_ /andP[_ hA]] := typing_gen_closed cumulx Σ Γ t A ht.
        exact: closedn_on_free_vars hA.
      * have [_ /andP[hB _]] := typing_gen_closed cumulx Σ Γ B _ htB.
        exact: closedn_on_free_vars hB.
      * exact: wf_local_x_closed_context hf.1.
Qed.

End Fixed.
(** The local context of a well-formed context ([PCUICTyping.env_prop_wf_local]). *)
Lemma wf_local_rename_prop_x Σ {wfΣ : wf Σ.1} Γ :
  wf_local_x Σ Γ -> All_local_env (rename_judg_x Σ) Γ.
Proof. move=> h; exact: (typing_rename_prop_x Σ (wfΣ := wfΣ) Γ _ _ (typeg_Sort _ _ _ sProp h I)).1. Qed.

(** MetaRocq's [typing_rename_P]. *)
Lemma typing_rename_P_x {P Σ Γ Δ f t A} {wfΣ : wf Σ.1} :
  renaming_x (shiftnP #|Γ| P) Σ Γ Δ f ->
  Σ ;;; Γ |-x t : A ->
  Σ ;;; Δ |-x rename f t : rename f A.
Proof. by move=> hf h; exact: (typing_rename_prop_x Σ (wfΣ := wfΣ) Γ t A h).2 _ _ _ hf. Qed.

(** MetaRocq's [typing_rename]. *)
Lemma typing_rename_x {Σ Γ Δ f t A} :
  wf Σ.1 -> wf_local_x Σ Δ ->
  renaming_closed Γ Δ f ->
  Σ ;;; Γ |-x t : A ->
  Σ ;;; Δ |-x rename f t : rename f A.
Proof.
  move=> wfΣ hΔ hf h.
  by apply: (typing_rename_P_x (P := fun _ => false) (wfΣ := wfΣ) _ h); split.
Qed.

End Renaming.
