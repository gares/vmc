(** * Instantiation and substitution for the extended typing

    The replay, on [RewTyping.typing_x] ([typing_gen] at the extended
    cumulativity [RewRules.cumulx]), of MetaRocq's
    - [PCUICInstTyp.type_inst] / [typing_inst]: typing is stable under a
      well-typed instantiation [σ] ([well_subst_x], MetaRocq's
      [well_subst] with [typing_x]): [typing_inst_x];
    - [PCUICSubstitution.substitution] (well-typed substitutions
      [subslet_x], MetaRocq's [subslet] with [typing_x]):
      [substitution_x], [substitution0_x], [substitution_let_x], and
      [rmb_substitution1_x], the statement of the former field
      [rmb_substitution1] of the former hypothesis record [rew_meta_base] (RewMetaProved.v).

    The proofs are MetaRocq's, case by case, by the induction principle
    [RewTypingInd.typing_gen_ind_env] (on [wf_x Σ], from MetaRocq's [wf
    Σ] by [RewTyping.wf_wf_x]); every fact about the environment is
    MetaRocq's, used as it is ([Σ] is MetaRocq-[wf]). The purely
    syntactic lemmas of the σ-calculus (PCUICSigmaCalculus,
    PCUICInstConv: [usubst], [closed_subst], [inst_case_branch_type],
    ...) are MetaRocq's too.

    ** What is used (section variables)

    - [rew_rules_ok R]: for weakening ([RewMetaWeak.weakening_x], the
      former field [rmb_weakening], MetaRocq's
      [PCUICWeakeningTyp.weakening]), which lifts a well-typed
      substitution under a binder ([well_subst_x_Up], MetaRocq's
      [well_subst_Up], and [shift_typing]); and for the stability of the
      extended cumulativity under instantiation
      ([RewMetaSubst.inst_cumulSpecx], MetaRocq's
      [PCUICInstTyp.inst_cumulSpec] with [cumulSpecx] for [cumulSpec0]).
    - [RewMeta.rew_guard R] (assumed): the guard condition is stable under
      an instantiation well typed for [typing_x]. MetaRocq's guard
      condition is abstract ([PCUICTyping.guard], an axiom) and its
      stability under instantiation is an axiom about MetaRocq's
      well-typed substitutions only ([PCUICGuardCondition.guard_inst],
      premise [well_subst]): it cannot be applied to a substitution typed
      in the extended system, and nothing about [guard] can be proved.
      [rg_guard_inst] is the same axiom with [well_subst_x]; it is not a
      consequence of the others, and is needed by the fixpoint and
      cofixpoint cases.

    ** Deviation from MetaRocq

    MetaRocq's [type_inst] is an [env_prop] (it also states the property
    of the declarations of the environment). Here the property of the
    derivation is stated under MetaRocq's [wf Σ] and [rew_env Σ] (which
    the prefixes of [Σ] seen by the induction need not satisfy); the
    environment part of the induction is not used. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICTactics PCUICCases
     PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICEquality
     PCUICGlobalEnv PCUICClosed PCUICClosedConv PCUICClosedTyp PCUICWeakeningEnvConv
     PCUICWeakeningEnvTyp PCUICSigmaCalculus PCUICRenameDef PCUICRenameConv PCUICInstDef
     PCUICInstConv PCUICInstTyp PCUICGuardCondition PCUICOnFreeVars PCUICSubstitution.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewMeta RewMetaSubst
     RewMetaRenameTyp RewMetaWeak.
Import ListNotations.

Set Default Goal Selector "!".
Set Keyed Unification.
Open Scope sigma_scope.

Section Inst.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** Well-typed instantiations ([RewMeta.well_subst_x], as
    [PCUICInstDef.well_subst]) *)

Notation "Σ ;;; Δ ⊢x σ : Γ" :=
  (well_subst_x Σ Γ σ Δ) (at level 50, Δ, σ, Γ at next level).

(** ** The ingredients *)

Context (HR : rew_rules_ok R) (RG : rew_guard R).

Let rmb_weakening (Σ : global_env_ext) (wfΣ : wf Σ) Γ Γ' t T :
  rew_env Σ -> wf_local_x Σ (Γ ,,, Γ') -> Σ ;;; Γ |-x t : T ->
  Σ ;;; Γ ,,, Γ' |-x lift0 #|Γ'| t : lift0 #|Γ'| T :=
  @weakening_x _ _ HR Σ wfΣ Γ Γ' t T.

Let inst_cumulSpecx (Σ : global_env_ext) (wfΣ : wf Σ) pb Γ Δ σ A B (_ : rew_env Σ) :
  closed_subst Γ σ Δ -> is_closed_context Γ -> is_open_term Γ A -> is_open_term Γ B ->
  Σ ;;; Γ ⊢ A ≤x[pb] B -> Σ ;;; Δ ⊢ A.[σ] ≤x[pb] B.[σ] :=
  @RewMetaSubst.inst_cumulSpecx _ _ HR Σ wfΣ pb Γ Δ σ A B.

Let guard_inst_x b (Σ : global_env_ext) Γ Δ mfix σ :
  Σ ;;; Γ ⊢x σ : Δ -> guard b Σ Δ mfix -> guard b Σ Γ (inst_mfix mfix σ) :=
  rg_guard_inst RG b Σ Γ Δ mfix σ.

Implicit Types (Σ : global_env_ext).

Lemma meta_conv_term_x {Σ Γ t t' A} : Σ ;;; Γ |-x t : A -> t = t' -> Σ ;;; Γ |-x t' : A.
Proof. by move=> h <-. Qed.

Lemma meta_conv_all_x {Σ Γ t A Γ' t' A'} :
  Σ ;;; Γ |-x t : A -> Γ = Γ' -> t = t' -> A = A' -> Σ ;;; Γ' |-x t' : A'.
Proof. by move=> h <- <- <-. Qed.

(** ** Scoping *)

Lemma well_subst_x_closed_subst Σ {wfΣ : wf Σ} Γ σ Δ :
  is_closed_context Δ ->
  Σ ;;; Δ ⊢x σ : Γ ->
  closed_subst Γ σ Δ.
Proof.
  move=> hΔ [typed_σ hσ]; repeat split => //.
  move=> x decl hnth; have := typed_σ x decl hnth.
  move/(typing_gen_closed _ Σ) => [_ /andb_prop [ht _]].
  by rw -is_open_term_closed.
Qed.

(** ** Lifting a well-typed instantiation under binders
    (as [PCUICInstConv.well_subst_Up], ...) *)

Lemma well_subst_x_ext Σ Δ σ σ' Γ :
  Σ ;;; Δ ⊢x σ : Γ -> σ ≐1 σ' -> Σ ;;; Δ ⊢x σ' : Γ.
Proof.
  move=> [typed_σ hσ] heq; split.
  - move=> n decl hnth; rw -(heq n).
    apply: meta_conv_x; first exact: typed_σ hnth.
    by rw heq.
  - exact: usubst_ext hσ heq.
Qed.

Section Lift.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Lemma shift_typing_x {Γ t T n Δ} :
  Σ ;;; Γ |-x t : T ->
  wf_local_x Σ (Γ ,,, Δ) ->
  n = #|Δ| ->
  Σ ;;; Γ ,,, Δ |-x t.[↑^n] : T.[↑^n].
Proof.
  move=> ht hΔ ->.
  by rw -!lift0_inst; exact: rmb_weakening.
Qed.

Lemma well_subst_x_Up {Γ Δ σ na A} :
  wf_local_x Σ (Δ ,, vass na A.[σ]) ->
  Σ ;;; Δ ⊢x σ : Γ ->
  Σ ;;; Δ ,, vass na A.[σ] ⊢x ⇑ σ : Γ ,, vass na A.
Proof.
  move=> hΔ h; split.
  - move=> [|n] decl e.
    + case: e => <- /=.
      apply: meta_conv_x.
      * apply: typeg_Rel => //; reflexivity.
      * by rw /=; autorewrite with sigma.
    + have h1 := h.1 _ _ e.
      have := shift_typing_x (Δ := [_]) h1 hΔ erefl.
      by move/meta_conv_all_x; apply => //; sigma.
  - exact: usubst_Up h.2.
Qed.

Lemma well_subst_x_Up' {Γ Δ σ na t A} :
  wf_local_x Σ (Δ ,, vdef na t.[σ] A.[σ]) ->
  Σ ;;; Δ ⊢x σ : Γ ->
  Σ ;;; Δ ,, vdef na t.[σ] A.[σ] ⊢x ⇑ σ : Γ ,, vdef na t A.
Proof.
  move=> hΔ h; split.
  - move=> [|n] decl e.
    + case: e => <- /=.
      apply: meta_conv_x.
      * apply: typeg_Rel => //; reflexivity.
      * by rw /=; autorewrite with sigma.
    + have h1 := h.1 _ _ e.
      have := shift_typing_x (Δ := [_]) h1 hΔ erefl.
      by move/meta_conv_all_x; apply => //; sigma.
  - exact: usubst_Up' h.2.
Qed.

Lemma well_subst_x_app {Γ Δ σ Δ'} :
  wf_local_x Σ (Δ ,,, inst_context σ Δ') ->
  Σ ;;; Δ ⊢x σ : Γ ->
  Σ ;;; Δ ,,, inst_context σ Δ' ⊢x ⇑^#|Δ'| σ : Γ ,,, Δ'.
Proof.
  elim: Δ' => [|[na [b|] ty] Δ' IH] /= hwf hsub.
  - by apply: well_subst_x_ext hsub _; rw Upn_0.
  - rw inst_context_snoc; rw inst_context_snoc in hwf.
    apply: well_subst_x_ext; last by rw Upn_S.
    apply: well_subst_x_Up' => //.
    by apply: IH => //; depelim hwf.
  - rw inst_context_snoc; rw inst_context_snoc in hwf.
    apply: well_subst_x_ext; last by rw Upn_S.
    apply: well_subst_x_Up => //.
    by apply: IH => //; depelim hwf.
Qed.

Lemma well_subst_x_app_up {Γ Δ σ Δ'} :
  wf_local_x Σ (Δ ,,, inst_context σ Δ') ->
  Σ ;;; Δ ⊢x σ : Γ ->
  Σ ;;; Δ ,,, inst_context σ Δ' ⊢x up #|Δ'| σ : Γ ,,, Δ'.
Proof.
  move=> wf Hσ; apply: well_subst_x_ext; last by rw up_Upn.
  exact: well_subst_x_app.
Qed.

Lemma wf_local_x_app_inst Γ Δ :
  All_local_rel (fun Γ j =>
    forall Δ σ,
    wf_local_x Σ Δ ->
    Σ ;;; Δ ⊢x σ : Γ ->
    lift_typing0 (fun t T => Σ ;;; Δ |-x t.[σ] : T.[σ]) j) Γ Δ ->
  forall Δ' σ,
  Σ ;;; Δ' ⊢x σ : Γ ->
  wf_local_x Σ Δ' ->
  wf_local_x Σ (Δ' ,,, inst_context σ Δ).
Proof.
  move=> X Δ' σ Hσ HΔ'.
  induction X using All_local_rel_ind1 => //.
  rw inst_context_snoc /=.
  apply: All_local_env_snoc => //.
  apply: (PCUICEnvTyping.lift_typing_map _ (j_decl _)) => //.
  eapply X => //.
  exact: well_subst_x_app.
Qed.

End Lift.

(** ** Type preservation for instantiation (as [PCUICInstTyp.type_inst]) *)

Local Abbreviation inst_prop Σ Γ j :=
  (forall Δ σ, wf_local_x Σ Δ -> Σ ;;; Δ ⊢x σ : Γ ->
    lift_typing0 (fun t T => Σ ;;; Δ |-x t.[σ] : T.[σ]) j).

Lemma type_inst_x : env_prop_gen cumulx cumulSpecx_pb
  (fun Σ Γ t A => wf Σ.1 -> rew_env Σ.1 ->
    forall Δ σ, wf_local_x Σ Δ -> Σ ;;; Δ ⊢x σ : Γ -> Σ ;;; Δ |-x t.[σ] : A.[σ])
  (fun Σ Γ j => wf Σ.1 -> rew_env Σ.1 -> inst_prop Σ Γ j)
  (fun Σ Γ => wf Σ.1 -> rew_env Σ.1 -> All_local_env (fun Γ j => inst_prop Σ Γ j) Γ).
Proof.
  apply: typing_gen_ind_env.
  - (* judgments *)
    move=> Σ _ Γ j H wfΣ HE Δ σ wfΔ Hσ.
    apply: (lift_typing_impl H) => t T [_ IH].
    exact: IH.
  - (* local contexts *)
    move=> Σ _ Γ _ _ X wfΣ HE.
    by apply: (All_local_env_impl _ _ _ X) => Γ' j /(_ wfΣ HE).
  - (* Rel *)
    move=> Σ _ Γ _ n decl e _ wfΣ HE Δ σ hΔ hσ /=.
    exact: hσ.1 _ _ e.
  - (* Sort *)
    move=> Σ _ Γ _ l _ H0 wfΣ HE Δ σ hΔ hσ /=.
    exact: typeg_Sort.
  - (* Prod *)
    move=> Σ _ Γ _ na A B s1 s2 _ hA ihA hB ihB wfΣ HE Δ σ hΔ hσ.
    autorewrite with sigma; rw /=.
    have ihA' : lift_typing0 (typing_x Σ Δ) (j_vass_s na A.[σ] s1) by exact: ihA.
    apply: typeg_Prod => //.
    apply lift_sorting_forget_univ in ihA'.
    have hΔ' : wf_local_x Σ (Δ ,, vass na A.[σ]) by constructor.
    apply: ihB => //.
    exact: well_subst_x_Up.
  - (* Lambda *)
    move=> Σ _ Γ _ na A t bty _ hA ihA ht iht wfΣ HE Δ σ hΔ hσ.
    autorewrite with sigma.
    have ihA' : lift_typing0 (typing_x Σ Δ) (j_vass na A.[σ]) by exact: ihA.
    apply: typeg_Lambda => //.
    have hΔ' : wf_local_x Σ (Δ ,, vass na A.[σ]) by constructor.
    apply: iht => //.
    exact: well_subst_x_Up.
  - (* LetIn *)
    move=> Σ _ Γ _ na b B t A _ hbB ihbB ht iht wfΣ HE Δ σ hΔ hσ.
    autorewrite with sigma.
    have ihbB' : lift_typing0 (typing_x Σ Δ) (j_vdef na b.[σ] B.[σ]) by exact: ihbB.
    apply: typeg_LetIn => //.
    have hΔ' : wf_local_x Σ (Δ ,, vdef na b.[σ] B.[σ]) by constructor.
    apply: iht => //.
    exact: well_subst_x_Up'.
  - (* App *)
    move=> Σ _ Γ _ t na A B u s _ hty ihty ht iht hu ihu wfΣ HE Δ σ hΔ hσ.
    autorewrite with sigma.
    apply: typeg_App.
    + have := ihty wfΣ HE _ _ hΔ hσ; rw /=.
      by move/meta_conv_term_x; apply; rw up_Up.
    + have := iht wfΣ HE _ _ hΔ hσ; rw /=.
      by move/meta_conv_x; apply; rw up_Up.
    + exact: ihu.
  - (* Const *)
    move=> Σ _ Γ wfΓ cst u decl _ _ isdecl hconst wfΣ HE Δ σ hΔ hσ.
    autorewrite with sigma; rw /=.
    apply: meta_conv_x; first by apply: typeg_Const; eauto.
    have cl := declared_constant_closed_type isdecl.
    by rw inst_closed0 // closedn_subst_instance; exact: cl.
  - (* Ind *)
    move=> Σ _ Γ wfΓ ind u mdecl idecl isdecl _ _ hconst wfΣ HE Δ σ hΔ hσ.
    apply: meta_conv_x; first by apply: typeg_Ind; eauto.
    rw inst_closed0 // closedn_subst_instance.
    by eapply declared_inductive_closed_type; eauto.
  - (* Construct *)
    move=> Σ _ Γ wfΓ ind i u mdecl idecl cdecl isdecl _ _ hconst wfΣ HE Δ σ hΔ hσ.
    apply: meta_conv_x; first by apply: typeg_Construct; eauto.
    rw inst_closed0 //.
    by eapply declared_constructor_closed_type; eauto.
  - (* Case *)
    move=> Σ _ Γ wfΓ ci p c brs indices ps mdecl idecl isdecl HΣ IHΔ ci_npar eqpctx predctx wfp
      cup Hpctx Hpret IHpret IHpredctx isallowed Her IHctxi Hc IHc iscof ptm wfbrs Hbrs
      wfΣ HE Δ f HΔ Hf.
    specialize (IHpredctx wfΣ HE).
    autorewrite with sigma. simpl.
    rw map_app. simpl.
    rw /ptm. rw inst_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    * erewrite inst_predicate_preturn.
      rw /predctx.
      rw inst_case_predicate_context //.
      eapply typeg_Case; eauto;
       rw - ?inst_case_predicate_context //.
      3,4 : constructor; eauto;
        rw - ?inst_case_predicate_context //.
      + apply All_local_env_app_inv in Hpctx as [].
        apply All_local_env_app_inv in IHpredctx as [].
        eapply IHpret => //.
        ++ eapply wf_local_x_app_inst; eauto.
        ++ (relativize #|pcontext p|; [eapply well_subst_x_app_up|]) => //; rw /predctx; len.
           2:{ rw case_predicate_context_length //. }
           eapply wf_local_x_app_inst; eauto.
      + simpl. try unfold Datatypes.id.
        specialize (IHc wfΣ HE _ _ HΔ Hf).
        by rw inst_mkApps map_app in IHc.
      + by eapply inst_wf_predicate.
      + simpl.
        apply All_local_env_app_inv in Hpctx as [].
        eapply wf_local_x_app_inst; eauto.
        apply All_local_env_app_inv in IHpredctx as [].
        apply a2.
      + revert IHctxi.
        rw /= /Datatypes.id -map_app.
        rw -{2}[subst_instance _ _](inst_closedn_ctx f 0).
        { pose proof (declared_inductive_closed_pars_indices isdecl).
          by rw closedn_subst_instance_context. }
        rw inst_context_telescope.
        rw inst_telescope_upn0.
        clear -Δ f HΔ Hf wfΣ HE.
        induction 1.
        { constructor; auto. }
        { destruct t0 as [t0 IH]; simpl. rw inst_telescope_cons.
          constructor; cbn; first exact: (IH wfΣ HE _ _ HΔ Hf).
          by rw inst_subst_telescope /= in IHIHctxi. }
        { simpl. rw inst_telescope_cons.
          constructor; cbn; eauto.
          by rw inst_subst_telescope /= in IHIHctxi. }
      + by eapply inst_wf_branches.
      + eapply Forall2_All2 in wfbrs.
        eapply All2i_All2_mix_left in Hbrs; eauto.
        eapply All2i_nth_hyp in Hbrs.
        eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
        set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
        move=> [Hnth [wfbr [Hconv [Hbrctx [[Hbr IHbr] [Hbty IHbty]]]]]].
        specialize (Hbrctx wfΣ HE).
        split => //.
        rw -(inst_closed_constructor_body mdecl cdecl f).
        { eapply (declared_constructor_closed (c:=(ci.(ci_ind),i))); eauto.
          split; eauto. }
        rw inst_case_predicate_context //.
        rw inst_case_branch_type //.
        rw -/brctxty. intros brctx'.
        assert (wf_local_x Σ (Δ,,, brctx'.1)).
        { rw /brctx'. cbn.
          apply All_local_env_app_inv in Hbrctx as [].
          eapply wf_local_x_app_inst; tea. }
        split => //. split.
        ++ eapply IHbr => //.
          rw /brctx' /brctxty; cbn.
          relativize #|bcontext br|.
          { eapply well_subst_x_app_up => //. }
          rw /case_branch_type /=.
          rw case_branch_context_length //.
        ++ eapply IHbty=> //.
          rw /brctx'; cbn.
          relativize #|bcontext br|.
          { eapply well_subst_x_app_up => //. }
          rw /brctxty /= case_branch_context_length //.
    * rw /predctx case_predicate_context_length //.
  - (* Proj *)
    move=> Σ _ Γ _ p c u mdecl idecl cdecl pdecl isdecl args _ _ hc ihc e wfΣ HE Δ σ hΔ hσ /=.
    apply: meta_conv_x.
    + apply: typeg_Proj; first eassumption.
      * have := ihc wfΣ HE _ _ hΔ hσ.
        by rw inst_mkApps; apply.
      * by rw length_map.
    + autorewrite with sigma.
      have cl : closedn (S (ind_npars mdecl)) (proj_type pdecl)@[u].
      { rw closedn_subst_instance; eapply declared_projection_closed; eauto. }
      apply: (inst_ext_closed _ _ _ _ _ cl) => x Hx.
      rw subst_consn_lt /=; len; try lia.
      rw Upn_comp; cbn; try by repeat len.
      rw subst_consn_lt /=; cbn; len; try lia.
      by rw map_rev.
  - (* Fix *)
    move=> Σ _ Γ wfΓ mfix n decl types hguard hnth htypes hmfixt ihmfixt hmfixb ihmfixb wffix
      wfΣ HE Δ σ hΔ hσ /=.
    specialize (htypes wfΣ HE).
    eapply meta_conv_x; [eapply typeg_Fix; eauto|].
    * exact: (guard_inst_x Fix Σ Δ Γ mfix σ hσ hguard).
    * by rw nth_error_map hnth.
    * apply All_map, (All_impl ihmfixt).
      move=> x t; exact: t.
    * pose proof (inst_fix_context mfix σ) as H.
      setoid_rewrite <-up_Upn at 1 in H. rw H.
      apply All_map, (All_impl ihmfixb).
      rw /on_def_body => x t. relativize (lift0 _ _).
      1: eenough (wf_local_x Σ (Δ ,,, _)).
      1: eapply t; eauto.
      + rw -(fix_context_length mfix).
        exact: well_subst_x_app_up.
      + eapply wf_local_x_app_inst; eauto.
        by eapply All_local_env_app_inv in htypes as [].
      + rw lift0_inst /types inst_context_length fix_context_length.
        by sigma.
    * by apply inst_wf_fixpoint.
    * reflexivity.
  - (* CoFix *)
    move=> Σ _ Γ wfΓ mfix n decl types hguard hnth htypes hmfixt ihmfixt hmfixb ihmfixb wffix
      wfΣ HE Δ σ hΔ hσ /=.
    specialize (htypes wfΣ HE).
    eapply meta_conv_x; [eapply typeg_CoFix; eauto|].
    * exact: (guard_inst_x CoFix Σ Δ Γ mfix σ hσ hguard).
    * by rw nth_error_map hnth.
    * apply All_map, (All_impl ihmfixt).
      move=> x t; exact: t.
    * pose proof (inst_fix_context mfix σ) as H.
      setoid_rewrite <-up_Upn at 1 in H. rw H.
      apply All_map, (All_impl ihmfixb).
      rw /on_def_body => x t. relativize (lift0 _ _).
      1: eenough (wf_local_x Σ (Δ ,,, _)).
      1: eapply t; eauto.
      + rw -(fix_context_length mfix).
        exact: well_subst_x_app_up.
      + eapply wf_local_x_app_inst; eauto.
        by eapply All_local_env_app_inv in htypes as [].
      + rw lift0_inst /types inst_context_length fix_context_length.
        by sigma.
    * by apply inst_wf_cofixpoint.
    * reflexivity.
  - (* Prim *)
    move=> Σ _ Γ wfΓ p pty cdecl _ hp hdecl pinv hty hind wfΣ HE Δ σ hΔ hσ.
    rw /= inst_prim_type.
    eapply typeg_Prim; tea.
    1-2: by rw prim_val_tag_map.
    have := primitive_typing_hyps_map
      (P := fun Γ t T => wf Σ.1 -> rew_env Σ.1 -> forall Δ σ, wf_local_x Σ Δ ->
         Σ ;;; Δ ⊢x σ : Γ -> Σ ;;; Δ |-x t.[σ] : T.[σ])
      (Q := fun _ t T => Σ ;;; Δ |-x t.[σ] : T.[σ]) Σ Γ
      (fun t T h => h wfΣ HE Δ σ hΔ hσ) _ hind.
    case=> [i|f|s|a wfl h1 h2 h3]; constructor => //=.
    exact: All_map.
  - (* Cumul *)
    move=> Σ _ Γ wfΓ t A B s _ ht iht hB ihB hcum wfΣ HE Δ σ hΔ hσ.
    apply: typeg_Cumul.
    + exact: iht.
    + exact: ihB.
    + have hΓ := wf_local_x_closed_context Σ (wfΣ := wfΣ) _ wfΓ.
      apply: (inst_cumulSpecx Σ wfΣ Cumul Γ) => //.
      * exact: (well_subst_x_closed_subst Σ (wfΣ := wfΣ) _ _ _
          (wf_local_x_closed_context Σ (wfΣ := wfΣ) _ hΔ) hσ).
      * have [_ /andb_prop [_ cl]] := typing_gen_closed _ Σ _ _ _ ht.
        by rw -is_open_term_closed.
      * have [_ /andb_prop [cl _]] := typing_gen_closed _ Σ _ _ _ hB.
        by rw -is_open_term_closed.
Qed.

Lemma typing_inst_x Σ {wfΣ : wf Σ} Γ t A Δ σ :
  rew_env Σ ->
  wf_local_x Σ Δ ->
  Σ ;;; Δ ⊢x σ : Γ ->
  Σ ;;; Γ |-x t : A ->
  Σ ;;; Δ |-x t.[σ] : A.[σ].
Proof.
  move=> HE hΔ hσ h.
  exact: ((type_inst_x Σ (wf_wf_x _ wfΣ) _ _ _ h).2.2 wfΣ HE _ _ hΔ hσ).
Qed.

(** ** Well-typed substitutions (as [PCUICSubstitution.subslet]) *)

Inductive subslet_x Σ (Γ : context) : list term -> context -> Type :=
| emptyslet_x : subslet_x Σ Γ [] []
| cons_let_ass_x Δ s na t T :
    subslet_x Σ Γ s Δ ->
    Σ ;;; Γ |-x t : subst0 s T ->
    subslet_x Σ Γ (t :: s) (Δ ,, vass na T)
| cons_let_def_x Δ s na t T :
    subslet_x Σ Γ s Δ ->
    Σ ;;; Γ |-x subst0 s t : subst0 s T ->
    subslet_x Σ Γ (subst0 s t :: s) (Δ ,, vdef na t T).

Lemma subslet_x_ass_tip {Σ Γ na t T} :
  Σ ;;; Γ |-x t : T -> subslet_x Σ Γ [t] [vass na T].
Proof.
  move=> h; apply: (cons_let_ass_x _ _ [] []); first by constructor.
  by rw subst_empty.
Qed.

Lemma subslet_x_def_tip {Σ Γ na t T} :
  Σ ;;; Γ |-x t : T -> subslet_x Σ Γ [t] [vdef na t T].
Proof.
  move=> h; have := cons_let_def_x Σ Γ [] [] na t T (emptyslet_x _ _).
  by rw !subst_empty; apply.
Qed.

Lemma subslet_x_untyped_subslet {Σ Γ s Γ'} : subslet_x Σ Γ s Γ' -> untyped_subslet Γ s Γ'.
Proof. by elim=> *; constructor. Qed.

Lemma subslet_x_length {Σ Γ s Δ} : subslet_x Σ Γ s Δ -> #|s| = #|Δ|.
Proof. by elim=> //= *; f_equal. Qed.

Lemma subslet_x_nth_error {Σ Γ s Δ decl n} :
  subslet_x Σ Γ s Δ ->
  nth_error Δ n = Some decl ->
  ∑ t, nth_error s n = Some t ×
  let ty := subst0 (skipn (S n) s) (decl_type decl) in
  Σ ;;; Γ |-x t : ty ×
  match decl_body decl return Type with
  | Some t' =>
    let b := subst0 (skipn (S n) s) t' in
    (t = b)
  | None => unit
  end.
Proof.
  induction 1 in n |- *; simpl; auto; destruct n; simpl; try congruence.
  - intros [= <-]. exists t; split; auto.
    simpl. split; auto.
  - intros. destruct decl as [na' [b|] ty]; cbn in *.
    + specialize (IHX _ H) as [t' [hnth [hty heq]]]. exists t'; intuition auto.
    + by apply IHX.
  - intros [= <-]. eexists; split; eauto.
    simpl. split; auto.
  - apply IHX.
Qed.

Section SubstitutionLemmas.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Lemma usubst_well_subst_x {Γ σ Δ} :
  usubst Γ σ Δ ->
  (forall x decl, nth_error Γ x = Some decl ->
    Σ ;;; Δ |-x σ x : (decl.(decl_type)).[↑^(S x) ∘s σ]) ->
  Σ ;;; Δ ⊢x σ : Γ.
Proof.
  intros us hty. split; eauto.
  intros x decl hnth. specialize (hty x decl hnth). by sigma.
Qed.

Lemma subslet_x_well_subst_x {Γ Γ' s Δ} :
  subslet_x Σ Γ s Γ' ->
  wf_local_x Σ (Γ ,,, subst_context s 0 Δ) ->
  Σ ;;; Γ ,,, subst_context s 0 Δ ⊢x ⇑^#|Δ| (s ⋅n ids) : Γ ,,, Γ' ,,, Δ.
Proof.
  intros hs hsΔ.
  apply usubst_well_subst_x.
  * apply (subslet_usubst (subslet_x_untyped_subslet hs)).
  * intros x decl.
    case: nth_error_app_context => //.
    { intros d hnth hn [= ->].
      rw {1}Upn_eq subst_consn_lt; len => //. rw /subst_fn.
      rw idsn_lt //.
      eapply meta_conv_x.
      - eapply typeg_Rel; auto.
        rw nth_error_app_lt; len => //.
        by rw nth_error_subst_context hnth.
      - rw /subst_decl. simpl.
        sigma. rw -shiftk_shift -subst_compose_assoc -shiftk_shift.
        rw subst_shift_comm.
        rw -subst_fn_subst_consn. lia_f_equal. }
    { intros n hnth; len; intros hd [= ->].
      pose proof (subslet_x_length hs).
      move: hnth; case: nth_error_app_context => //.
      * intros n hnth hx [= ->].
        rw {1}Upn_eq subst_consn_ge; len => //; try lia.
        rw subst_consn_compose.
        rw subst_consn_lt; len; try lia.
        unfold subst_fn. rw nth_error_map.
        destruct (subslet_x_nth_error hs hnth) as [t [hnths [hty hb]]].
        rw hnths /=. sigma in hty.
        eapply meta_conv_x in hty.
        2:by rw skipn_subst ?Upn_0; try lia.
        eapply (shift_typing_x Σ HE (Δ := subst_context s 0 Δ)) in hty.
        2:tas.
        2:by len.
        rw inst_assoc in hty.
        rw Upn_eq.
        eapply meta_conv_x; eauto.
        eapply inst_ext.
        rw (shift_subst_consn_ge (S x)); len; try lia.
        rw subst_compose_assoc.
        by replace (S x - #|Δ|) with (S (x - #|Δ|)) by lia.
      * intros n hnth hn [= ->].
        eapply meta_conv_all_x.
        2:reflexivity.
        2:{ rw Upn_subst_consn_ge; try lia. rw compose_ids_l.
            instantiate (1 := tRel (x - #|s|)).
            rw /shiftk. lia_f_equal. }
        2:reflexivity.
        eapply meta_conv_x.
        { eapply typeg_Rel; tas.
          rw nth_error_app_context_ge; len; try lia.
          rw H. erewrite <- hnth. lia_f_equal. }
        rw lift0_inst.
        rw Upn_eq.
        rw shift_subst_consn_ge; len; try lia.
        rw subst_consn_compose shift_subst_consn_ge; len; try lia.
        rw H. rw shiftk_compose. lia_f_equal.
    }
Qed.

Lemma All_local_env_inst_x {Γ0 Γ' Δ s} :
  All_local_env (fun Γ j =>
    forall Δ σ, wf_local_x Σ Δ -> Σ ;;; Δ ⊢x σ : Γ ->
    lift_typing0 (fun t T => Σ ;;; Δ |-x t.[σ] : T.[σ]) j)
    (Γ0 ,,, Γ' ,,, Δ) ->
  wf_local_x Σ Γ0 ->
  subslet_x Σ Γ0 s Γ' ->
  wf_local_x Σ (Γ0 ,,, subst_context s 0 Δ).
Proof.
  intros HΓ HΓ0 sub.
  rw subst_context_inst_context.
  eapply (wf_local_x_app_inst Σ HE (Γ0 ,,, Γ')); eauto.
  * by eapply All_local_env_app_inv in HΓ as [].
  * eapply (subslet_x_well_subst_x (Δ := [])) in sub;
    rw ?subst_context_nil in sub |- *.
    + apply sub.
    + by [].
Qed.

(** ** Substitution (as [PCUICSubstitution.substitution]) *)

Theorem substitution_wf_local_x {Γ Γ' s Δ} :
  subslet_x Σ Γ s Γ' ->
  wf_local_x Σ (Γ ,,, Γ' ,,, Δ) ->
  wf_local_x Σ (Γ ,,, subst_context s 0 Δ).
Proof.
  move=> Hs hwf.
  have HPΓ : All_local_env (fun Γ j => forall Δ σ, wf_local_x Σ Δ -> Σ ;;; Δ ⊢x σ : Γ ->
      lift_typing0 (fun t T => Σ ;;; Δ |-x t.[σ] : T.[σ]) j) (Γ ,,, Γ' ,,, Δ).
  { apply: (All_local_env_impl_ind hwf) => Γ0 j _ hj Δ' σ hΔ' hσ.
    apply: (lift_typing_impl hj) => t T h.
    exact: (typing_inst_x Σ (wfΣ := wfΣ) _ _ _ _ _ HE hΔ' hσ h). }
  apply: All_local_env_inst_x HPΓ _ Hs.
  by do 2 apply All_local_env_app_inv in hwf as [hwf _].
Qed.

Theorem substitution_x {Γ Γ' s Δ t T} :
  subslet_x Σ Γ s Γ' ->
  Σ ;;; Γ ,,, Γ' ,,, Δ |-x t : T ->
  Σ ;;; Γ ,,, subst_context s 0 Δ |-x subst s #|Δ| t : subst s #|Δ| T.
Proof.
  move=> Hs Ht.
  have hwf := substitution_wf_local_x Hs (typing_gen_wf_local _ Ht).
  rw !subst_inst; apply: (typing_inst_x Σ (wfΣ := wfΣ) _ _ _ _ _ HE hwf _ Ht).
  exact: subslet_x_well_subst_x.
Qed.

Corollary lift_typing_substitution_x {Γ Γ' s Δ} j :
  subslet_x Σ Γ s Γ' ->
  lift_typing typing_x Σ (Γ ,,, Γ' ,,, Δ) j ->
  lift_typing typing_x Σ (Γ ,,, subst_context s 0 Δ) (judgment_map (subst s #|Δ|) j).
Proof.
  move=> Hs HT.
  apply: (lift_typing_f_impl _ HT) => // ?? Ht.
  exact: substitution_x Ht.
Qed.

Corollary isType_substitution_x {Γ Γ' s Δ T} :
  subslet_x Σ Γ s Γ' ->
  isType_x Σ (Γ ,,, Γ' ,,, Δ) T ->
  isType_x Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| T).
Proof. exact: lift_typing_substitution_x. Qed.

Corollary isType_subst_x {Γ Δ s T} :
  subslet_x Σ Γ s Δ ->
  isType_x Σ (Γ ,,, Δ) T ->
  isType_x Σ Γ (subst0 s T).
Proof. exact: (@lift_typing_substitution_x _ _ _ []). Qed.

Lemma substitution0_x {Γ n u U t T} :
  Σ ;;; Γ ,, vass n U |-x t : T -> Σ ;;; Γ |-x u : U ->
  Σ ;;; Γ |-x t {0 := u} : T {0 := u}.
Proof.
  move=> Ht Hu.
  exact: (substitution_x (Γ' := [vass n U]) (Δ := []) (subslet_x_ass_tip Hu) Ht).
Qed.

Lemma substitution_let_x {Γ n u U t T} :
  Σ ;;; Γ ,, vdef n u U |-x t : T ->
  Σ ;;; Γ |-x t {0 := u} : T {0 := u}.
Proof.
  move=> Ht.
  have tyu : Σ ;;; Γ |-x u : U.
  { have := typing_gen_wf_local _ Ht => hw; depelim hw.
    by case: l => [? _]. }
  exact: (substitution_x (Γ' := [vdef n u U]) (Δ := []) (subslet_x_def_tip tyu) Ht).
Qed.

End SubstitutionLemmas.

End Inst.

(** The former hypothesis [rmb_substitution1]. *)
Lemma rmb_substitution1_x `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (RG : rew_guard R)
  (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A u t T :
  rew_env Σ -> Σ ;;; Γ |-x u : A -> Σ ;;; Γ ,, vass na A |-x t : T ->
  Σ ;;; Γ |-x t {0 := u} : T {0 := u}.
Proof. move=> HE hu ht; exact: (substitution0_x HR RG Σ HE ht hu). Qed.
