(** * MetaRocq's [projection_cumulative_indices] without proof irrelevance

    [PCUICInductiveInversion.projection_cumulative_indices] (the type of a
    projection at two related universe instances) depends on the axiom
    [ProofIrrelevance.proof_irrelevance], through
    [PCUICInductiveInversion.declared_inductive_unique] (two proofs of
    [declared_inductive_gen] are equal, by [uip]). That axiom is not in
    the trusted base of the development (and MetaRocq's own subject
    reduction does not use it). [projection_cumulative_indices_dec] is
    MetaRocq's proof, copied verbatim except for its first steps, which
    obtain the two proofs of [declared_inductive] as the same term
    instead of identifying them. Used by RewMetaSRProj.v. *)

From Stdlib Require Import Utf8.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICInduction
     PCUICLiftSubst PCUICUnivSubst
     PCUICTyping PCUICGlobalEnv
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICWeakeningConv PCUICWeakeningTyp
     PCUICSigmaCalculus
     PCUICSubstitution PCUICClosed PCUICClosedConv PCUICClosedTyp
     PCUICCumulativity PCUICGeneration PCUICReduction
     PCUICEquality PCUICConfluence PCUICCasesContexts
     PCUICOnFreeVars PCUICContextConversion PCUICContextConversionTyp PCUICContextSubst
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
     PCUICConversion PCUICInversion PCUICContexts PCUICArities
     PCUICSpine PCUICInductives PCUICWellScopedCumulativity PCUICValidity
     PCUICInductiveInversion.

From Equations.Type Require Import Relation_Properties.
From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.
Import ssrbool.

Local Set SimplIsCbn.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** [PCUICInductiveInversion.projection_cumulative_indices], without
    [declared_inductive_unique]. *)
Lemma projection_cumulative_indices_dec {cf} {Σ} {wfΣ : wf Σ} :
  forall {mdecl idecl cdecl p pdecl u u' },
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  on_udecl_prop Σ (ind_universes mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_ind_universes Σ p.(proj_ind) (ind_npars mdecl) u u' ->
  Σ ;;; projection_context p.(proj_ind) mdecl idecl u ⊢
    subst_instance u pdecl.(proj_type) ≤ subst_instance u' pdecl.(proj_type).
Proof.
  intros * declp onudecl cu cu' Ru.
  (* MetaRocq: the constructor is obtained from [declp] through
     [declared_projection_to_gen] and back, and the two proofs of
     [declared_inductive] are identified by [declared_inductive_unique]
     (proof irrelevance). Here [declp] is rebuilt from its components, so
     that both [on_declared_constructor] and [on_declared_projection] use
     the same proof, by conversion. *)
  destruct declp as [[d e] h].
  pose (declp := conj (conj d e) h : declared_projection Σ p mdecl idecl cdecl pdecl).
  unshelve epose proof (declp' := declared_projection_to_gen declp); eauto.
  destruct (on_declared_constructor (proj1 declp)) as [_ [sort [onc1 onc2]]].
  epose proof (declared_projection_type_and_eq wfΣ declp).
  destruct (on_declared_projection declp).
  set (oib := declared_inductive_inv _ _ _ _) in p1.
  change (nth_error (ind_cunivs oib) 0 = Some sort) in onc1.
  have onc := (onc1, onc2). clear onc1 onc2.
  simpl in p1, X.
  destruct X as [[? ?] ?].
  destruct p1 as [[[H onps] onidx] onproj].
  simpl in *.
  destruct (ind_cunivs oib) as [|? []] eqn:cseq => //.
  destruct onc as []. noconf e1.
  simpl in *.
  destruct s as [idecl' [idecl'nth _ _ pty pty']].
  rw -pty.
  destruct declp' as [[[? ?] ?] ?]. red in H0.
  destruct p0 as [p0 _].
  epose proof (declared_projection_closed declp).
  pose proof (wf_projection_context _ _ declp cu) as wfpctx.
  eapply cmp_global_instance_ind_inv in Ru as [(comp & l & eqv & Ru) | Ru]; eauto; tc; revgoals.
  { eapply into_ws_cumul_pb; cycle 1.
    { eauto with fvs. }
    { rw -is_open_term_closed.
      all:rw closedn_subst_instance /projection_context; len; cbn; len.
      all:now rw -(declared_minductive_ind_npars declp). }
    { rw -is_open_term_closed.
      all:rw closedn_subst_instance /projection_context; len; cbn; len.
      all:now rw -(declared_minductive_ind_npars declp). }
    constructor. eapply eq_term_leq_term.
      eapply eq_term_upto_univ_subst_instance; eauto. all:tc. }
  simpl in Ru.
  pose proof (on_ctype_variance o _ eqv); eauto.
  red in X.
  destruct variance_universes as [[[udecl inst] inst']|] eqn:vu => //.
  destruct X as [onctx _]. simpl in onctx.
  assert (wf_local Σ
  ((ind_arities mdecl)@[u],,, smash_context []
      (subst_instance u (PCUICEnvironment.ind_params mdecl)) ,,,
    smash_context []
      (subst_instance u
        (expand_lets_ctx (PCUICEnvironment.ind_params mdecl)
            (cstr_args cdecl))))).
  { pose proof (on_constructor_wf_args declp).
    eapply (wf_local_subst_instance _ _ _ u) in X; tea.
    2:{ apply (declared_inductive_wf_global_ext _ _ _ _ declp). }
    rw subst_instance_expand_lets_ctx.
    rw -(expand_lets_smash_context _ []).
    rw -app_context_assoc -(smash_context_app_expand []).
    eapply wf_local_smash_end.
    rw - !subst_instance_app_ctx app_context_assoc //. }
  eapply cumul_ctx_relSpec_Algo in onctx; auto.
  2:{ move/wf_local_closed_context: X.
      rw - !(subst_instance_smash _ _ []).
      rw - !subst_instance_app_ctx !is_closed_subst_inst //.
      now rw expand_lets_smash_context. }
  2:{ move/wf_local_closed_context: X.
      rw - !(subst_instance_smash _ _ []).
      rw - !subst_instance_app_ctx !is_closed_context_subst_instance !is_closed_subst_inst //.
      rw !on_free_vars_ctx_app is_closed_subst_inst !on_free_vars_ctx_app.
      rw expand_lets_smash_context /= //. len. }
  eapply (All2_fold_inst  _ _ _ _ _ u u') in onctx; eauto.
  2:{ rw -eqv.
      eapply (onVariance p0). }
  rw subst_instance_app_ctx in onctx.
  epose proof (positive_cstr_closed_args declp cu) as hpos.
  rw eqv in hpos; simpl in hpos.
  forward hpos. 1: now right.
  rw - !(subst_instance_smash _ _ []) in hpos.
  rw - !(expand_lets_smash_context _ []) in hpos.
  apply hpos in onctx. clear hpos.
  destruct onctx as [onctx wfctx].
  eapply PCUICRedTypeIrrelevance.All2_fold_nth_ass in wfctx.
  2:{ rw nth_error_subst_context; len.
    simpl. rw nth_error_map nth_error_expand_lets.
    erewrite idecl'nth. simpl. reflexivity. }
  2:pcuic.
  move:wfctx => [decl' []].
  destruct idecl' as [na [b|] ty]; simpl => //.
  intros Hd [[] Hd'']; discriminate. simpl.
  rw nth_error_subst_context nth_error_map nth_error_expand_lets idecl'nth.
  rw !subst_instance_length !expand_lets_ctx_length !smash_context_length /=.
  simpl. move=> [= <-]. simpl.
  move=> [[Hd _] Hty].
  depelim Hty; simpl in *.
  move: eqt.
  rw subst_instance_smash. len. simpl.
  epose proof (subslet_projs_smash _ _ _ _ _ declp). rw e0 in X0.
  unfold projection_context.
  set (ind_decl := vass _ _).
  specialize (X0 onps (smash_context [] (subst_instance u (ind_params mdecl)) ,, ind_decl) (tRel 0) u).
  simpl in X0.
  eapply untyped_subslet_skipn in X0.
  rw skipn_lift_context in X0.
  move => Hty.
  eapply (weakening_ws_cumul_pb (Γ'' := [ind_decl])) in Hty; auto.
  simpl in Hty.
  eapply (untyped_substitution_ws_cumul_pb (Γ'' := [])) in Hty. 2:eapply X0.
  2:{ clear Hty.
      rw forallb_skipn //.
      clear. cbn. len. clear.
      induction (context_assumptions (cstr_args cdecl)); cbn => //. }
  2:{ clear Hty.
      rw -is_closed_ctx_closed.
      rw closedn_ctx_app /=; len.
      apply/andP; split. eapply closedn_smash_context.
      rw closedn_subst_instance_context.
      eapply (declared_inductive_closed_params declp).
      rw /ind_decl. cbn. rw closedn_mkApps /= //.
      relativize (context_assumptions _); [eapply closedn_to_extended_list|]. len. }
  move: Hty; rw subst_context_nil /=.
  rw length_skipn. len. simpl. len.
  rw /projection_type /=.
  fold (expand_lets_k (ind_params mdecl) p.(proj_arg) ty).
  rw projs_inst_skipn.
  assert (context_assumptions (cstr_args cdecl) -
    S (context_assumptions (cstr_args cdecl) - S p.(proj_arg)) = p.(proj_arg)) as -> by lia.
  clear X.
  rw subst_instance_subst.
  rw (subst_instance_subst u').
  rw !subst_instance_subst [subst_instance _ (projs _ _ _)]subst_instance_projs.
  rw - !subst_instance_subst.
  fold (expand_lets_k (ind_params mdecl) p.(proj_arg) ty).
  rw commut_lift_subst_rec => /lens.
  rw commut_lift_subst_rec => /lens.
  rw distr_subst projs_subst_above. lia.
  rw (instantiate_inds declp cu).
  rw subst_instance_subst.
  rw (instantiate_inds declp cu').
  rw subst_instance_subst.
  rw ![subst_instance _ (projs _ _ _)]subst_instance_projs.
  rw distr_subst projs_subst_above. lia.
  rw projs_length !Nat.add_succ_r Nat.add_0_r /= //.
  rw !subst_instance_lift // projs_inst_0 //.
  rw p0.(onNpars) //.
Qed.
