(** * Typed terms have well-formed universes (replay of PCUICWfUniverses)

    [typing_gen_wf_universes]: every universe of a term typed by the
    generic judgment [RewTyping.typing_gen cmp], and of its type, is well
    formed ([wf_universes]); [typing_gen_wf_ctx_universes]: the same for a
    well-formed local context; [typing_gen_wf_sort]: the sort of a typed
    type is well formed. Instances for the extended typing:
    [typing_x_wf_universes], [typing_x_wf_sort].

    Replay of MetaRocq's [PCUICWfUniverses.wf_types] (and its corollaries
    [typing_wf_universes], [typing_wf_sort]), case by case, by the
    structural induction [RewTypingInd.typing_gen_ind_fixed] on one
    environment [Σ], MetaRocq-[wf]: the facts about declarations
    ([declared_constant_inv], [declared_inductive_inv] with
    [wf_universes_weaken], [onArity], [on_projections], …) are taken from
    MetaRocq as in its proof. The conversion [cmp] of the cumulativity rule
    is never used (that case only needs the induction hypotheses on the
    term and on the target type), so the results hold for any [cmp]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICEquality PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICSigmaCalculus PCUICSubstitution
     PCUICWfUniverses
     PCUICUnivSubstitutionConv PCUICCases.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd.
Import ListNotations.

Set Default Goal Selector "!".

(** The tactics of PCUICWfUniverses (section-local there). *)
Ltac to_prop :=
  repeat match goal with
  | [ H: is_true (?x && ?y) |- _ ] =>
   let x := fresh in let y := fresh in move/andP: H; move=> [x y]; rw ?x ?y; simpl
  end.

Ltac to_wfu :=
  repeat match goal with
  | [ H: is_true (wf_universeb _ _) |- _ ] => move/wf_universeP: H => H
  | [ |- is_true (wf_universeb _ _) ] => apply/wf_universeP
  | [ H: is_true (Sort.on_sort (wf_universeb _) _ _) |- _ ] => move/wf_sort_reflect: H => H
  | [ |- is_true (Sort.on_sort (wf_universeb _) _ _) ] => apply/wf_sort_reflect
  | [ H: is_true (wf_sortb _ _) |- _ ] => move/wf_sort_reflect: H => H
  | [ |- is_true (wf_sortb _ _) ] => apply/wf_sort_reflect
  end.

Section WfUniv.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type).
Context (Σ : global_env_ext) {wfΣ : wf Σ}.

(** [PCUICWfUniverses.wf_types], for one environment: the context and the
    term and type of a judgment have well-formed universes. *)
Lemma typing_gen_wf_types Γ t T :
  Σ ;;; Γ |-[cmp] t : T -> wf_ctx_universes Σ Γ × (wf_universes Σ t && wf_universes Σ T).
Proof.
  move=> d.
  (* The property of the declarations of [Σ], from MetaRocq's [wf_types]. *)
  have X : on_global_env cumulSpec0
      (fun Σ _ j => lift_wfbu_term (wf_universes Σ) (wf_sortb Σ) j) Σ.1.
  { exact: (wf_types Σ wfΣ [] _ _ (type_Sort Σ [] _ localenv_nil (wf_sort_type0 Σ))).1. }
  have wf := wfΣ.
  refine (typing_gen_ind_fixed cmp Σ (fun _ t T => wf_universes Σ t && wf_universes Σ T)
    (fun _ j => lift_wfbu_term (wf_universes Σ) (wf_sortb Σ) j)
    (fun Γ => wf_ctx_universes Σ Γ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ t T d).
  - (* judgments *)
    move=> Γ' j Xj.
    eapply MRReflect.introT. 1: apply lift_wfu_wfbu_term.
    apply lift_typing_subjtyp with (1 := Xj) => //= t' T' [] _ /andP[] //.
  - (* local contexts *)
    move=> Γ' _ X0.
    apply All_local_env_cst, All_forallb in X0.
    apply forallb_impl with (2 := X0) => [] [na bo ty] _ //= /andP[] //=.
  - (* Rel *)
    move=> Γ' _ n decl hn H0 /=.
    rw wf_universes_lift.
    eapply forallb_nth_error with (n := n) in H0. rw hn /= in H0.
    now move/andP: H0.
  - (* Sort *)
    move=> Γ' _ u _ wu /=.
    cbn; apply/andP; split; to_wfu; eauto with pcuic.
  - (* Prod *)
    move=> Γ' _ na A B s1 s2 _ _ hA _ /andP[hB hs2].
    move: hA; rw /lift_wfbu_term /= => /andP[hA hs1].
    rw /wf_universes /= -!/(wf_universes _ _) hA hB /=.
    cbn in hs1, hs2; to_wfu; eauto with pcuic.
  - (* Lambda *)
    move=> Γ' _ na A b bty _ _ hA _ /andP[hb hbty].
    move: hA; rw /lift_wfbu_term /= => /andP[hA _].
    by rw /wf_universes /= -!/(wf_universes _ _) hA hb hbty.
  - (* LetIn *)
    move=> Γ' _ na b B b' B' _ _ hb _ /andP[hb' hB'].
    move: hb; rw /lift_wfbu_term /= => /andP[/andP[hb hB] _].
    by rw /wf_universes /= -!/(wf_universes _ _) hb hB hb' hB'.
  - (* App *)
    move=> Γ' _ t0 na A B u s _ _ /andP[hP _] _ /andP[ht _] _ /andP[hu _] /=.
    rw /wf_universes /= -!/(wf_universes _ _) ht hu /=.
    rw wf_universes_subst. 1: constructor; [exact hu | constructor].
    by move: hP => /= /andP[].
  - (* Const *)
    move=> Γ' _ cst u decl _ H0 H1.
    apply/andP; split.
    { rw /wf_universes /= wf_universeb_instance_forall.
      apply/wf_instanceP.
      eapply consistent_instance_ext_wf; eauto. }
    pose proof (declared_constant_inv _ _ _ _ wf_universes_weaken wf X H0) as [[_ X0]%andb_and _]%andb_and.
    unshelve eapply declared_constant_to_gen in H0; eauto.
    epose proof (weaken_lookup_on_global_env' Σ.1 _ _ wf H0).
    eapply wf_universes_inst. 2:eauto. all:eauto.
    now eapply consistent_instance_ext_wf.
  - (* Ind *)
    move=> Γ' _ ind u mdecl idecl isdecl _ H1.
    apply/andP; split.
    { rw /wf_universes /= wf_universeb_instance_forall.
      apply/wf_instanceP.
      eapply consistent_instance_ext_wf; eauto. }
    pose proof (declared_inductive_inv wf_universes_weaken wf X isdecl) as X0.
    move/onArity : X0 => /andP[] /andP[] /= _ Hind _.
    unshelve eapply declared_inductive_to_gen in isdecl; eauto.
    eapply wf_universes_inst; eauto.
    + exact (weaken_lookup_on_global_env' Σ.1 _ _ wf (proj1 isdecl)).
    + now eapply consistent_instance_ext_wf.
  - (* Construct *)
    move=> Γ' _ ind i u mdecl idecl cdecl isdecl _ H1.
    apply/andP; split.
    { rw /wf_universes /= wf_universeb_instance_forall.
      apply/wf_instanceP.
      eapply consistent_instance_ext_wf; eauto. }
    pose proof (declared_constructor_inv wf_universes_weaken wf X isdecl) as [sc [nthe onc]].
    unfold type_of_constructor.
    rw wf_universes_subst.
    { apply wf_universes_inds.
      now eapply consistent_instance_ext_wf. }
    move/on_ctype : onc => /andP[] /andP[] /= _ onc _.
    clear nthe. unshelve eapply declared_constructor_to_gen in isdecl; eauto.
    eapply wf_universes_inst; eauto.
    + exact (weaken_lookup_on_global_env' Σ.1 _ _ wf (proj1 (proj1 isdecl))).
    + now eapply consistent_instance_ext_wf.
  - (* Case *)
    move=> Γ' _ ci p c brs indices ps mdecl idecl isdecl _ _ eqpc predctx _ H2 _ _
      /andP[H7 _] H4 _ _ _ _ /andP[Hc H6] _ ptm _ hbrs.
    rw /wf_universes /= -!/(wf_universes _ _) H7 /=.
    rw wf_universes_mkApps in H6.
    move/andP: H6 => /= [] wfu; rw forallb_app.
    move/andP=> [] wfpars wfinds.
    cbn in wfu.
    rw wfu /= wfpars wf_universes_mkApps /=
      forallb_app wfinds /= ?Hc /= !andb_true_r.
    pose proof (declared_inductive_inv wf_universes_weaken wf X isdecl) as X3.
    move:(onArity X3) => /andP[] /andP[] /= _ hty _.
    rw (ind_arity_eq X3) in hty.
    rw !wf_universes_it_mkProd_or_LetIn in hty.
    move/and3P: hty => [] wfp wfindis wfisort.
    have ond : on_udecl_prop Σ (ind_universes mdecl).
    { eapply (weaken_lookup_on_global_env' _ _ (InductiveDecl mdecl)); eauto.
      unshelve eapply declared_inductive_to_gen in isdecl; eauto. }
    eapply wf_ctx_universes_closed in wfp => //.
    eapply wf_ctx_universes_closed in wfindis => //.
    rw (consistent_instance_length H2).
    erewrite closedu_compare_decls; tea.
    rw closed_ind_predicate_context // /=.
    unfold test_branch.
    apply/andP; split.
    * have wfbrctx : All (fun cdecl =>
        test_context (closedu #|polymorphic_instance (ind_universes mdecl)|) (cstr_args cdecl))
        (ind_ctors idecl).
      { pose proof (onConstructors := onConstructors X3).
        clear -wf ond onConstructors.
        red in onConstructors. solve_all. destruct X.
        move : on_ctype => /andP[] /andP[] /= _ wfty _.
        rw cstr_eq in wfty.
        rw !wf_universes_it_mkProd_or_LetIn in wfty.
        move/and3P: wfty => [] _ clargs _.
        apply wf_ctx_universes_closed in clargs => //. }
      solve_all.
      erewrite closedu_compare_decls; [|tea].
      rw /cstr_branch_context.
      eapply closedu_expand_lets_ctx.
      rw wfp. eapply closedu_subst_context.
      rw a.
      now rw closedu_inds.
    * rw wf_universes_it_mkLambda_or_LetIn H7 andb_true_r.
      move: H4.
      rw /wf_ctx_universes forallb_app => /andP[hctx _].
      apply (MRReflect.introT onctxP).
      solve_all. unfold ondecl, wf_decl_universes, on_decl_universes in *.
      move/andP:H => [Hb Ht] //; split; tas.
      now destruct decl_body.
  - (* Proj *)
    move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ _ /andP[Hc H2] _.
    rw /wf_universes /= -!/(wf_universes _ _) Hc /=.
    rw wf_universes_subst.
    { constructor => //. eapply All_rev.
      rw wf_universes_mkApps in H2.
      move/andP: H2 => [].
      now intros _ hargs%forallb_All. }
    pose proof (declared_projection_inv wf_universes_weaken wf X isdecl).
    destruct (declared_inductive_inv); simpl in *.
    destruct ind_ctors as [|cs []] => //.
    destruct ind_cunivs as [|cunivs []] => //;
    destruct X0 as [[[? ?] ?] ?] => //.
    red in o0.
    destruct nth_error eqn:heq => //.
    destruct o0  as [_ ->].
    rw wf_universes_mkApps {1}/wf_universes /= -!/(wf_universes _ _)
      wf_universeb_instance_forall in H2.
    move/andP: H2 => [/wf_instanceP wfu wfargs].
    unshelve eapply declared_projection_to_gen in isdecl; eauto.
    eapply (wf_universes_inst (ind_universes mdecl)); eauto.
    + exact (weaken_lookup_on_global_env' Σ.1 _ _ wf (proj1 (proj1 (proj1 isdecl)))).
    + rw wf_universes_subst.
      { eapply wf_universes_inds; eauto.
        eapply wf_abstract_instance. }
      rw wf_universes_subst. 1: apply wf_projs.
      rw wf_universes_lift.
      rw smash_context_app smash_context_acc in heq.
      autorewrite with len in heq. rw nth_error_app_lt in heq.
      { autorewrite with len. lia. }
      rw nth_error_subst_context in heq.
      autorewrite with len in heq. simpl in heq.
      epose proof (nth_error_lift_context_eq _ (smash_context [] (ind_params mdecl)) _ _) as H0.
      autorewrite with len in H0. simpl in H0. rewrite -> H0 in heq. clear H0.
      autorewrite with len in heq.
      simpl in heq.
      destruct nth_error eqn:hnth; simpl in * => //.
      noconf heq. simpl.
      rw wf_universes_subst.
      { apply wf_extended_subst.
        rw ind_arity_eq in onArity. move:onArity => /andP[] /andP[] /= _ Hs _.
        rw !wf_universes_it_mkProd_or_LetIn in Hs.
        now move/andP: Hs => /andP /andP []. }
      rw wf_universes_lift.
      eapply PCUICWfUniverses.wf_universes_local_ctx_smash in s.
      eapply wf_universes_local_ctx_nth_error in s; eauto.
  - (* Fix *)
    move=> Γ' _ mfix n decl types _ _ hn _ hty _ hbody _.
    rw /wf_universes /= -!/(wf_universes _ _).
    apply/andP; split.
    + apply: All_forallb; apply: (All_impl (All_mix hty hbody)) => d'.
      rw /on_def_type /on_def_body /lift_wfbu_term /= => -[/andP[h1 _] /andP[/andP[h2 _] _]].
      by apply/andP; split.
    + move: (nth_error_all hn hty).
      by rw /on_def_type /lift_wfbu_term /= => /andP[].
  - (* CoFix *)
    move=> Γ' _ mfix n decl types _ _ hn _ hty _ hbody _.
    rw /wf_universes /= -!/(wf_universes _ _).
    apply/andP; split.
    + apply: All_forallb; apply: (All_impl (All_mix hty hbody)) => d'.
      rw /on_def_type /on_def_body /lift_wfbu_term /= => -[/andP[h1 _] /andP[/andP[h2 _] _]].
      by apply/andP; split.
    + move: (nth_error_all hn hty).
      by rw /on_def_type /lift_wfbu_term /= => /andP[].
  - (* Prim *)
    move=> Γ' _ p prim_ty cdecl _ _ _ _ _ X0.
    cbn.
    apply/andP; split; eauto.
    + destruct X0; cbn => //.
      rtoProp; intuition eauto. solve_all.
    + destruct X0; cbn => //.
      simp prim_type. cbn. rtoProp; intuition.
  - (* Cumul *)
    by move=> Γ' _ t0 A B s _ _ /andP[-> _] _ /andP[-> _] _.
Qed.

(** [PCUICWfUniverses.typing_wf_universes]. *)
Lemma typing_gen_wf_universes Γ t T :
  Σ ;;; Γ |-[cmp] t : T -> wf_universes Σ t && wf_universes Σ T.
Proof. by move=> /typing_gen_wf_types []. Qed.

(** A well-formed local context has well-formed universes (the case of
    the local contexts in [PCUICWfUniverses.wf_types]). *)
Lemma typing_gen_wf_ctx_universes Γ :
  All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ -> wf_ctx_universes Σ Γ.
Proof.
  move=> wfΓ.
  have X0 : All_local_env (fun _ j => lift_wfbu_term (wf_universes Σ) (wf_sortb Σ) j) Γ.
  { refine (All_local_env_impl _ _ _ wfΓ _) => Γ' j Xj.
    eapply MRReflect.introT. 1: apply lift_wfu_wfbu_term.
    apply lift_typing_subjtyp with (1 := Xj) => //= t' T' /typing_gen_wf_universes /andP[] //. }
  apply All_local_env_cst, All_forallb in X0.
  apply forallb_impl with (2 := X0) => [] [na bo ty] _ //= /andP[] //=.
Qed.

(** [PCUICWfUniverses.typing_wf_sort]. *)
Corollary typing_gen_wf_sort Γ t s :
  Σ ;;; Γ |-[cmp] t : tSort s -> wf_sort Σ s.
Proof.
  move=> /typing_gen_wf_universes /andP[_ wfs].
  cbn in wfs. by to_wfu.
Qed.

End WfUniv.

(** The instances for the extended typing [typing_x = typing_gen cumulx]. *)
Section WfUnivX.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma typing_x_wf_universes (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  Σ ;;; Γ |-x t : T -> wf_universes Σ t && wf_universes Σ T.
Proof. exact: (typing_gen_wf_universes cumulx Σ (wfΣ := wfΣ)). Qed.

Lemma typing_x_wf_sort (Σ : global_env_ext) {wfΣ : wf Σ} Γ t s :
  Σ ;;; Γ |-x t : tSort s -> wf_sort Σ s.
Proof. exact: (typing_gen_wf_sort cumulx Σ (wfΣ := wfΣ)). Qed.

End WfUnivX.
