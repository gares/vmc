(** * Scoping of typed terms, for the typing judgment generic in its conversion

    [typing_gen_closed]: in a derivation of [Σ ;;; Γ |-[cmp] t : T], the
    context is closed and [t], [T] have no free variable beyond [Γ], for
    any conversion [cmp], when [Σ] is well formed for MetaRocq. MetaRocq's
    [PCUICClosedTyp.typecheck_closed], by [RewTypingInd.typing_gen_ind_fixed]
    (the cumulativity rule only combines the facts of its premises, so the
    conversion does not matter); the facts about the declarations of [Σ]
    are MetaRocq's ([declared_constant_closed_type], ...,
    [env_prop_sigma typecheck_closed]). Instance: [typing_x_closed], the
    statement of the former field [rmb_typing_closed] of
    the former hypothesis record [rew_meta_base] (RewMetaProved.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICInduction
     PCUICClosed PCUICOnFreeVars PCUICClosedConv PCUICClosedTyp PCUICGlobalEnv.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd.

Arguments Nat.ltb : simpl never.

Lemma closed_ctx_All_local_env (Γ : context) :
  All_local_env (fun Γ j => lift_wfb_term (fun t => closedn #|Γ| t) j) Γ -> closed_ctx Γ.
Proof.
  elim=> [|Γ' na t _ ih h|Γ' na b t _ ih h] //;
    rw closedn_ctx_cons ih /= /test_decl /=; move: h; rw /lift_wfb_term /=.
  - by move=> ->.
  - by move/andP=> [-> ->].
Qed.

Section Closed.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext) {wfΣ : wf Σ.1}.

Lemma typing_gen_closed Γ t T :
  Σ ;;; Γ |-[cmp] t : T -> closed_ctx Γ × (closedn #|Γ| t && closedn #|Γ| T).
Proof.
  have X0 := env_prop_sigma typecheck_closed _ wfΣ.
  apply: (typing_gen_ind_fixed cmp Σ (fun Γ t T => closedn #|Γ| t && closedn #|Γ| T)
    (fun Γ j => lift_wfb_term (fun t => closedn #|Γ| t) j) (fun Γ => closed_ctx Γ)).
  - (* judgments *)
    move=> Γ' j [Htm [s [[_ Hty] _]]].
    rw /lift_wfb_term; move/andP: Hty => [-> _]; rw andb_true_r.
    by case: (j_term j) Htm => //= tm [_ /andP [-> _]].
  - (* local contexts *)
    by move=> Γ' _; exact: closed_ctx_All_local_env.
  - (* Rel *)
    move=> Γ' _ n decl H H0; cbn; rewrite -> andb_and.
    pose proof (nth_error_Some_length H).
    elim (Nat.ltb_spec n #|Γ'|); intuition auto. all: try lia. clear H1.
    induction Γ' in n, H, H0, H2 |- *.
    { rw nth_error_nil in H. cbn in *. discriminate. }
    destruct n.
    simpl in H. noconf H. simpl.
    rw -Nat.add_1_r. apply closedn_lift.
    rw closedn_ctx_cons in H0. move/andP: H0 => [_ ca].
    destruct a as [na [b|] ty]. simpl in ca.
    rw /test_decl /= in ca.
    now move/andP: ca => [_ cty].
    now rw /test_decl /= in ca.
    simpl.
    rw -Nat.add_1_r.
    rw -(simpl_lift _ (S n) 0 1 0); try lia.
    apply closedn_lift. apply IHΓ'; auto.
    rw closedn_ctx_cons in H0.
    now move/andP: H0 => [H0 _]. simpl in H2; lia.
  - (* Sort *)
    by [].
  - (* Prod *)
    move=> Γ' _ na A B s1 s2 _ _ hj _ /andP [hb _].
    by move: hj hb; rw /lift_wfb_term /= => -> ->.
  - (* Lambda *)
    move=> Γ' _ na A b bty _ _ hj _ /andP [hb hbty].
    by move: hj hb hbty; rw /lift_wfb_term /= => -> -> ->.
  - (* LetIn *)
    move=> Γ' _ na b B b' B' _ _ hj _ /andP [hb hbty].
    by move: hj hb hbty; rw /lift_wfb_term /= => /andP [-> ->] -> ->.
  - (* App *)
    move=> Γ' _ t0 na A B u s _ _ /andP [/= /andP [_ hB] _] _ /andP [ht _] _ /andP [hu _].
    rw /= ht hu /=.
    apply: closedn_subst0; first by rw /= hu.
    by rw /= Nat.add_1_r.
  - (* Const *)
    move=> Γ' _ cst u decl _ hd _ /=.
    rw closedn_subst_instance.
    apply: closed_upwards (declared_constant_closed_type hd) _; lia.
  - (* Ind *)
    move=> Γ' _ ind u mdecl idecl hd _ _ /=.
    rw closedn_subst_instance.
    apply: closed_upwards (declared_inductive_closed_type _ _ _ _ wfΣ hd) _; lia.
  - (* Construct *)
    move=> Γ' _ ind i u mdecl idecl cdecl hd _ _ /=.
    apply: closed_upwards (declared_constructor_closed_type hd) _; lia.
  - (* Case *)
    move=> Γ' wfΓ ci p c brs indices ps mdecl idecl isdecl H H0 X1 predctx H1 H2 X2 pret H3 H4
      H5 H6 X3 X4 H7 H8 ptm H9 X5.
    rewrite -> ?andb_and in *.
    destruct H3 as [clret _].
    destruct H7 as [clc clty].
    rw closedn_mkApps in clty. simpl in clty.
    rw forallb_app in clty. move/andP: clty => [clpar clinds].
    rw app_context_length in clret.
    red in H9. eapply Forall2_All2 in H9.
    eapply All2i_All2_mix_left in X5; eauto.
    clear X0; have X0 := declared_minductive_closed (wfΣ := wfΣ) (proj1 isdecl).
    pose proof (closed_ind_closed_cstrs X0 isdecl).
    eapply All2i_All_mix_left in X5; tea. clear X.
    intuition auto.
    + simpl. unfold test_predicate_k. simpl. rtoProp; intuition eauto.
      rw (closedn_ctx_alpha X1).
      eapply closed_ind_predicate_context in X0; tea.
      rw (wf_predicate_length_pars H1).
      now rw (declared_minductive_ind_npars isdecl).
      rw (All2_length X1).
      rw /predctx in clret.
      rw case_predicate_context_length_indices // in clret.
      { now rw ind_predicate_context_length. }
      clear H9. solve_all. unfold test_branch_k. solve_all.
      * rw (closedn_ctx_alpha a1).
        unshelve eapply closed_cstr_branch_context_gen in X0; tea. exact ci.
        rw (wf_predicate_length_pars H1).
        now rw (declared_minductive_ind_npars isdecl).
      * rw (All2_length a1).
        len in H9.
        rw case_branch_context_length_args in H9 => //.
        now rw cstr_branch_context_length.
    + rw closedn_mkApps; auto.
      rw closedn_it_mkLambda_or_LetIn //.
      rw closedn_ctx_app in H4.
      now move/andP: H4 => [].
      now rw Nat.add_comm.
      rw forallb_app. simpl. now rw clc clinds.
  - (* Proj *)
    move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ _ /andP [hc hty] hl /=.
    rw hc /=.
    apply closedn_subst0.
    + rw /= hc /= forallb_rev.
      by move: hty; rw closedn_mkApps => /andP [].
    + rw closedn_subst_instance /= List.length_rev hl.
      apply: closed_upwards (declared_projection_closed isdecl) _; lia.
  - (* Fix *)
    move=> Γ' _ mfix n decl types _ _ hn _ a0 _ b _.
    apply/andP; split.
    + rw /=; solve_all.
      move: a b; rw /on_def_type /on_def_body /lift_wfb_term /=.
      move=> ht /andP [hb _].
      rw /test_def ht /=.
      by move: hb; rw /types app_context_length fix_context_length Nat.add_comm.
    + eapply nth_error_all in a0; tea.
      by move: a0; rw /on_def_type /lift_wfb_term /=.
  - (* CoFix *)
    move=> Γ' _ mfix n decl types _ _ hn _ a0 _ b _.
    apply/andP; split.
    + rw /=; solve_all.
      move: a b; rw /on_def_type /on_def_body /lift_wfb_term /=.
      move=> ht /andP [hb _].
      rw /test_def ht /=.
      by move: hb; rw /types app_context_length fix_context_length Nat.add_comm.
    + eapply nth_error_all in a0; tea.
      by move: a0; rw /on_def_type /lift_wfb_term /=.
  - (* Prim *)
    move=> Γ' _ p prim_ty cdecl _ _ _ _ X0' X1.
    destruct p as [[] pv]; cbn in X0' |- *; simp prim_type => //.
    depelim pv. simp prim_type. cbn. depelim X1.
    move: hdef => /andb_and [hd ht].
    rw /= hd ht /=; rtoProp; intuition auto.
    solve_all.
  - (* Cumul *)
    by move=> Γ' _ t0 A B s _ _ /andP [-> _] _ /andP [-> _].
Qed.

End Closed.

(** The extended judgment: the former field [rmb_typing_closed]. *)
Lemma typing_x_closed `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  rew_env Σ -> Σ ;;; Γ |-x t : T ->
  [× is_closed_context Γ, is_open_term Γ t & is_open_term Γ T].
Proof.
  move=> _ /(@typing_gen_closed _ _ Σ wfΣ) [hΓ /andP [ht hT]].
  by rw -is_closed_ctx_closed -!is_open_term_closed.
Qed.
