(** * Subject reduction for the extended system: arrays and cofixpoints

    Five fields of [RewMetaSR.sr_residue]: a step inside a primitive
    array literal ([sr_array_val], [sr_array_def], [sr_array_type]) and
    the unfolding of a cofixpoint under a match or a projection
    ([sr_cofix_case], [sr_cofix_proj]). This replays the corresponding
    cases of MetaRocq's [PCUICSR.sr_red1] on [typing_x]. Each lemma's
    statement is the type of the field.

    - Arrays: inversion of the literal's typing; when its type steps,
      the literal's type [tApp (tConst array [u]) ty] is converted back
      by congruence.
    - A match on a cofixpoint is ill typed (the inductive of a match is
      not coinductive, the type of an applied cofixpoint is).
    - A projection of a cofixpoint: the unfolding has the cofixpoint's
      type ([subslet_cofix_x], [type_tCoFix_inv_x]); the type of the
      projection mentions the projected term only through the
      projections of the earlier fields ([proj_type_projs_eq]), which
      take the same step ([red_projs_inst], [proj_type_red]).

    Assumed: the section hypotheses of RewMetaSR.v ([rew_meta R]: rule
    conditions and guard axioms, the latter through substitution); no
    other guard axiom is used. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosedTyp PCUICOnOne
  PCUICClosed PCUICUnivSubst PCUICConversion PCUICInductives PCUICInductiveInversion
  PCUICSubstitution PCUICContexts PCUICConvCumInversion.
From Equations Require Import Equations.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaValidity RewMetaProved
  RewMetaCtxConv RewMetaSR.

Set Default Goal Selector "!".

Section SRMisc.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

(** ** Primitive arrays *)

Lemma sr_array_val : sr_array_val_hyp Σ.
Proof.
  move=> Γ arr value hv T h.
  have [pty [cdecl [wfΓ hpc hd hinv hh hc]]] :=
    inversion_Prim cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  depelim hh.
  apply: (retype MB Σ HE h _ hc).
  apply: (@typeg_Prim _ cumulx Σ Γ (primArray; primArrayModel (set_array_value arr value))
    pty cdecl wfΓ hpc hd hinv).
  constructor => //=.
  apply: (OnOne2_All_All hv hvalue) => [x hx|x y [_ ih] hx]; [exact: hx|exact: ih _ hx].
Qed.

Lemma sr_array_def : sr_array_def_hyp Σ.
Proof.
  move=> Γ arr def [r ih] T h.
  have [pty [cdecl [wfΓ hpc hd hinv hh hc]]] :=
    inversion_Prim cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  depelim hh.
  apply: (retype MB Σ HE h _ hc).
  apply: (@typeg_Prim _ cumulx Σ Γ (primArray; primArrayModel (set_array_default arr def))
    pty cdecl wfΓ hpc hd hinv).
  by constructor => //=; exact: ih.
Qed.

(** The type of the literal changes: the old type is converted to the
    new one by the congruence of applications. *)
Lemma sr_array_type : sr_array_type_hyp Σ.
Proof.
  move=> Γ arr ty [r ih] T h.
  have [pty [cdecl [wfΓ hpc hd hinv hh hc]]] :=
    inversion_Prim cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  have hold := @typeg_Prim _ cumulx Σ Γ _ pty cdecl wfΓ hpc hd hinv hh.
  depelim hh.
  have hty' := ih _ hty.
  apply: (retype MB Σ HE h (@typeg_Prim _ cumulx Σ Γ
    (primArray; primArrayModel (set_array_type arr ty)) pty cdecl wfΓ hpc hd hinv _)).
  - constructor => //=.
    + by apply: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ hdef hty'); exact: red1x_cumul r.
    + apply: (All_impl hvalue) => x hx.
      by apply: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ hx hty'); exact: red1x_cumul r.
  - have [hΓ _ ho] := tyx_closed Σ HE hold.
    apply: (cumulx_Trans _ _ _ _ _ _ hΓ ho _ hc).
    apply: cumulx_App; [exact: cumulx_Refl|exact: red1x_conv_sym r].
Qed.

(** ** Cofixpoints *)

(** A match on a cofixpoint is ill typed: a match needs an inductive
    type that is not coinductive ([not_cofinite]), while a cofixpoint
    applied to arguments has a coinductive type
    ([rmb_wf_cofixpoint_spine]). As MetaRocq's case. *)
Lemma sr_cofix_case : sr_cofix_case_hyp Σ.
Proof.
  move=> Γ ci p mfix idx args narg fn brs _ T h.
  have [mdecl [idecl [isdecl [indices [data _]]]]] := rmb_inversion_Case MB Σ _ _ _ _ _ _ HE h.
  destruct data.
  have [A [hf sp]] := rmb_inversion_mkApps MB Σ _ _ _ _ HE scrut_ty.
  have [d [_ hn htys _ hwf hc]] := rmb_inversion_CoFix MB Σ _ _ _ _ HE hf.
  have hT : isType_x Σ Γ (dtype d) by exact: (lift_sorting_forget_rel (nth_error_all hn htys)).
  have sp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE sp hT hc.
  have hk := rmb_wf_cofixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HE hwf hn hT sp'.
  move: hk not_cofinite; rw /check_recursivity_kind.
  have hl := (declared_inductive_to_gen (wfΣ := wfΣ) isdecl).1.
  move: hl; rw /declared_minductive_gen => ->.
  by case: (ind_finite mdecl).
Qed.

(** The substitution of the cofixpoints of a block ([PCUICInductiveInversion.subslet_cofix]). *)
Lemma subslet_cofix_x Γ mfix :
  wf_local_x Σ Γ -> cofix_guard Σ Γ mfix ->
  All (on_def_type (lift_typing1 (typing_x Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing_x Σ)) (fix_context mfix) Γ) mfix ->
  wf_cofixpoint Σ mfix -> subslet_x Σ Γ (cofix_subst mfix) (fix_context mfix).
Proof.
  intros wfΓ hguard types bodies wfcofix.
  pose proof bodies as X1. apply All_rev in X1.
  unfold cofix_subst, fix_context. simpl.
  revert X1. rw -(@List.length_rev _ mfix) rev_mapi /mapi.
  assert (#|mfix| >= #|List.rev mfix|) by (rw List.length_rev; lia).
  assert (He : 0 = #|mfix| - #|List.rev mfix|) by (rw List.length_rev; auto with arith).
  rw {2}He. clear He. revert H.
  assert (forall i, i < #|List.rev mfix| ->
    nth_error (List.rev mfix) i = nth_error mfix (#|List.rev mfix| - S i)).
  { intros. rw nth_error_rev; first by [].
    by rw List.length_rev List.rev_involutive. }
  revert H.
  generalize (List.rev mfix).
  intros l Hi Hlen H.
  induction H; simpl; constructor.
  - unfold mapi in IHAll.
    simpl in Hlen. replace (S (#|mfix| - S #|l|)) with (#|mfix| - #|l|) by lia.
    apply IHAll.
    + intros. simpl in Hi. specialize (Hi (S i)). apply Hi. lia.
    + lia.
  - clear IHAll.
    simpl in Hlen. assert ((Nat.pred #|mfix| - (#|mfix| - S #|l|)) = #|l|) by lia.
    rw H0 simpl_subst_k.
    + clear. induction l; simpl; auto with arith.
    + eapply typeg_CoFix; auto.
      simpl in Hi. specialize (Hi 0). forward Hi.
      * lia.
      * simpl in Hi. rw Hi. f_equal. lia.
Qed.

(** The unfolding of a cofixpoint has its type
    ([PCUICInductiveInversion.type_tCoFix_inv]). *)
Lemma type_tCoFix_inv_x Γ mfix idx T : Σ ;;; Γ |-x tCoFix mfix idx : T ->
  ∑ d, [× nth_error mfix idx = Some d, wf_cofixpoint Σ mfix,
    Σ ;;; Γ |-x subst0 (cofix_subst mfix) (dbody d) : dtype d &
    ws_cumul_pb_x Cumul Σ Γ (dtype d) T].
Proof.
  move=> h.
  have wfΓ := @typing_x_wf_local R cf Σ wfΣ _ _ _ HE h.
  have [d [hg hn htys hbods hwf hc]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HE h.
  exists d; split => //.
  have hb := unlift_TermTyp (nth_error_all hn hbods).
  have hs := subslet_cofix_x Γ mfix wfΓ hg htys hbods hwf.
  have := substitution_x HR (rm_guard MB) Σ (wfΣ := wfΣ) HE (Δ := []) hs hb.
  by rw subst_context_nil /= -(subslet_x_length hs) simpl_subst_k.
Qed.

(** *** The type of a projection of an unfolded cofixpoint

    The type of a projection mentions the projected term only through
    the projections of the earlier fields ([projection_type']), which
    reduce in the same way. *)

Lemma subst_projs_cons ind npars k c s :
  map (subst0 (c :: s)) (projs ind npars k) = projs_inst ind npars k c.
Proof. elim: k => [|k ih] //=; by rw ih lift0_id. Qed.

Lemma proj_type_projs_eq mdecl ind k ty u c s :
  subst0 (c :: s) (projection_type' mdecl ind k ty)@[u] =
  subst0 (projs_inst ind (ind_npars mdecl) k c)
    (subst s k (subst (extended_subst (ind_params mdecl) 0) k
      (subst (inds (inductive_mind ind) (abstract_instance (ind_universes mdecl))
        (ind_bodies mdecl)) (k + #|ind_params mdecl|) ty))@[u]).
Proof.
  rw /projection_type' /= subst_instance_subst.
  rw [(projs _ _ _)@[u]]subst_instance_projs.
  rw distr_subst subst_projs_cons projs_length Nat.add_0_r.
  f_equal.
  rw -Nat.add_1_r -(commut_lift_subst_rec _ _ 1 k k) // subst_instance_lift.
  rw -[c :: s]/([c] ++ s) subst_app_simpl /= Nat.add_1_r.
  rw -Nat.add_1_r -commut_lift_subst_rec //.
  exact: simpl_subst_k.
Qed.

(** A context of [k] assumptions, to state the scoping of a term under
    [k] substituted variables. *)
Definition dummy_ctx (k : nat) : context :=
  repeat (vass {| binder_name := nAnon; binder_relevance := Relevant |} (tSort sProp)) k.

Lemma red_projs_inst Γ ind npars k c c' Z :
  is_closed_context Γ -> is_open_term Γ c -> is_open_term Γ c' ->
  (forall q, red1 Σ Γ (tProj q c) (tProj q c')) ->
  on_free_vars (shiftnP (k + #|Γ|) xpred0) Z ->
  red Σ Γ (subst0 (projs_inst ind npars k c) Z) (subst0 (projs_inst ind npars k c') Z).
Proof.
  move=> hΓ hc hc' hr hZ.
  have hD : is_closed_context (Γ ,,, dummy_ctx k).
  { rw on_free_vars_ctx_app hΓ /=.
    elim: k {hZ} => [|k ih] //=.
    by rw /dummy_ctx /= -/(dummy_ctx k) on_free_vars_ctx_snoc ih. }
  have hlen : #|dummy_ctx k| = k by rw /dummy_ctx repeat_length.
  have hs : untyped_subslet Γ (projs_inst ind npars k c) (dummy_ctx k).
  { clear hD hlen hZ.
    by elim: k => [|k ih] /=; [exact: untyped_emptyslet|exact: untyped_cons_let_ass]. }
  have hr' : red_terms Σ Γ (projs_inst ind npars k c) (projs_inst ind npars k c').
  { clear hD hlen hZ hs.
    elim: k => [|k ih] /=; constructor => //.
    by split => //=; exact: red1_red (hr _). }
  have hZ' : is_open_term (Γ ,,, dummy_ctx k) Z by move: hZ; rw length_app hlen Nat.add_comm.
  exact: (PCUICWellScopedCumulativity.clrel_rel
    (closed_red_red_subst0 (Γ := Γ) (Δ := dummy_ctx k) hD hr' hs hZ')).
Qed.

(** The type of a projection, with the projected term changed into
    one whose projections it reduces to. *)
Lemma proj_type_red Γ p mdecl idecl cdecl pdecl u args c c' :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  is_closed_context Γ -> forallb (is_open_term Γ) args ->
  is_open_term Γ c -> is_open_term Γ c' ->
  (forall q, red1 Σ Γ (tProj q c) (tProj q c')) ->
  red Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
    (subst0 (c' :: List.rev args) pdecl.(proj_type)@[u]).
Proof.
  move=> isdecl hlen hΓ hargs hc hc' hr.
  have [[hctors _] [decl [hnth hty _ peq peq']]] := declared_projection_type_and_eq wfΣ isdecl.
  rw -peq peq' !proj_type_projs_eq.
  apply: red_projs_inst => //.
  set k := proj_arg p.
  set I := inds (inductive_mind (proj_ind p)) (abstract_instance (ind_universes mdecl))
    (ind_bodies mdecl).
  have hnp : ind_npars mdecl = context_assumptions (ind_params mdecl).
  { exact: (declared_minductive_ind_npars (wfΣ := wfΣ) isdecl.p1.p1.p1). }
  have clpars : closed_ctx (ind_params mdecl).
  { exact: (declared_inductive_closed_params isdecl.p1.p1). }
  have clty := @isType_closed _ (Σ.1, ind_universes mdecl) wfΣ _ _ hty.
  move: clty; rw !length_app arities_context_length length_skipn smash_context_length => clty.
  have cl1 : closedn (k + #|ind_params mdecl|)
      (subst I (k + #|ind_params mdecl|) (decl_type decl)).
  { apply: (closedn_subst _ 0); first exact: closed_inds.
    rw inds_length.
    apply: (closed_upwards _ clty) => /=.
    rw /k; lia. }
  have cl2 : closedn (context_assumptions (ind_params mdecl) + k)
      (subst (extended_subst (ind_params mdecl) 0) k
        (subst I (k + #|ind_params mdecl|) (decl_type decl)))@[u].
  { rw closedn_subst_instance.
    apply: closedn_subst; first exact: closedn_extended_subst.
    rw extended_subst_length.
    apply: (closed_upwards _ cl1); lia. }
  have hlk : #|dummy_ctx k| = k by rw /dummy_ctx repeat_length.
  have := @on_free_vars_subst Γ (dummy_ctx k) (List.rev args) _ _ _.
  rw hlk; apply; first by rw forallb_rev.
  rw List.length_rev hlen hnp.
  have := closedn_on_free_vars (P := shiftnP #|Γ| xpred0) cl2.
  rw shiftnP_add.
  by have -> : #|Γ| + context_assumptions (ind_params mdecl) + k =
    context_assumptions (ind_params mdecl) + k + #|Γ| by lia.
Qed.

(** As MetaRocq's case: the unfolded cofixpoint has the type of the
    cofixpoint ([type_tCoFix_inv_x]), and the type of the projection
    changes by [proj_type_red]. *)
Lemma sr_cofix_proj : sr_cofix_proj_hyp Σ.
Proof.
  move=> Γ p mfix idx args narg fn hu T h.
  have [u [mdecl [idecl [cdecl [pdecl [args' [isdecl [hc [hlen hconv]]]]]]]]] :=
    inversion_Proj cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  have [A [hf sp]] := rmb_inversion_mkApps MB Σ _ _ _ _ HE hc.
  have [d [hn hwf hbody hdc]] := type_tCoFix_inv_x _ _ _ _ hf.
  have efn : fn = subst0 (cofix_subst mfix) (dbody d).
  { by move: hu; rw /unfold_cofix hn => -[_ <-]. }
  have hT := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hbody.
  have sp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HE sp hT hdc.
  have hc' := RewMetaCtxInst.type_mkApps_x _ _ _ _ _ _ hbody sp'.
  rw -efn in hc'.
  apply: (retype MB Σ HE h
    (@typeg_Proj _ cumulx Σ Γ p (mkApps fn args) u mdecl idecl cdecl pdecl args' isdecl hc' hlen)).
  have hold := @typeg_Proj _ cumulx Σ Γ p _ u mdecl idecl cdecl pdecl args' isdecl hc hlen.
  have [hΓ _ ho] := tyx_closed Σ HE hold.
  have [_ hc'o hio] := tyx_closed Σ HE hc'.
  have [_ hco _] := tyx_closed Σ HE hc.
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ ho _ hconv).
  apply: cumulx_Sym.
  apply: (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HE).
  apply: (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HE hΓ ho).
  apply: red_redx.
  apply: (proj_type_red _ _ _ _ _ _ _ _ _ _ isdecl hlen hΓ) => //.
  - by move: hio; rw on_free_vars_mkApps => /andP[].
  - by move=> q; exact: red_cofix_proj hu.
Qed.

End SRMisc.
