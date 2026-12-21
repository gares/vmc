(** * Typed terms have no existential variable; typing inversions

    - [typing_gen_noevar_term]: in a derivation of [Σ ;;; Γ |-[cmp] t : T]
      (any conversion [cmp], any [Σ]), the context and the term have no
      [tEvar] ([RewRules.noevar], [noevar_ctx]): the typing has no rule for
      [tEvar], and every subterm of a typed term, including the types of
      its binders, is itself typed. The contexts of a [tCase] (its
      predicate and branch contexts) are not typed themselves, but they
      agree with the contexts of the inductive declaration up to names
      ([eq_context_upto_names]), and these, instantiated, are the typed
      contexts [case_predicate_context] / [case_branch_context]
      ([noevar_subst_inv]: a substitution does not remove an [tEvar]).
    - [declared_*_noevar]: the types of the declarations of a
      MetaRocq-well-formed environment have none (they are typed by
      MetaRocq's [typing], an instance of [typing_gen]); [wf_noevar_env]:
      neither have the bodies of its constants ([RewRules.noevar_env]).
    - [typing_gen_noevar], [typing_x_noevar]: the type of a typed term has
      none either, when [Σ] is well formed.
    These are what lets the confluence of the extended reduction
    ([RewConfluence.redx_confluent], for terms without [tEvar]) be applied
    to typed terms. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICInduction
     PCUICOnFreeVars PCUICWeakeningEnvTyp PCUICInductives.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewEvar RewTypingClosed RewTypingInv
     RewMeta RewMetaRed.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Syntax: substitutions do not remove existential variables *)

Section Syntax.
Context `{R : rew_rules}.

Lemma noevar_subst_inv s k t : noevar (subst s k t) -> noevar t.
Proof.
  elim/term_forall_list_ind: t k => //=.
  - by move=> na A ihA B ihB k /andP[hA hB]; rw (ihA _ hA) (ihB _ hB).
  - by move=> na A ihA B ihB k /andP[hA hB]; rw (ihA _ hA) (ihB _ hB).
  - by move=> na d ihd A ihA b ihb k /andP[/andP[hd hA] hb]; rw (ihd _ hd) (ihA _ hA) (ihb _ hb).
  - by move=> g a ihg iha k /andP[hg ha]; rw (ihg _ hg) (iha _ ha).
  - move=> ci p [hpar [_ hret]] c hc brs hbrs k /andP[/andP[/andP[/andP[hp hctx] hr] hcc] hb].
    move: hp hb; rw /= forallb_map => hp hb.
    rw hctx (hret _ hr) (hc _ hcc) /= andbT; apply/andP; split.
    + by elim: hpar hp => //= x l hx _ ih /andP[h1 h2]; rw (hx _ h1) ih.
    + move: hb; rw forallb_map; elim: hbrs => //= br l [_ ihb] _ ih /andP[/andP[h1 h2] h3].
      by rw h1 (ihb _ h2) ih.
  - move=> m n hm k; rw forallb_map; move: (#|m| + k) => j.
    by elim: hm => //= d l [h1 h2] _ ih /andP[/andP[e1 e2] e3]; rw /test_def (h1 _ e1) (h2 _ e2) ih.
  - move=> m n hm k; rw forallb_map; move: (#|m| + k) => j.
    by elim: hm => //= d l [h1 h2] _ ih /andP[/andP[e1 e2] e3]; rw /test_def (h1 _ e1) (h2 _ e2) ih.
  - move=> [? []] //= a [h1 [h2 h3]] k /andP[/andP[e1 e2] e3].
    rw (h1 _ e1) (h2 _ e2) /=; move: e3; rw forallb_map.
    by elim: h3 => //= x l hx _ ih /andP[f1 f2]; rw (hx _ f1) ih.
Qed.

Lemma noevar_ctx_subst_context_inv s k Γ :
  noevar_ctx (subst_context s k Γ) -> noevar_ctx Γ.
Proof.
  elim: Γ => [|d Γ ih] //.
  rw subst_context_snoc !noevar_ctx_snoc => /andP[hΓ hd].
  rw (ih hΓ) /=; move: hd; rw /test_decl; case: d => [na [b|] ty] /=.
  - by move=> /andP[h1 h2]; rw (noevar_subst_inv _ _ _ h1) (noevar_subst_inv _ _ _ h2).
  - exact: noevar_subst_inv.
Qed.

Lemma noevar_inst_case_context_inv pars u ctx :
  noevar_ctx (inst_case_context pars u ctx) -> noevar_ctx ctx.
Proof.
  by rw /inst_case_context => /noevar_ctx_subst_context_inv; rw noevar_ctx_subst_instance.
Qed.

Lemma noevar_ctx_map2_set_binder_name (nas : list aname) Γ :
  #|nas| = #|Γ| -> noevar_ctx (map2 set_binder_name nas Γ) = noevar_ctx Γ.
Proof.
  elim: nas Γ => [|na nas ih] [|d Γ] //= [e].
  by rw -/(noevar_ctx _) -/(noevar_ctx Γ) ih //; case: d.
Qed.

Lemma noevar_ctx_eq_upto_names Γ Δ :
  eq_context_upto_names Γ Δ -> noevar_ctx Δ -> noevar_ctx Γ.
Proof.
  elim=> [|d d' Γ' Δ' hd _ ih] //=.
  rw -/(noevar_ctx Γ') -/(noevar_ctx Δ') => /andP[h1 h2]; rw (ih h1) /=.
  by case: hd h2.
Qed.

Lemma noevar_it_mkLambda_or_LetIn Γ t :
  noevar_ctx Γ -> noevar t -> noevar (it_mkLambda_or_LetIn Γ t).
Proof.
  elim: Γ t => [|[na [b|] ty] Γ ih] t //= /andP[hΓ hd] ht; apply: ih => //=;
    move: hd; rw /test_decl /=.
  - by move=> /andP[-> ->].
  - by move=> ->.
Qed.

Lemma noevar_inds ind u l : forallb noevar (inds ind u l).
Proof. rw /inds; elim: #|l| => //= n ->. Qed.

End Syntax.

(** ** Terms and contexts of a derivation, for any conversion and environment *)

Section Term.
Context `{R : rew_rules} {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext).

Lemma All_local_env_noevar Γ :
  All_local_env (fun Γ j => lift_wfb_term noevar j) Γ -> noevar_ctx Γ.
Proof.
  elim=> [|Γ' na t _ ih h|Γ' na b t _ ih h] //=;
    rw -/(noevar_ctx Γ') ih /test_decl /=; move: h; rw /lift_wfb_term /=.
  - by move=> ->.
  - by move/andP=> [-> ->].
Qed.

Lemma typing_gen_noevar_term Γ t T :
  Σ ;;; Γ |-[cmp] t : T -> noevar_ctx Γ × noevar t.
Proof.
  apply: (typing_gen_ind_fixed cmp Σ (fun Γ t T => noevar t)
    (fun Γ j => lift_wfb_term noevar j) (fun Γ => noevar_ctx Γ)).
  - (* judgments *)
    move=> Γ' j [Htm [s [[_ Hty] _]]].
    rw /lift_wfb_term Hty andbT.
    by case: (j_term j) Htm => //= tm [_ ->].
  - (* local contexts *)
    by move=> Γ' _; exact: All_local_env_noevar.
  - by [].
  - by [].
  - (* Prod *)
    by move=> Γ' _ na A B s1 s2 _ _; rw /lift_wfb_term /= => -> _ ->.
  - (* Lambda *)
    by move=> Γ' _ na A b bty _ _; rw /lift_wfb_term /= => -> _ ->.
  - (* LetIn *)
    by move=> Γ' _ na b B b' B' _ _; rw /lift_wfb_term /= => /andP [-> ->] _ ->.
  - (* App *)
    by move=> Γ' _ t0 na A B u s _ _ _ _ ht _ hu /=; rw ht hu.
  - by [].
  - by [].
  - by [].
  - (* Case *)
    move=> Γ' _ ci p c brs indices ps mdecl idecl isdecl _ _ conv_pctx predctx _ _ _ _
      hret hpredctx _ _ ii _ hc _ ptm _ hbrs /=.
    rw hret hc !andbT; apply/andP; split; [apply/andP; split|].
    + (* parameters *)
      suff : forallb noevar (pparams p ++ indices) by rw forallb_app => /andP [].
      elim: ii => [|na t0 i inst Δ [_ hi] _ ih|na b t0 inst Δ _ ih] //=.
      by rw hi ih.
    + (* predicate context *)
      move: hpredctx; rw noevar_ctx_app => /andP [_].
      rw /predctx /case_predicate_context /case_predicate_context_gen.
      rw noevar_ctx_map2_set_binder_name.
      { rw /pre_case_predicate_context_gen inst_case_context_length /forget_types length_map.
        exact: All2_length conv_pctx. }
      move/noevar_inst_case_context_inv; exact: noevar_ctx_eq_upto_names conv_pctx.
    + (* branches *)
      elim: hbrs => //= i cdecl br cdecls brs' [hctx [hΓ [[_ hb] _]]] _ ->.
      rw hb !andbT; move: hΓ; rw noevar_ctx_app => /andP [_].
      rw /case_branch_type /case_branch_type_gen /= /case_branch_context_gen.
      rw noevar_ctx_map2_set_binder_name.
      { rw /pre_case_branch_context_gen inst_case_context_length /forget_types length_map.
        exact: All2_length hctx. }
      move/noevar_inst_case_context_inv; exact: noevar_ctx_eq_upto_names hctx.
  - (* Proj *)
    by move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ _ hc _.
  - (* Fix *)
    move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
    elim: (All_mix a0 b) => //= d l [ht hb] _ ->.
    move: ht hb; rw /on_def_type /on_def_body /lift_wfb_term /test_def /= => -> /andP [-> _] //.
  - (* CoFix *)
    move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
    elim: (All_mix a0 b) => //= d l [ht hb] _ ->.
    move: ht hb; rw /on_def_type /on_def_body /lift_wfb_term /test_def /= => -> /andP [-> _] //.
  - (* Prim *)
    move=> Γ' _ p prim_ty cdecl _ _ _ _ _ X1.
    destruct p as [[] pv]; depelim pv => //=; depelim X1.
    by rw /= hty hdef /=; solve_all.
  - (* Cumul *)
    by [].
Qed.

Lemma lift_typing_gen_noevar Γ j :
  lift_typing (typing_gen cmp) Σ Γ j -> lift_wfb_term noevar j.
Proof.
  move=> [Htm [s [Hty _]]]; rw /lift_wfb_term (typing_gen_noevar_term _ _ _ Hty).2 andbT.
  by case: (j_term j) Htm => //= tm /typing_gen_noevar_term [].
Qed.

End Term.

(** ** The declarations of a well-formed environment *)

Section Env.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma lift_typing_noevar (Σ : global_env_ext) Γ j :
  lift_typing typing Σ Γ j -> lift_wfb_term noevar j.
Proof.
  move=> h; apply: (lift_typing_gen_noevar cumulSpec_cmp Σ Γ j).
  exact: lift_typing_map (typing_typing_gen_fix Σ Γ) j h.
Qed.

Context {Σ : global_env} {wfΣ : wf Σ}.

Lemma declared_constant_noevar cst decl :
  declared_constant Σ cst decl ->
  noevar (cst_type decl) && option_default noevar (cst_body decl) true.
Proof.
  move=> /(on_declared_constant wfΣ) /lift_typing_noevar.
  by rw /lift_wfb_term /= andbC.
Qed.

Lemma wf_noevar_env : noevar_env Σ.
Proof.
  move=> kn cb b /declared_constant_noevar /andP [_]; by move=> + e; rw e.
Qed.

Lemma declared_inductive_noevar ind mdecl idecl :
  declared_inductive Σ ind mdecl idecl -> noevar (ind_type idecl).
Proof.
  move=> /(on_declared_inductive (wfΣ := wfΣ)) [_ /onArity /lift_typing_noevar].
  by rw /lift_wfb_term.
Qed.

Lemma declared_constructor_noevar c mdecl idecl cdecl :
  declared_constructor Σ c mdecl idecl cdecl -> noevar (cstr_type cdecl).
Proof.
  move=> /(on_declared_constructor (wfΣ := wfΣ)) [_ [s [_ /on_ctype /lift_typing_noevar]]].
  by rw /lift_wfb_term.
Qed.

Lemma declared_projection_noevar p mdecl idecl cdecl pdecl :
  declared_projection Σ p mdecl idecl cdecl pdecl -> noevar (proj_type pdecl).
Proof.
  move=> h; have := @declared_projection_type cf (Σ, ind_universes mdecl) _ _ _ _ _ wfΣ h.
  by move/lift_typing_noevar; rw /lift_wfb_term.
Qed.

End Env.

(** ** Types of a derivation, in a well-formed environment *)

Section Types.
Context `{R : rew_rules} {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext) {wfΣ : wf Σ}.

Lemma typing_gen_noevar Γ t T :
  Σ ;;; Γ |-[cmp] t : T -> [/\ noevar_ctx Γ, noevar t & noevar T].
Proof.
  move=> h; have [hΓ ht] := typing_gen_noevar_term cmp Σ _ _ _ h.
  suff : noevar_ctx Γ × noevar T by case.
  have TM : forall Γ t T, @typing_gen cf cmp Σ Γ t T -> noevar t :=
    fun Γ t T h => (typing_gen_noevar_term cmp Σ Γ t T h).2.
  move: h; apply: (typing_gen_ind_fixed cmp Σ (fun Γ t T => noevar T)
    (fun Γ j => lift_wfb_term noevar j) (fun Γ => noevar_ctx Γ)).
  - (* judgments *)
    move=> Γ' j [Htm [s [[Hs _] _]]].
    rw /lift_wfb_term (TM _ _ _ Hs) andbT.
    by case: (j_term j) Htm => //= tm [/TM ->].
  - (* local contexts *)
    by move=> Γ' _; exact: All_local_env_noevar.
  - (* Rel *)
    move=> Γ' _ n decl hn hΓ'; rw noevar_lift.
    move: hΓ'; rw noevar_ctx_forallb => hΓ'.
    by move: (forallb_nth_error_some _ _ _ _ hΓ' hn); rw /test_decl => /andP [].
  - by [].
  - by [].
  - (* Lambda *)
    by move=> Γ' _ na A b bty _ _; rw /lift_wfb_term /= => -> _ ->.
  - (* LetIn *)
    by move=> Γ' _ na b B b' B' _ _; rw /lift_wfb_term /= => /andP [-> ->] _ ->.
  - (* App *)
    move=> Γ' _ t0 na A B u s _ _ _ _ /= /andP [_ hB] hu _.
    by apply: noevar_subst => //=; rw (TM _ _ _ hu).
  - (* Const *)
    move=> Γ' _ cst u decl _ hd _; rw noevar_subst_instance.
    by case/andP: (declared_constant_noevar (wfΣ := wfΣ) _ _ hd).
  - (* Ind *)
    move=> Γ' _ ind u mdecl idecl hd _ _; rw noevar_subst_instance.
    exact: (declared_inductive_noevar (wfΣ := wfΣ) _ _ _ hd).
  - (* Construct *)
    move=> Γ' _ ind i u mdecl idecl cdecl hd _ _.
    apply: noevar_subst; first exact: noevar_inds.
    rw noevar_subst_instance; exact: (declared_constructor_noevar (wfΣ := wfΣ) _ _ _ _ hd).
  - (* Case *)
    move=> Γ' _ ci p c brs indices ps mdecl idecl isdecl _ _ _ predctx _ _ _ pret _ hpredctx _ _ _
      hc hcT _ ptm _ _.
    rw noevar_mkApps forallb_app /= (TM _ _ _ hc) !andbT.
    move: hcT; rw noevar_mkApps forallb_app /= => /andP [_ ->]; rw andbT.
    apply: noevar_it_mkLambda_or_LetIn; last exact: TM _ _ _ pret.
    by move: hpredctx; rw noevar_ctx_app => /andP [].
  - (* Proj *)
    move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ hc hcT _.
    apply: noevar_subst.
    + move: hcT; rw noevar_mkApps /= forallb_rev (TM _ _ _ hc) => -> //.
    + rw noevar_subst_instance; exact: (declared_projection_noevar (wfΣ := wfΣ) _ _ _ _ _ isdecl).
  - (* Fix *)
    move=> Γ' _ mfix n decl types _ _ hn _ a0 _ _ _.
    by move: (nth_error_all hn a0); rw /on_def_type /lift_wfb_term.
  - (* CoFix *)
    move=> Γ' _ mfix n decl types _ _ hn _ a0 _ _ _.
    by move: (nth_error_all hn a0); rw /on_def_type /lift_wfb_term.
  - (* Prim *)
    move=> Γ' _ p prim_ty cdecl _ _ _ _ X0 _.
    destruct p as [[] pv]; depelim pv => //=; depelim X0.
    by simp prim_type; rw /= (TM _ _ _ hty).
  - (* Cumul *)
    by move=> Γ' _ t0 A B s _ _ _ hB _ _; exact: TM _ _ _ hB.
Qed.

End Types.

(** The extended judgment: what lets [RewConfluence.redx_confluent] apply to
    typed terms, their types and contexts ([wf_noevar_env] for the
    environment). *)
Lemma typing_x_noevar `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ t T :
  Σ ;;; Γ |-x t : T -> [/\ noevar_ctx Γ, noevar t & noevar T].
Proof. exact: typing_gen_noevar. Qed.

(** ** Transitivity through evar-free terms

    [RewMetaRed.ws_x_trans] with the premise on the environment
    discharged ([wf_noevar_env]), and its form through the type of a typed
    term ([typing_x_noevar]). *)

Lemma ws_x_trans_noevar `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u v :
  rew_env Σ -> noevar_ctx Γ -> noevar u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof. move=> HE; refine (@ws_x_trans _ _ HR Σ wfΣ Γ pb t u v HE (@wf_noevar_env _ Σ wfΣ)). Qed.

Lemma ws_x_trans_typed `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u v x :
  rew_env Σ -> Σ ;;; Γ |-x x : u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof. by move=> HE /typing_x_noevar [hΓ _ hu]; apply: ws_x_trans_noevar. Qed.

(** ** Inversions of the extended typing

    The lemmas [rmb_inversion_*] of RewMetaProved.v, as instances of
    RewTypingInv.v's [inversion_*_x]: these need the scoping of typed terms
    ([RewTypingClosed.typing_x_closed]), and two conversion facts proved
    elsewhere: [rmb_cumul_ws] (the extended cumulativity between
    well-scoped terms is a [ws_cumul_pb_x]; a section hypothesis, proved
    in RewMetaCumulWs.v, which uses this file) and the transitivity of
    [ws_cumul_pb_x] ([ws_x_trans_typed], through the type of a typed
    term).
    (The scoping lemmas themselves are [RewTypingInd.typing_x_wf_local]
    for [rmb_typing_wf_local] and [RewTypingClosed.typing_x_closed] for
    [rmb_typing_closed].) *)

Section Inversion.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).
Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).

(** [rmb_cumul_ws] between the type of a typed term and a typed type. *)
Lemma cumul_ws_typed (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u x s :
  rew_env Σ -> Σ ;;; Γ |-x x : t -> Σ ;;; Γ |-x u : tSort s ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u.
Proof.
  move=> HE hx hu.
  have [hΓ _ ht] := typing_x_closed Σ Γ x t HE hx.
  have [_ hu' _] := typing_x_closed Σ Γ u _ HE hu.
  have [nΓ _ nt] := typing_x_noevar Σ Γ x t hx.
  have [_ nu _] := typing_x_noevar Σ Γ u _ hu.
  exact: rmb_cumul_ws.
Qed.

(** [lem Σ HC HW HT], the hypotheses of RewTypingInv.v's section
    [InversionX] instantiated. *)
Local Ltac invx lem Σ wfΣ HE :=
  pose proof (lem _ _ Σ (fun Γ t T h => @typing_x_closed _ _ Σ wfΣ Γ t T HE h)
    (fun Γ pb t u x s => @cumul_ws_typed Σ wfΣ Γ pb t u x s HE)
    (fun Γ pb t u v x hx => @ws_x_trans_typed _ _ HR Σ wfΣ Γ pb t u v x HE hx)) as INV.

Lemma inversion_App_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u T :
  rew_env Σ -> Σ ;;; Γ |-x tApp t u : T ->
  ∑ na A B, [× Σ ;;; Γ |-x t : tProd na A B, Σ ;;; Γ |-x u : A &
    ws_cumul_pb_x Cumul Σ Γ (B {0 := u}) T].
Proof.
  move=> HE.
  have := (@inversion_App_x _ _ Σ (fun Γ t T h => @typing_x_closed _ _ Σ wfΣ Γ t T HE h)
    (fun Γ pb t u x s => @cumul_ws_typed Σ wfΣ Γ pb t u x s HE)
    (fun Γ pb t u v x hx => @ws_x_trans_typed _ _ HR Σ wfΣ Γ pb t u v x HE hx)).
  exact.
Qed.

Lemma inversion_Lambda_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A t T :
  rew_env Σ -> Σ ;;; Γ |-x tLambda na A t : T ->
  ∑ B, [× lift_typing typing_x Σ Γ (j_vass na A), Σ ;;; Γ ,, vass na A |-x t : B &
    ws_cumul_pb_x Cumul Σ Γ (tProd na A B) T].
Proof. by move=> HE; invx @inversion_Lambda_x Σ wfΣ HE; exact: INV. Qed.

Lemma inversion_Const_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ c u T :
  rew_env Σ -> Σ ;;; Γ |-x tConst c u : T ->
  ∑ decl, [× wf_local_x Σ Γ, declared_constant Σ c decl,
    consistent_instance_ext Σ decl.(cst_universes) u &
    ws_cumul_pb_x Cumul Σ Γ (subst_instance u (cst_type decl)) T].
Proof. by move=> HE; invx @inversion_Const_x Σ wfΣ HE; exact: INV. Qed.

Lemma inversion_Rel_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ n T :
  rew_env Σ -> Σ ;;; Γ |-x tRel n : T ->
  ∑ decl, [× wf_local_x Σ Γ, nth_error Γ n = Some decl &
    ws_cumul_pb_x Cumul Σ Γ (lift0 (S n) (decl_type decl)) T].
Proof.
  move=> HE h; invx @inversion_Rel_x Σ wfΣ HE; move: (INV _ _ _ h) => [decl [h1 [h2 h3]]].
  by exists decl.
Qed.

Lemma inversion_Sort_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ s T :
  rew_env Σ -> Σ ;;; Γ |-x tSort s : T ->
  [× wf_local_x Σ Γ, wf_sort Σ s & ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.super s)) T].
Proof. by move=> HE h; invx @inversion_Sort_x Σ wfΣ HE; move: (INV _ _ _ h) => [h1 [h2 h3]]. Qed.

Lemma inversion_Prod_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A B T :
  rew_env Σ -> Σ ;;; Γ |-x tProd na A B : T ->
  ∑ s1 s2, [× lift_typing typing_x Σ Γ (j_vass_s na A s1),
    Σ ;;; Γ ,, vass na A |-x B : tSort s2 &
    ws_cumul_pb_x Cumul Σ Γ (tSort (Sort.sort_of_product s1 s2)) T].
Proof.
  move=> HE h; invx @inversion_Prod_x Σ wfΣ HE; move: (INV _ _ _ _ _ h) => [s1 [s2 [h1 [h2 h3]]]].
  by exists s1, s2.
Qed.

Lemma inversion_Ind_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u T :
  rew_env Σ -> Σ ;;; Γ |-x tInd ind u : T ->
  ∑ mdecl idecl, [× wf_local_x Σ Γ, declared_inductive Σ ind mdecl idecl,
    consistent_instance_ext Σ (ind_universes mdecl) u &
    ws_cumul_pb_x Cumul Σ Γ (subst_instance u idecl.(ind_type)) T].
Proof.
  move=> HE h; invx @inversion_Ind_x Σ wfΣ HE; move: (INV _ _ _ _ h) => [m [i [h1 [h2 [h3 h4]]]]].
  by exists m, i.
Qed.

Lemma inversion_Construct_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind i u T :
  rew_env Σ -> Σ ;;; Γ |-x tConstruct ind i u : T ->
  ∑ mdecl idecl cdecl, [× wf_local_x Σ Γ,
    declared_constructor Σ.1 (ind, i) mdecl idecl cdecl,
    consistent_instance_ext Σ (ind_universes mdecl) u &
    ws_cumul_pb_x Cumul Σ Γ (type_of_constructor mdecl cdecl (ind, i) u) T].
Proof.
  move=> HE h; invx @inversion_Construct_x Σ wfΣ HE;
    move: (INV _ _ _ _ _ h) => [m [id [c [h1 [h2 [h3 h4]]]]]].
  by exists m, id, c.
Qed.

Lemma inversion_Case_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ ci p c brs T :
  rew_env Σ -> Σ ;;; Γ |-x tCase ci p c brs : T ->
  ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    case_inversion_data_x Σ Γ ci p c brs mdecl idecl indices ×
    ws_cumul_pb_x Cumul Σ Γ (mkApps ptm (indices ++ [c])) T.
Proof.
  move=> HE h; invx @inversion_Case_x Σ wfΣ HE;
    move: (INV _ _ _ _ _ _ h) => [m [id [isd [ind [d hc]]]]].
  exists m, id, isd, ind; split => //.
  destruct d; by econstructor; eassumption.
Qed.

Lemma inversion_Proj_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ p c T :
  rew_env Σ -> Σ ;;; Γ |-x tProj p c : T ->
  ∑ u mdecl idecl cdecl pdecl args,
    [× declared_projection Σ p mdecl idecl cdecl pdecl,
      Σ ;;; Γ |-x c : mkApps (tInd p.(proj_ind) u) args,
      #|args| = ind_npars mdecl &
      ws_cumul_pb_x Cumul Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) T].
Proof.
  move=> HE h; invx @inversion_Proj_x Σ wfΣ HE;
    move: (INV _ _ _ _ h) => [u [m [id [cd [pd [args [h1 [h2 [h3 h4]]]]]]]]].
  by exists u, m, id, cd, pd, args.
Qed.

Lemma inversion_Fix_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix n T :
  rew_env Σ -> Σ ;;; Γ |-x tFix mfix n : T ->
  ∑ decl, [× fix_guard Σ Γ mfix, nth_error mfix n = Some decl,
    All (on_def_type (lift_typing1 (typing_x Σ)) Γ) mfix,
    All (on_def_body (lift_typing1 (typing_x Σ)) (fix_context mfix) Γ) mfix,
    wf_fixpoint Σ mfix & ws_cumul_pb_x Cumul Σ Γ (dtype decl) T].
Proof.
  move=> HE h; invx @inversion_Fix_x Σ wfΣ HE;
    move: (INV _ _ _ _ h) => [d [h1 [h2 [h3 [h4 [h5 h6]]]]]].
  by exists d.
Qed.

Lemma inversion_CoFix_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix n T :
  rew_env Σ -> Σ ;;; Γ |-x tCoFix mfix n : T ->
  ∑ decl, [× cofix_guard Σ Γ mfix, nth_error mfix n = Some decl,
    All (on_def_type (lift_typing1 (typing_x Σ)) Γ) mfix,
    All (on_def_body (lift_typing1 (typing_x Σ)) (fix_context mfix) Γ) mfix,
    wf_cofixpoint Σ mfix & ws_cumul_pb_x Cumul Σ Γ (dtype decl) T].
Proof.
  move=> HE h; invx @inversion_CoFix_x Σ wfΣ HE;
    move: (INV _ _ _ _ h) => [d [h1 [h2 [h3 [h4 [h5 h6]]]]]].
  by exists d.
Qed.

Lemma inversion_Prim_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ p T :
  rew_env Σ -> Σ ;;; Γ |-x tPrim p : T ->
  ∑ prim_ty cdecl, [× wf_local_x Σ Γ,
    primitive_constant Σ (prim_val_tag p) = Some prim_ty,
    declared_constant Σ prim_ty cdecl,
    primitive_invariants (prim_val_tag p) cdecl,
    primitive_typing_hyps (typing_x Σ) Σ Γ p &
    ws_cumul_pb_x Cumul Σ Γ (prim_type p prim_ty) T].
Proof. by move=> HE h; invx @inversion_Prim_x Σ wfΣ HE; exact: (INV _ _ _ h). Qed.

End Inversion.
