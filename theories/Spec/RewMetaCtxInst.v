(** * Context instances, substitutions and arity spines of the extended typing

    The parts of MetaRocq's PCUICSpine.v and PCUICArities.v that the
    validity of [tCase] and [tProj] needs (RewMetaValidityCase.v), for
    [RewTyping.typing_x], without validity: they are proved before it.

    - Context instances ([PCUICTyping.ctx_inst P], MetaRocq's [ctx_inst]):
      MetaRocq states its lemmas for [ctx_inst (typing Σ)] only; the
      syntactic ones are replayed here for any judgment [P]
      ([ctx_inst_sub_g], [ctx_inst_app_g], [ctx_inst_app_inv_g],
      [ctx_inst_smash_g]: an instance of a context is an instance of
      the context with its let-ins expanded). On a context without
      let-ins the substitution of an instance is the reversed list of
      the arguments ([ctx_inst_sub_g_assumptions]), so an instance of
      [typing_x] gives a well-typed substitution ([ctx_inst_subslet_x]).
      MetaRocq goes through [spine_subst] (an instance with the
      well-formedness of the context, whose smashing needs
      [wf_local_smash_context]); the instances of a smashed context are
      enough here.
    - Well-typed substitutions [RewMetaSubstTyp.subslet_x]:
      [subslet_x_app_inv] (MetaRocq's [subslet_app_inv]).
    - Arity spines ([arity_spine_x], MetaRocq's [arity_spine] with
      [ws_cumul_pb_x]), their typing spines ([wf_arity_spine_typing_spine_x])
      and the spine of [it_mkProd_or_LetIn Δ T] for a substitution of the
      smashed [Δ] ([arity_spine_it_mkProd_or_LetIn_smash_x]).
    - Typing of [mkApps] along a spine ([type_mkApps_x]), of
      [it_mkLambda_or_LetIn] ([type_it_mkLambda_or_LetIn_x]) and of
      [it_mkProd_or_LetIn Δ (tSort s)] ([isType_it_mkProd_or_LetIn_sort_x]).

    ** What is used

    The rule conditions [HR] and the guard axioms [RG] (substitution,
    RewMetaSubstTyp.v), [rmb_cumul_ws] (a section hypothesis, with its
    statement in RewMetaProved.v; for the inversion of a product,
    [RewMetaSpine.isType_apply_x]) and [wf_sort_typed]: the sort of a typed
    type is well formed (MetaRocq's [PCUICWfUniverses.typing_wf_sort],
    replayed in RewMetaWfUniv.v), to type the sort into which a let-in
    type is converted. Validity is not used: these lemmas are the
    material of its [tCase] and [tProj] cases. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICInduction
     PCUICOnFreeVars PCUICReduction PCUICClosed PCUICClosedTyp PCUICContextSubst
     PCUICContexts PCUICSpine PCUICSigmaCalculus PCUICSubstitution PCUICGlobalEnv
     PCUICValidity.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewTypingInv
     RewMeta RewMetaRed RewMetaInj RewMetaSubst RewMetaSubstTyp RewMetaInv RewMetaWeak
     RewMetaRenameTyp RewMetaSpine RewMetaCumul.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Context instances, for any judgment (PCUICSpine.v) *)

Section Generic.
Context (P : context -> term -> term -> Type).
Local Abbreviation ctx_inst := (PCUICTyping.ctx_inst P).

(** As [PCUICSpine.ctx_inst_sub]: the substitution of an instance, let
    bodies included. *)
Fixpoint ctx_inst_sub_g {Γ args Δ} (c : ctx_inst Γ args Δ) {struct c} : list term :=
  match c with
  | PCUICTyping.ctx_inst_nil => []
  | PCUICTyping.ctx_inst_ass na t i inst Δ _ c => ctx_inst_sub_g c ++ [i]
  | PCUICTyping.ctx_inst_def na b t inst Δ c => ctx_inst_sub_g c ++ [b]
  end.

Lemma ctx_inst_sub_spec_g {Γ Δ args} (c : ctx_inst Γ args Δ) :
  make_context_subst Δ args [] = Some (ctx_inst_sub_g c).
Proof.
  induction c; simpl; auto.
  - by apply (make_context_subst_tele [] [i]) in IHc.
  - apply (make_context_subst_tele [] [b]) in IHc.
    by rw subst_empty.
Qed.

Lemma ctx_inst_subst_length_g {Γ Δ args} (c : ctx_inst Γ args Δ) :
  #|ctx_inst_sub_g c| = #|Δ|.
Proof.
  induction c; simpl; auto; rw length_app IHc subst_telescope_length /=; lia.
Qed.

Lemma ctx_inst_app_g {Γ} {Δ : context} {Δ' args args'} (dom : ctx_inst Γ args Δ) :
  ctx_inst Γ args' (subst_telescope (ctx_inst_sub_g dom) 0 Δ') ->
  ctx_inst Γ (args ++ args') (Δ ++ Δ').
Proof.
  induction dom in args', Δ' |- *; simpl.
  - by rw subst_telescope_empty.
  - rw subst_app_telescope /= ctx_inst_subst_length_g /= subst_telescope_length Nat.add_0_r /=.
    move/IHdom => IH.
    constructor => //.
    by rw subst_telescope_app Nat.add_0_r.
  - rw subst_app_telescope /= ctx_inst_subst_length_g /= subst_telescope_length Nat.add_0_r /=.
    move/IHdom => IH.
    constructor => //.
    by rw subst_telescope_app Nat.add_0_r.
Qed.

Lemma ctx_inst_app_inv_g {Γ} {Δ : context} {Δ' args} (c : ctx_inst Γ args (Δ ++ Δ')) :
  ∑ (dom : ctx_inst Γ (firstn (context_assumptions Δ) args) Δ),
    ctx_inst Γ (skipn (context_assumptions Δ) args) (subst_telescope (ctx_inst_sub_g dom) 0 Δ').
Proof.
  revert args Δ' c.
  induction Δ using ctx_length_ind; intros.
  { simpl. unshelve eexists; first by constructor.
    simpl. rw skipn_0. by rw subst_telescope_empty. }
  depelim c; simpl.
  - specialize (X (subst_telescope [i] 0 Γ0) ltac:(by rw /subst_telescope mapi_length)).
    rw subst_telescope_app in c.
    specialize (X _ _ c).
    rw context_assumptions_subst_telescope in X.
    destruct X as [dom codom].
    unshelve eexists; first by constructor.
    simpl.
    pose proof (ctx_inst_sub_spec_g dom) as Hsub.
    simpl in *. rw Nat.add_0_r in codom. rw skipn_S.
    rw subst_app_telescope.
    apply make_context_subst_length in Hsub.
    rw subst_telescope_length Nat.add_0_r in Hsub.
    by rw Hsub Nat.add_0_r.
  - specialize (X (subst_telescope [b] 0 Γ0) ltac:(by rw /subst_telescope mapi_length)).
    rw subst_telescope_app in c.
    specialize (X _ _ c).
    rw context_assumptions_subst_telescope in X.
    destruct X as [dom codom].
    unshelve eexists; first by constructor.
    simpl.
    pose proof (ctx_inst_sub_spec_g dom) as Hsub.
    simpl in *. rw Nat.add_0_r in codom.
    rw subst_app_telescope.
    apply make_context_subst_length in Hsub.
    rw subst_telescope_length Nat.add_0_r in Hsub.
    by rw Hsub Nat.add_0_r.
Qed.

(** As [PCUICSpine.ctx_inst_smash_acc] and [ctx_inst_smash]: the let-ins
    of the context can be expanded. *)
Lemma ctx_inst_smash_acc_g {Γ i Δ} :
  ctx_inst Γ i Δ <~> ctx_inst Γ i (List.rev (smash_context [] (List.rev Δ))).
Proof.
  split.
  - induction 1.
    + constructor.
    + simpl.
      rw smash_context_app_ass. len.
      rw List.rev_app_distr /=.
      constructor; first by [].
      rw subst_telescope_subst_context.
      rw -smash_context_subst /=; len.
      by rw subst_context_rev_subst_telescope.
    + simpl. rw smash_context_app_def.
      by rw subst_context_rev_subst_telescope.
  - induction Δ using ctx_length_ind in i |- *; simpl; auto.
    destruct d as [na [b|] ty] => /=.
    + rw smash_context_app_def /=.
      rw subst_context_rev_subst_telescope.
      intros ctxi. constructor.
      apply X => //. by rw subst_telescope_length //.
    + rw smash_context_app_ass List.rev_app_distr /=.
      intros ctxi; depelim ctxi.
      constructor => //.
      apply X; first by rw subst_telescope_length //.
      rw subst_telescope_subst_context in ctxi.
      rw -(smash_context_subst []) in ctxi.
      by rw subst_context_rev_subst_telescope in ctxi.
Qed.

Lemma ctx_inst_smash_g {Γ i Δ} :
  ctx_inst Γ i (List.rev Δ) <~> ctx_inst Γ i (List.rev (smash_context [] Δ)).
Proof.
  split; intros X.
  - apply (fst ctx_inst_smash_acc_g) in X. by rw List.rev_involutive in X.
  - apply (snd ctx_inst_smash_acc_g). by rw List.rev_involutive.
Qed.

(** A telescope without let-ins. *)
Definition tele_assumptions (Δ : context) : bool := forallb (fun d => ~~ isSome (decl_body d)) Δ.

Lemma tele_assumptions_subst s k Δ :
  tele_assumptions Δ -> tele_assumptions (subst_telescope s k Δ).
Proof.
  rw /subst_telescope /mapi; move: 0.
  elim: Δ => [|[na [b|] ty] Δ IH] n //=; exact: IH.
Qed.

Lemma tele_assumptions_rev Δ : assumption_context Δ -> tele_assumptions (List.rev Δ).
Proof.
  elim=> [|na t Γ _ IH] //=.
  by move: IH; rw /tele_assumptions forallb_app /= => ->.
Qed.

(** On a context without let-ins, the substitution of an instance is the
    reversed list of the arguments. *)
Lemma ctx_inst_sub_g_assumptions {Γ args Δ} (c : ctx_inst Γ args Δ) :
  tele_assumptions Δ -> ctx_inst_sub_g c = List.rev args.
Proof.
  elim: c => [|na t i inst Δ' _ c IH|na b t inst Δ' c IH] //=.
  move/(tele_assumptions_subst [i] 0)/IH => ->; by [].
Qed.

(** As [PCUICSpine.ctx_inst_length]. *)
Lemma ctx_inst_length_g {Γ args Δ} : ctx_inst Γ args Δ -> #|args| = context_assumptions Δ.
Proof. exact: ctx_inst_length. Qed.

(** The instance of a context without let-ins in front of a context:
    the rest is instantiated by the reversed arguments. *)
Lemma ctx_inst_app_inv_assumptions {Γ} {Δ : context} {Δ' args args'} :
  assumption_context Δ -> #|args| = #|Δ| ->
  ctx_inst Γ (args ++ args') (List.rev Δ ++ Δ') ->
  ctx_inst Γ args (List.rev Δ) × ctx_inst Γ args' (subst_telescope (List.rev args) 0 Δ').
Proof.
  move=> ass len c.
  have [dom codom] := ctx_inst_app_inv_g c.
  have hca : context_assumptions (List.rev Δ) = #|args|.
  { rw context_assumptions_rev len; exact: assumption_context_length ass. }
  move: dom codom; rw hca firstn_app_left // skipn_all_app_eq // => dom codom.
  split => //.
  by move: codom; rw (ctx_inst_sub_g_assumptions dom (tele_assumptions_rev _ ass)).
Qed.

(** Contexts equal up to the names of their binders. *)
Definition decl_eq_names (d d' : context_decl) : Type :=
  (decl_body d = decl_body d') × (decl_type d = decl_type d').

Lemma subst_telescope_eq_names s k Δ Δ' :
  All2 decl_eq_names Δ Δ' -> All2 decl_eq_names (subst_telescope s k Δ) (subst_telescope s k Δ').
Proof.
  rw /subst_telescope /mapi; move: 0 => n h.
  elim: h n => [|d d' Δ0 Δ0' [eb et] _ IH] n /=; first by constructor.
  constructor; last exact: IH.
  by split; rw /= ?eb ?et.
Qed.

(** An instance does not depend on the names of the binders. *)
Lemma ctx_inst_eq_names {Γ a Δ Δ'} :
  ctx_inst Γ a Δ -> All2 decl_eq_names Δ Δ' -> ctx_inst Γ a Δ'.
Proof.
  move=> c; elim: c Δ' => [|na t i inst Δ0 hi c IH|na b t inst Δ0 c IH] Δ' h.
  - by depelim h; constructor.
  - depelim h; case: y d h => [na' [b'|] t'] [/= eb et] h //; subst t'.
    constructor => //; apply: IH; exact: subst_telescope_eq_names.
  - depelim h; case: y d h => [na' [b'|] t'] [/= eb et] h //; case: eb => <-; subst t'.
    constructor; apply: IH; exact: subst_telescope_eq_names.
Qed.

Lemma eq_names_rev_map2 (nas : list aname) Δ :
  #|nas| = #|Δ| -> All2 decl_eq_names (List.rev Δ) (List.rev (map2 set_binder_name nas Δ)).
Proof.
  move=> hl; apply: All2_rev.
  elim: Δ nas hl => [|d Δ IH] [|na nas] //= [hl]; try by constructor.
  constructor; last exact: IH.
  by case: d.
Qed.

End Generic.

Arguments ctx_inst_sub_g {P Γ args Δ}.

(** ** For the extended typing *)

Derive Signature for subslet_x.

Section Typed.
Context `{R : rew_rules} {cf : checker_flags}.

(** [rmb_cumul_ws] (its statement in RewMetaProved.v). *)
Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
(** The rule conditions and the guard axioms. *)
Context (HR : rew_rules_ok R) (RG : rew_guard R).
(** The sort of a typed type is well formed ([PCUICWfUniverses.typing_wf_sort]). *)
Context (wf_sort_typed : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ t s,
  Σ ;;; Γ |-x t : tSort s -> wf_sort Σ s).

Section Fixed.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Local Abbreviation HC := (fun Γ t T h => @typing_x_closed _ _ Σ wfΣ Γ t T HE h).
Local Abbreviation HW := (fun Γ pb t u x s =>
  @cumul_ws_typed _ _ rmb_cumul_ws Σ wfΣ Γ pb t u x s HE).
Local Abbreviation HT := (fun Γ pb t u v x hx => @ws_x_trans_typed _ _ HR Σ wfΣ Γ pb t u v x HE hx).

(** *** Well-typed substitutions *)

(** As [PCUICArities.subslet_app_inv]. *)
Lemma subslet_x_app_inv {Γ Δ Δ' s} :
  subslet_x Σ Γ s (Δ ,,, Δ') ->
  subslet_x Σ Γ (skipn #|Δ'| s) Δ *
  subslet_x Σ Γ (firstn #|Δ'| s) (subst_context (skipn #|Δ'| s) 0 Δ').
Proof.
  intros sub. split.
  - induction Δ' in Δ, s, sub |- *; simpl; first by rw skipn_0.
    depelim sub; rw skipn_S; auto.
  - induction Δ' in Δ, s, sub |- *; simpl; first by constructor.
    destruct s; depelim sub; cbn.
    + rw subst_context_snoc. constructor; eauto.
      rw skipn_S Nat.add_0_r /=.
      assert (#|Δ'| = #|firstn #|Δ'| s|).
      { pose proof (subslet_x_length sub).
        rw app_context_length in H.
        rw firstn_length_le; lia. }
      rw {3}H.
      rw -subst_app_simpl.
      by rw firstn_skipn.
    + rw subst_context_snoc.
      rw skipn_S Nat.add_0_r /=.
      rw /subst_decl /map_decl /=.
      specialize (IHΔ' _ _ sub).
      epose proof (cons_let_def_x _ _ _ _ na (subst (skipn #|Δ'| s0) #|Δ'| t0)
        (subst (skipn #|Δ'| s0) #|Δ'| T) IHΔ').
      assert (#|Δ'| = #|firstn #|Δ'| s0|).
      { pose proof (subslet_x_length sub).
        rw app_context_length in H.
        rw firstn_length_le; lia. }
      have e : forall x, subst0 (firstn #|Δ'| s0) (subst (skipn #|Δ'| s0) #|Δ'| x) = subst0 s0 x.
      { move=> x; transitivity (subst0 (firstn #|Δ'| s0 ++ skipn #|Δ'| s0) x);
          last by rw firstn_skipn.
        by rw subst_app_simpl /= -H. }
      rw !e in X; exact: X t1.
Qed.

(** An instance of a context without let-ins is a well-typed
    substitution by the reversed arguments (as [PCUICSpine.ctx_inst_spine_subst]
    after [spine_subst_smash]). *)
Lemma ctx_inst_subslet_x {Γ args Δ} :
  assumption_context Δ ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ args (List.rev Δ) ->
  subslet_x Σ Γ (List.rev args) Δ.
Proof.
  elim: Δ args => [|d Δ' IH] args ass /= c.
  - have := ctx_inst_length_g _ c; case: args c => //= c _; constructor.
  - case: d ass c => [na [b|] t] ass c; first by exfalso; inversion ass.
    have {}ass : assumption_context Δ' by inversion ass.
    have {}IH := IH _ ass.
    have len := ctx_inst_length_g _ c.
    rw context_assumptions_app /= context_assumptions_rev
      (assumption_context_length _ ass) in len.
    have hl : #|firstn #|Δ'| args| = #|Δ'| by rw firstn_length_le //; lia.
    rw -(firstn_skipn #|Δ'| args) in c *.
    have [c1 c2] := ctx_inst_app_inv_assumptions _ ass hl c.
    move: c2; rw /subst_telescope /= => c2.
    depelim c2. depelim c2.
    rw rev_app_distr H /=.
    apply: cons_let_ass_x; first exact: IH.
    by move: t1; rw Nat.add_0_r.
Qed.

(** *** Arity spines (as [PCUICSpine.arity_spine]) *)

Inductive arity_spine_x (Γ : context) : term -> list term -> term -> Type :=
| arity_spine_x_nil ty : arity_spine_x Γ ty [] ty
| arity_spine_x_conv ty ty' : isType_x Σ Γ ty' ->
    ws_cumul_pb_x Cumul Σ Γ ty ty' -> arity_spine_x Γ ty [] ty'
| arity_spine_x_def tl na A a B B' :
    arity_spine_x Γ (B {0 := a}) tl B' ->
    arity_spine_x Γ (tLetIn na a A B) tl B'
| arity_spine_x_ass hd tl na A B B' :
    Σ ;;; Γ |-x hd : A ->
    arity_spine_x Γ (B {0 := hd}) tl B' ->
    arity_spine_x Γ (tProd na A B) (hd :: tl) B'.

(** As [PCUICArities.isType_tLetIn_red], without validity: the sort is
    well formed by [wf_sort_typed]. *)
Lemma isType_tLetIn_red_x' Γ na b B T :
  isType_x Σ Γ (tLetIn na b B T) -> isType_x Σ Γ (T {0 := b}).
Proof.
  move=> /(isType_x_typing Σ) [s h].
  have := inversion_LetIn_x Σ HC HW HT h => [[A' [_ [hT c]]]].
  have hTb := substitution_let_x HR RG Σ (wfΣ := wfΣ) HE hT.
  have [hΓ _ hA'] := HC _ _ _ hTb.
  have [hΓe /= /andP [/andP [hbe hBe] _] _] := typing_x_noevar Σ (wfΣ := wfΣ) _ _ _ h.
  have [_ _ hA'e] := typing_x_noevar Σ (wfΣ := wfΣ) _ _ _ hT.
  have c' : ws_cumul_pb_x Cumul Σ Γ (A' {0 := b}) (tSort s).
  { apply: (ws_x_red1_l HR Σ (wfΣ := wfΣ) HE _ _ _ _ _ _ hA' hΓe _ c);
      first by apply: red1x_red1; exact: red_zeta.
    by rw /= hbe hBe hA'e. }
  apply: (has_sort_isType_x Σ _ _ s).
  exact: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ hTb
    (@typeg_Sort _ cumulx Σ Γ s (typing_gen_wf_local _ h) (@wf_sort_typed Σ wfΣ _ _ _ h))
    (ws_x_cumulSpecx _ _ _ _ _ c')).
Qed.

(** A zeta step, as a cumulativity. *)
Lemma ws_x_zeta Γ na b B T :
  isType_x Σ Γ (tLetIn na b B T) ->
  ws_cumul_pb_x Cumul Σ Γ (tLetIn na b B T) (T {0 := b}).
Proof.
  move=> hty; have [hΓ ho] := isType_x_open Σ (wfΣ := wfΣ) HE _ _ hty.
  have ho' := zeta_open Σ (wfΣ := wfΣ) _ _ _ _ _ hΓ ho.
  have r : Σ ;;; Γ |- tLetIn na b B T ⇝x T {0 := b}.
  { apply: red1x_red1; exact: red_zeta. }
  exact: (@wsx_red_l _ _ Cumul Σ Γ _ _ _ hΓ ho ho' ho' r (ws_x_refl Σ _ _ hΓ ho')).
Qed.

(** As [PCUICSpine.wf_arity_spine_typing_spine]. *)
Lemma wf_arity_spine_typing_spine_x Γ T args T' :
  isType_x Σ Γ T -> arity_spine_x Γ T args T' -> typing_spine_x Σ Γ T args T'.
Proof.
  move=> isty sp; elim: sp isty => {T args T'}
    [ty|ty ty' i w|tl na A a B B' _ IH|hd tl na A B B' hhd _ IH] isty.
  - have [hΓ ho] := isType_x_open Σ (wfΣ := wfΣ) HE _ _ isty.
    by apply: typex_spine_nil => //; exact: ws_x_refl.
  - by apply: typex_spine_nil.
  - have isty' := isType_tLetIn_red_x' _ _ _ _ _ isty.
    apply: (typing_spine_strengthen_x HR Σ (wfΣ := wfΣ) HE _ _ _ _ _ (IH isty') isty).
    exact: ws_x_zeta.
  - have [hΓ ho] := isType_x_open Σ (wfΣ := wfΣ) HE _ _ isty.
    apply: (typex_spine_cons _ _ _ _ _ _ _ _ _ isty isty (ws_x_refl Σ _ _ hΓ ho) hhd).
    apply: IH; exact: (isType_apply_x rmb_cumul_ws HR RG Σ (wfΣ := wfΣ) HE _ _ _ _ _ isty hhd).
Qed.

(** *** Typing of applications, abstractions and products *)

(** As [PCUICSpine.type_mkApps]. *)
Lemma type_mkApps_x Γ t T args U :
  Σ ;;; Γ |-x t : T -> typing_spine_x Σ Γ T args U -> Σ ;;; Γ |-x mkApps t args : U.
Proof.
  move=> ht sp; elim: sp t ht => {T args U}
    [ty ty' _ hty' w|ty hd tl na A B B' _ hP w hhd _ IH] t ht /=.
  - have [s hs] := isType_x_typing Σ _ _ hty'.
    exact: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ ht hs (ws_x_cumulSpecx _ _ _ _ _ w)).
  - apply: IH.
    have [s hs] := isType_x_typing Σ _ _ hP.
    apply: (@typeg_App _ cumulx Σ Γ _ na A B s hd hs _ hhd).
    exact: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ ht hs (ws_x_cumulSpecx _ _ _ _ _ w)).
Qed.

(** As [PCUICGeneration.type_it_mkLambda_or_LetIn]. *)
Lemma type_it_mkLambda_or_LetIn_x Γ Δ t T :
  Σ ;;; Γ ,,, Δ |-x t : T ->
  Σ ;;; Γ |-x it_mkLambda_or_LetIn Δ t : it_mkProd_or_LetIn Δ T.
Proof.
  elim: Δ t T => [|[na [b|] B] Δ IH] t T //= h; apply: IH.
  - have hw := typing_gen_wf_local _ h; depelim hw.
    exact: (@typeg_LetIn _ cumulx Σ _ na b B t T l h).
  - have hw := typing_gen_wf_local _ h; depelim hw.
    exact: (@typeg_Lambda _ cumulx Σ _ na B t T l h).
Qed.

(** As [PCUICGeneration.type_it_mkProd_or_LetIn]: the product of a typed
    type over a well-formed context is typed. *)
Lemma type_it_mkProd_or_LetIn_x Γ Δ T s :
  Σ ;;; Γ ,,, Δ |-x T : tSort s ->
  ∑ s', Σ ;;; Γ |-x it_mkProd_or_LetIn Δ T : tSort s'.
Proof.
  elim: Δ T s => [|[na [b|] B] Δ IH] T s //= h; first by exists s.
  - have hw := typing_gen_wf_local _ h; depelim hw.
    apply: (IH _ s).
    have hS := @typeg_Sort _ cumulx Σ _ s hw (@wf_sort_typed Σ wfΣ _ _ _ h).
    apply: (@typeg_Cumul _ cumulx Σ _ _ _ _ _ (@typeg_LetIn _ cumulx Σ _ na b B T _ l h) hS).
    rw /cumulx; exact: cumulx_zeta.
  - have hw := typing_gen_wf_local _ h; depelim hw.
    have [_ [sA [hA hr]]] := l.
    apply: (IH _ (Sort.sort_of_product sA s)).
    apply: (@typeg_Prod _ cumulx Σ _ na B T sA s _ h).
    split; first exact tt.
    exists sA; split; first exact hA.
    split; [reflexivity | exact hr.2].
Qed.

Lemma isType_it_mkProd_or_LetIn_sort_x Γ Δ s :
  wf_local_x Σ (Γ ,,, Δ) -> wf_sort Σ s ->
  isType_x Σ Γ (it_mkProd_or_LetIn Δ (tSort s)).
Proof.
  move=> hw ws.
  have [s' h] := type_it_mkProd_or_LetIn_x Γ Δ _ _ (@typeg_Sort _ cumulx Σ _ s hw ws).
  exact: has_sort_isType_x h.
Qed.

(** As [PCUICSpine.arity_spine_it_mkProd_or_LetIn_smash] (same proof). *)
Set Default Goal Selector "1".
Lemma arity_spine_it_mkProd_or_LetIn_smash_x {Γ Δ T args args' T'} :
  subslet_x Σ Γ (List.rev args) (smash_context [] Δ) ->
  arity_spine_x Γ (subst_let_expand (List.rev args) Δ T) args' T' ->
  arity_spine_x Γ (it_mkProd_or_LetIn Δ T) (args ++ args') T'.
Proof.
  intros subsl asp.
  rw /subst_let_expand /expand_lets /expand_lets_k in asp.
  move: Δ T args subsl asp.
  induction Δ using ctx_length_rev_ind => T args subsl asp.
  - simpl in subsl. simpl in asp. rw subst_empty lift0_id in asp. depelim subsl.
    rw /= H !subst_empty in asp. destruct args => //.
    simpl in H. apply (f_equal (@List.length _)) in H. simpl in H.
    rw length_app /= in H. lia.
  - rw it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /=.
    destruct d as [na [b|] ty]; simpl in *.
    * constructor. rw /subst1 subst_it_mkProd_or_LetIn.
      rw Nat.add_0_r.
      rw smash_context_app smash_context_acc /= in subsl.
      rw  lift0_id /= subst_context_nil app_nil_r
        lift0_context in subsl.
      rw -(smash_context_subst []) /= subst_context_nil in subsl.
      rw subst_empty in subsl.
      apply (X (subst_context [b] 0 Γ0) ltac:(now autorewrite with len)
        (subst [b] #|Γ0| T) _ subsl).
      rw extended_subst_app /= in asp.
      rw !subst_empty lift0_id lift0_context in asp.
      erewrite subst_app_simpl' in asp.
      2:now autorewrite with len.
      simpl in asp. autorewrite with len in asp.
      simpl in asp.
      autorewrite with len.
      now rw -{1}(Nat.add_0_r #|Γ0|) distr_lift_subst_rec /= Nat.add_0_r.
    * simpl in *. len in asp.
      simpl in asp.
      assert (len:=subslet_x_length subsl).
      len in len. simpl in len.
      rw Nat.add_1_r in len.
      rw smash_context_app smash_context_acc /= in subsl.
      rw subst_context_lift_id // in subsl.
      have [subsl' subsr] := subslet_x_app_inv subsl; clear subsl; rename subsl' into subsl.
      destruct args; simpl in * => //.
      noconf len.
      len in subsl; len in subsr. simpl in *.
      rw -H in subsl subsr. rw skipn_all_app_eq ?List.length_rev in subsl subsr => //.
      rw (firstn_app_left) ?firstn_0 ?app_nil_r ?List.length_rev in subsr => //.
      depelim subsl.
      constructor. now rw subst_empty in t1.
      rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r.
      rw lift0_context -(smash_context_subst []) /= in subsr.
      apply (X (subst_context [t] 0 Γ0) ltac:(now autorewrite with len)
        (subst [t] #|Γ0| T) _ subsr).
      rw extended_subst_app /= in asp.
      rw subst_context_lift_id // lift0_context in asp.
      erewrite subst_app_simpl' in asp.
      2:now autorewrite with len.
      simpl in asp.
      autorewrite with len.
      rw -{1}(Nat.add_0_r #|Γ0|) distr_lift_subst_rec /= Nat.add_0_r.
      move: asp. rw subst_app_simpl /=; autorewrite with len.
      rw distr_subst. autorewrite with len.
      rw (distr_subst_rec _ _ [t]).
      cbn [map]. rw -H. erewrite (subst_rel_eq _ _ 0) =>//.
      simpl; autorewrite with len.
      rw (Nat.add_1_r #|args|).
      erewrite <-(simpl_lift T #|args| _ 1 (#|Γ0| + 1 + #|args|)).
      all:try lia.
      rw (simpl_subst_k) //.
      now rw subst_extended_subst H.
Qed.
Set Default Goal Selector "!".

(** The arity spine of [it_mkProd_or_LetIn Δ T] along an instance of [Δ]
    (as [PCUICSpine.arity_spine_it_mkProd_or_LetIn], with an instance
    instead of a [spine_subst]). *)
Lemma arity_spine_ctx_inst_x {Γ args Δt} (ci : PCUICTyping.ctx_inst (typing_x Σ) Γ args Δt)
    T args' U :
  arity_spine_x Γ (subst0 (ctx_inst_sub_g ci) T) args' U ->
  arity_spine_x Γ (it_mkProd_or_LetIn (List.rev Δt) T) (args ++ args') U.
Proof.
  elim: ci T => [|na t i inst Δ0 hi ci IH|na b t inst Δ0 ci IH] T /=.
  - by rw subst_empty.
  - move=> h; rw it_mkProd_or_LetIn_app /=.
    apply: arity_spine_x_ass hi _.
    rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r subst_context_rev_subst_telescope.
    apply: IH.
    move: h; rw subst_app_simpl /= (ctx_inst_subst_length_g _ ci) subst_telescope_length.
    by rw List.length_rev.
  - move=> h; rw it_mkProd_or_LetIn_app /=.
    apply: arity_spine_x_def.
    rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r subst_context_rev_subst_telescope.
    apply: IH.
    move: h; rw subst_app_simpl /= (ctx_inst_subst_length_g _ ci) subst_telescope_length.
    by rw List.length_rev.
Qed.

(** *** Typing spines, without validity *)

(** As [PCUICArities.typing_spine_letin_inv] ([RewMetaSpine.typing_spine_letin_inv_x]
    uses validity). *)
Lemma typing_spine_letin_inv_x' Γ na b B T args U :
  typing_spine_x Σ Γ (tLetIn na b B T) args U -> typing_spine_x Σ Γ (T {0 := b}) args U.
Proof.
  have red : Σ ;;; Γ |- tLetIn na b B T ⇝x T {0 := b} by apply: red1x_red1; exact: red_zeta.
  move eqty: (tLetIn na b B T) => ty0 sp.
  case: sp eqty => [ty ty' hty hty' c|ty hd tl na' A B' B'' hty hP c hhd sp] E; subst ty.
  - have hT := isType_tLetIn_red_x' _ _ _ _ _ hty.
    have ho := (isType_x_open Σ (wfΣ := wfΣ) HE _ _ hT).2.
    have [hΓe hte] := isType_x_noevar Σ (wfΣ := wfΣ) _ _ hty.
    apply: typex_spine_nil => //.
    exact: (ws_x_red1_l HR Σ (wfΣ := wfΣ) HE _ _ _ _ _ red ho hΓe hte c).
  - have hT := isType_tLetIn_red_x' _ _ _ _ _ hty.
    have ho := (isType_x_open Σ (wfΣ := wfΣ) HE _ _ hT).2.
    have [hΓe hte] := isType_x_noevar Σ (wfΣ := wfΣ) _ _ hty.
    apply: (typex_spine_cons _ _ _ _ _ _ _ _ _ hT hP _ hhd sp).
    exact: (ws_x_red1_l HR Σ (wfΣ := wfΣ) HE _ _ _ _ _ red ho hΓe hte c).
Qed.

(** The arguments of a spine over [it_mkProd_or_LetIn Δ T] form an
    instance of [Δ] (as [PCUICSpine.typing_spine_ctx_inst]). *)
Lemma typing_spine_ctx_inst_x Γ Δ T args args' U :
  #|args| = context_assumptions Δ ->
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) (args ++ args') U ->
  PCUICTyping.ctx_inst (typing_x Σ) Γ args (List.rev Δ).
Proof.
  elim/ctx_length_rev_ind: Δ T args => [|d Δ IH] T args.
  - by case: args => //= _ _; constructor.
  - rw context_assumptions_app it_mkProd_or_LetIn_app List.rev_app_distr /=.
    case: d => [na [b|] B] /=.
    + rw Nat.add_0_r => len /typing_spine_letin_inv_x'.
      rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      constructor; rw subst_telescope_subst_context.
      apply: (IH (subst_context [b] 0 Δ) ltac:(rw subst_context_length; lia)
        (subst [b] #|Δ| T) args ltac:(rw context_assumptions_subst; lia) sp).
    + rw Nat.add_1_r; case: args => [|a args] //= [len].
      move/(typing_spine_prod_inv_x rmb_cumul_ws (fun Σ _ Γ pb t u _ h => ws_x_cumulSpecx Σ Γ pb t u h)
        HR RG Σ (wfΣ := wfΣ) HE) => -[ha sp].
      move: sp; rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      constructor => //; rw subst_telescope_subst_context.
      apply: (IH (subst_context [a] 0 Δ) ltac:(rw subst_context_length; lia)
        (subst [a] #|Δ| T) args ltac:(rw context_assumptions_subst; lia) sp).
Qed.

(** As [PCUICArities.typing_spine_app]. *)
Lemma typing_spine_app_x Γ ty args na A B arg :
  typing_spine_x Σ Γ ty args (tProd na A B) -> Σ ;;; Γ |-x arg : A ->
  typing_spine_x Σ Γ ty (args ++ [arg]) (B {0 := arg}).
Proof.
  move=> sp harg; move eqP: (tProd na A B) sp => P sp.
  elim: sp eqP => {ty args P} [ty ty' hty hty' w|ty hd tl na' A' B' B'' hty hP w hhd _ IH] E /=.
  - subst ty'.
    have isB := isType_apply_x rmb_cumul_ws HR RG Σ (wfΣ := wfΣ) HE _ _ _ _ _ hty' harg.
    have [hΓ ho] := isType_x_open Σ (wfΣ := wfΣ) HE _ _ isB.
    apply: (typex_spine_cons _ _ _ _ _ _ _ _ _ hty hty' w harg).
    exact: (typex_spine_nil _ _ _ _ isB isB (ws_x_refl Σ _ _ hΓ ho)).
  - exact: (typex_spine_cons _ _ _ _ _ _ _ _ _ hty hP w hhd (IH E)).
Qed.

(** As [PCUICArities.typing_spine_weaken_concl]. *)
Lemma typing_spine_weaken_concl_x Γ T args U U' :
  typing_spine_x Σ Γ T args U -> ws_cumul_pb_x Cumul Σ Γ U U' -> isType_x Σ Γ U' ->
  typing_spine_x Σ Γ T args U'.
Proof.
  move=> sp; elim: sp U' => {T args U} [ty ty' hty hty' w|ty hd tl na A B B' hty hP w hhd _ IH] U' w' hU'.
  - exact: (typex_spine_nil _ _ _ _ hty hU' (HTty HR Σ (wfΣ := wfΣ) HE _ _ _ _ _ hty' w w')).
  - exact: (typex_spine_cons _ _ _ _ _ _ _ _ _ hty hP w hhd (IH _ w' hU')).
Qed.

(** A closed term typed by MetaRocq, in a well-formed context (as
    [RewMetaValidity.closed_typing_x], from the rule conditions alone). *)
Lemma closed_typing_x' Γ t T : wf_local_x Σ Γ -> Σ ;;; [] |- t : T -> Σ ;;; Γ |-x t : T.
Proof.
  move=> wfΓ h.
  have ct := subject_closed (wfΣ := wfΣ) h; have cT := type_closed (wfΣ := wfΣ) h.
  have wfΓ' : wf_local_x Σ ([] ,,, Γ) by rw app_context_nil_l.
  have := weakening_x HR Σ (wfΣ := wfΣ) [] Γ t T HE wfΓ' (typing_typing_x Σ (wfΣ := wfΣ) _ _ _ h).
  by rw app_context_nil_l (lift_closed _ _ _ ct) (lift_closed _ _ _ cT).
Qed.

(** As [PCUICInductives.invert_type_mkApps_ind]: the spine of an applied
    inductive type, from its declared type. *)
Lemma invert_type_mkApps_ind_x Γ ind u args T mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |-x mkApps (tInd ind u) args : T ->
  typing_spine_x Σ Γ (subst_instance u (ind_type idecl)) args T *
  consistent_instance_ext Σ (ind_universes mdecl) u.
Proof.
  move=> decli h.
  remember (mkApps (tInd ind u) args) as t eqn:Et.
  induction h in args, Et |- *.
  all: try (destruct args using rev_case; [|rw mkApps_app in Et]; discriminate Et).
  - destruct args using rev_case; first by discriminate Et.
    rw mkApps_app /= in Et; case: Et => Et1 Et2; subst.
    have [IH cu] := IHh2 _ erefl; split => //.
    exact: typing_spine_app_x IH h3.
  - destruct args using rev_case; last by rw mkApps_app in Et; discriminate Et.
    case: Et => ?? ; subst.
    have [e1 e2] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) d)
      (declared_inductive_to_gen (wfΣ := wfΣ) decli); subst mdecl0 idecl0.
    split => //.
    have hT : Σ ;;; [] |- tInd ind u : (ind_type idecl)@[u].
    { by econstructor; [constructor|exact decli|]. }
    have [_ [s [hs _]]] := @PCUICValidity.validity _ Σ wfΣ _ _ _ hT.
    have hs' := closed_typing_x' _ _ _ a hs.
    have isT : isType_x Σ Γ (ind_type idecl)@[u] := has_sort_isType_x Σ _ _ _ hs'.
    have [hΓ ho] := isType_x_open Σ (wfΣ := wfΣ) HE _ _ isT.
    exact: (typex_spine_nil _ _ _ _ isT isT (ws_x_refl Σ _ _ hΓ ho)).
  - have [IH cu] := IHh1 _ Et; split => //.
    apply: typing_spine_weaken_concl_x IH _ (has_sort_isType_x Σ _ _ _ h2).
    exact: (cumul_ws_typed rmb_cumul_ws Σ (wfΣ := wfΣ) _ _ _ _ _ _ HE h1 h2 c).
Qed.

End Fixed.
End Typed.
