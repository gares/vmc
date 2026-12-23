(** * Metatheory of PCUIC extended with rewrite rules (hypotheses)

    The facts about the extended typing ([RewTyping.typing_x]),
    reduction ([RewRules.redx]) and conversion that the development
    uses, stated generically in the rule set. Every fact of MetaRocq's
    metatheory that the development uses is proved for any rule set
    satisfying the conditions [RewRules.rew_rules_ok] (RewMetaProved.v
    gathers them, under the names [rmb_*] of the fields of a former
    hypothesis record), given the guard axioms; subject reduction
    ([rew_sr R], stated here) is proved in RewMetaSRAll.v, given also
    the type preservation of the rules. What is still assumed is stated
    here:
    - [rew_guard R]: MetaRocq's guard axioms restated for the extended
      system (not provable while the guard is abstract);
    - [eta_inv_x]: the inversions of conversion with eta, generalising
      [EtaInv.eta_inv] (assumed, as [eta_inv] is: they need Church–Rosser
      for beta-eta, see EtaInv.v).
    The development passes around the bundle [rew_meta R] of the rule
    conditions ([rm_ok], a theorem for the integer rules,
    [RewPrim.prim_rules_ok]) and the guard axioms ([rm_guard]).

    MetaRocq's metatheory is stated on its own closed [typing], [red1]
    and [cumulSpec0], not on a parameter (RewTyping.v); its results
    therefore cannot be instantiated for the extended system. Its proofs
    are either derived from MetaRocq's results (applied to MetaRocq's own
    relations) plus confluence ([RewConfluence.redx_confluent]) and the
    rule conditions, or replayed on the copied judgment, with one more
    case per lemma for [cumulx_rew]. Subject reduction is [rew_sr_goal]
    (proved in RewMetaSRAll.v): with the type preservation of each rule
    ([rew_rules_typed R]).

    ** Three former hypotheses were false as stated

    - Transitivity of [ws_cumul_pb_x] ([rmb_ws_trans]) fails with
      existential variables (confluence of [redx] only holds for terms
      without [tEvar]) and for rule sets that are not compatible with
      equality up to universes (RewMetaRed.v gives both
      counterexamples). The proved form ([RewMetaRed.ws_x_trans]) has
      the premises [noevar_ctx Γ] and [noevar u] on the middle term, and
      the condition [rr_eq_term] was added to [rew_rules_ok].
    - "A primitive type is not convertible to an inductive type"
      ([rmb_prim_type_ind]) with the premise "no rule step from
      [prim_type p cst]" fails for arrays: [prim_type] of an array is
      the symbol applied to the element type, and a rule may rewrite the
      symbol alone, or at some argument, into an inductive type
      (RewMetaInj.v). The proved form ([RewMetaInj.prim_type_ind_x])
      assumes that no rule rewrites the symbol, at any instance and
      arguments.
    - The passage from the declarative to the reduction-based extended
      conversion ([rmb_cumul_ws]) fails, for the same reason as
      transitivity: [?e[add 1 2] ≤x ?e[3]] ([cumulx_Evar] and
      [cumulx_rew]) between well-scoped terms, but they have no common
      reduct ([red1x] only reduces evar arguments by MetaRocq's [red1]).
      The proved form ([RewMetaCumulWs.rmb_cumul_ws_proof]) has [noevar]
      premises on the context and both sides, which typing provides
      ([RewMetaInv.cumul_ws_typed]); it also needs the condition
      [rr_erase] on the rules (rule steps commute with the erasure of
      existential variables, since the middle terms of [cumulx_Trans]
      may have some), without which it is false even between terms
      without [tEvar] (counterexample at [RewRules.rew_rules_erase]).

    ** The shortcut "MetaRocq up to rule steps" is not sound

    One could hope to characterise [A ≤x B] as "[A ⇝rules* A'],
    [B ⇝rules* B'] and [A' ≤s B']" (rule steps postponed or anticipated),
    and the extended typing as MetaRocq's typing up to rule steps in the
    types, so that inversions and injectivity would be MetaRocq's. Both
    orders of postponement fail, because each kind of step creates
    redexes of the other:
    - beta creates rule redexes: [(fun x => P (eqb x 1)) 1 ≤x P true]
      holds (beta, then the rule), but no rule step applies to
      [(fun x => P (eqb x 1)) 1], and it is not [≤s] [P true];
    - rules create MetaRocq redexes: [match eqb 1 1 with true => A |
      false => B end ≤x A] needs the rule, then iota; the results of
      rules are constructors (iota), literals inside arrays, or array
      elements (any redex).
    So rule steps and MetaRocq steps interleave without bound, and the
    extended conversion is "common [redx]-reducts up to [compare_term]"
    ([rmb_cumul_ws], [rmb_ws_red]), which needs confluence of [redx]
    itself. The sound reuse is: confluence of [redx] from MetaRocq's
    [red_confluence] by commutation (RewCommute.v, RewConfluence.v), and the inversions of
    reduction ([invert_redx_*]) from MetaRocq's [invert_red_*] plus
    [rr_head] (a rule step is never at a product, sort or inductive
    head). What is lost is everything proved by induction on a typing
    derivation (weakening, substitution, validity, subject reduction):
    a [typing_x] derivation is not a [typing] derivation, and those
    proofs are replayed.

    ** Dependency chain of subject reduction beyond confluence

    PCUICSR proves [subject_reduction] by induction on [typing] and on
    [red1], using: [typing_wf_local], closedness of typed terms,
    weakening, substitution ([substitution], [substitution_let]), universe
    instantiation ([typing_subst_instance]), validity, the inversions of
    typing ([PCUICInversion]), injectivity of products and of applied
    inductives and their discriminations ([PCUICConversion], from
    confluence), context conversion ([PCUICContextConversionTyp]: a
    reduction in a binder type, [red_decl]), the typing of case branches
    and constructor arguments ([PCUICInductiveInversion],
    [PCUICInductives], [PCUICSpine]), and the cofix/fix unfolding lemmas.
    For [typing_x] all of these but context conversion and the unfolding
    lemmas are proved (RewMetaProved.v); the rule case of [red1x] at the head is [rew_rules_typed], and a
    rule step under a context reduces to it by the inversions plus
    context conversion and substitution (as MetaRocq's congruence
    cases). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICRedTypeIrrelevance PCUICSigmaCalculus PCUICInstDef PCUICGuardCondition.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta EtaInv PrimRed RewRules RewTyping RewPrim.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The guard axioms on reduction and context cumulativity, restated *)

(** [PCUICGuardCondition.guard_context_cumulativity] with [cumulSpecx]
    for [cumulSpec0]. *)
Definition guard_context_cumulativity_x `{R : rew_rules} {cf : checker_flags} : Prop :=
  forall b (Σ : global_env_ext) Γ Γ' mfix,
    All2_fold (cumul_decls cumulSpecx Σ) Γ' Γ ->
    guard b Σ Γ mfix -> guard b Σ Γ' mfix.

(** [PCUICGuardCondition.guard_red1] with [red1x] for [red1]. *)
Definition guard_red1x `{R : rew_rules} : Prop :=
  forall b (Σ : global_env_ext) Γ mfix mfix' idx,
    Σ.1 ;;; Γ |- tFixCoFix b mfix idx ⇝x tFixCoFix b mfix' idx ->
    guard b Σ Γ mfix -> guard b Σ Γ mfix'.

Section Meta.
Context `{R : rew_rules} {cf : checker_flags}.

(** The data of [PCUICInversion.case_inversion_data], for [typing_x]. *)
Variant case_inversion_data_x (Σ : global_env_ext) Γ ci p c brs mdecl idecl indices : Type :=
| case_inv_x
    (ps : sort)
    (eq_npars : mdecl.(ind_npars) = ci.(ci_npar))
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (wf_pred : wf_predicate mdecl idecl p)
    (cons : consistent_instance_ext Σ (ind_universes mdecl) p.(puinst))
    (wf_pctx : wf_local_x Σ (Γ ,,, predctx))
    (conv_pctx : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl))
    (pret_ty : Σ ;;; Γ ,,, predctx |-x p.(preturn) : tSort ps)
    (allowed_elim : is_allowed_elimination Σ idecl.(ind_kelim) ps)
    (elim_relevance : isSortRel ps ci.(ci_relevance))
    (ind_inst : ctx_inst (typing_x Σ) Γ (p.(pparams) ++ indices)
                         (List.rev (subst_instance p.(puinst)
                                                   (ind_params mdecl ,,, ind_indices idecl : context))))
    (scrut_ty : Σ ;;; Γ |-x c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    (not_cofinite : isCoFinite mdecl.(ind_finite) = false)
    (ptm := it_mkLambda_or_LetIn predctx p.(preturn))
    (wf_brs : wf_branches idecl brs)
    (brs_ty :
       All2i (fun i cdecl br =>
                eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ×
                let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
                (wf_local_x Σ (Γ ,,, brctxty.1) ×
                ((Σ ;;; Γ ,,, brctxty.1 |-x br.(bbody) : brctxty.2) ×
                 (Σ ;;; Γ ,,, brctxty.1 |-x brctxty.2 : tSort ps))))
             0 idecl.(ind_ctors) brs).

(** A type with a well-formed sort. *)
Definition isType_wf_x (Σ : global_env_ext) Γ T : Type :=
  ∑ s, (Σ ;;; Γ |-x T : tSort s) × wf_sort Σ s.

(** The statements of validity at [tCase] and [tProj], proved
    separately (RewMetaValidityCase.v, RewMetaValidityProj.v) and used by
    the induction of RewMetaValidity.v.

    The [tCase] case: MetaRocq's argument (PCUICValidity, "Case predicate
    application") goes through the spines of the predicate context
    (PCUICSpine, PCUICInductives). *)
Definition validity_case_hyp : Type :=
  forall (Σ : global_env_ext) (wfΣ : wf Σ) Γ ci p c indices ps mdecl idecl,
  rew_env Σ ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |-x p.(preturn) : tSort ps ->
  Σ ;;; Γ |-x c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  isType_x Σ Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci p ps mdecl idecl indices
    predctx ->
  Σ ;;; Γ |-x mkApps ptm (indices ++ [c]) : tSort ps.

(** The [tProj] case (PCUICValidity, "Proj": the type of the projection
    in the declaration, instantiated by the universe instance, the
    parameters and the scrutinee); its sort is the instantiated sort of
    the declaration, well formed. *)
Definition validity_proj_hyp : Type :=
  forall (Σ : global_env_ext) (wfΣ : wf Σ) Γ p c u mdecl idecl cdecl pdecl args,
  rew_env Σ ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |-x c : mkApps (tInd p.(proj_ind) u) args ->
  isType_x Σ Γ (mkApps (tInd p.(proj_ind) u) args) ->
  #|args| = ind_npars mdecl ->
  isType_wf_x Σ Γ (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type))).

(** ** The guard condition

    MetaRocq's guard condition is abstract ([PCUICTyping.guard], an
    axiom), and so are its properties ([PCUICGuardCondition.GuardCheckerCorrect],
    an axiom of MetaRocq). Those that mention typing are stated for
    MetaRocq's own [typing]: [guard_inst] takes an instantiation well
    typed for [typing] ([PCUICInstDef.well_subst]). The substitution
    lemma of the extended typing (RewMetaSubstTyp.v) instantiates the
    fixpoints of a derivation by an instantiation well typed for
    [typing_x]: it needs the same axiom with [well_subst_x]. [rew_guard]
    restates MetaRocq's guard axioms for the extended system; they are
    not provable while the guard is abstract. *)

(** As [PCUICInstDef.well_subst], for [typing_x]. *)
Definition well_subst_x (Σ : global_env_ext) (Γ : context) σ (Δ : context) :=
  (forall x decl,
    nth_error Γ x = Some decl ->
    Σ ;;; Δ |-x σ x : inst σ (lift0 (S x) (decl_type decl))) ×
  usubst Γ σ Δ.

Record rew_guard : Prop := {
  (** [PCUICGuardCondition.guard_inst], for [well_subst_x] *)
  rg_guard_inst b (Σ : global_env_ext) Γ Δ mfix σ :
    well_subst_x Σ Δ σ Γ -> guard b Σ Δ mfix -> guard b Σ Γ (inst_mfix mfix σ);
  (** [PCUICGuardCondition.guard_context_cumulativity], for [cumulSpecx]
      (context conversion, RewMetaCtxConv.v) *)
  rg_guard_context_cumulativity : @guard_context_cumulativity_x R cf;
  (** [PCUICGuardCondition.guard_red1], for [red1x] (subject reduction in
      a fixpoint, RewMetaSRFix.v) *)
  rg_guard_red1x : @guard_red1x R }.

(** ** What the development passes around

    The rule conditions (proved for the integer rules:
    [RewPrim.prim_rules_ok]) and the guard axioms, together: the lemmas
    of RewMetaProved.v and their consumers take one [MB : rew_meta R]. *)
Record rew_meta : Type := {
  rm_ok : rew_rules_ok R;
  rm_guard : rew_guard }.

(** ** Subject reduction *)

(** The replay of PCUICSR, PCUICContextConversion(Typ) and the inductive
    lemmas of PCUICInductiveInversion / PCUICInductives / PCUICSpine it
    uses, on top of RewMetaProved.v (RewMetaSR*.v, RewMetaCtxConv.v); the
    rule case is [rew_rules_typed]. Proved: [RewMetaSRAll.rew_sr_proof]. *)
Record rew_sr : Type := {
  rsr_subject_reduction (Σ : global_env_ext) (wfΣ : wf Σ) Γ t u T :
    rew_env Σ -> Σ ;;; Γ |-x t : T -> Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ |-x u : T }.

(** Subject reduction from its premises ([RewMetaSRAll.rew_sr_goal_proof]). *)
Definition rew_sr_goal : Type :=
  rew_rules_ok R -> rew_rules_typed R -> rew_guard -> rew_sr.

(** Corollaries the development uses. *)
Lemma redx_welltyped_x {SR : rew_sr} (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u :
  rew_env Σ -> Σ ;;; Γ |- t ⇝x* u -> welltyped_x Σ Γ t -> welltyped_x Σ Γ u.
Proof. by move=> HE h [A hA]; exists A; exact: rsr_subject_reduction SR Σ wfΣ _ _ _ _ HE hA h. Qed.

(** Typed MetaRocq terms are kept typed (extended) by extended reduction:
    the repair of [PrimRed.red1p_typing]. *)
Lemma redx_typing_of_typing {SR : rew_sr} (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u T :
  rew_env Σ -> Σ ;;; Γ |- t : T -> Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ |-x u : T.
Proof. by move=> HE ht h; apply: (rsr_subject_reduction SR Σ wfΣ Γ t u T HE _ h); exact: typing_typing_x. Qed.

(** ** Helpers on [ws_cumul_pb_x] *)

(** Scoping. *)
Lemma ws_x_open {Σ : global_env_ext} pb Γ t u : ws_cumul_pb_x pb Σ Γ t u ->
  [/\ is_closed_context Γ, is_open_term Γ t & is_open_term Γ u].
Proof. by case=> [? ? HΓ Ht Hu _|? ? ? HΓ Ht Hu _ _ _|? ? ? HΓ Ht Hu _ _ _]; split. Qed.

(** Symmetry of conversion. *)
Lemma ws_x_sym {Σ : global_env_ext} Γ t u : ws_cumul_pb_x Conv Σ Γ t u -> ws_cumul_pb_x Conv Σ Γ u t.
Proof.
elim=> {t u} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ IH|t u v hΓ ht hu hv _ IH r].
- by apply: wsx_compare => //; symmetry.
- exact: wsx_red_r IH r.
- exact: wsx_red_l r IH.
Qed.

Lemma All2_fold_pres_refl Γ : All2_fold (fun _ _ => pres_let_bodies) Γ Γ.
Proof. by elim: Γ => [|[na [b|] ty] Γ IH]; constructor. Qed.

(** As [EnvironmentTyping.isTypeRel_isType]. *)
Lemma isTypeRel_x_isType_x (Σ : global_env_ext) Γ T r : isTypeRel_x Σ Γ T r -> isType_x Σ Γ T.
Proof. exact: lift_sorting_forget_rel. Qed.

(** ** Conversion with eta (generalising EtaInv.v) *)

Definition ctx_eta_x_decl (Σ : global_env_ext) (Δ Δ' : context) (d d' : context_decl) : Type :=
  (decl_body d = decl_body d') × (Σ ;;; Δ |- decl_type d =ηx decl_type d').

Definition ctx_eta_x (Σ : global_env_ext) (Γ Γ' : context) : Prop :=
  ∥ All2_fold (ctx_eta_x_decl Σ) Γ Γ' ∥.

Inductive eta_heads_x (Σ : global_env_ext) (Γ : context) : term -> term -> Prop :=
| ehx_prod na1 A1 B1 na2 A2 B2 :
    ∥ Σ ;;; Γ |- A1 =ηx A2 ∥ -> ∥ Σ ;;; Γ ,, vass na1 A1 |- B1 =ηx B2 ∥ ->
    eta_heads_x Σ Γ (tProd na1 A1 B1) (tProd na2 A2 B2)
| ehx_ind i u1 u2 args1 args2 :
    Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηx a2 ∥) args1 args2 ->
    eta_heads_x Σ Γ (mkApps (tInd i u1) args1) (mkApps (tInd i u2) args2)
(** applied primitive types ([EtaInv.prim_type_const]), as applied
    inductive types: no rule rewrites a primitive type constant (the
    left-hand sides of the rules are headed by the operations, [rr_head]),
    and it has no body, so it is as rigid as an inductive type *)
| ehx_prim k u1 u2 args1 args2 :
    prim_type_const Σ k ->
    Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηx a2 ∥) args1 args2 ->
    eta_heads_x Σ Γ (mkApps (tConst k u1) args1) (mkApps (tConst k u2) args2).

(** Assumed: as [EtaInv.eta_inv], for [typing_x], [=ηx] and [redx]: the same
    argument (Church–Rosser for beta-eta on domain-erased terms, eta
    postponement), with the rules added to beta; assumed. *)
Record eta_inv_x (Σ : global_env_ext) : Prop := {
  eix_prod Γ Γ2 T1 T2 s1 s2 :
    ctx_eta_x Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηx T2 ->
    (exists na1 A1 B1, ∥ Σ ;;; Γ |- T1 ⇝x* tProd na1 A1 B1 ∥) <->
    (exists na2 A2 B2, ∥ Σ ;;; Γ2 |- T2 ⇝x* tProd na2 A2 B2 ∥);
  eix_heads Γ Γ2 T1 T2 s1 s2 h1 h2 :
    ctx_eta_x Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηx T2 -> Σ ;;; Γ |- T1 ⇝x* h1 -> Σ ;;; Γ2 |- T2 ⇝x* h2 ->
    type_head Σ h1 -> type_head Σ h2 -> eta_heads_x Σ Γ h1 h2 }.

End Meta.

Arguments rew_guard R {cf}.
Arguments rew_meta R {cf}.
Arguments rew_sr R {cf}.

(** They are classes, so that a section or a lemma assuming them
    ([Context {MB : rew_meta R} {SR : rew_sr R}]) passes them on
    implicitly. *)
Existing Class rew_guard.
Existing Class rew_meta.
Existing Class rew_sr.

(** As MetaRocq's [iswelltyped]: the type is implicit. *)
#[global] Arguments iswelltyped_x {R cf Σ Γ t A} _.

(** ** The integers *)

Section Prim.
Context `{PT : prim_table} {cf : checker_flags}.

(** [prim_table_wf] is the environment condition of [prim_rules]; this
    cast lets the generic lemmas (stated for any rule set) infer it. *)
Definition prim_env {Σ : global_env} (H : prim_table_wf Σ) : @rew_env prim_rules Σ := H.

(** Subject reduction for [⇝p*] (the repair of the false
    [PrimRed.redp_typing]). *)
Lemma redp_typing_x {SR : rew_sr prim_rules} (Σ : global_env_ext) {wfΣ : wf Σ}
    (HT : prim_table_wf Σ) Γ t u A :
  Σ ;;; Γ |- t ⇝p* u -> Σ ;;; Γ |-x t : A -> Σ ;;; Γ |-x u : A.
Proof. by move=> h ht; apply: (rsr_subject_reduction SR Σ wfΣ Γ t u A HT ht); exact: redp_redx. Qed.

Lemma redp_welltyped_x {SR : rew_sr prim_rules} (Σ : global_env_ext) {wfΣ : wf Σ}
    (HT : prim_table_wf Σ) Γ t u :
  Σ ;;; Γ |- t ⇝p* u -> welltyped_x Σ Γ t -> welltyped_x Σ Γ u.
Proof. by move=> h [A hA]; exists A; exact: redp_typing_x h hA. Qed.

Lemma welltyped_x_redp {SR : rew_sr prim_rules} (Σ : global_env_ext) {wfΣ : wf Σ}
    (HT : prim_table_wf Σ) Γ t u :
  welltyped_x Σ Γ t -> ∥ Σ ;;; Γ |- t ⇝p* u ∥ -> welltyped_x Σ Γ u.
Proof. by move=> h [r]; exact: redp_welltyped_x r h. Qed.

End Prim.
