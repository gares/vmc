(** * Typing spines of the extended typing

    The lemmas of RewMetaProved.v about [typing_spine_x], as
    MetaRocq's PCUICSpine.v, PCUICValidity.v ([inversion_mkApps]),
    PCUICClassification.v ([wf_fixpoint_spine]) and
    PCUICInductiveInversion.v ([wf_cofixpoint_typing_spine]):
    - [typing_spine_strengthen_xm] ([rmb_typing_spine_strengthen]);
    - [inversion_mkApps_xm] ([rmb_inversion_mkApps]);
    - [typing_spine_inv_xm] ([rmb_typing_spine_inv]);
    - [wf_cofixpoint_spine_xm] ([rmb_wf_cofixpoint_spine]);
    - [wf_fixpoint_spine_xm] ([rmb_wf_fixpoint_spine]).

    The facts proved later or elsewhere ([rmb_cumul_ws], [rmb_ws_cumul],
    [rmb_validity]) are section hypotheses, with their statements in
    RewMetaProved.v, which instantiates them; the others (substitution,
    inversions of typing and reduction, injectivity of type heads) are
    section [Let]s under the former field names, from the rule conditions
    [HR] and the guard axioms [RG]. Transitivity of [ws_cumul_pb_x] needs
    a middle term without existential variables
    ([RewMetaInv.ws_x_trans_typed]): it is the type of a typed term, or a
    term known to be a type ([HTty]); hence the [isType_x] premises of
    [ws_x_zeta_it], [ws_it_ind_ind] and [ws_it_prod]. One is not a field:
    [substitution_let_x], the substitution of a let-bound variable by its
    body in a typing ([PCUICSubstitution.substitution_let]); it is needed
    for the let-ins of [rmb_typing_spine_inv]'s context (a spine over
    [tLetIn na b B T] is a spine over [T {0 := b}], whose being a type
    needs it), and is an instance of the general substitution lemma for
    [typing_x]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCases PCUICInduction
     PCUICOnFreeVars PCUICReduction PCUICClosed PCUICClosedTyp PCUICInductiveInversion
     PCUICClassification PCUICSubstitution.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingClosed RewTypingInv
     RewMeta RewMetaRed RewMetaInj RewMetaSubst RewMetaSubstTyp RewMetaInv.
Import ListNotations.

Set Default Goal Selector "!".

Derive Signature for typing_spine_x.

Section Spine.
Context `{R : rew_rules} {cf : checker_flags}.

(** Facts proved elsewhere (RewMetaProved.v), with
    their statements. *)
Context (rmb_cumul_ws : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u).
Context (rmb_ws_cumul : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u,
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ t u -> Σ ;;; Γ ⊢ t ≤x[pb] u).
Context (rmb_validity : forall (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T,
  rew_env Σ -> Σ ;;; Γ |-x t : T -> isType_x Σ Γ T).
(** The rule conditions and the guard axioms, for the proved facts. *)
Context (HR : rew_rules_ok R) (RG : rew_guard R).

(** The proved facts used, under the names of the former fields. *)
Let rmb_substitution1 (Σ : global_env_ext) (wfΣ : wf Σ) Γ na A u t T :
  rew_env Σ -> Σ ;;; Γ |-x u : A -> Σ ;;; Γ ,, vass na A |-x t : T ->
  Σ ;;; Γ |-x t {0 := u} : T {0 := u} :=
  @rmb_substitution1_x _ _ HR RG Σ wfΣ Γ na A u t T.
Let rmb_substitution_ws_cumul_vass (Σ : global_env_ext) (wfΣ : wf Σ) pb Γ na A B B' a :
  rew_env Σ -> Σ ;;; Γ |-x a : A -> ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B' ->
  ws_cumul_pb_x pb Σ Γ (B {0 := a}) (B' {0 := a}) :=
  @rmb_substitution_ws_cumul_vass_proof _ _ HR Σ wfΣ pb Γ na A B B' a.
Let rmb_Prod_Prod_inv (Σ : global_env_ext) (wfΣ : wf Σ) Γ pb na na' A A' B B' :
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (tProd na' A' B') ->
  [× eq_binder_annot na na', ws_cumul_pb_x Conv Σ Γ A A' &
    ws_cumul_pb_x pb Σ (Γ ,, vass na' A') B B'] :=
  @Prod_Prod_inv_x _ _ HR Σ wfΣ Γ pb na na' A A' B B'.
(** [PCUICSubstitution.substitution_let] for [typing_x]. *)
Let substitution_let_x (Σ : global_env_ext) (wfΣ : wf Σ) Γ na b B t T (HE : rew_env Σ) :
  Σ ;;; Γ ,, vdef na b B |-x t : T ->
  Σ ;;; Γ |-x t {0 := b} : T {0 := b} :=
  @RewMetaSubstTyp.substitution_let_x _ _ HR RG Σ wfΣ HE Γ na b B t T.
Let rmb_invert_redx_mkApps_tInd (Σ : global_env_ext) (wfΣ : wf Σ) Γ ind u args T :
  rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x* T ->
  ∑ args', (T = mkApps (tInd ind u) args') × All2 (redx Σ Γ) args args' :=
  @invert_redx_mkApps_tInd _ _ HR Σ wfΣ Γ ind u args T.
Let rmb_Ind_l_inv (Σ : global_env_ext) (wfΣ : wf Σ) Γ pb ind u args T :
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) T ->
  ∑ u' args', [× Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') args',
    cumul_Ind_univ Σ pb ind #|args| u u' &
    All2 (ws_cumul_pb_x Conv Σ Γ) args args'] :=
  @Ind_l_inv_x _ _ HR Σ wfΣ Γ pb ind u args T.
Let rmb_prod_ind (Σ : global_env_ext) (wfΣ : wf Σ) Γ pb na A B ind u args :
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (mkApps (tInd ind u) args) -> False :=
  @prod_ind_x _ _ HR Σ wfΣ Γ pb na A B ind u args.
Let rmb_ind_prod (Σ : global_env_ext) (wfΣ : wf Σ) Γ pb na A B ind u args :
  rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) (tProd na A B) -> False :=
  @ind_prod_x _ _ HR Σ wfΣ Γ pb na A B ind u args.

Section Fixed.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Local Abbreviation HC := (fun Γ t T h => @typing_x_closed _ _ Σ wfΣ Γ t T HE h).
Local Abbreviation HW := (fun Γ pb t u x s =>
  @cumul_ws_typed _ _ rmb_cumul_ws Σ wfΣ Γ pb t u x s HE).
Local Abbreviation HT := (fun Γ pb t u v x hx => @ws_x_trans_typed _ _ HR Σ wfΣ Γ pb t u v x HE hx).

(** ** Basic facts *)

Lemma has_sort_isType_x Γ T s : Σ ;;; Γ |-x T : tSort s -> isType_x Σ Γ T.
Proof. by move=> h; split => //; exists s; split. Qed.

Lemma isType_x_typing Γ T : isType_x Σ Γ T -> ∑ s, Σ ;;; Γ |-x T : tSort s.
Proof. by move=> [_ [s [h _]]]; exists s. Qed.

Lemma isType_x_open Γ T : isType_x Σ Γ T -> is_closed_context Γ × is_open_term Γ T.
Proof. by move/isType_x_typing => [s /HC [? ? _]]. Qed.

Lemma isType_x_noevar Γ T : isType_x Σ Γ T -> noevar_ctx Γ /\ noevar T.
Proof. by move/isType_x_typing => [s hs]; have [? ? _] := typing_x_noevar Σ _ _ _ hs. Qed.

(** Transitivity through a type ([RewMetaInv.ws_x_trans_noevar]). *)
Lemma HTty Γ pb t u v : isType_x Σ Γ u ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof. by move/isType_x_noevar => [hΓe hue]; exact: (ws_x_trans_noevar HR Σ (wfΣ := wfΣ) _ _ _ _ _ HE hΓe hue). Qed.

Lemma ws_x_refl Γ T : is_closed_context Γ -> is_open_term Γ T -> ws_cumul_pb_x Cumul Σ Γ T T.
Proof. by move=> hΓ hT; apply: wsx_compare => //; reflexivity. Qed.

Lemma ws_x_conv_cumul Γ t u : ws_cumul_pb_x Conv Σ Γ t u -> ws_cumul_pb_x Cumul Σ Γ t u.
Proof.
  elim=> {t u} [t u hΓ ht hu hc|t u v hΓ ht hu hv r _ IH|t u v hΓ ht hu hv _ IH r].
  - apply: wsx_compare => //; move: hc.
    by apply: eq_term_upto_univ_impl; auto; typeclasses eauto.
  - exact: wsx_red_l r IH.
  - exact: wsx_red_r IH r.
Qed.

(** A one-step reduct on the left. *)
Lemma ws_x_red1_l pb Γ t v u : Σ ;;; Γ |- t ⇝x v -> is_open_term Γ v ->
  noevar_ctx Γ -> noevar t ->
  ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ v u.
Proof.
  move=> r hv hΓe hte h; have [hΓ ht hu] := ws_x_open _ _ _ _ h.
  apply: (ws_x_trans_noevar HR Σ (wfΣ := wfΣ) _ _ _ _ _ HE hΓe hte) h; apply: wsx_red_r r => //.
  by apply: wsx_compare => //; reflexivity.
Qed.

(** A term of type [A'] has the type [A] when [A' ≤ A] and [A] is a type. *)
Lemma type_ws_x Γ t A A' : Σ ;;; Γ |-x t : A' -> isType_x Σ Γ A ->
  ws_cumul_pb_x Cumul Σ Γ A' A -> Σ ;;; Γ |-x t : A.
Proof.
  move=> ht /isType_x_typing [s hs] c.
  exact: (@typeg_Cumul _ cumulx Σ Γ t A' A s ht hs (@rmb_ws_cumul Σ wfΣ _ _ _ _ HE c)).
Qed.

(** As [PCUICArities.isType_apply]. *)
Lemma isType_apply_x Γ na A B t :
  isType_x Σ Γ (tProd na A B) -> Σ ;;; Γ |-x t : A -> isType_x Σ Γ (B {0 := t}).
Proof.
  move=> /isType_x_typing [s hP] ht.
  have [s1 [s2 [_ hB _]]] := @inversion_Prod_xm _ _ HR rmb_cumul_ws Σ wfΣ Γ na A B _ HE hP.
  apply: (has_sort_isType_x _ _ s2).
  exact: (@rmb_substitution1 Σ wfΣ _ _ _ _ _ _ HE ht hB).
Qed.

(** ** [rmb_typing_spine_strengthen] *)

Lemma typing_spine_strengthen_x Γ T args U T' :
  typing_spine_x Σ Γ T args U -> isType_x Σ Γ T' ->
  ws_cumul_pb_x Cumul Σ Γ T' T -> typing_spine_x Σ Γ T' args U.
Proof.
  case=> [ty ty' hty0 hty' c|ty hd tl na A B B' hty0 hP c hhd sp] hT' c'.
  - by apply: typex_spine_nil => //; exact: (HTty _ _ _ _ _ hty0 c' c).
  - by apply: typex_spine_cons hP (HTty _ _ _ _ _ hty0 c' c) hhd sp.
Qed.

(** ** [rmb_inversion_mkApps] *)

Lemma inversion_mkApps_x Γ f args T :
  Σ ;;; Γ |-x mkApps f args : T ->
  ∑ A, (Σ ;;; Γ |-x f : A) × typing_spine_x Σ Γ A args T.
Proof.
  elim: args f T => [|a args IH] f T /= h.
  - exists T; split => //.
    have hT := @rmb_validity Σ wfΣ _ _ _ HE h; have [hΓ hT'] := isType_x_open _ _ hT.
    by apply: typex_spine_nil => //; exact: ws_x_refl.
  - have [T' [hfa sp]] := IH _ _ h.
    have [na [A [B [hf ha c]]]] := @inversion_App_xm _ _ HR rmb_cumul_ws Σ wfΣ Γ f a T' HE hfa.
    exists (tProd na A B); split => //.
    have hP := @rmb_validity Σ wfΣ _ _ _ HE hf; have [hΓ hP'] := isType_x_open _ _ hP.
    have hTB := isType_apply_x _ _ _ _ _ hP ha.
    have hP0 := hP.
    apply: typex_spine_cons hP hP0 (ws_x_refl _ _ hΓ hP') ha _.
    exact: typing_spine_strengthen_x sp hTB c.
Qed.

(** ** [rmb_typing_spine_inv] *)

(** As [PCUICArities.isType_tLetIn_red]. *)
Lemma isType_tLetIn_red_x Γ na b B T :
  isType_x Σ Γ (tLetIn na b B T) -> isType_x Σ Γ (T {0 := b}).
Proof.
  move=> /isType_x_typing [s h].
  have := inversion_LetIn_x Σ HC HW HT h => [[A' [_ [hT c]]]].
  have hTb := @substitution_let_x Σ wfΣ _ _ _ _ _ _ HE hT.
  have [hΓ _ hA'] := HC _ _ _ hTb.
  have [hΓe /= /andP [/andP [hbe hBe] _] _] := typing_x_noevar Σ _ _ _ h.
  have [_ _ hA'e] := typing_x_noevar Σ _ _ _ hT.
  have c' : ws_cumul_pb_x Cumul Σ Γ (A' {0 := b}) (tSort s).
  { apply: (ws_x_red1_l _ _ _ _ _ _ hA' hΓe _ c); first by apply: red1x_red1; exact: red_zeta.
    by rw /= hbe hBe hA'e. }
  have [_ [s' [hs' _]]] := @rmb_validity Σ wfΣ _ _ _ HE h.
  have [hwfΓ hwf _] := @inversion_Sort_xm _ _ HR rmb_cumul_ws Σ wfΣ Γ s _ HE hs'.
  apply: (has_sort_isType_x _ _ s).
  exact: (@typeg_Cumul _ cumulx Σ Γ _ _ _ _ hTb (@typeg_Sort _ cumulx Σ Γ s hwfΓ hwf)
    (@rmb_ws_cumul Σ wfΣ _ _ _ _ HE c')).
Qed.

(** As [PCUICArities.typing_spine_letin_inv]. *)
Lemma typing_spine_letin_inv_x Γ na b B T args U :
  typing_spine_x Σ Γ (tLetIn na b B T) args U -> typing_spine_x Σ Γ (T {0 := b}) args U.
Proof.
  have red : Σ ;;; Γ |- tLetIn na b B T ⇝x T {0 := b} by apply: red1x_red1; exact: red_zeta.
  move eqty: (tLetIn na b B T) => ty0 sp.
  case: sp eqty => [ty ty' hty hty' c|ty hd tl na' A B' B'' hty hP c hhd sp] E; subst ty.
  - have hT := isType_tLetIn_red_x _ _ _ _ _ hty.
    have ho := (isType_x_open _ _ hT).2.
    have [hΓe hte] := isType_x_noevar _ _ hty.
    by apply: typex_spine_nil => //; apply: ws_x_red1_l red ho hΓe hte c.
  - have hT := isType_tLetIn_red_x _ _ _ _ _ hty.
    have ho := (isType_x_open _ _ hT).2.
    have [hΓe hte] := isType_x_noevar _ _ hty.
    by apply: typex_spine_cons hT hP _ hhd sp; apply: ws_x_red1_l red ho hΓe hte c.
Qed.

(** The first argument of a spine over a product. *)
Lemma typing_spine_prod_inv_x Γ na A T a args U :
  typing_spine_x Σ Γ (tProd na A T) (a :: args) U ->
  (Σ ;;; Γ |-x a : A) × typing_spine_x Σ Γ (T {0 := a}) args U.
Proof.
  move=> sp; depelim sp.
  have [_ hAA' hTB] := @rmb_Prod_Prod_inv Σ wfΣ _ _ _ _ _ _ _ _ HE w.
  have hA : isType_x Σ Γ A.
  { have [s hP] := isType_x_typing _ _ i.
    have [s1 [s2 [hA _ _]]] := @inversion_Prod_xm _ _ HR rmb_cumul_ws Σ wfΣ Γ na A T _ HE hP.
    by apply: lift_sorting_forget_rel; move: hA; apply: lift_sorting_forget_univ. }
  have ha : Σ ;;; Γ |-x a : A.
  { by apply: type_ws_x t hA _; apply: ws_x_conv_cumul; exact: ws_x_sym. }
  split => //.
  apply: typing_spine_strengthen_x sp (isType_apply_x _ _ _ _ _ i ha) _.
  exact: (@rmb_substitution_ws_cumul_vass Σ wfΣ _ _ _ _ _ _ _ HE t hTB).
Qed.

Lemma typing_spine_inv_len Γ Δ T args args' T' :
  #|args| = context_assumptions Δ ->
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) (args ++ args') T' ->
  ∑ args_sub, (#|args_sub| = #|Δ|) × typing_spine_x Σ Γ (subst0 args_sub T) args' T'.
Proof.
  elim/ctx_length_rev_ind: Δ T args => [|d Δ IH] T args.
  - case: args => //= _ sp; exists []; split => //; by rw subst_empty.
  - rw context_assumptions_app it_mkProd_or_LetIn_app length_app /=.
    case: d => [na [b|] B] /=.
    + rw Nat.add_0_r => len sp.
      move/typing_spine_letin_inv_x: sp; rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      have [args_sub [ln sp']] := IH (subst_context [b] 0 Δ)
        ltac:(rw subst_context_length; lia) (subst [b] #|Δ| T) args
        ltac:(rw context_assumptions_subst; lia) sp.
      exists (args_sub ++ [b]); split; first by rw length_app ln subst_context_length.
      by rw subst_app_simpl /= ln subst_context_length.
    + rw Nat.add_1_r; case: args => [|a args] //= [len] /typing_spine_prod_inv_x [_].
      rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r => sp.
      have [args_sub [ln sp']] := IH (subst_context [a] 0 Δ)
        ltac:(rw subst_context_length; lia) (subst [a] #|Δ| T) args
        ltac:(rw context_assumptions_subst; lia) sp.
      exists (args_sub ++ [a]); split; first by rw length_app ln subst_context_length.
      by rw subst_app_simpl /= ln subst_context_length.
Qed.

Lemma typing_spine_inv_x Γ Δ T args args' T' :
  #|args| = context_assumptions Δ ->
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) (args ++ args') T' ->
  ∑ args_sub, typing_spine_x Σ Γ (subst0 args_sub T) args' T'.
Proof. by move=> len /(typing_spine_inv_len _ _ _ _ _ _ len) [s [_ sp]]; exists s. Qed.


(** ** Spines over a product of an inductive type ([rmb_wf_fixpoint_spine],
    [rmb_wf_cofixpoint_spine])

    MetaRocq goes through [typing_spine_smash] and [spine_subst]; here the
    spine is followed directly: the type of the spine stays above
    ([ws_cumul_pb_x Cumul]) an instance [it_mkProd_or_LetIn ctx
    (mkApps (tInd ind u) l)] of the declared type, whose let-ins are
    reduced and whose products are instantiated by the arguments. *)


Lemma zeta_open Γ na b B t :
  is_closed_context Γ -> is_open_term Γ (tLetIn na b B t) -> is_open_term Γ (t {0 := b}).
Proof.
  move=> hΓ h; apply: (red1_on_free_vars (red_zeta Σ Γ na b B t) h).
  by rw on_free_vars_ctx_on_ctx_free_vars.
Qed.

(** One let-in reduced at the head of [it_mkProd_or_LetIn]. *)
Lemma ws_x_zeta_it Γ ctx na b B M T :
  isType_x Σ Γ (it_mkProd_or_LetIn (ctx ++ [vdef na b B]) M) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn (ctx ++ [vdef na b B]) M) T ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn (subst_context [b] 0 ctx) (subst [b] #|ctx| M)) T.
Proof.
  move/isType_x_noevar => [hΓe]; rw it_mkProd_or_LetIn_app /= => hte h.
  have [hΓ ho _] := ws_x_open _ _ _ _ h.
  have := ws_x_red1_l _ _ _ _ _ (red1x_red1 _ _ _ _ (red_zeta Σ Γ na b B _)) (zeta_open _ _ _ _ _ hΓ ho)
    hΓe hte h.
  by rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r.
Qed.

Lemma isType_zeta_it Γ ctx na b B M :
  isType_x Σ Γ (it_mkProd_or_LetIn (ctx ++ [vdef na b B]) M) ->
  isType_x Σ Γ (it_mkProd_or_LetIn (subst_context [b] 0 ctx) (subst [b] #|ctx| M)).
Proof.
  rw it_mkProd_or_LetIn_app /= => /isType_tLetIn_red_x.
  by rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r; apply.
Qed.

Lemma subst_mkApps_tInd s k ind u l :
  subst s k (mkApps (tInd ind u) l) = mkApps (tInd ind u) (map (subst s k) l).
Proof. by rw subst_mkApps. Qed.

(** The conclusion of a spine over an inductive type. *)
Lemma ws_it_ind_ind Γ ctx ind0 u0 a0 ind u args :
  isType_x Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0)) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0))
    (mkApps (tInd ind u) args) -> ind0 = ind.
Proof.
  elim/ctx_length_rev_ind: ctx a0 => [|d ctx IH] a0 /=.
  - move=> _ /(@rmb_Ind_l_inv Σ wfΣ _ _ _ _ _ _ HE) [u' [args' [r _ _]]].
    have [args'' [E _]] := @rmb_invert_redx_mkApps_tInd Σ wfΣ _ _ _ _ _ HE r.
    have := f_equal (fun t => fst (decompose_app t)) E.
    by rw !decompose_app_mkApps //= => -[].
  - case: d => [na [b|] B] hty h.
    + move: (ws_x_zeta_it _ _ _ _ _ _ _ hty h); clear h; move/isType_zeta_it: hty.
      rw subst_mkApps_tInd.
      by apply: IH; rw subst_context_length.
    + move: h; rw it_mkProd_or_LetIn_app /mkProd_or_LetIn /=.
      by move/(@rmb_prod_ind Σ wfΣ _ _ _ _ _ _ _ _ HE).
Qed.

(** One argument of a spine over an instance of the declared type. *)
Lemma ws_it_ind_prod Γ ctx ind0 u0 a0 na A B a :
  isType_x Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0)) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0)) (tProd na A B) ->
  Σ ;;; Γ |-x a : A ->
  ∑ ctx' a', isType_x Σ Γ (it_mkProd_or_LetIn ctx' (mkApps (tInd ind0 u0) a')) ×
    ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx' (mkApps (tInd ind0 u0) a')) (B {0 := a}).
Proof.
  elim/ctx_length_rev_ind: ctx a0 => [|d ctx IH] a0 /=.
  - by move=> _ /(@rmb_ind_prod Σ wfΣ _ _ _ _ _ _ _ _ HE).
  - case: d => [na0 [b0|] B0] hty h ha.
    + move: (ws_x_zeta_it _ _ _ _ _ _ _ hty h); clear h.
      move/isType_zeta_it: hty; rw subst_mkApps_tInd => hty h.
      by apply: IH hty h ha; rw subst_context_length.
    + move: hty h; rw it_mkProd_or_LetIn_app /mkProd_or_LetIn /= => hty h.
      have [_ hc hB] := @rmb_Prod_Prod_inv Σ wfΣ _ _ _ _ _ _ _ _ HE h.
      have [s hP] := isType_x_typing _ _ hty.
      have [s1 [s2 [hA0 _ _]]] := @inversion_Prod_xm _ _ HR rmb_cumul_ws Σ wfΣ _ _ _ _ _ HE hP.
      have ha0 : Σ ;;; Γ |-x a : B0.
      { apply: type_ws_x ha _ _.
        - by apply: lift_sorting_forget_rel; move: hA0; apply: lift_sorting_forget_univ.
        - by apply: ws_x_conv_cumul; exact: ws_x_sym. }
      have hB' := @rmb_substitution_ws_cumul_vass Σ wfΣ _ _ _ _ _ _ _ HE ha hB.
      move: (isType_apply_x _ _ _ _ _ hty ha0) hB'.
      rw /subst1 subst_it_mkProd_or_LetIn subst_mkApps_tInd => hty' hB'.
      by exists (subst_context [a] 0 ctx), (map (subst [a] (#|ctx| + 0)) a0).
Qed.

Lemma typing_spine_it_ind Γ ctx ind0 u0 a0 ty args T :
  isType_x Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0)) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx (mkApps (tInd ind0 u0) a0)) ty ->
  typing_spine_x Σ Γ ty args T ->
  ∑ ctx' a', isType_x Σ Γ (it_mkProd_or_LetIn ctx' (mkApps (tInd ind0 u0) a')) ×
    ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx' (mkApps (tInd ind0 u0) a')) T.
Proof.
  move=> + + sp; elim: sp ctx a0 => {ty args T}
    [ty ty' hty0 _ c|ty hd tl na A B B' hty0 _ c hhd _ IH] ctx a0 hty h.
  - by exists ctx, a0; split => //; exact: (HTty _ _ _ _ _ hty0 h c).
  - have [ctx' [a' [hty' h']]] :=
      ws_it_ind_prod _ _ _ _ _ _ _ _ _ hty (HTty _ _ _ _ _ hty0 h c) hhd.
    exact: IH hty' h'.
Qed.

(** [rmb_wf_cofixpoint_spine] *)
Lemma wf_cofixpoint_spine_x Γ ind u mfix idx d args args' :
  wf_cofixpoint Σ mfix -> nth_error mfix idx = Some d ->
  isType_x Σ Γ (dtype d) -> typing_spine_x Σ Γ (dtype d) args (mkApps (tInd ind u) args') ->
  check_recursivity_kind (lookup_env Σ) (inductive_mind ind) CoFinite.
Proof.
  move=> /wf_cofixpoint_all [mind [hk hall]] hn hty sp.
  have [ctx [i [u' [a0 E]]]] := nth_error_all hn hall.
  rw E in hty sp.
  have [hΓ ho] := isType_x_open _ _ hty.
  have [ctx' [a' [hty' h]]] := typing_spine_it_ind _ _ _ _ _ _ _ _ hty (ws_x_refl _ _ hΓ ho) sp.
  by move: (ws_it_ind_ind _ _ _ _ _ _ _ _ hty' h) => <-.
Qed.


(** [rmb_wf_fixpoint_spine]: the recursive argument, as the [k]-th
    assumption of the smashed context ([check_one_fix]). *)
Definition ind_head (mind : kername) (t : term) : Type :=
  ∑ ind u l, (t = mkApps (tInd ind u) l) × (inductive_mind ind = mind).

Definition rec_arg (mind : kername) (ctx : context) (k : nat) : Type :=
  ∑ d, (nth_error (List.rev (smash_context [] ctx)) k = Some d) × ind_head mind (decl_type d).

Lemma rev_subst_context_nth s k Γ n d :
  nth_error (List.rev Γ) n = Some d ->
  ∑ m, nth_error (List.rev (subst_context s k Γ)) n = Some (subst_decl s m d).
Proof.
  elim: Γ n => [|d0 Γ ih] n; first by rw /= nth_error_nil.
  rw subst_context_snoc /= => h.
  case hn: (n <? #|Γ|); [move/Nat.ltb_lt: hn => hn|move/Nat.ltb_ge: hn => hn].
  - rw nth_error_app_lt in h; first by rw List.length_rev.
    have [m e] := ih _ h; exists m.
    by rw nth_error_app_lt ?e //; rw List.length_rev subst_context_length.
  - rw nth_error_app_ge in h; first by rw List.length_rev.
    move: h; rw List.length_rev; case E: (n - #|Γ|) => [|?] /=; last by rw nth_error_nil.
    case=> <-; exists (#|Γ| + k).
    rw nth_error_app_ge; first by rw List.length_rev subst_context_length.
    by rw List.length_rev subst_context_length E.
Qed.

Lemma ind_head_subst mind s m t : ind_head mind t -> ind_head mind (subst s m t).
Proof. move=> [ind [u [l [-> e]]]]; exists ind, u, (map (subst s m) l); by rw subst_mkApps. Qed.

Lemma rec_arg_subst mind ctx k s : rec_arg mind ctx k -> rec_arg mind (subst_context s 0 ctx) k.
Proof.
  move=> [d [hn hd]].
  have E : smash_context [] (subst_context s 0 ctx) = subst_context s 0 (smash_context [] ctx) :=
    smash_context_subst [] s 0 ctx.
  rw /rec_arg E.
  have [m e] := rev_subst_context_nth s 0 _ _ _ hn.
  exists (subst_decl s m d); split => //; exact: ind_head_subst.
Qed.

Lemma rec_arg_pos mind ctx k : rec_arg mind ctx k -> 0 < context_assumptions ctx.
Proof.
  move=> [d [hn _]]; have := nth_error_Some_length hn.
  rw List.length_rev smash_context_length /=; lia.
Qed.

Lemma rec_arg_def mind ctx na b B k :
  rec_arg mind (ctx ++ [vdef na b B]) k -> rec_arg mind (subst_context [b] 0 ctx) k.
Proof. by rw /rec_arg /vdef smash_context_app_def. Qed.

Lemma rec_arg_ass mind ctx na A k :
  rec_arg mind (ctx ++ [vass na A]) k ->
  match k with 0 => ind_head mind A | S k' => rec_arg mind ctx k' end.
Proof.
  rw /rec_arg /vass smash_context_app_ass rev_unit.
  by case: k => [|k] [d [/= hn hd]]; [case: hn hd => <-|exists d].
Qed.

(** A context with an assumption: a product, once its let-ins are reduced. *)
Lemma ws_it_prod Γ ctx M T :
  0 < context_assumptions ctx -> isType_x Σ Γ (it_mkProd_or_LetIn ctx M) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx M) T ->
  ∑ na dom codom, ws_cumul_pb_x Cumul Σ Γ (tProd na dom codom) T.
Proof.
  elim/ctx_length_rev_ind: ctx M => [|d ctx IH] M /=; first lia.
  case: d => [na [b|] B]; rw context_assumptions_app /= => hpos hty h.
  - move: (ws_x_zeta_it _ _ _ _ _ _ _ hty h); clear h; move/isType_zeta_it: hty.
    apply: IH; first by rw subst_context_length.
    by rw context_assumptions_subst; lia.
  - by move: h; rw it_mkProd_or_LetIn_app /mkProd_or_LetIn /=; exists na, B, (it_mkProd_or_LetIn ctx M).
Qed.

(** One argument of the spine. *)
Lemma ws_it_rec_arg Γ mind ctx M k na A B a :
  isType_x Σ Γ (it_mkProd_or_LetIn ctx M) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx M) (tProd na A B) ->
  Σ ;;; Γ |-x a : A -> rec_arg mind ctx k ->
  match k with
  | 0 => ∑ ind u l, (Σ ;;; Γ |-x a : mkApps (tInd ind u) l) × (inductive_mind ind = mind)
  | S k' => ∑ ctx' M', [× isType_x Σ Γ (it_mkProd_or_LetIn ctx' M'),
      ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx' M') (B {0 := a}) &
      rec_arg mind ctx' k']
  end.
Proof.
  elim/ctx_length_rev_ind: ctx M k => [|d ctx IH] M k /=.
  - by move=> _ _ _ [d [hn _]]; move: hn; rw nth_error_nil.
  - case: d => [na0 [b0|] B0] hty h ha hr.
    + move: (ws_x_zeta_it _ _ _ _ _ _ _ hty h); clear h.
      move/isType_zeta_it: hty; move/rec_arg_def: hr => hr hty h.
      by apply: IH hty h ha hr; rw subst_context_length.
    + move/rec_arg_ass: hr; move: hty h; rw it_mkProd_or_LetIn_app /mkProd_or_LetIn /= => hty h hr.
      have [_ hc hB] := @rmb_Prod_Prod_inv Σ wfΣ _ _ _ _ _ _ _ _ HE h.
      have [s hP] := isType_x_typing _ _ hty.
      have [s1 [s2 [hA0 _ _]]] := @inversion_Prod_xm _ _ HR rmb_cumul_ws Σ wfΣ _ _ _ _ _ HE hP.
      have hB0 : isType_x Σ Γ B0.
      { by apply: lift_sorting_forget_rel; move: hA0; apply: lift_sorting_forget_univ. }
      have ha0 : Σ ;;; Γ |-x a : B0.
      { by apply: type_ws_x ha hB0 _; apply: ws_x_conv_cumul; exact: ws_x_sym. }
      case: k hr => [|k] hr.
      * have [ind [u [l [E hm]]]] := hr.
        by exists ind, u, l; split => //; rw -E.
      * have hB' := @rmb_substitution_ws_cumul_vass Σ wfΣ _ _ _ _ _ _ _ HE ha hB.
        move: (isType_apply_x _ _ _ _ _ hty ha0) hB'.
        rw /subst1 subst_it_mkProd_or_LetIn => hty' hB'.
        exists (subst_context [a] 0 ctx), (subst [a] (#|ctx| + 0) M); split => //.
        exact: rec_arg_subst.
Qed.

Lemma typing_spine_rec_arg Γ mind ctx M ty args T k :
  isType_x Σ Γ (it_mkProd_or_LetIn ctx M) ->
  ws_cumul_pb_x Cumul Σ Γ (it_mkProd_or_LetIn ctx M) ty ->
  typing_spine_x Σ Γ ty args T -> rec_arg mind ctx k ->
  match nth_error args k with
  | Some arg => ∑ ind u l, (Σ ;;; Γ |-x arg : mkApps (tInd ind u) l) × (inductive_mind ind = mind)
  | None => ∑ na dom codom, ws_cumul_pb_x Cumul Σ Γ (tProd na dom codom) T
  end.
Proof.
  move=> + + sp; elim: sp ctx M k => {ty args T}
    [ty ty' hty0 _ c|ty hd tl na A B B' hty0 _ c hhd _ IH] ctx M k hty h hr.
  - rw nth_error_nil; apply: (ws_it_prod _ _ _ _ (rec_arg_pos _ _ _ hr) hty).
    exact: (HTty _ _ _ _ _ hty0 h c).
  - have := ws_it_rec_arg _ _ _ _ _ _ _ _ _ hty (HTty _ _ _ _ _ hty0 h c) hhd hr.
    case: k hr => [|k] hr //= [ctx' [M' [hty' h' hr']]].
    exact: IH hty' h' hr'.
Qed.

Lemma wf_fixpoint_spine_x Γ mfix idx decl args ty :
  wf_fixpoint Σ.1 mfix -> nth_error mfix idx = Some decl ->
  isType_x Σ Γ (dtype decl) -> typing_spine_x Σ Γ (dtype decl) args ty ->
  match nth_error args decl.(rarg) with
  | Some arg => ∑ ind u indargs,
      (Σ ;;; Γ |-x arg : mkApps (tInd ind u) indargs) ×
      check_recursivity_kind (lookup_env Σ) (inductive_mind ind) Finite
  | None => ∑ na dom codom, ws_cumul_pb_x Cumul Σ Γ (tProd na dom codom) ty
  end.
Proof.
  move=> wffix hn hty sp.
  have [mind [cfix ck]] := wf_fixpoint_inv (Σ := Σ) wfΣ mfix idx decl wffix hn.
  case: decl hn hty sp cfix => [dna dty dbod rarg] /= _ hty sp.
  rw /check_one_fix; case E: (decompose_prod_assum [] dty) => [ctx concl].
  case hargd: (nth_error _ rarg) => [argd|] //.
  case da: (decompose_app (decl_type argd)) => [hd tl].
  case di: (destInd hd) => [[[mind' i] u]|] // [em]; subst mind'.
  have hr : rec_arg mind ctx rarg.
  { exists argd; split => //; exists (mkInd mind i), u, tl; split => //.
    rw (decompose_app_inv da); by case: hd di {da} => // ? ? [-> ->]. }
  move/decompose_prod_assum_it_mkProd_or_LetIn: E => /= E; subst dty.
  have [hΓ ho] := isType_x_open _ _ hty.
  have := typing_spine_rec_arg _ _ _ _ _ _ _ _ hty (ws_x_refl _ _ hΓ ho) sp hr.
  case: (nth_error args rarg) => // arg [ind [u' [l [harg e]]]].
  by exists ind, u', l; split => //; rw e.
Qed.

End Fixed.

(** ** The statements of RewMetaProved.v *)

Lemma typing_spine_strengthen_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ T args U T' :
  rew_env Σ -> typing_spine_x Σ Γ T args U -> isType_x Σ Γ T' ->
  ws_cumul_pb_x Cumul Σ Γ T' T -> typing_spine_x Σ Γ T' args U.
Proof. move=> HE; exact: typing_spine_strengthen_x. Qed.

Lemma inversion_mkApps_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ f args T :
  rew_env Σ -> Σ ;;; Γ |-x mkApps f args : T ->
  ∑ A, (Σ ;;; Γ |-x f : A) × typing_spine_x Σ Γ A args T.
Proof. move=> HE; exact: inversion_mkApps_x. Qed.

Lemma typing_spine_inv_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ T args args' T' :
  rew_env Σ -> #|args| = context_assumptions Δ ->
  typing_spine_x Σ Γ (it_mkProd_or_LetIn Δ T) (args ++ args') T' ->
  ∑ args_sub, typing_spine_x Σ Γ (subst0 args_sub T) args' T'.
Proof. move=> HE; exact: typing_spine_inv_x. Qed.

Lemma wf_cofixpoint_spine_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u mfix idx d args args' :
  rew_env Σ -> wf_cofixpoint Σ mfix -> nth_error mfix idx = Some d ->
  isType_x Σ Γ (dtype d) -> typing_spine_x Σ Γ (dtype d) args (mkApps (tInd ind u) args') ->
  check_recursivity_kind (lookup_env Σ) (inductive_mind ind) CoFinite.
Proof. move=> HE; exact: wf_cofixpoint_spine_x. Qed.

Lemma wf_fixpoint_spine_xm (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix idx decl args ty :
  rew_env Σ -> wf_fixpoint Σ.1 mfix -> nth_error mfix idx = Some decl ->
  isType_x Σ Γ (dtype decl) -> typing_spine_x Σ Γ (dtype decl) args ty ->
  match nth_error args decl.(rarg) with
  | Some arg => ∑ ind u indargs,
      (Σ ;;; Γ |-x arg : mkApps (tInd ind u) indargs) ×
      check_recursivity_kind (lookup_env Σ) (inductive_mind ind) Finite
  | None => ∑ na dom codom, ws_cumul_pb_x Cumul Σ Γ (tProd na dom codom) ty
  end.
Proof. move=> HE; exact: wf_fixpoint_spine_x. Qed.

End Spine.
