(** * From the reduction-based to the declarative extended conversion

    [ws_x_cumulSpecx]: a well-scoped extended cumulativity
    ([ws_cumul_pb_x], common reducts up to [compare_term]) is an extended
    specification cumulativity ([cumulSpecx]). It is the field
    [rmb_ws_cumul] of the former hypothesis record [rew_meta_base], for any rule set and
    without premise. It replays MetaRocq's [cumulAlgo_cumulSpec]
    (PCUICConversion.v), whose ingredients [red1_cumulSpec],
    [convSpec_cumulSpec] and [eq_term_upto_univ_cumulSpec] are used as
    they are, through the inclusion [RewRules.cumulSpec0_cumulSpecx]. The
    new case is a rule step under a context ([rew1]): it is a
    [cumulx_rew] step under the stack, closed by one congruence
    constructor per stack frame ([cumulx_fill_hole], [cumulx_zipc]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICConversion.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewConfluence.
Import ListNotations.

Set Default Goal Selector "!".

Section CumulX.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

Lemma All2_convx_refl Γ l : All2 (fun t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) l l.
Proof. by apply: All2_refl => x; exact: cumulx_Refl. Qed.

Lemma All2_convx_hole Γ l1 l2 t u :
  Σ ;;; Γ ⊢ t ≤x[Conv] u ->
  All2 (fun t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) (l1 ++ t :: l2) (l1 ++ u :: l2).
Proof.
  move=> h; apply: All2_app; first exact: All2_convx_refl.
  by constructor => //; exact: All2_convx_refl.
Qed.

Lemma cumul_mfixpoint_hole Γ m t u :
  Σ ;;; Γ ,,, mfix_hole_context m ⊢ t ≤x[Conv] u ->
  cumul_mfixpoint (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) Γ
    (fill_mfix_hole m t) (fill_mfix_hole m u).
Proof.
  have hr Ξ (l : mfixpoint term) :
    All2 (fun d d' => Σ ;;; Γ ⊢ dtype d ≤x[Conv] dtype d' ×
      Σ ;;; Γ ,,, Ξ ⊢ dbody d ≤x[Conv] dbody d' ×
      rarg d = rarg d' × eq_binder_annot (dname d) (dname d')) l l.
  { by apply: All2_refl => d; split; [|split; [|split]]; try exact: cumulx_Refl. }
  case: m => [[mfix1 [na b ra|na ty ra]] mfix2] /= h; rw /cumul_mfixpoint;
    apply: All2_app; try exact: hr; constructor; try exact: hr.
  - by split; [|split; [exact: cumulx_Refl|split]].
  - split; [exact: cumulx_Refl|split; [|split => //]].
    by rw fix_context_fix_context_alt map_app.
Qed.

(** Congruence for one stack frame. *)
Lemma cumulx_fill_hole Γ se t u :
  Σ ;;; Γ ,,, stack_entry_context se ⊢ t ≤x[Conv] u ->
  Σ ;;; Γ ⊢ fill_hole t se ≤x[Conv] fill_hole u se.
Proof.
  have hbrs p (brs : list (branch term)) :
    cumul_branches (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) Γ p brs brs.
  { by apply: All2_refl => br; split; [reflexivity|exact: cumulx_Refl]. }
  case: se => /=.
  - by move=> v h; apply: cumulx_App => //; exact: cumulx_Refl.
  - by move=> v h; apply: cumulx_App => //; exact: cumulx_Refl.
  - by move=> mfix idx args h; apply: cumulx_App => //; exact: cumulx_Refl.
  - by move=> m idx h; apply: cumulx_Fix; exact: cumul_mfixpoint_hole.
  - by move=> mfix idx args h; apply: cumulx_App => //; exact: cumulx_Refl.
  - by move=> m idx h; apply: cumulx_CoFix; exact: cumul_mfixpoint_hole.
  - move=> ci [params1 params2 ui pctx pret|pars ui pctx] c brs /= h;
      (apply: cumulx_Case; [|exact: cumulx_Refl|exact: hbrs]).
    + split; [exact: All2_convx_hole|split; [reflexivity|split; [reflexivity|]]].
      exact: cumulx_Refl.
    + by split; [exact: All2_convx_refl|split; [reflexivity|split; [reflexivity|]]].
  - move=> ci p brs h; apply: cumulx_Case.
    + split; [exact: All2_convx_refl|split; [reflexivity|split; [reflexivity|]]].
      exact: cumulx_Refl.
    + exact: h.
    + exact: hbrs.
  - move=> ci p c [[brs1 [bctx]] brs2] /= h; apply: cumulx_Case.
    + split; [exact: All2_convx_refl|split; [reflexivity|split; [reflexivity|]]].
      exact: cumulx_Refl.
    + exact: cumulx_Refl.
    + apply: All2_app; first exact: hbrs.
      by constructor; [split; [reflexivity|]|exact: hbrs].
  - by move=> p h; apply: cumulx_Proj.
  - by move=> na B h; apply: cumulx_Prod => //; exact: cumulx_Refl.
  - by move=> na A h; apply: cumulx_Prod => //; exact: cumulx_Refl.
  - by move=> na b h; apply: cumulx_Lambda => //; exact: cumulx_Refl.
  - by move=> na A h; apply: cumulx_Lambda => //; exact: cumulx_Refl.
  - by move=> na B b h; apply: cumulx_LetIn => //; exact: cumulx_Refl.
  - by move=> na b b' h; apply: cumulx_LetIn => //; exact: cumulx_Refl.
  - by move=> na b B h; apply: cumulx_LetIn => //; exact: cumulx_Refl.
  - move=> l v d h; apply: cumulx_Prim; apply: onPrimsArray => //=.
    + reflexivity.
    + exact: cumulx_Refl.
    + exact: All2_convx_refl.
  - move=> l v ty h; apply: cumulx_Prim; apply: onPrimsArray => //=.
    + reflexivity.
    + exact: cumulx_Refl.
    + exact: All2_convx_refl.
  - move=> l bef aft d ty h; apply: cumulx_Prim; apply: onPrimsArray => //=.
    + reflexivity.
    + exact: cumulx_Refl.
    + exact: cumulx_Refl.
    + exact: All2_convx_hole.
Qed.

(** Congruence for a stack. *)
Lemma cumulx_zipc Γ π t u :
  Σ ;;; Γ ,,, stack_context π ⊢ t ≤x[Conv] u ->
  Σ ;;; Γ ⊢ zipc t π ≤x[Conv] zipc u π.
Proof.
  elim: π t u => [|se π ih] t u //= h.
  apply: ih; apply: cumulx_fill_hole.
  by move: h; rw /stack_context /= -/(stack_context π) app_context_assoc.
Qed.

Lemma rew1_convx Γ t u : rew1 Σ Γ t u -> Σ ;;; Γ ⊢ t ≤x[Conv] u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ π t u _ ih].
  - exact: cumulx_rew.
  - exact: cumulx_zipc.
Qed.

Lemma red1x_convx Γ t u : Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ ⊢ t ≤x[Conv] u.
Proof.
  case/red1x_red1_rew1 => h.
  - by apply: cumulSpec0_cumulSpecx; exact: red1_cumulSpec.
  - exact: rew1_convx.
Qed.

Lemma ws_x_cumulSpecx Γ pb t u :
  ws_cumul_pb_x pb Σ Γ t u -> Σ ;;; Γ ⊢ t ≤x[pb] u.
Proof.
  elim=> {t u} [t u _ _ _ h|t u v hΓ _ _ hv r _ ih|t u v hΓ _ _ hv _ ih r].
  - by apply: cumulSpec0_cumulSpecx; exact: eq_term_upto_univ_cumulSpec.
  - apply: cumulx_Trans hΓ hv _ ih.
    by apply: cumulx_Sym; apply: cumulx_Sym; exact: red1x_convx.
  - apply: cumulx_Trans hΓ hv ih _.
    by apply: cumulx_Sym; exact: red1x_convx.
Qed.

End CumulX.
