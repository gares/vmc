(** * From the declarative to the reduction-based extended conversion

    [rmb_cumul_ws_proof] (RewMetaProved.rmb_cumul_ws): a derivation of
    [Σ ;;; Γ ⊢ t ≤x[pb] u] between well-scoped terms without [tEvar]
    gives [ws_cumul_pb_x pb Σ Γ t u], for any rule set with
    [rew_rules_ok R]. It uses the condition [rr_erase] (rule steps are
    stable under the erasure of existential variables,
    [RewRules.rew_rules_erase]), without which the statement is false
    (counterexample at [RewRules.rew_rules_erase]).

    It replays MetaRocq's [PCUICConversion.cumulSpec_cumulAlgo], by
    induction on the derivation ([RewMetaRename.cumulSpecx_rect_all]):
    each constructor of [cumulSpecx] is a congruence or a reduction step
    of [ws_cumul_pb_x], and [cumulx_Trans] its transitivity. Transitivity
    holds only through terms without [tEvar] ([RewMetaRed.ws_x_trans],
    confluence), and the middle term of [cumulx_Trans] may contain some
    even when the ends do not. The induction therefore proves the result
    for the images of the terms by [erase_evars], which have none: every
    constructor is preserved by the erasure (it commutes with lifting,
    substitution and the reducts; [cumulx_Evar] becomes reflexivity;
    [cumulx_rew] is [rew_rules_erase]), and the erasure is the identity
    on the ends.

    The congruences are proved on [joinx] (common reducts up to
    [compare_term]), as MetaRocq's [ws_cumul_pb_*] lemmas through
    [ws_cumul_pb_alt]; the reduction congruences ([redx_*]) reduce one
    component after the other ([redx_chain] for lists). For [tLetIn] and
    [tCase], whose binder contexts differ by let-bodies on the two sides
    (the parameters in the contexts of a [tCase]), the congruence goes
    through a middle term (bodies first, then heads), as MetaRocq's
    [ws_cumul_pb_LetIn]/[ws_cumul_pb_Case] avoid context conversion. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICInduction PCUICCases PCUICRedTypeIrrelevance PCUICOnOne.
From Equations.Type Require Import Relation Relation_Properties.
From MetaRocq.PCUIC Require PCUICOnFreeVarsConv.
From VMC.Spec Require Import RewRules RewEvar RewConfluence RewMetaRed RewMetaInv RewMetaRename
  RewMetaSubst RewMetaCumulWsErase.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Congruences of the extended reduction *)

Section RedCongr.
Context `{R : rew_rules} (Σ : global_env).

Lemma redx_app Γ t t' u u' :
  Σ ;;; Γ |- t ⇝x* t' -> Σ ;;; Γ |- u ⇝x* u' -> Σ ;;; Γ |- tApp t u ⇝x* tApp t' u'.
Proof.
move=> h1 h2; apply: rt_trans (redx_ctx Σ Γ [App_l u] _ _ h1) _.
exact: (redx_ctx Σ Γ [App_r t'] _ _ h2).
Qed.

Lemma redx_mkApps Γ f f' l l' :
  Σ ;;; Γ |- f ⇝x* f' -> All2 (redx Σ Γ) l l' -> Σ ;;; Γ |- mkApps f l ⇝x* mkApps f' l'.
Proof.
move=> hf a; elim: a f f' hf => [|x y l0 l0' r _ ih] f f' hf //=.
by apply: ih; apply: redx_app.
Qed.

Lemma redx_lambda Γ na A A' b b' :
  Σ ;;; Γ |- A ⇝x* A' -> Σ ;;; Γ ,, vass na A |- b ⇝x* b' ->
  Σ ;;; Γ |- tLambda na A b ⇝x* tLambda na A' b'.
Proof.
move=> h1 h2; apply: rt_trans (redx_ctx Σ Γ [Lambda_bd na A] _ _ h2) _.
exact: (redx_ctx Σ Γ [Lambda_ty na b'] _ _ h1).
Qed.

Lemma redx_prod Γ na A A' b b' :
  Σ ;;; Γ |- A ⇝x* A' -> Σ ;;; Γ ,, vass na A |- b ⇝x* b' ->
  Σ ;;; Γ |- tProd na A b ⇝x* tProd na A' b'.
Proof.
move=> h1 h2; apply: rt_trans (redx_ctx Σ Γ [Prod_r na A] _ _ h2) _.
exact: (redx_ctx Σ Γ [Prod_l na b'] _ _ h1).
Qed.

Lemma redx_letin_body Γ na d A b b' :
  Σ ;;; Γ ,, vdef na d A |- b ⇝x* b' -> Σ ;;; Γ |- tLetIn na d A b ⇝x* tLetIn na d A b'.
Proof. exact: (redx_ctx Σ Γ [LetIn_in na d A]). Qed.

Lemma redx_letin_head Γ na d d' A A' b :
  Σ ;;; Γ |- d ⇝x* d' -> Σ ;;; Γ |- A ⇝x* A' ->
  Σ ;;; Γ |- tLetIn na d A b ⇝x* tLetIn na d' A' b.
Proof.
move=> h1 h2; apply: rt_trans (redx_ctx Σ Γ [LetIn_bd na A b] _ _ h1) _.
exact: (redx_ctx Σ Γ [LetIn_ty na d' b] _ _ h2).
Qed.

Lemma redx_proj Γ p c c' : Σ ;;; Γ |- c ⇝x* c' -> Σ ;;; Γ |- tProj p c ⇝x* tProj p c'.
Proof. exact: (redx_ctx Σ Γ [Proj p]). Qed.

(** One element of a list at a time: [l1] is the part already reduced
    (related by [P] to the prefix [l1o] of the original list). *)
Lemma redx_chain {A} Γ (F : list A -> term) (P : A -> A -> Type) l l' :
  (forall l1o l1 a a' l2, l = l1o ++ a :: l2 -> All2 P l1o l1 -> P a a' ->
     Σ ;;; Γ |- F (l1 ++ a :: l2) ⇝x* F (l1 ++ a' :: l2)) ->
  All2 P l l' -> Σ ;;; Γ |- F l ⇝x* F l'.
Proof.
move=> hs a.
suff aux : forall l1o l1 l2 l2', l = l1o ++ l2 -> All2 P l1o l1 -> All2 P l2 l2' ->
  @redx R Σ Γ (F (l1 ++ l2)) (F (l1 ++ l2')).
{ refine (aux [] [] l l' erefl _ a); constructor. }
move=> l1o l1 l2 l2' e h1 h2; elim: h2 l1o l1 e h1 => [|x y m m' r _ ih] l1o l1 e h1.
- exact: rt_refl.
- apply: rt_trans (hs _ _ _ _ _ e h1 r) _.
  have -> : l1 ++ y :: m = (l1 ++ [y]) ++ m by rw -app_assoc.
  have -> : l1 ++ y :: m' = (l1 ++ [y]) ++ m' by rw -app_assoc.
  apply: (ih (l1o ++ [x])); first by rw e -app_assoc.
  by apply: All2_app => //; constructor.
Qed.

Lemma All2_mid {A} (P Q1 Q2 : A -> A -> Type) l l' :
  (forall a a', P a a' -> ∑ b, Q1 a b × Q2 b a') -> All2 P l l' ->
  ∑ m, All2 Q1 l m × All2 Q2 m l'.
Proof.
move=> h; elim=> [|x y l0 l0' r _ [m [h1 h2]]]; first by exists []; split; constructor.
have [b [hb1 hb2]] := h _ _ r.
by exists (b :: m); split; constructor.
Qed.

Lemma redx_fix_congr_gen (isfix : bool) Γ mfix mfix1 idx :
  All2 (fun d d1 => [× dname d = dname d1, rarg d = rarg d1,
      Σ ;;; Γ |- dtype d ⇝x* dtype d1 &
      Σ ;;; Γ ,,, fix_context mfix |- dbody d ⇝x* dbody d1]) mfix mfix1 ->
  Σ ;;; Γ |- (if isfix then tFix else tCoFix) mfix idx ⇝x*
    (if isfix then tFix else tCoFix) mfix1 idx.
Proof.
move=> a.
pose Q1 d b := [× dname b = dname d, dtype b = dtype d, rarg b = rarg d &
    @redx R Σ (Γ ,,, fix_context mfix) (dbody d) (dbody b)].
pose Q2 b d1 := [× dname b = dname d1, dbody b = dbody d1, rarg b = rarg d1 &
    @redx R Σ Γ (dtype b) (dtype d1)].
have [m [a1 a2]] : ∑ m, All2 Q1 mfix m × All2 Q2 m mfix1.
{ apply: (All2_mid _ _ _ _ _ _ a) => d d1 [e1 e2 h1 h2].
  by exists {| dname := dname d; dtype := dtype d; dbody := dbody d1; rarg := rarg d |}. }
apply: rt_trans.
- apply: (redx_chain Γ (fun l0 => (if isfix then tFix else tCoFix) l0 idx) _ _ _ _ a1).
  move=> l1o l1 [na ty bd ra] [na' ty' bd' ra'] l2 e h1 [/= -> -> -> hb].
  have ec : fix_context_alt (map def_sig l1 ++ (na, ty) :: map def_sig l2) ++ [] =
      fix_context mfix.
  { rw app_nil_r fix_context_fix_context_alt e map_app /=; do 2 f_equal.
    by elim: h1 => //= x y l0 l0' [e1 e2 _ _] _ ->; rw /def_sig e1 e2. }
  case: isfix.
  + by have := redx_ctx Σ Γ [Fix (l1, def_hole_body na ty ra, l2) idx] bd bd';
      rw /= ec; apply.
  + by have := redx_ctx Σ Γ [CoFix (l1, def_hole_body na ty ra, l2) idx] bd bd';
      rw /= ec; apply.
- apply: (redx_chain Γ (fun l0 => (if isfix then tFix else tCoFix) l0 idx) _ _ _ _ a2).
  move=> l1o l1 [na ty bd ra] [na' ty' bd' ra'] l2 e h1 [/= -> -> -> hb].
  case: isfix.
  + exact: (redx_ctx Σ Γ [Fix (l1, def_hole_type na' bd' ra', l2) idx] ty ty' hb).
  + exact: (redx_ctx Σ Γ [CoFix (l1, def_hole_type na' bd' ra', l2) idx] ty ty' hb).
Qed.

Lemma redx_ctx1 Γ se t u :
  Σ ;;; Γ ,,, stack_entry_context se |- t ⇝x* u ->
  Σ ;;; Γ |- fill_hole t se ⇝x* fill_hole u se.
Proof. by move=> h; have := redx_ctx Σ Γ [se] t u; rw /= app_nil_r; apply. Qed.

Lemma redx_case_bodies Γ ci p c brs r' brs1 :
  Σ ;;; Γ ,,, inst_case_predicate_context p |- preturn p ⇝x* r' ->
  All2 (fun br br1 => (bcontext br1 = bcontext br) ×
    Σ ;;; Γ ,,, inst_case_branch_context p br |- bbody br ⇝x* bbody br1) brs brs1 ->
  Σ ;;; Γ |- tCase ci p c brs ⇝x* tCase ci (set_preturn p r') c brs1.
Proof.
case: p => pars u ctx ret /= hr a.
apply: rt_trans (redx_ctx1 Γ (Case_pred ci (pred_hole_return pars u ctx) c brs) _ _ hr) _.
apply: (redx_chain Γ (fun l0 => tCase ci (set_preturn (mk_predicate pars u ctx ret) r') c l0)
  _ _ _ _ a).
move=> l1o l1 [bctx bb] [bctx' bb'] l2 e h1 [/= -> hb].
exact: (redx_ctx1 Γ (Case_branch ci (set_preturn (mk_predicate pars u ctx ret) r') c
  (l1, branch_hole_body bctx, l2)) bb bb' hb).
Qed.

Lemma redx_case_heads Γ ci p c c1 brs pars1 :
  All2 (redx Σ Γ) (pparams p) pars1 -> Σ ;;; Γ |- c ⇝x* c1 ->
  Σ ;;; Γ |- tCase ci p c brs ⇝x*
    tCase ci {| pparams := pars1; puinst := puinst p; pcontext := pcontext p;
      preturn := preturn p |} c1 brs.
Proof.
case: p => pars u ctx ret /= a hc.
apply: rt_trans (redx_ctx1 Γ (Case_discr ci (mk_predicate pars u ctx ret) brs) _ _ hc) _.
apply: (redx_chain Γ (fun l0 => tCase ci (mk_predicate l0 u ctx ret) c1 brs) _ _ _ _ a).
move=> l1o l1 a0 a0' l2 e h1 hb.
exact: (redx_ctx1 Γ (Case_pred ci (pred_hole_params l1 l2 u ctx ret) c1 brs) a0 a0' hb).
Qed.

Lemma redx_array Γ u ty ty' def def' vals vals' :
  Σ ;;; Γ |- ty ⇝x* ty' -> Σ ;;; Γ |- def ⇝x* def' -> All2 (redx Σ Γ) vals vals' ->
  Σ ;;; Γ |- tPrim (primArray; primArrayModel {| array_universe := u; array_type := ty;
      array_default := def; array_value := vals |}) ⇝x*
    tPrim (primArray; primArrayModel {| array_universe := u; array_type := ty';
      array_default := def'; array_value := vals' |}).
Proof.
move=> h1 h2 a.
apply: rt_trans (redx_ctx1 Γ (PrimArray_ty u vals def) _ _ h1) _.
apply: rt_trans (redx_ctx1 Γ (PrimArray_def u vals ty') _ _ h2) _.
apply: (redx_chain Γ (fun l0 => tPrim (primArray; primArrayModel {| array_universe := u;
  array_type := ty'; array_default := def'; array_value := l0 |})) _ _ _ _ a).
move=> l1o l1 a0 a0' l2 e h hb.
exact: (redx_ctx1 Γ (PrimArray_val u l1 l2 def' ty') a0 a0' hb).
Qed.

End RedCongr.

(** ** Common reducts

    [joinx Γ pb t u]: [t] and [u] have reducts related by
    [compare_term], the content of [ws_cumul_pb_x] without the scoping
    ([RewMetaRed.ws_x_red], [RewMetaRed.red_compare_ws_x]). The
    congruences are proved on it, as MetaRocq's [ws_cumul_pb_*] lemmas
    (PCUICConversion.v) through [ws_cumul_pb_alt]: the components are
    reduced one after the other, and the reducts compared. A reduction in
    a binder's scope is moved to the other side's context when the two
    contexts have the same let-bodies ([context_pres_let_bodies_redx]);
    when they do not ([tLetIn], the contexts of [tCase], which contain
    the parameters), the congruence is split in two steps whose middle
    term is formed by the caller, as MetaRocq does. *)

Section Join.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

Definition joinx Γ pb t u : Type :=
  ∑ v v', [× @redx R Σ Γ t v, @redx R Σ Γ u v' &
    compare_term Σ (global_ext_constraints Σ) pb v v'].

Lemma cmp_conv_pb pb t u :
  compare_term Σ (global_ext_constraints Σ) Conv t u ->
  compare_term Σ (global_ext_constraints Σ) pb t u.
Proof.
move=> h; refine (eq_term_upto_univ_leq _ _ _ pb 0 0 _ _ _ _ _ h).
all: try tc; try lia.
Qed.

Lemma cmp_napp pb n t u :
  compare_term Σ (global_ext_constraints Σ) pb t u ->
  eq_term_upto_univ_napp Σ (compare_universe (global_ext_constraints Σ))
    (compare_sort (global_ext_constraints Σ)) pb n t u.
Proof.
move=> h; refine (eq_term_upto_univ_impl _ _ _ _ _ pb pb 0 n _ _ _ _ _ _ _ h).
all: try (by move=> ? ?); try lia.
Qed.

Lemma cmp_refl pb t : compare_term Σ (global_ext_constraints Σ) pb t t.
Proof. reflexivity. Qed.

Lemma joinx_refl Γ pb t : joinx Γ pb t t.
Proof. by exists t, t; split; [exact: rt_refl|exact: rt_refl|exact: cmp_refl]. Qed.

Lemma joinx_red Γ pb t u : Σ ;;; Γ |- t ⇝x* u -> joinx Γ pb t u.
Proof. by move=> h; exists u, u; split; [|exact: rt_refl|exact: cmp_refl]. Qed.

Lemma joinx_sym Γ pb t u : joinx Γ Conv t u -> joinx Γ pb u t.
Proof.
move=> [v [v' [h1 h2 c]]]; exists v', v; split => //.
by apply: cmp_conv_pb; symmetry.
Qed.

Lemma joinx_compare Γ pb t u :
  compare_term Σ (global_ext_constraints Σ) pb t u -> joinx Γ pb t u.
Proof. by move=> c; exists t, u; split => //; exact: rt_refl. Qed.

(** Lists of joinable terms, and lists of joinable pairs. *)
Lemma All2_pairs {A} (P : A -> A -> Type) (Q1 Q2 Q3 : A -> A -> Type) l l' :
  (forall a a', P a a' -> ∑ b b', [× Q1 a b, Q2 a' b' & Q3 b b']) -> All2 P l l' ->
  ∑ m m', [× All2 Q1 l m, All2 Q2 l' m' & All2 Q3 m m'].
Proof.
move=> h; elim=> [|x y l0 l0' r _ [m [m' [h1 h2 h3]]]].
- by exists [], []; split; constructor.
- have [b [b' [hb1 hb2 hb3]]] := h _ _ r.
  by exists (b :: m), (b' :: m'); split; constructor.
Qed.

Lemma All2_joinx Γ pb l l' : All2 (joinx Γ pb) l l' ->
  ∑ m m', [× All2 (redx Σ Γ) l m, All2 (redx Σ Γ) l' m' &
    All2 (compare_term Σ (global_ext_constraints Σ) pb) m m'].
Proof. by apply: All2_pairs => a a' [v [v' [h1 h2 h3]]]; exists v, v'. Qed.

(** ** Congruences *)

Lemma joinx_App Γ pb t t' u u' :
  joinx Γ pb t t' -> joinx Γ Conv u u' -> joinx Γ pb (tApp t u) (tApp t' u').
Proof.
move=> [v [v' [h1 h2 c]]] [w [w' [h3 h4 c']]].
exists (tApp v w), (tApp v' w'); split; [exact: redx_app|exact: redx_app|].
by constructor => //; exact: cmp_napp.
Qed.

Lemma joinx_Lambda Γ pb na na' A A' b b' :
  eq_binder_annot na na' -> joinx Γ Conv A A' -> joinx (Γ ,, vass na A) Conv b b' ->
  joinx Γ pb (tLambda na A b) (tLambda na' A' b').
Proof.
move=> e [v [v' [h1 h2 c]]] [w [w' [h3 h4 c']]].
exists (tLambda na v w), (tLambda na' v' w'); split.
- exact: redx_lambda.
- by apply: redx_lambda => //; exact: (redx_vass_irr Σ Γ na' na A' A).
- by constructor.
Qed.

Lemma joinx_Prod Γ pb na na' A A' b b' :
  eq_binder_annot na na' -> joinx Γ Conv A A' -> joinx (Γ ,, vass na A) pb b b' ->
  joinx Γ pb (tProd na A b) (tProd na' A' b').
Proof.
move=> e [v [v' [h1 h2 c]]] [w [w' [h3 h4 c']]].
exists (tProd na v w), (tProd na' v' w'); split.
- exact: redx_prod.
- by apply: redx_prod => //; exact: (redx_vass_irr Σ Γ na' na A' A).
- by constructor.
Qed.

Lemma joinx_LetIn_body Γ pb na d A b b' :
  joinx (Γ ,, vdef na d A) Conv b b' -> joinx Γ pb (tLetIn na d A b) (tLetIn na d A b').
Proof.
move=> [w [w' [h3 h4 c']]].
exists (tLetIn na d A w), (tLetIn na d A w'); split; try exact: redx_letin_body.
by constructor => //; exact: cmp_refl.
Qed.

Lemma joinx_LetIn_head Γ pb na na' d d' A A' b :
  eq_binder_annot na na' -> joinx Γ Conv d d' -> joinx Γ Conv A A' ->
  joinx Γ pb (tLetIn na d A b) (tLetIn na' d' A' b).
Proof.
move=> e [v [v' [h1 h2 c]]] [w [w' [h3 h4 c']]].
exists (tLetIn na v w b), (tLetIn na' v' w' b); split; try exact: redx_letin_head.
by constructor => //; exact: cmp_refl.
Qed.

Lemma joinx_Proj Γ pb p c c' : joinx Γ Conv c c' -> joinx Γ pb (tProj p c) (tProj p c').
Proof.
move=> [v [v' [h1 h2 c0]]].
by exists (tProj p v), (tProj p v'); split; try exact: redx_proj; constructor.
Qed.

Lemma joinx_Ind Γ pb i u u' args args' :
  cumul_Ind_univ Σ pb i #|args| u u' -> All2 (joinx Γ Conv) args args' ->
  joinx Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args').
Proof.
move=> hu /All2_joinx [m [m' [h1 h2 h3]]].
exists (mkApps (tInd i u) m), (mkApps (tInd i u') m'); split.
- by apply: redx_mkApps => //; exact: rt_refl.
- by apply: redx_mkApps => //; exact: rt_refl.
- apply: eq_term_upto_univ_napp_mkApps => //; constructor.
  by rw -(All2_length h1) Nat.add_0_r.
Qed.

Lemma joinx_Construct Γ pb i k u u' args args' :
  cumul_Construct_univ Σ pb i k #|args| u u' -> All2 (joinx Γ Conv) args args' ->
  joinx Γ pb (mkApps (tConstruct i k u) args) (mkApps (tConstruct i k u') args').
Proof.
move=> hu /All2_joinx [m [m' [h1 h2 h3]]].
exists (mkApps (tConstruct i k u) m), (mkApps (tConstruct i k u') m'); split.
- by apply: redx_mkApps => //; exact: rt_refl.
- by apply: redx_mkApps => //; exact: rt_refl.
- apply: eq_term_upto_univ_napp_mkApps => //; constructor.
  by rw -(All2_length h1) Nat.add_0_r.
Qed.

Lemma joinx_Case_bodies Γ pb ci p p1 c brs brs1 :
  pparams p1 = pparams p -> puinst p1 = puinst p -> pcontext p1 = pcontext p ->
  joinx (Γ ,,, inst_case_predicate_context p) Conv (preturn p) (preturn p1) ->
  All2 (fun br br1 => (bcontext br1 = bcontext br) ×
    joinx (Γ ,,, inst_case_branch_context p br) Conv (bbody br) (bbody br1)) brs brs1 ->
  joinx Γ pb (tCase ci p c brs) (tCase ci p1 c brs1).
Proof.
case: p p1 => pars u ctx ret [pars1 u1 ctx1 ret1] /= -> -> -> [v [v' [hr1 hr2 cr]]] a.
pose Q1 (br b : branch term) := ((bcontext b = bcontext br) ×
  @redx R Σ (Γ ,,, inst_case_context pars u (bcontext br)) (bbody br) (bbody b))%type.
pose Q3 (b b' : branch term) := eq_branch
  (@compare_term cf Σ (global_ext_constraints Σ) Conv) b b'.
have [m [m' [h1 h2 h3]]] : ∑ m m', [× All2 Q1 brs m, All2 Q1 brs1 m' & All2 Q3 m m'].
{ apply: (All2_pairs _ _ _ _ _ _ _ a) => br br1 [e [w [w' [hw1 hw2 cw]]]].
  exists {| bcontext := bcontext br; bbody := w |}, {| bcontext := bcontext br1; bbody := w' |}.
  split => //; [by rw /Q1 e|]; rw /Q3 /eq_branch /= e; split => //; reflexivity. }
exists (tCase ci (mk_predicate pars u ctx v) c m), (tCase ci (mk_predicate pars u ctx v') c m').
split.
- exact: (redx_case_bodies Σ Γ ci (mk_predicate pars u ctx ret) c brs v m hr1 h1).
- exact: (redx_case_bodies Σ Γ ci (mk_predicate pars u ctx ret1) c brs1 v' m' hr2 h2).
- constructor => //; last exact: cmp_refl.
  split => /=; [|split; [reflexivity|split => //; reflexivity]].
  by apply: All2_same => x; exact: cmp_refl.
Qed.

Lemma joinx_Case_heads Γ pb ci p p' c c' brs brs' :
  All2 (joinx Γ Conv) (pparams p) (pparams p') ->
  cmp_universe_instance (compare_universe Σ Conv) (puinst p) (puinst p') ->
  eq_context_upto_names (pcontext p) (pcontext p') -> preturn p = preturn p' ->
  joinx Γ Conv c c' ->
  All2 (fun br br' => eq_context_upto_names (bcontext br) (bcontext br') ×
    (bbody br = bbody br')) brs brs' ->
  joinx Γ pb (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
move=> /All2_joinx [m [m' [h1 h2 h3]]] hu hctx hret [v [v' [hc1 hc2 cc]]] hb.
exists (tCase ci {| pparams := m; puinst := puinst p; pcontext := pcontext p;
  preturn := preturn p |} v brs).
exists (tCase ci {| pparams := m'; puinst := puinst p'; pcontext := pcontext p';
  preturn := preturn p' |} v' brs').
split; try exact: redx_case_heads.
constructor => //.
- by split => //=; split => //; split => //; rw hret; exact: cmp_refl.
- rw /eq_branches; apply: (All2_impl hb) => br br' [e1 e2].
  by split => //; rw e2; exact: cmp_refl.
Qed.

Lemma pres_fix_context_app Γ (mfix mfix' : mfixpoint term) : #|mfix| = #|mfix'| ->
  All2_fold (fun _ _ => pres_let_bodies) (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix').
Proof.
move=> e.
have h : All2 pres_let_bodies (fix_context mfix) (fix_context mfix').
{ rw /fix_context; apply: All2_rev; rw /mapi.
  have gen : forall n (m m' : mfixpoint term), #|m| = #|m'| ->
    All2 pres_let_bodies
      (mapi_rec (fun i d => vass (dname d) (lift0 i (dtype d))) m n)
      (mapi_rec (fun i d => vass (dname d) (lift0 i (dtype d))) m' n).
  { move=> n m; elim: m n => [|d m ih] n [|d' m'] //= [e'].
    by constructor; [exact: tt|exact: ih]. }
  exact: gen. }
elim: h => [|x y l l' r _ ih] /=; [exact: All2_fold_pres_refl'|by constructor].
Qed.

Lemma joinx_Fix_gen (isfix : bool) Γ pb mfix mfix' idx :
  cumul_mfixpoint (fun Γ t u => joinx Γ Conv t u) Γ mfix mfix' ->
  joinx Γ pb ((if isfix then tFix else tCoFix) mfix idx)
    ((if isfix then tFix else tCoFix) mfix' idx).
Proof.
move=> a; have el := All2_length a.
pose Q1 Δ (d b : def term) := [× dname d = dname b, rarg d = rarg b,
  @redx R Σ Γ (dtype d) (dtype b) & @redx R Σ (Γ ,,, Δ) (dbody d) (dbody b)].
pose Q3 (b b' : def term) := (@compare_term cf Σ (global_ext_constraints Σ) Conv (dtype b) (dtype b') ×
  @compare_term cf Σ (global_ext_constraints Σ) Conv (dbody b) (dbody b') ×
  (rarg b = rarg b') × eq_binder_annot (dname b) (dname b'))%type.
have [m [m' [h1 h2 h3]]] : ∑ m m', [× All2 (Q1 (fix_context mfix)) mfix m,
  All2 (Q1 (fix_context mfix')) mfix' m' & All2 Q3 m m'].
{ apply: (All2_pairs _ _ _ _ _ _ _ a) => d d'.
  move=> [[t [t' [ht1 ht2 ct]]] [[w [w' [hw1 hw2 cw]]] [er en]]].
  exists {| dname := dname d; dtype := t; dbody := w; rarg := rarg d |}.
  exists {| dname := dname d'; dtype := t'; dbody := w'; rarg := rarg d' |}.
  split => //.
  by split => //; exact: (context_pres_let_bodies_redx Σ _ _ _ _
    (pres_fix_context_app Γ mfix mfix' el) hw2). }
exists ((if isfix then tFix else tCoFix) m idx), ((if isfix then tFix else tCoFix) m' idx).
split; try exact: redx_fix_congr_gen.
by case: isfix; constructor.
Qed.

Lemma joinx_Prim Γ pb p p' :
  onPrims (joinx Γ Conv) (compare_universe Σ Conv) p p' -> joinx Γ pb (tPrim p) (tPrim p').
Proof.
case=> [i|f|s|a a' hu hd ht hv]; try exact: joinx_refl.
move: a a' hu hd ht hv => [u ty def vals] [u' ty' def' vals'] /= hu
  [d [d' [hd1 hd2 cd]]] [t [t' [ht1 ht2 ct]]] /All2_joinx [m [m' [h1 h2 h3]]].
exists (tPrim (primArray; primArrayModel {| array_universe := u; array_type := t;
  array_default := d; array_value := m |})).
exists (tPrim (primArray; primArrayModel {| array_universe := u'; array_type := t';
  array_default := d'; array_value := m' |})).
split; try exact: redx_array.
by constructor; constructor.
Qed.

End Join.

(** ** The proof *)

Section CumulWs.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
  (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Lemma joinx_ws Γ pb t u : is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  joinx Σ Γ pb t u -> ws_cumul_pb_x pb Σ Γ t u.
Proof. by move=> hΓ ht hu [v [v' [h1 h2 c]]]; exact: (red_compare_ws_x HR Σ Γ pb t u v v'). Qed.

Lemma joinx_trans Γ pb t u v : is_closed_context Γ -> noevar_ctx Γ ->
  is_open_term Γ t -> is_open_term Γ u -> is_open_term Γ v -> noevar u ->
  joinx Σ Γ pb t u -> joinx Σ Γ pb u v -> joinx Σ Γ pb t v.
Proof.
move=> hΓ hΓe ht hu hv hue h1 h2.
apply: (ws_x_red Σ Γ pb t v HE).
apply: (ws_x_trans_noevar HR Σ Γ pb t u v HE hΓe hue); exact: joinx_ws.
Qed.

Lemma open_erase Γ t : is_open_term Γ t -> is_open_term (erase_ctx Γ) (erase_evars t).
Proof. by rw erase_ctx_length; exact: on_free_vars_erase_evars. Qed.

Lemma closed_erase Γ : is_closed_context Γ -> is_closed_context (erase_ctx Γ).
Proof. exact: on_free_vars_ctx_erase_ctx. Qed.

Lemma forallb_All2_both {A} (Q1 Q2 : A -> A -> Type) (p q r : A -> bool) l m l' :
  All2 Q1 l m -> All2 Q2 m l' -> forallb p l -> forallb q l' ->
  (forall x y z, Q1 x y -> Q2 y z -> p x -> q z -> r y) -> forallb r m.
Proof.
move=> a; elim: a l' => [|x y l0 m0 h1 _ ih] [|z l'] //= a2; inversion a2; subst.
move=> /andP[hx hl] /andP[hz hl'] h; rw (h _ _ _ h1 X hx hz) /=.
exact: ih X0 hl hl' h.
Qed.

Lemma All2_forallb2 {A} (Q : A -> A -> Type) (p q : A -> bool) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  All2 (fun x y => Q x y × p x × q y) l l'.
Proof.
elim=> [|x y l0 l0' h _ ih]; first by constructor.
move=> /= /andP[hx hl] /andP[hy hl'].
by constructor; [exact: (h, (hx, hy))|exact: ih].
Qed.

#[local] Abbreviation E := erase_evars.

(** The image of a derivation by the erasure: its intermediate terms have
    no existential variable, so [joinx] is transitive on them. *)
Lemma cumulx_erase_joinx Γ pb t u : Σ ;;; Γ ⊢ t ≤x[pb] u ->
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  joinx Σ (erase_ctx Γ) pb (E t) (E u).
Proof.
move=> h; apply: (cumulSpecx_rect_all Σ (fun Γ pb t u => is_closed_context Γ ->
  is_open_term Γ t -> is_open_term Γ u -> joinx Σ (erase_ctx Γ) pb (E t) (E u))) h
  => {Γ pb t u}.
- (* Trans *)
  move=> Γ pb t u v _ hu [_ ih1] [_ ih2] hΓ ht hv.
  apply: (joinx_trans _ _ _ (E u)); try exact: open_erase; try exact: closed_erase.
  + exact: noevar_ctx_erase_ctx.
  + exact: noevar_erase_evars.
  + exact: ih1.
  + exact: ih2.
- (* Sym *)
  by move=> Γ pb t u [_ ih] hΓ hu ht; apply: joinx_sym; exact: ih.
- (* Refl *)
  by move=> *; exact: joinx_refl.
- (* Ind *)
  move=> Γ pb i u u' args args' hu a hΓ.
  rw !on_free_vars_mkApps !erase_evars_mkApps /= => hA hB.
  apply: joinx_Ind; first by rw length_map.
  by apply: All2_map_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
- (* Construct *)
  move=> Γ pb i k u u' args args' hu a hΓ.
  rw !on_free_vars_mkApps !erase_evars_mkApps /= => hA hB.
  apply: joinx_Construct; first by rw length_map.
  by apply: All2_map_fb a hA hB _ => x y [_ ih] hx hy; exact: ih.
- (* Sort *)
  by move=> Γ pb s s' h *; apply: joinx_compare; constructor.
- (* Const *)
  by move=> Γ pb c u u' h *; apply: joinx_compare; constructor.
- (* Evar *)
  by move=> *; exact: joinx_refl.
- (* App *)
  move=> Γ pb t t' u u' [_ ih1] [_ ih2] hΓ /= /andP[h1 h2] /andP[h1' h2'].
  by apply: joinx_App; [exact: ih1|exact: ih2].
- (* Lambda *)
  move=> Γ pb na na' ty ty' t t' e [_ ih1] [_ ih2] hΓ /= /andP[hty ht] /andP[hty' ht'].
  apply: joinx_Lambda => //; first exact: ih1.
  have := ih2; rw erase_ctx_snoc; apply.
  + by rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= hty.
  + by rw is_open_term_snoc.
  + by rw is_open_term_snoc.
- (* Prod *)
  move=> Γ pb na na' a a' b b' e [_ ih1] [_ ih2] hΓ /= /andP[ha hb] /andP[ha' hb'].
  apply: joinx_Prod => //; first exact: ih1.
  have := ih2; rw erase_ctx_snoc; apply.
  + by rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= ha.
  + by rw is_open_term_snoc.
  + by rw is_open_term_snoc.
- (* LetIn: through [tLetIn na t ty u'] *)
  move=> Γ pb na na' t t' ty ty' u u' e [_ ih1] [_ ih2] [_ ih3] hΓ
    /= /and3P[ht hty hu] /and3P[ht' hty' hu'].
  have hm : is_open_term Γ (tLetIn na t ty u') by rw /= ht hty.
  apply: (joinx_trans _ _ _ (E (tLetIn na t ty u'))).
  + exact: closed_erase.
  + exact: noevar_ctx_erase_ctx.
  + by apply: (open_erase _ (tLetIn _ _ _ _)) => /=; rw ht hty.
  + exact: open_erase.
  + by apply: (open_erase _ (tLetIn _ _ _ _)) => /=; rw ht' hty'.
  + exact: noevar_erase_evars.
  + apply: joinx_LetIn_body; have := ih3; rw erase_ctx_snoc; apply.
    * exact: on_free_vars_ctx_snoc_def hΓ ht hty.
    * by rw is_open_term_snoc.
    * by rw is_open_term_snoc.
  + by apply: joinx_LetIn_head => //; [exact: ih1|exact: ih2].
- (* Case: through the predicate and branch bodies of the right-hand
     side under the contexts of the left-hand side *)
  move=> Γ pb indn p p' c c' brs brs' [hpar [hu [hctx [_ ihret]]]] [_ ihc] hbrs hΓ hA hB.
  move: (hA) (hB) => /= /and5P[hpA hretA hctxA hcA hbrsA] /and5P[hpB hretB hctxB hcB hbrsB].
  have elc := All2_length hctx.
  have hctxA' := hctxA; rw test_context_k_closed_on_free_vars_ctx in hctxA'.
  have hclp : is_closed_context (Γ ,,, inst_case_predicate_context p) :=
    PCUICOnFreeVarsConv.on_free_vars_ctx_inst_case_context _ _ _ _ _ hpA hctxA' hΓ.
  pose sh (br : branch term) := shiftnP #|bcontext br| (shiftnP #|Γ| xpred0).
  pose Q1 (br b : branch term) := ((bcontext b = bcontext br) ×
    (is_closed_context (Γ ,,, inst_case_branch_context p br) ->
     is_open_term (Γ ,,, inst_case_branch_context p br) (bbody br) ->
     is_open_term (Γ ,,, inst_case_branch_context p br) (bbody b) ->
     @joinx R cf Σ (erase_ctx (Γ ,,, inst_case_branch_context p br)) Conv
       (E (bbody br)) (E (bbody b))) ×
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams p| (bcontext br) ×
    on_free_vars (sh br) (bbody br) × on_free_vars (sh br) (bbody b))%type.
  pose Q2 (b br' : branch term) :=
    (eq_context_upto_names (bcontext b) (bcontext br') × (bbody b = bbody br'))%type.
  have [brs1 [a1 a2]] : ∑ brs1, All2 Q1 brs brs1 × All2 Q2 brs1 brs'.
  { apply: (All2_mid _ _ _ _ _ _ (All2_forallb2 _ _ _ _ _ hbrs hbrsA hbrsB)).
    move=> br br' [[e [_ ih]] [/andP[hc1 hb1] /andP[_ hb2]]].
    exists {| bcontext := bcontext br; bbody := bbody br' |}; split => //=.
    split => //; split => //; split => //; split => //.
    by rw /sh (All2_length e). }
  have hM : is_open_term Γ (tCase indn (set_preturn p (preturn p')) c brs1).
  { rw /= hpA /= elc hretB hctxA hcA /=.
    by elim: a1 {a2} => //= br b l l' [e [_ [h1 [_ h2]]]] _ ->; rw e h1 h2. }
  apply: (joinx_trans _ _ _ (E (tCase indn (set_preturn p (preturn p')) c brs1))).
  + exact: closed_erase.
  + exact: noevar_ctx_erase_ctx.
  + exact: (open_erase _ _ hA).
  + exact: (open_erase _ _ hM).
  + exact: (open_erase _ _ hB).
  + exact: noevar_erase_evars.
  + apply: joinx_Case_bodies => //.
    * have := ihret hclp; rw erase_ctx_app erase_inst_case_predicate_context; apply.
      -- by rw is_open_term_app inst_case_predicate_context_length.
      -- by rw is_open_term_app inst_case_predicate_context_length elc.
    * rw /map_branches; apply: All2_map; apply: (All2_impl a1).
      move=> br b [e [ih [hc [ho1 ho2]]]]; split; first by rw /= e.
      have hc' := hc; rw test_context_k_closed_on_free_vars_ctx in hc'.
      have := ih (PCUICOnFreeVarsConv.on_free_vars_ctx_inst_case_context _ _ _ _ _ hpA hc' hΓ).
      rw erase_ctx_app erase_inst_case_branch_context; apply.
      -- by rw is_open_term_app inst_case_branch_context_length.
      -- by rw is_open_term_app inst_case_branch_context_length.
  + apply: joinx_Case_heads => //=.
    * by apply: All2_map_fb hpar hpA hpB _ => x y [_ ih] hx hy; exact: ih.
    * exact: erase_eq_context_upto_names.
    * exact: ihc.
    * rw /map_branches; apply: All2_map; apply: (All2_impl a2) => b br' [e1 e2].
      by split; [exact: erase_eq_context_upto_names|rw /= e2].
- (* Proj *)
  by move=> Γ pb p c c' [_ ih] hΓ /= hA hB; apply: joinx_Proj; exact: ih.
- (* Fix *)
  move=> Γ pb mfix mfix' idx hm hΓ /= hA hB.
  have el := All2_length hm; rw -el in hB.
  have hcl : is_closed_context (Γ ,,, fix_context mfix).
  { rw on_free_vars_ctx_app hΓ /=; apply: on_free_vars_fix_context; exact: forallb_All. }
  apply: (joinx_Fix_gen _ true); rw /cumul_mfixpoint -erase_fix_context -erase_ctx_app.
  apply: All2_map_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
  split; first exact: ih1.
  split => //=; apply: ih2 => //; by rw is_open_term_app fix_context_length.
- (* CoFix *)
  move=> Γ pb mfix mfix' idx hm hΓ /= hA hB.
  have el := All2_length hm; rw -el in hB.
  have hcl : is_closed_context (Γ ,,, fix_context mfix).
  { rw on_free_vars_ctx_app hΓ /=; apply: on_free_vars_fix_context; exact: forallb_All. }
  apply: (joinx_Fix_gen _ false); rw /cumul_mfixpoint -erase_fix_context -erase_ctx_app.
  apply: All2_map_fb hm hA hB _ => d d' [[_ ih1] [[_ ih2] [er ena]]] /andP[hd1 hd2] /andP[hd1' hd2'].
  split; first exact: ih1.
  split => //=; apply: ih2 => //; by rw is_open_term_app fix_context_length.
- (* Prim *)
  move=> Γ pb p p' hp hΓ /= hA hB; apply: joinx_Prim.
  case: hp hA hB => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /=; try by constructor.
  rw /test_prim /= => /andP[/andP[hv1 hd1] ht1] /andP[/andP[hv2 hd2] ht2].
  constructor => //=; [exact: ihd|exact: iht|].
  by apply: All2_map_fb hv hv1 hv2 _ => x y [_ ih] hx hy; exact: ih.
- (* beta *)
  move=> Γ pb na t b a *; rw /subst1 erase_evars_subst /=.
  by apply: joinx_red; apply: rt_step; apply: red1x_red1; exact: red_beta.
- (* zeta *)
  move=> Γ pb na b t b' *; rw /subst1 erase_evars_subst /=.
  by apply: joinx_red; apply: rt_step; apply: red1x_red1; exact: red_zeta.
- (* rel *)
  move=> Γ pb i body hb *; rw erase_evars_lift /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_rel.
  rw nth_error_erase_ctx; case: (nth_error Γ i) hb => [d|] //= [hd].
  by rw /map_decl /= hd.
- (* iota *)
  move=> Γ pb ci c u args p brs br hbr hn *; rw /= erase_evars_mkApps erase_iota_red /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_iota.
  + by rw /map_branches nth_error_map hbr.
  + by rw length_map hn /= context_assumptions_erase_ctx.
- (* fix *)
  move=> Γ pb mfix idx args narg fn hf hc *; rw !erase_evars_mkApps /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_fix.
  + exact: erase_unfold_fix hf.
  + exact: erase_is_constructor.
- (* cofix_case *)
  move=> Γ pb ip p mfix idx args narg fn brs hf *; rw /= !erase_evars_mkApps /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_cofix_case.
  exact: erase_unfold_cofix hf.
- (* cofix_proj *)
  move=> Γ pb p mfix idx args narg fn hf *; rw /= !erase_evars_mkApps /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_cofix_proj.
  exact: erase_unfold_cofix hf.
- (* delta *)
  move=> Γ pb c decl body hd u hb *; rw /= erase_evars_noevar.
  + by rw noevar_subst_instance; exact: (wf_noevar_env c decl body hd hb).
  + by apply: joinx_red; apply: rt_step; apply: red1x_red1; exact: red_delta hd _ hb.
- (* proj *)
  move=> Γ pb p args u arg h *; rw /= erase_evars_mkApps /=.
  apply: joinx_red; apply: rt_step; apply: red1x_red1; apply: red_proj.
  by rw nth_error_map h.
- (* rule step *)
  by move=> Γ pb t u h *; apply: joinx_red; apply: rt_step; apply: red1x_rew; exact: (rr_erase HR).
Qed.

End CumulWs.

(** The former hypothesis [rmb_cumul_ws], from the
    rule conditions (with [rr_erase], necessary). *)
Lemma rmb_cumul_ws_proof `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
  rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  noevar_ctx Γ -> noevar t -> noevar u ->
  Σ ;;; Γ ⊢ t ≤x[pb] u -> ws_cumul_pb_x pb Σ Γ t u.
Proof.
move=> HE hΓ ht hu hΓe hte hue h.
apply: (joinx_ws HR Σ) => //.
have := @cumulx_erase_joinx R cf HR Σ wfΣ HE Γ pb t u h hΓ ht hu.
by rw (erase_ctx_noevar _ hΓe) (erase_evars_noevar _ hte) (erase_evars_noevar _ hue).
Qed.
