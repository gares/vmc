(** * Injectivity and discrimination of type heads, without typing

    Proofs of the fields of the former hypothesis record [rew_meta_base] about the type
    heads (products, applied inductive types, sorts, applied primitive
    types) under [ws_cumul_pb_x], as MetaRocq's [PCUICConversion]
    ([ws_cumul_pb_Prod_l_inv], [ws_cumul_pb_Prod_Prod_inv],
    [ws_cumul_pb_Ind_l_inv], ..., [invert_cumul_prod_ind],
    [invert_cumul_prim_type_ind]): the two sides have common reducts up
    to [compare_term] ([RewMetaRed.ws_x_red]), a type head only reduces
    to a type head of the same kind ([RewMetaRed.invert_redx_prod], ...),
    and [compare_term] relates heads of the same kind
    ([RewMetaRed.eq_napp_prod_l], ...). No confluence is needed
    ([ws_x_red] holds by definition of [ws_cumul_pb_x]), hence no
    [noevar] premise. The codomain of a product
    reduces under the reduced domain
    ([RewMetaRed.context_pres_let_bodies_redx]).

    ** Correction to [rmb_prim_type_ind]

    The field's premise, "no rule step from [prim_type p cst]", is too
    weak for arrays: [prim_type] of an array is [tApp (tConst cst [u]) A],
    and a rule rewriting the symbol alone, [cst@{u} ⇝ tInd list [u]],
    satisfies [rew_rules_ok] (the arity of [cst] is then 0) and the
    premise, while [cst@{u} A ⇝ list@{u} A] is an applied inductive type;
    likewise a rule [cst@{u} nat ⇝ list nat] with [A := (fun x => x) nat].
    [prim_type_ind_x] takes the premise in the form of the type heads of
    [EtaInv.prim_type_const]: no rule rewrites the symbol, at any
    universe instance and with any arguments. For the integer, float and
    string tags ([prim_type p cst = tConst cst []]) the field's premise
    is enough ([prim_type_ind_x_nonarray]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICRedTypeIrrelevance PCUICGlobalEnv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewPar RewParConfl RewCommute RewConfluence RewMetaRed.
Import ListNotations.

Set Default Goal Selector "!".


Section Inj.
Context `{R : rew_rules} {cf : checker_flags}.
Variable (HR : rew_rules_ok R).


Lemma open_prod_inv (Γ : context) na A B :
  is_open_term Γ (tProd na A B) -> is_open_term Γ A × is_open_term (Γ ,, vass na A) B.
Proof. by rw /= shiftnP_add => /andP[h1 h2]; split. Qed.

Lemma open_mkApps_inv (Γ : context) f args :
  is_open_term Γ (mkApps f args) -> forallb (is_open_term Γ) args.
Proof. by rw on_free_vars_mkApps => /andP[]. Qed.

Lemma All2_red_compare_ws (Σ : global_env_ext) {wfΣ : wf Σ} Γ l l1 l2 :
  is_closed_context Γ -> forallb (is_open_term Γ) l -> forallb (is_open_term Γ) l2 ->
  All2 (redx Σ Γ) l l1 -> All2 (compare_term Σ (global_ext_constraints Σ) Conv) l1 l2 ->
  All2 (ws_cumul_pb_x Conv Σ Γ) l l2.
Proof.
move=> hΓ + + h; elim: h l2 => {l l1} [|x y l l1 r _ ih] l2 ho ho2 h2.
- by inversion h2; constructor.
- inversion h2 as [|? z ? l3 hc h2']; subst.
  move: ho ho2 => /= /andP[hx ho] /andP[hz ho2].
  constructor; last exact: ih.

  exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv x z y z hΓ hx hz r (rt_refl _ _) hc).
Qed.

Lemma All2_compare_red_ws (Σ : global_env_ext) {wfΣ : wf Σ} Γ l l1 l2 :
  is_closed_context Γ -> forallb (is_open_term Γ) l -> forallb (is_open_term Γ) l2 ->
  All2 (redx Σ Γ) l l1 -> All2 (compare_term Σ (global_ext_constraints Σ) Conv) l2 l1 ->
  All2 (ws_cumul_pb_x Conv Σ Γ) l2 l.
Proof.
move=> hΓ + + h; elim: h l2 => {l l1} [|x y l l1 r _ ih] l2 ho ho2 h2.
- by inversion h2; constructor.
- inversion h2 as [|z ? l3 ? hc h2']; subst.
  move: ho ho2 => /= /andP[hx ho] /andP[hz ho2].
  constructor; last exact: ih.
  exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv z x z y hΓ hz hx (rt_refl _ _) r hc).
Qed.

(** [rmb_Prod_l_inv] *)
Lemma Prod_l_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) T ->
    ∑ na' A' B', [× Σ ;;; Γ |- T ⇝x* tProd na' A' B', eq_binder_annot na na',
      ws_cumul_pb_x Conv Σ Γ A A' & ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B'].
Proof.
move=> hE h.
have [hΓ hP hT] := ws_open _ _ _ _ _ h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [A1 [B1 [? hA hB]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v hE hv; subst v.
have ov' := redx_open HR Σ (wfΣ := wfΣ) Γ T v' hΓ hT hv'.
have [na' [A2 [B2 [? hn hcA hcB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ hc; subst v'.
have [hA0 hB0] := open_prod_inv _ _ _ _ hP.
have [hA2 hB2] := open_prod_inv _ _ _ _ ov'.
exists na', A2, B2; split => //.
- exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv A A2 A1 A2 hΓ hA0 hA2 hA (rt_refl _ _) hcA).
- apply: (red_compare_ws_x HR Σ (wfΣ := wfΣ) (Γ ,, vass na A) pb B B2 B1 B2 _ hB0 hB2 hB
    (rt_refl _ _) hcB).
  exact: on_free_vars_ctx_snoc_ass.
Qed.

(** [rmb_Prod_r_inv] *)
Lemma Prod_r_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ T (tProd na A B) ->
    ∑ na' A' B', [× Σ ;;; Γ |- T ⇝x* tProd na' A' B', eq_binder_annot na na',
      ws_cumul_pb_x Conv Σ Γ A' A & ws_cumul_pb_x pb Σ (Γ ,, vass na A) B' B].
Proof.
move=> hE h.
have [hΓ hT hP] := ws_open _ _ _ _ _ h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [A1 [B1 [? hA hB]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v' hE hv'; subst v'.
have ov := redx_open HR Σ (wfΣ := wfΣ) Γ T v hΓ hT hv.
have [na' [A2 [B2 [? hn hcA hcB]]]] := eq_napp_prod_r _ _ _ _ _ _ _ _ _ hc; subst v.
have [hA0 hB0] := open_prod_inv _ _ _ _ hP.
have [hA2 hB2] := open_prod_inv _ _ _ _ ov.
exists na', A2, B2; split => //.
- exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv A2 A A2 A1 hΓ hA2 hA0 (rt_refl _ _) hA hcA).
- apply: (red_compare_ws_x HR Σ (wfΣ := wfΣ) (Γ ,, vass na A) pb B2 B B2 B1 _ hB2 hB0
    (rt_refl _ _) hB hcB).
  exact: on_free_vars_ctx_snoc_ass.
Qed.

(** [rmb_Prod_Prod_inv] *)
Lemma Prod_Prod_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na na' A A' B B' :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (tProd na' A' B') ->
    [× eq_binder_annot na na', ws_cumul_pb_x Conv Σ Γ A A' &
      ws_cumul_pb_x pb Σ (Γ ,, vass na' A') B B'].
Proof.
move=> hE h.
have [hΓ hP hP'] := ws_open _ _ _ _ _ h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [A1 [B1 [? hA hB]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v hE hv; subst v.
have [A2 [B2 [? hA' hB']]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na' A' B' v' hE hv';
  subst v'.
have [na2 [A3 [B3 [[<- <- <-] hn hcA hcB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ hc.
have [hA0 hB0] := open_prod_inv _ _ _ _ hP.
have [hA0' hB0'] := open_prod_inv _ _ _ _ hP'.
split => //.
- exact: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ Conv A A' A1 A2 hΓ hA0 hA0' hA hA' hcA).
- apply: (red_compare_ws_x HR Σ (wfΣ := wfΣ) (Γ ,, vass na' A') pb B B' B1 B2 _ hB0 hB0'
    (redx_vass_irr _ _ _ _ _ _ _ _ hB) hB' hcB).
  exact: on_free_vars_ctx_snoc_ass.
Qed.

(** [rmb_Ind_l_inv] *)
Lemma Ind_l_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb ind u args T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) T ->
    ∑ u' args', [× Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') args',
      cumul_Ind_univ Σ pb ind #|args| u u' &
      All2 (ws_cumul_pb_x Conv Σ Γ) args args'].
Proof.
move=> hE h.
have [hΓ hI hT] := ws_open _ _ _ _ _ h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [args1 [? ha]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v hE hv; subst v.
have ov' := redx_open HR Σ (wfΣ := wfΣ) Γ T v' hΓ hT hv'.
have [u' [args2 [? hu hargs]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ hc; subst v'.
exists u', args2; split => //.
- by rw /cumul_Ind_univ (All2_length ha).
- exact: (All2_red_compare_ws Σ (wfΣ := wfΣ) Γ args args1 args2 hΓ (open_mkApps_inv _ _ _ hI)
    (open_mkApps_inv _ _ _ ov') ha hargs).
Qed.

(** [rmb_Ind_r_inv] *)
Lemma Ind_r_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb ind u args T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ T (mkApps (tInd ind u) args) ->
    ∑ u' args', [× Σ ;;; Γ |- T ⇝x* mkApps (tInd ind u') args',
      cumul_Ind_univ Σ pb ind #|args| u' u &
      All2 (ws_cumul_pb_x Conv Σ Γ) args' args].
Proof.
move=> hE h.
have [hΓ hT hI] := ws_open _ _ _ _ _ h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [args1 [? ha]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v' hE hv';
  subst v'.
have ov := redx_open HR Σ (wfΣ := wfΣ) Γ T v hΓ hT hv.
have [u' [args2 [? hu hargs]]] := eq_mkApps_ind_r _ _ _ _ _ _ _ _ hc; subst v.
exists u', args2; split => //.
- by rw /cumul_Ind_univ (All2_length ha).
- exact: (All2_compare_red_ws Σ (wfΣ := wfΣ) Γ args args1 args2 hΓ (open_mkApps_inv _ _ _ hI)
    (open_mkApps_inv _ _ _ ov) ha hargs).
Qed.

(** [rmb_Sort_l_inv] *)
Lemma Sort_l_inv_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s T :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) T ->
    ∑ s', (Σ ;;; Γ |- T ⇝x* tSort s') × compare_sort Σ pb s s'.
Proof.
move=> hE h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
rw (invert_redx_sort HR Σ (wfΣ := wfΣ) Γ s v hE hv) in hc.
have [s' [? hs]] := eq_napp_sort_l _ _ _ _ _ _ _ hc; subst v'.
by exists s'.
Qed.

(** ** Discriminations *)

(** [rmb_prod_ind] *)
Lemma prod_ind_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tProd na A B) (mkApps (tInd ind u) args) -> False.
Proof.
move=> hE h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [A1 [B1 [? _ _]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v hE hv; subst v.
have [args1 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v' hE hv';
  subst v'.
have [u' [args2 [E _ _]]] := eq_mkApps_ind_r _ _ _ _ _ _ _ _ hc.
exact: mkApps_tInd_not_prod (esym E).
Qed.

(** [rmb_ind_prod] *)
Lemma ind_prod_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb na A B ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (mkApps (tInd ind u) args) (tProd na A B) -> False.
Proof.
move=> hE h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [args1 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v hE hv; subst v.
have [A1 [B1 [? _ _]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v' hE hv'; subst v'.
have [u' [args2 [E _ _]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ hc.
exact: mkApps_tInd_not_prod (esym E).
Qed.

(** [rmb_sort_prod] *)
Lemma sort_prod_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s na A B :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) (tProd na A B) -> False.
Proof.
move=> hE h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
rw (invert_redx_sort HR Σ (wfΣ := wfΣ) Γ s v hE hv) in hc.
have [A1 [B1 [? _ _]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v' hE hv'; subst v'.
by have [s' [E _]] := eq_napp_sort_l _ _ _ _ _ _ _ hc.
Qed.

(** [rmb_sort_ind] *)
Lemma sort_ind_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb s ind u args :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ (tSort s) (mkApps (tInd ind u) args) -> False.
Proof.
move=> hE h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
rw (invert_redx_sort HR Σ (wfΣ := wfΣ) Γ s v hE hv) in hc.
have [args1 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v' hE hv';
  subst v'.
have [u' [args2 [E _ _]]] := eq_mkApps_ind_r _ _ _ _ _ _ _ _ hc.
exact: mkApps_tInd_not_sort (esym E).
Qed.

(** ** Primitive types *)

Lemma prim_type_mkApps p cst : ∑ ui args, prim_type p cst = mkApps (tConst cst ui) args.
Proof.
case: p => t m; case: m => [i|f|s|a].
- by exists [], []; simp prim_type.
- by exists [], []; simp prim_type.
- by exists [], []; simp prim_type.
- by exists [array_universe a], [array_type a]; simp prim_type.
Qed.

Lemma primitive_invariants_no_body (Σ : global_env) {wfΣ : wf Σ} cst cdecl tag :
  declared_constant Σ cst cdecl -> primitive_invariants tag cdecl -> no_body Σ cst.
Proof.
move=> hd hinv cb hcb.
have e := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
  (declared_constant_to_gen (wfΣ := wfΣ) hcb); subst cb.
by case: tag hinv => [] [].
Qed.

(** An applied symbol without body that no rule rewrites is not
    convertible to an applied inductive type (MetaRocq's
    [invert_cumul_axiom_ind]). *)
Lemma axiom_ind_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb kn ui args0 ind u args :
    rew_env Σ -> no_body Σ kn ->
    (forall ui' args' u', rew_step Σ (mkApps (tConst kn ui') args') u' -> False) ->
    ws_cumul_pb_x pb Σ Γ (mkApps (tConst kn ui) args0) (mkApps (tInd ind u) args) -> False.
Proof.
move=> hE hb hn h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [args1 [? _]] := invert_redx_axiom HR Σ Γ kn ui args0 v hE hb hn hv; subst v.
have [args2 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v' hE hv';
  subst v'.
have [u' [args3 [E _ _]]] := eq_mkApps_ind_r _ _ _ _ _ _ _ _ hc.
exact: mkApps_tInd_not_tConst (esym E).
Qed.

(** [rmb_prim_type_ind], with the premise on the symbol (see the header). *)
Lemma prim_type_ind_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb cst cdecl p ind u args :
    rew_env Σ -> declared_constant Σ cst cdecl -> primitive_invariants (prim_val_tag p) cdecl ->
    (forall ui args' u', rew_step Σ (mkApps (tConst cst ui) args') u' -> False) ->
    ws_cumul_pb_x pb Σ Γ (prim_type p cst) (mkApps (tInd ind u) args) -> False.
Proof.
move=> hE hd hinv hn.
have [ui [args0 ->]] := prim_type_mkApps p cst.
exact: (axiom_ind_x Σ (wfΣ := wfΣ) Γ pb cst ui args0 ind u args hE
  (primitive_invariants_no_body Σ (wfΣ := wfΣ) _ _ _ hd hinv) hn).
Qed.

(** A symbol without body, not applied, that no rule rewrites is only
    reduced to itself. *)
Lemma redx_const_inv (Σ : global_env) Γ kn ui T :
  rew_env Σ -> no_body Σ kn -> (forall u', rew_step Σ (tConst kn ui) u' -> False) ->
  Σ ;;; Γ |- tConst kn ui ⇝x* T -> T = tConst kn ui.
Proof.
move=> hE hb hn h; move E: (tConst kn ui) h => t0 h.
elim: h E => {t0 T} [x y r|x|x y z _ ih1 _ ih2] E; subst x => //.
- case/red1x_red1_rew1: r => r.
  + have [l' [_ ho]] := red1_mkApps_tConst Σ Γ kn ui [] y hb r.
    by inversion ho.
  + by case/prew_tConst_inv: (rew1_prew HR Σ Γ _ _ hE r) => // /hn.
- by move: (ih1 erefl) => Ey; subst y; exact: ih2.
Qed.

(** The field's statement holds for the non-array tags. *)
Lemma prim_type_ind_x_nonarray (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb cst cdecl p ind u args :
    prim_val_tag p <> primArray ->
    rew_env Σ -> declared_constant Σ cst cdecl -> primitive_invariants (prim_val_tag p) cdecl ->
    (forall u', rew_step Σ (prim_type p cst) u' -> False) ->
    ws_cumul_pb_x pb Σ Γ (prim_type p cst) (mkApps (tInd ind u) args) -> False.
Proof.
move=> hna hE hd hinv hn h.
have hb := primitive_invariants_no_body Σ (wfΣ := wfΣ) _ _ _ hd hinv.
have ep : prim_type p cst = tConst cst [].
{ by case: p hna {hn hinv h} => t m; case: m => [i|f|s|a] //=; simp prim_type. }
rw ep in hn h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
rw (redx_const_inv Σ Γ cst [] v hE hb hn hv) in hc.
have [args1 [? _]] := invert_redx_mkApps_tInd HR Σ (wfΣ := wfΣ) Γ ind u args v' hE hv';
  subst v'.
have [u' [args2 [E _ _]]] := eq_mkApps_ind_r _ _ _ _ _ _ _ _ hc.
exact: (mkApps_tInd_not_tConst ind u' args2 cst [] []) (esym E).
Qed.

End Inj.
