(** * Eta postponement with auxiliary rules: virtual reducts

    An auxiliary step [f a ⇝ λy. r] ([EtaDefs.eta_rule]) of the erased
    term [N] has no counterpart in the extended reduction of the typed
    term [T]: [f a] is a partial application, stuck. The proof of
    [postpone_prod_gen_proof] (EtaPostponeGenFinal.v) keeps a virtual
    term [M̃] with [px N M̃] ([EtaPostponeBase.px]) and [vr Σ Γ T M̃]:
    [M̃] is a "virtual reduct" of [T].

    [vr Σ Δ M M̃], for [M] in the context [Δ], says that a reduct [M0] of
    [M] ([Δ ⊢ M ⇝x* M0]) has the same top node as [M̃], with children
    related by [vr] in the contexts extended by the binders of [M0]
    ([vr_c]); or that a reduct [m] of [M] has an auxiliary rule and
    [M̃ = λy. r̃] with [r̃] related to a reduct of [m y] ([vr_reg], a
    region). [M] is never reduced as a whole: each node records its own
    reduction. Hence the contexts of the children of a node (the
    let-bodies and case parameters of [M0]) never change when the virtual
    term [M̃] is reduced, and the chains [m y ⇝x* r'] of the regions,
    which may unfold their let-bound variables, never go stale: a step
    of [M̃] in a let-body [d̃] only changes the reduct of the body [d0] of
    [M0] recorded at that child. A redex of [M̃] whose children are
    related through reductions of [M0]'s children is simulated by first
    gathering these reductions in [M0], then firing the redex
    (EtaPostponeGenSimHead.v).

    [cvr Σ Δ Δ']: [Δ'], the context of [M̃], has the declarations of [Δ]
    with related let-bodies. Auxiliary steps are lifted to [M̃] by the
    parallel replacements [radd] of subterms [m] by [λ^j. r̃] ([raddh]);
    [pa] are the parallel auxiliary steps of [N]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules EtaDefs EtaBasic EtaPostponeBase.
From VMC.Spec Require EtaCRMin EtaCRSim.
Import ListNotations.

Set Default Goal Selector "!".

(** The declaration of the variable of a region, on the side of [M]. *)
Definition vdom : context_decl := vass eta_ann eta_dom.

Section Virtual.
Context `{R : rew_rules}.

(** One congruence layer: the children of a node of [M0] in [Δ] extended
    by the binders of [M0]. *)
Inductive vrc (P : context -> term -> term -> Type) (Δ : context) : term -> term -> Type :=
| vrc_rel n : vrc P Δ (tRel n) (tRel n)
| vrc_var i : vrc P Δ (tVar i) (tVar i)
| vrc_evar ev l l' : All2 (P Δ) l l' -> vrc P Δ (tEvar ev l) (tEvar ev l')
| vrc_sort s : vrc P Δ (tSort s) (tSort s)
| vrc_prod na A A' B B' :
    P Δ A A' -> P (Δ ,, vass na A) B B' -> vrc P Δ (tProd na A B) (tProd na A' B')
| vrc_lambda na A A' b b' :
    P Δ A A' -> P (Δ ,, vass na A) b b' -> vrc P Δ (tLambda na A b) (tLambda na A' b')
| vrc_letin na d d' A A' b b' :
    P Δ d d' -> P Δ A A' -> P (Δ ,, vdef na d A) b b' ->
    vrc P Δ (tLetIn na d A b) (tLetIn na d' A' b')
| vrc_app f f' a a' : P Δ f f' -> P Δ a a' -> vrc P Δ (tApp f a) (tApp f' a')
| vrc_const kn ui : vrc P Δ (tConst kn ui) (tConst kn ui)
| vrc_indc i ui : vrc P Δ (tInd i ui) (tInd i ui)
| vrc_construct i k ui : vrc P Δ (tConstruct i k ui) (tConstruct i k ui)
| vrc_case ci p p' c c' brs brs' :
    All2 (P Δ) p.(pparams) p'.(pparams) ->
    p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
    P (Δ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn) ->
    P Δ c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) ×
      P (Δ ,,, inst_case_branch_context p br) br.(bbody) br'.(bbody)) brs brs' ->
    vrc P Δ (tCase ci p c brs) (tCase ci p' c' brs')
| vrc_proj pr c c' : P Δ c c' -> vrc P Δ (tProj pr c) (tProj pr c')
| vrc_fix mfix mfix' idx :
    All2 (fun d d' => P Δ d.(dtype) d'.(dtype) ×
      P (Δ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    vrc P Δ (tFix mfix idx) (tFix mfix' idx)
| vrc_cofix mfix mfix' idx :
    All2 (fun d d' => P Δ d.(dtype) d'.(dtype) ×
      P (Δ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    vrc P Δ (tCoFix mfix idx) (tCoFix mfix' idx)
| vrc_prim p p' : onPrims (P Δ) eq p p' -> vrc P Δ (tPrim p) (tPrim p').

Inductive vr (Σ : global_env) : context -> term -> term -> Type :=
| vr_reg Δ M m u r' r :
    Σ ;;; Δ |- M ⇝x* m -> eta_rule Σ m u ->
    Σ ;;; Δ ,, vdom |- tApp (lift0 1 m) (tRel 0) ⇝x* r' ->
    vr Σ (Δ ,, vdom) r' r ->
    vr Σ Δ M (tLambda eta_ann eta_dom r)
| vr_c Δ M M0 M1 : Σ ;;; Δ |- M ⇝x* M0 -> vrc (vr Σ) Δ M0 M1 -> vr Σ Δ M M1.

(** ** Maps and induction *)

Definition vrc_map {P Q : context -> term -> term -> Type}
    (h : forall Δ x y, P Δ x y -> Q Δ x y) {Δ k m} (c : vrc P Δ k m) : vrc Q Δ k m :=
  match c with
  | vrc_rel n => vrc_rel _ _ n
  | vrc_var i => vrc_var _ _ i
  | vrc_evar ev l l' a => vrc_evar _ _ ev l l' (All2_mapr (h _) a)
  | vrc_sort s => vrc_sort _ _ s
  | vrc_prod na A A' B B' h1 h2 => vrc_prod _ _ na A A' B B' (h _ _ _ h1) (h _ _ _ h2)
  | vrc_lambda na A A' b b' h1 h2 => vrc_lambda _ _ na A A' b b' (h _ _ _ h1) (h _ _ _ h2)
  | vrc_letin na d d' A A' b b' h1 h2 h3 =>
      vrc_letin _ _ na d d' A A' b b' (h _ _ _ h1) (h _ _ _ h2) (h _ _ _ h3)
  | vrc_app f f' a a' h1 h2 => vrc_app _ _ f f' a a' (h _ _ _ h1) (h _ _ _ h2)
  | vrc_const kn ui => vrc_const _ _ kn ui
  | vrc_indc i ui => vrc_indc _ _ i ui
  | vrc_construct i k ui => vrc_construct _ _ i k ui
  | vrc_case ci p p' c c' brs brs' hpar hu hctx hret hc hbrs =>
      vrc_case _ _ ci p p' c c' brs brs' (All2_mapr (h _) hpar) hu hctx (h _ _ _ hret) (h _ _ _ hc)
        (All2_mapr (fun br br' (x : _ × _) => (x.1, h _ _ _ x.2)) hbrs)
  | vrc_proj pr c c' h1 => vrc_proj _ _ pr c c' (h _ _ _ h1)
  | vrc_fix mfix mfix' idx a =>
      vrc_fix _ _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) => (h _ _ _ x.1, (h _ _ _ x.2.1, x.2.2))) a)
  | vrc_cofix mfix mfix' idx a =>
      vrc_cofix _ _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) => (h _ _ _ x.1, (h _ _ _ x.2.1, x.2.2))) a)
  | vrc_prim p p' o => vrc_prim _ _ p p' (onPrims_mapr (h _) o)
  end.

Section Ind.
Context (Σ : global_env) (Q : context -> term -> term -> Type).
Hypothesis Hreg : forall Δ M m u r' r, Σ ;;; Δ |- M ⇝x* m -> eta_rule Σ m u ->
  Σ ;;; Δ ,, vdom |- tApp (lift0 1 m) (tRel 0) ⇝x* r' ->
  vr Σ (Δ ,, vdom) r' r -> Q (Δ ,, vdom) r' r -> Q Δ M (tLambda eta_ann eta_dom r).
Hypothesis Hc : forall Δ M M0 M1, Σ ;;; Δ |- M ⇝x* M0 ->
  vrc (fun Δ x y => vr Σ Δ x y × Q Δ x y) Δ M0 M1 -> Q Δ M M1.

Fixpoint vr_rect_all Δ k m (h : vr Σ Δ k m) {struct h} : Q Δ k m :=
  match h with
  | vr_reg Δ M m u r' r hM ha hr h1 => Hreg Δ M m u r' r hM ha hr h1 (vr_rect_all _ _ _ h1)
  | vr_c Δ M M0 M1 hM c => Hc Δ M M0 M1 hM (vrc_map (fun Δ x y h => (h, vr_rect_all Δ x y h)) c)
  end.

End Ind.

(** The contexts of [M] and [M̃]: the same declarations, with related
    bodies. *)
Definition cvr (Σ : global_env) (Δ Δ' : context) : Type :=
  All2_fold (fun Γ Γ' d d' => match decl_body d, decl_body d' with
    | Some b, Some b' => vr Σ Γ b b'
    | None, None => True
    | _, _ => False
    end) Δ Δ'.

(** Contexts extending [Δ] (that of [M]) by the same declarations, with
    related bodies. *)
Definition cvr_ext (Σ : global_env) (Δ C C' : context) : Type :=
  All2_fold (fun Γ Γ' d d' => match decl_body d, decl_body d' with
    | Some b, Some b' => vr Σ (Δ ,,, Γ) b b'
    | None, None => True
    | _, _ => False
    end) C C'.

Lemma cvr_app Σ Δ Δ' C C' : cvr Σ Δ Δ' -> cvr_ext Σ Δ C C' -> cvr Σ (Δ ,,, C) (Δ' ,,, C').
Proof. by move=> h; elim=> [|d d' Γ Γ' _ ih hd] //=; constructor. Qed.

(** ** Reflexivity; [M] may be reduced *)

Lemma vr_refl Σ Δ t : vr Σ Δ t t.
Proof.
  have r0 : forall Δ t, Σ ;;; Δ |- t ⇝x* t by move=> *; exact: rt_refl.
  elim/term_forall_list_ind: t Δ => /=; try by move=> *; apply: vr_c (r0 _ _) _; constructor.
  - move=> n l h Δ; apply: vr_c (r0 _ _) _; constructor.
    by elim: h => *; constructor.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs Δ; apply: vr_c (r0 _ _) _; apply: vrc_case => //.
    + by elim: hpar => *; constructor.
    + by elim: hbrs => // br brs' [_ h] _ ih; constructor.
  - move=> m n h Δ; apply: vr_c (r0 _ _) _; constructor; move: (Δ ,,, fix_context m) => Δ'.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> m n h Δ; apply: vr_c (r0 _ _) _; constructor; move: (Δ ,,, fix_context m) => Δ'.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> [? []] /= x h Δ; apply: vr_c (r0 _ _) _; constructor; try by constructor.
    move: h => [h1 [h2 h3]]; constructor => //.
    by elim: h3 => *; constructor.
Qed.

Lemma cvr_refl Σ Δ : cvr Σ Δ Δ.
Proof.
  elim: Δ => [|d Δ ih]; constructor => //.
  by case: (decl_body d) => // b; exact: vr_refl.
Qed.

Lemma vr_redx_l Σ Δ M M' M1 : Σ ;;; Δ |- M ⇝x* M' -> vr Σ Δ M' M1 -> vr Σ Δ M M1.
Proof.
  move=> h hv; case: hv h => {Δ M' M1}.
  - move=> Δ M' m u r' r hM ha hr hv h; apply: vr_reg ha hr hv; exact: rt_trans h hM.
  - by move=> Δ M' M0 M1 hM c h; apply: vr_c c; exact: rt_trans h hM.
Qed.

(** ** Auxiliary steps, parallel replacements *)

(** [t] has an auxiliary rule: [t #j-1 … #0] is a rule redex, [j > 0]. *)
Definition auxh (Σ : global_env) (t u : term) : Type :=
  ∑ j r, [× 0 < j, rew_step Σ (mkApps (lift0 j t) (EtaCRMin.rels j)) r &
    u = EtaCRMin.lams j r].

Lemma auxh_eta_rule Σ t u : auxh Σ t u -> eta_rule Σ t u.
Proof.
  move=> [j [r [hj h ->]]]; elim: j t r hj h => [|j ih] t r hj; first lia.
  case: j ih hj => [|j] ih _ h.
  - exact: er_rule.
  - apply: er_eta; apply: ih; first lia.
    by rw -EtaCRSim.lift_rels_succ.
Qed.

(** Parallel steps of a relation [H] at the head of subterms, shaped as
    [RewRules.prew], but without steps inside a redex. *)
Inductive ppar (H : term -> term -> Type) : term -> term -> Type :=
| ppar_head t u : H t u -> ppar H t u
| ppar_rel n : ppar H (tRel n) (tRel n)
| ppar_var i : ppar H (tVar i) (tVar i)
| ppar_evar ev l : ppar H (tEvar ev l) (tEvar ev l)
| ppar_sort s : ppar H (tSort s) (tSort s)
| ppar_prod na A A' B B' :
    ppar H A A' -> ppar H B B' -> ppar H (tProd na A B) (tProd na A' B')
| ppar_lambda na A A' b b' :
    ppar H A A' -> ppar H b b' -> ppar H (tLambda na A b) (tLambda na A' b')
| ppar_letin na d d' A A' b b' :
    ppar H d d' -> ppar H A A' -> ppar H b b' ->
    ppar H (tLetIn na d A b) (tLetIn na d' A' b')
| ppar_app f f' a a' :
    ppar H f f' -> ppar H a a' -> ppar H (tApp f a) (tApp f' a')
| ppar_const kn ui : ppar H (tConst kn ui) (tConst kn ui)
| ppar_inductive i ui : ppar H (tInd i ui) (tInd i ui)
| ppar_construct i k ui : ppar H (tConstruct i k ui) (tConstruct i k ui)
| ppar_case ci p p' c c' brs brs' :
    All2 (ppar H) p.(pparams) p'.(pparams) ->
    p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
    ppar H p.(preturn) p'.(preturn) ->
    ppar H c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × ppar H br.(bbody) br'.(bbody))
      brs brs' ->
    ppar H (tCase ci p c brs) (tCase ci p' c' brs')
| ppar_proj p c c' : ppar H c c' -> ppar H (tProj p c) (tProj p c')
| ppar_fix mfix mfix' idx :
    All2 (fun d d' => ppar H d.(dtype) d'.(dtype) × ppar H d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    ppar H (tFix mfix idx) (tFix mfix' idx)
| ppar_cofix mfix mfix' idx :
    All2 (fun d d' => ppar H d.(dtype) d'.(dtype) × ppar H d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    ppar H (tCoFix mfix idx) (tCoFix mfix' idx)
| ppar_prim p p' : onPrims (ppar H) eq p p' -> ppar H (tPrim p) (tPrim p').

(** The replacement of a subterm [m] by [λ^j. r] when [m #j-1 … #0 ⇝ r]. *)
Definition raddh (Σ : global_env) (m u : term) : Type :=
  ∑ j r, [× 0 < j, rew_step Σ (mkApps (lift0 j m) (EtaCRMin.rels j)) r &
    u = EtaCRMin.lams j r].

Definition radd (Σ : global_env) := ppar (raddh Σ).

(** Auxiliary steps of [N], in parallel. *)
Definition pa (Σ : global_env) := ppar (auxh Σ).

End Virtual.
