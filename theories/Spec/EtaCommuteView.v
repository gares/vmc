(** * Eta commutation (1): one-level view of the extended reduction

    A step of [RewRules.red1x] is a head step of MetaRocq ([head1]: the
    nine non-congruence constructors of [red1]), a rule step at the root,
    a step inside the arguments of an existential variable, or a step
    under one [PCUICPosition] stack frame ([fill_hole]). The induction
    principle [red1x_rect_se] has one case for each; the view [red1x_view]
    is its non-recursive form. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICReduction PCUICPosition PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules.
Import ListNotations.

Set Default Goal Selector "!".

(** MetaRocq's head steps. *)
Inductive head1 (Σ : global_env) (Γ : context) : term -> term -> Type :=
| h_beta na t b a : head1 Σ Γ (tApp (tLambda na t b) a) (b {0 := a})
| h_zeta na b t b' : head1 Σ Γ (tLetIn na b t b') (b' {0 := b})
| h_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    head1 Σ Γ (tRel i) (lift0 (S i) body)
| h_iota ci c u args p brs br :
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    head1 Σ Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
      (iota_red ci.(ci_npar) p args br)
| h_fix mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args = true ->
    head1 Σ Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| h_cofix_case ip p mfix idx args narg fn brs :
    unfold_cofix mfix idx = Some (narg, fn) ->
    head1 Σ Γ (tCase ip p (mkApps (tCoFix mfix idx) args) brs)
      (tCase ip p (mkApps fn args) brs)
| h_cofix_proj p mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    head1 Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args))
| h_delta c decl body (isdecl : declared_constant Σ c decl) u :
    decl.(cst_body) = Some body -> head1 Σ Γ (tConst c u) (subst_instance u body)
| h_proj p args u arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    head1 Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg.

Lemma head1_red1 Σ Γ t u : head1 Σ Γ t u -> red1 Σ Γ t u.
Proof. by case; intros; econstructor; eauto. Qed.

Section View.
Context `{R : rew_rules}.

(** Induction with an induction hypothesis on the arguments of an
    existential variable. *)
Section IndEv.
Context (Σ : global_env) (P : context -> term -> term -> Type).
Hypothesis Hhead : forall Γ t u, head1 Σ Γ t u -> P Γ t u.
Hypothesis Hrew : forall Γ t u, rew_step Σ t u -> P Γ t u.
Hypothesis Hevar : forall Γ ev l l', OnOne2 (fun x y => red1 Σ Γ x y × P Γ x y) l l' ->
  P Γ (tEvar ev l) (tEvar ev l').
Hypothesis Hse : forall Γ se t u,
  red1x Σ (Γ ,,, stack_entry_context se) t u -> P (Γ ,,, stack_entry_context se) t u ->
  P Γ (fill_hole t se) (fill_hole u se).

Let Hse1 Γ se t u :
  red1 Σ (Γ ,,, stack_entry_context se) t u -> P (Γ ,,, stack_entry_context se) t u ->
  P Γ (fill_hole t se) (fill_hole u se).
Proof. by move=> h; apply: Hse; apply: red1x_red1. Qed.

Lemma red1_rect_se_ev Γ t u : red1 Σ Γ t u -> P Γ t u.
Proof.
  move=> h; induction h using red1_ind_all.
  all: try by apply: Hhead; econstructor; eauto.
  - exact: (Hse1 Γ (Lambda_ty _ _) _ _ h IHh).
  - exact: (Hse1 Γ (Lambda_bd _ _) _ _ h IHh).
  - exact: (Hse1 Γ (LetIn_bd _ _ _) _ _ h IHh).
  - exact: (Hse1 Γ (LetIn_ty _ _ _) _ _ h IHh).
  - exact: (Hse1 Γ (LetIn_in _ _ _) _ _ h IHh).
  - have [x [y [l1 [l2 [[hr ih] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X.
    case: p e1 => pars ui pctx pret /= e1; subst pars params'.
    exact: (Hse1 Γ (Case_pred ci (pred_hole_params l1 l2 ui pctx pret) c brs)).
  - case: p h IHh => pars ui pctx pret /= h ih.
    exact: (Hse1 Γ (Case_pred _ (pred_hole_return pars ui pctx) _ _) _ _ h ih).
  - exact: (Hse1 Γ (Case_discr _ _ _) _ _ h IHh).
  - have [x [y [l1 [l2 [[[hr ih] ec] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X; subst brs brs'.
    case: x y ec hr ih => [cx bx] [cy dy] /= ec hr ih; subst cy.
    exact: (Hse1 Γ (Case_branch ci p c (l1, branch_hole_body cx, l2))).
  - exact: (Hse1 Γ (Proj _) _ _ h IHh).
  - exact: (Hse1 Γ (App_l _) _ _ h IHh).
  - exact: (Hse1 Γ (App_r _) _ _ h IHh).
  - exact: (Hse1 Γ (Prod_l _ _) _ _ h IHh).
  - exact: (Hse1 Γ (Prod_r _ _) _ _ h IHh).
  - exact: Hevar.
  - have [x [y [l1 [l2 [[[hr ih] ec] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X; subst mfix0 mfix1.
    case: x y ec hr ih => [nx tx bx rx] [ny ty by_ ry] /= [-> -> ->] hr ih.
    exact: (Hse1 Γ (Fix (l1, def_hole_type ny by_ ry, l2) idx)).
  - have [x [y [l1 [l2 [[[hr ih] ec] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X; subst mfix0 mfix1.
    case: x y ec hr ih => [nx tx bx rx] [ny ty by_ ry] /= [-> -> ->] hr ih.
    move: hr ih; rw fix_context_fix_context_alt map_app /= => hr ih.
    exact: (Hse1 Γ (Fix (l1, def_hole_body ny ty ry, l2) idx)).
  - have [x [y [l1 [l2 [[[hr ih] ec] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X; subst mfix0 mfix1.
    case: x y ec hr ih => [nx tx bx rx] [ny ty by_ ry] /= [-> -> ->] hr ih.
    exact: (Hse1 Γ (CoFix (l1, def_hole_type ny by_ ry, l2) idx)).
  - have [x [y [l1 [l2 [[[hr ih] ec] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X; subst mfix0 mfix1.
    case: x y ec hr ih => [nx tx bx rx] [ny ty by_ ry] /= [-> -> ->] hr ih.
    move: hr ih; rw fix_context_fix_context_alt map_app /= => hr ih.
    exact: (Hse1 Γ (CoFix (l1, def_hole_body ny ty ry, l2) idx)).
  - have [x [y [l1 [l2 [[hr ih] [e1 e2]]]]]] := OnOne2_split _ _ _ _ X; clear X.
    case: arr e1 => ul aty d vals /= e1; subst vals value.
    exact: (Hse1 Γ (PrimArray_val ul l1 l2 d aty)).
  - case: arr h IHh => ul aty d vals /= h ih.
    exact: (Hse1 Γ (PrimArray_def ul vals aty) _ _ h ih).
  - case: arr h IHh => ul aty d vals /= h ih.
    exact: (Hse1 Γ (PrimArray_ty ul vals d) _ _ h ih).
Qed.

Lemma red1x_rect_se_ev Γ t u : red1x Σ Γ t u -> P Γ t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u h ih].
  - exact: red1_rect_se_ev.
  - exact: Hrew.
  - elim: π t u h ih => [|se π ihπ] t u //= h ih.
    move: h ih; rw /stack_context /= -/(stack_context π) app_context_assoc => h ih.
    apply: ihπ.
    + apply: (red1x_ctx _ _ [se]).
      by rw /stack_context /= app_nil_r.
    + exact: Hse.
Qed.

End IndEv.

Section Ind.
Context (Σ : global_env) (P : context -> term -> term -> Type).
Hypothesis Hhead : forall Γ t u, head1 Σ Γ t u -> P Γ t u.
Hypothesis Hrew : forall Γ t u, rew_step Σ t u -> P Γ t u.
Hypothesis Hevar : forall Γ ev l l', OnOne2 (red1 Σ Γ) l l' -> P Γ (tEvar ev l) (tEvar ev l').
Hypothesis Hse : forall Γ se t u,
  red1x Σ (Γ ,,, stack_entry_context se) t u -> P (Γ ,,, stack_entry_context se) t u ->
  P Γ (fill_hole t se) (fill_hole u se).

Let Hevar_ev Γ ev l l' : OnOne2 (fun x y => red1 Σ Γ x y × P Γ x y) l l' ->
  P Γ (tEvar ev l) (tEvar ev l').
Proof. by move=> h; apply: Hevar; elim: h => [? ? ? [? _]|? ? ? _ ?]; constructor. Qed.

Lemma red1_rect_se Γ t u : red1 Σ Γ t u -> P Γ t u.
Proof. exact: (red1_rect_se_ev Σ P Hhead Hevar_ev Hse Γ t u). Qed.

Lemma red1x_rect_se Γ t u : red1x Σ Γ t u -> P Γ t u.
Proof. exact: (red1x_rect_se_ev Σ P Hhead Hrew Hevar_ev Hse Γ t u). Qed.

End Ind.

(** The one-level view. *)
Inductive xview (Σ : global_env) (Γ : context) : term -> term -> Type :=
| xv_head t u : head1 Σ Γ t u -> xview Σ Γ t u
| xv_rew t u : rew_step Σ t u -> xview Σ Γ t u
| xv_evar ev l l' : xview Σ Γ (tEvar ev l) (tEvar ev l')
| xv_ctx se t u : red1x Σ (Γ ,,, stack_entry_context se) t u ->
    xview Σ Γ (fill_hole t se) (fill_hole u se).

Lemma red1x_view Σ Γ t u : red1x Σ Γ t u -> xview Σ Γ t u.
Proof.
  apply: (red1x_rect_se Σ (xview Σ)).
  - exact: xv_head.
  - exact: xv_rew.
  - by move=> *; exact: xv_evar.
  - by move=> Γ0 se t0 u0 h _; exact: xv_ctx.
Qed.

End View.
