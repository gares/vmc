(** * Eta postponement with auxiliary rules: every step of the virtual term

    [vr_red1x_proof]: a step of the virtual term [M̃] keeps it a
    virtual reduct of the same [M]. By induction on the step, in the
    one-level view of [EtaCommuteView] (with an induction hypothesis on
    the arguments of an existential variable): a head step by the lemmas
    (EtaPostponeGenSimHead.v, EtaPostponeGenSimRule.v); a step under a stack frame descends into the related child of
    the reduct [M0] of the node ([vr_c]), whose context is related to
    that of [M̃]'s child by [cvr], or into the body of a region
    ([vr_reg], whose domain [eta_dom] does not reduce). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules EtaDefs EtaBasic EtaPostponeGen EtaPostponeGenSubst
     EtaPostponeGenSimHead EtaPostponeGenSimRule
     EtaCommuteView ConvEtaWeak.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Section Sim.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

(** [red1x_rect_se] with an induction hypothesis on the arguments of an
    existential variable. *)
Section Ind.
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

End Ind.

(** ** Auxiliary facts *)

Lemma mkApps_tVar f args i : mkApps f args = tVar i -> f = tVar i.
Proof. by elim/@rev_ind: args => //= x l _; rw mkApps_app. Qed.

(** The domain [eta_dom] of a region does not reduce. *)
Lemma red1x_tVar (Σ : global_env) Γ i u : rew_env Σ -> Σ ;;; Γ |- tVar i ⇝x u -> False.
Proof.
  move=> hE h; suff : tVar i <> tVar i by [].
  move: h; apply: (red1x_rect_se Σ (fun _ t _ => t <> tVar i)).
  - by move=> ? ? ? [] //= *; move/mkApps_tVar.
  - by move=> ? t ? /(rr_head HR _ _ _ hE) [kn [ui [args [cb [-> _ _]]]]] /mkApps_tVar.
  - by [].
  - by move=> ? [].
Qed.

Lemma open_fill Δ t se : is_closed_context Δ -> is_open_term Δ (fill_hole t se) ->
  is_closed_context (Δ ,,, stack_entry_context se) ×
  is_open_term (Δ ,,, stack_entry_context se) t.
Proof.
  move=> hΔ h; have [h1 h2 _] := on_free_vars_zipc _ t [se] h.
  move: h1 h2; rw /stack_context /= app_nil_r => h1 h2; split.
  - by rw on_free_vars_ctx_app hΔ.
  - by rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ _)).
Qed.

Lemma vr_nl (Σ : global_env) Δ M X : vr Σ Δ M X -> ~~ isLambda X ->
  ∑ M0, (Σ ;;; Δ |- M ⇝x* M0) × vrc (vr Σ) Δ M0 X.
Proof. by case=> // ? ? M0 ? h c _; exists M0. Qed.

Lemma vr_lam_inv (Σ : global_env) Δ M na A b : vr Σ Δ M (tLambda na A b) ->
  ((na = eta_ann) × (A = eta_dom) ×
    ∑ m u r', [× Σ ;;; Δ |- M ⇝x* m, eta_rule Σ m u,
      Σ ;;; Δ ,, vdom |- tApp (lift0 1 m) (tRel 0) ⇝x* r' & vr Σ (Δ ,, vdom) r' b])
  + ∑ A0 b0, [× Σ ;;; Δ |- M ⇝x* tLambda na A0 b0, vr Σ Δ A0 A &
      vr Σ (Δ ,, vass na A0) b0 b].
Proof.
  move E: (tLambda na A b) => X h; case: h E => {Δ M X}.
  - move=> Δ M m u r' r hm ha hr hv [-> -> ->]; left; do 2 split => //.
    by exists m, u, r'.
  - move=> Δ M M0 X hm c e; right; subst X; depelim c.
    by do 2 eexists; split; eassumption.
Qed.

Lemma cvr_ext_assums (Σ : global_env) Δ C C' : #|C| = #|C'| ->
  All (fun d => decl_body d = None) C -> All (fun d => decl_body d = None) C' ->
  cvr_ext Σ Δ C C'.
Proof.
  elim: C C' => [|d C ih] [|d' C'] //= e h h'.
  - constructor.
  - depelim h; depelim h'; constructor; first by apply: ih => //; lia.
    by rw e0 e1.
Qed.

Lemma fix_context_alt_assum l : All (fun d => decl_body d = None) (fix_context_alt l).
Proof.
  rw /fix_context_alt; apply: All_rev; rw /mapi; move: {2}0 => n.
  by elim: l n => [|x l ih] n //=; constructor.
Qed.

Lemma cvr_ext_fix (Σ : global_env) Δ l l' : #|l| = #|l'| ->
  cvr_ext Σ Δ (fix_context_alt l) (fix_context_alt l').
Proof.
  move=> e; apply: cvr_ext_assums; try exact: fix_context_alt_assum.
  by rw /fix_context_alt !List.length_rev !mapi_length.
Qed.

Lemma vr_red1x_proof (Σ : global_env_ext) {wfΣ : wf Σ} Δ Δ' M M1 M1' : rew_env Σ ->
  is_closed_context Δ -> is_open_term Δ M -> cvr Σ Δ Δ' ->
  vr Σ Δ M M1 -> Σ ;;; Δ' |- M1 ⇝x M1' -> vr Σ Δ M M1'.
Proof.
  move=> hE hΔ hM hc hv h; move: h Δ M hΔ hM hc hv.
  apply: (red1x_rect_se_ev Σ (fun Δ' M1 M1' => forall Δ M, is_closed_context Δ ->
    is_open_term Δ M -> cvr Σ Δ Δ' -> vr Σ Δ M M1 -> vr Σ Δ M M1')).
  - move=> Γ t u hh Δ M hΔ hM hc.
    case: hh => [na A b a|na b A b'|i body hi|ci c ui args p brs br h1 h2
      |mfix idx args narg fn h1 h2|ip p mfix idx args narg fn brs h1|pr mfix idx args narg fn h1
      |c decl body isdecl ui h1|pr args ui arg h1].
    + exact: (vr_beta_proof HR HE Σ hE Δ M hΔ hM).
    + exact: (vr_zeta_proof HR HE Σ hE Δ M hΔ hM).
    + exact: (vr_rel_proof HR HE Σ hE Δ M hΔ hM Γ i body hc hi).
    + exact: (vr_iota_proof HR HE Σ hE Δ M hΔ hM _ _ _ _ _ _ br h1 h2).
    + exact: (vr_fix_proof HR HE Σ hE Δ M hΔ hM _ _ _ narg fn h1 h2).
    + exact: (vr_cofix_case_proof HR HE Σ hE Δ M hΔ hM _ _ _ _ _ narg fn _ h1).
    + exact: (vr_cofix_proj_proof HR HE Σ hE Δ M hΔ hM _ _ _ _ narg fn h1).
    + exact: (vr_delta_proof HR HE Σ hE Δ M hΔ hM _ decl body _ isdecl h1).
    + exact: (vr_proj_proof HR HE Σ hE Δ M hΔ hM _ _ _ arg h1).
  - move=> Γ t u h Δ M hΔ hM hc; exact: (vr_rule_proof HR HE Σ hE Δ M hΔ hM _ _ h).
  - move=> Γ ev l l' ho Δ M hΔ hM hc hv.
    have [M0 [hr c]] := vr_nl _ _ _ _ hv isT.
    have hM0 := redx_open HR Σ (wfΣ := wfΣ) Δ M M0 hΔ hM hr.
    apply: vr_c hr _; depelim c; constructor.
    move: hM0 => /= hM0.
    elim: ho l0 a hM0 => [x y tl [_ ih]|x tl tl' _ ihl] l0 a hl0.
    + depelim a; constructor => //; move/andP: hl0 => [h1 _]; exact: ih.
    + depelim a; constructor => //; move/andP: hl0 => [_ h2]; exact: ihl.
  - move=> Γ se t u h ih Δ M hΔ hM hc hv.
    case: se h ih hv => [v|a|mfix idx args|[[l1 [na b r|na ty r]] l2] idx|mfix idx args
      |[[l1 [na b r|na ty r]] l2] idx|ci [l1 l2 ui pctx pret|pars ui pctx] c brs|ci p brs
      |ci p c [[l1 [bctx]] l2]|pr|na B|na A|na b|na A|na B b|na b b'|na b B|ul vals def
      |ul vals ty|ul bef aft def ty] /= h ih hv.
    all: try (have [M0 [hr c0]] := vr_nl _ _ _ _ hv isT;
      have hM0 := redx_open HR Σ (wfΣ := wfΣ) Δ M M0 hΔ hM hr; apply: vr_c hr _; move: hM0; depelim c0;
      move=> hM0).
    + have [/= c1 o1] := open_fill Δ f (App_l a) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ a0 (App_r f) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ a (App_r f) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [m1 [m2 [e [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a; subst mfix; depelim a2.
      clear a hv; move: p a1 a2 hM0; case: x => [nx tx bx rx] /= [hty [hbd [en er]]] a1 a2 hM0.
      have [/= c1 o1] := open_fill Δ tx (Fix (m1, def_hole_type nx bx rx, l) idx) hΔ hM0.
      constructor; apply: All2_app => //; constructor => //=.
      by split; [apply: (ih _ _ c1 o1 hc)|].
    + have [m1 [m2 [e [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a; subst mfix; depelim a2.
      clear a hv; move: p a1 a2 hM0; case: x => [nx tx bx rx] /= [hty [hbd [en er]]] a1 a2 hM0.
      have [/= c1 o1] := open_fill Δ bx (Fix (m1, def_hole_body nx tx rx, l) idx) hΔ hM0.
      constructor; apply: All2_app => //; constructor => //=; split => //; split => //.
      move: hbd; rw fix_context_fix_context_alt map_app /= => hbd.
      apply: (ih _ _ c1 o1 _ hbd); apply: cvr_app hc (cvr_ext_fix _ _ _ _ _).
      by rw !length_app /= !length_map (All2_length a1) (All2_length a2).
    + have [/= c1 o1] := open_fill Δ a (App_r f) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [m1 [m2 [e [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a; subst mfix; depelim a2.
      clear a hv; move: p a1 a2 hM0; case: x => [nx tx bx rx] /= [hty [hbd [en er]]] a1 a2 hM0.
      have [/= c1 o1] := open_fill Δ tx (CoFix (m1, def_hole_type nx bx rx, l) idx) hΔ hM0.
      constructor; apply: All2_app => //; constructor => //=.
      by split; [apply: (ih _ _ c1 o1 hc)|].
    + have [m1 [m2 [e [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a; subst mfix; depelim a2.
      clear a hv; move: p a1 a2 hM0; case: x => [nx tx bx rx] /= [hty [hbd [en er]]] a1 a2 hM0.
      have [/= c1 o1] := open_fill Δ bx (CoFix (m1, def_hole_body nx tx rx, l) idx) hΔ hM0.
      constructor; apply: All2_app => //; constructor => //=; split => //; split => //.
      move: hbd; rw fix_context_fix_context_alt map_app /= => hbd.
      apply: (ih _ _ c1 o1 _ hbd); apply: cvr_app hc (cvr_ext_fix _ _ _ _ _).
      by rw !length_app /= !length_map (All2_length a1) (All2_length a2).
    + case: p a e e0 v a0 hM0 => pars0 ui0 pctx0 pret0 /= a e e0 v a0 hM0; subst ui0 pctx0.
      have [m1 [m2 [ee [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a; subst pars0; depelim a2.
      have [/= c1 o1] :=
        open_fill Δ x (Case_pred ci (pred_hole_params m1 l ui pctx pret0) c0 brs0) hΔ hM0.
      apply: vrc_case => //=; apply: All2_app => //; constructor => //.
      by apply: (ih _ _ c1 o1 hc).
    + case: p a e e0 v a0 hM0 => pars0 ui0 pctx0 pret0 /= a e e0 v a0 hM0; subst ui0 pctx0.
      have [/= c1 o1] :=
        open_fill Δ pret0 (Case_pred ci (pred_hole_return pars0 ui pctx) c0 brs0) hΔ hM0.
      apply: vrc_case => //=; apply: (ih _ _ c1 o1 _ v).
      move: hM0 => /= /and5P [hp _ ht _ _].
      apply: cvr_app hc _; apply: (cvr_ext_subst_context_proof HR Σ hE) => //.
      by rw on_free_vars_ctx_subst_instance -test_context_k_closed_on_free_vars_ctx.
    + have [/= c1 o1] := open_fill Δ c (Case_discr ci p0 brs0) hΔ hM0.
      apply: vrc_case => //; by apply: (ih _ _ c1 o1 hc).
    + clear hv; have [m1 [m2 [ee [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a0; subst brs; depelim a2.
      move: p1 hM0 => [/= ec hb] hM0; clear a0.
      case: x ec hb hM0 => bc0 bb0 /= ec hb hM0; subst bc0.
      have [/= c1 o1] :=
        open_fill Δ bb0 (Case_branch ci p0 c0 (m1, branch_hole_body bctx, l)) hΔ hM0.
      apply: vrc_case => //=; apply: All2_app => //; constructor => //=; split => //.
      apply: (ih _ _ c1 o1 _ hb).
      move: hM0 => /and5P [hp _ _ _].
      rw forallb_app /= => /andP [_ /andP [/andP [ht _] _]].
      rw -e; apply: cvr_app hc _; apply: (cvr_ext_subst_context_proof HR Σ hE) => //.
      by rw on_free_vars_ctx_subst_instance -test_context_k_closed_on_free_vars_ctx.
    + have [/= c1 o1] := open_fill Δ c (Proj pr) hΔ hM0.
      constructor; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ A (Prod_l na B0) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ B (Prod_r na A0) hΔ hM0.
      constructor => //; apply: (ih _ _ c1 o1 _) => //; by constructor.
    + have [[_ [eA _]]|[A0 [b0 [hr hA hb]]]] := vr_lam_inv _ _ _ _ _ _ hv.
      * by subst t; case: (red1x_tVar _ _ _ _ hE h).
      * have hM0 := redx_open HR Σ (wfΣ := wfΣ) Δ M _ hΔ hM hr.
        apply: vr_c hr _.
        have [/= c1 o1] := open_fill Δ A0 (Lambda_ty na b0) hΔ hM0.
        constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [[en [eA [m [u' [r' [hm ha hr hb]]]]]]|[A0 [b0 [hr hA hb]]]] :=
        vr_lam_inv _ _ _ _ _ _ hv.
      * subst na A.
        have hcl : is_closed_context (Δ ,, vdom) by rw on_free_vars_ctx_snoc hΔ.
        have hm0 := redx_open HR Σ (wfΣ := wfΣ) Δ M m hΔ hM hm.
        have ho : is_open_term (Δ ,, vdom) (tApp (lift0 1 m) (tRel 0)).
        { move: hm0; rw !is_open_term_closedn /= andbT -Nat.add_1_r => hm0.
          exact: PCUICClosed.closedn_lift. }
        have hr0 := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hcl ho hr.
        apply: vr_reg hm ha hr _; apply: (ih _ _ hcl hr0 _ hb).
        by constructor.
      * have hM0 := redx_open HR Σ (wfΣ := wfΣ) Δ M _ hΔ hM hr.
        apply: vr_c hr _.
        have [/= c1 o1] := open_fill Δ b0 (Lambda_bd na A0) hΔ hM0.
        constructor => //; apply: (ih _ _ c1 o1 _) => //; by constructor.
    + have [/= c1 o1] := open_fill Δ d (LetIn_bd na A b0) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ A (LetIn_ty na d b0) hΔ hM0.
      constructor => //; by apply: (ih _ _ c1 o1 hc).
    + have [/= c1 o1] := open_fill Δ b0 (LetIn_in na d A) hΔ hM0.
      constructor => //; apply: (ih _ _ c1 o1 _) => //; by constructor.
    + depelim o; case: a e v v0 a0 hM0 => ul0 ty0 def0 vals0 /= e v v0 a0 hM0; subst ul0.
      have [/= c1 o1] := open_fill Δ ty0 (PrimArray_ty ul vals0 def0) hΔ hM0.
      do 2 constructor => //=; by apply: (ih _ _ c1 o1 hc).
    + depelim o; case: a e v v0 a0 hM0 => ul0 ty0 def0 vals0 /= e v v0 a0 hM0; subst ul0.
      have [/= c1 o1] := open_fill Δ def0 (PrimArray_def ul vals0 ty0) hΔ hM0.
      do 2 constructor => //=; by apply: (ih _ _ c1 o1 hc).
    + depelim o; case: a e v v0 a0 hM0 => ul0 ty0 def0 vals0 /= e v v0 a0 hM0; subst ul0.
      have [m1 [m2 [ee [a1 a2]]]] := All2_app_inv_r _ _ _ _ _ _ a0; subst vals0; depelim a2.
      have [/= c1 o1] := open_fill Δ x (PrimArray_val ul m1 l def0 ty0) hΔ hM0.
      do 2 constructor => //=; apply: All2_app => //; constructor => //.
      by apply: (ih _ _ c1 o1 hc).
Qed.

End Sim.
