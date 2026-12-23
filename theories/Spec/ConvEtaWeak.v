(** * Weakening (lifting) of conversion with lambda-eta

    [convSpecη_weakening]: a conversion [Σ ;;; Γ ,,, Δ |- t =η u] between
    well-scoped terms survives inserting a context [Γ'] below [Δ], the terms
    being lifted by [#|Γ'|] above [#|Δ|]; [convSpecη_lift0] is the case
    [Δ = []].

    - The [convSpec] rule goes through MetaRocq's weakening of the
      well-scoped algorithmic conversion ([weakening_ws_cumul_pb]); this is
      why [Γ ,,, Δ] must be closed and [t], [u] well-scoped in it.
    - The congruence rule lifts the stack ([lift_stack]).  The context of
      the hole of the lifted stack is the lifted context of the hole only
      if the binder contexts of the matches on the stack are closed (they
      are not lifted, see [map_predicate_k]); this follows from the
      well-scopedness of [zipc t π] ([on_free_vars_zipc]): a let-in of a
      [pcontext] whose body had a free variable would not be shifted by
      [lift]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion PCUICPosition PCUICCases
     PCUICSigmaCalculus PCUICRenameConv PCUICWeakeningConv.
From VMC.Spec Require Import ConvEta.

Set Default Goal Selector "!".

(** ** Lifting a stack

    [lift_stack n k π] lifts every stack entry of [π] as [lift n k] lifts the
    constructor around the hole, each entry at the depth of the binders of
    the entries above it. *)

Definition lift_mfix_hole n k (mh : mfix_hole) : mfix_hole :=
  let '(m1, dh, m2) := mh in
  let k' := #|m1| + S #|m2| + k in
  (map (map_def (lift n k) (lift n k')) m1,
   match dh with
   | def_hole_type na b ra => def_hole_type na (lift n k' b) ra
   | def_hole_body na ty ra => def_hole_body na (lift n k ty) ra
   end,
   map (map_def (lift n k) (lift n k')) m2).

Definition lift_predicate_hole n k (p : predicate_hole) : predicate_hole :=
  match p with
  | pred_hole_params p1 p2 u ctx ret =>
    pred_hole_params (map (lift n k) p1) (map (lift n k) p2) u ctx
      (lift n (#|ctx| + k) ret)
  | pred_hole_return pars u ctx => pred_hole_return (map (lift n k) pars) u ctx
  end.

Definition lift_branches_hole n k (bh : branches_hole) : branches_hole :=
  let '(b1, h, b2) := bh in
  (map_branches_k (lift n) Datatypes.id k b1, h, map_branches_k (lift n) Datatypes.id k b2).

Definition lift_stack_entry n k (se : stack_entry) : stack_entry :=
  match se with
  | App_l v => App_l (lift n k v)
  | App_r u => App_r (lift n k u)
  | Fix_app mfix idx args =>
    Fix_app (map (map_def (lift n k) (lift n (#|mfix| + k))) mfix) idx
      (map (lift n k) args)
  | Fix mh idx => Fix (lift_mfix_hole n k mh) idx
  | CoFix_app mfix idx args =>
    CoFix_app (map (map_def (lift n k) (lift n (#|mfix| + k))) mfix) idx
      (map (lift n k) args)
  | CoFix mh idx => CoFix (lift_mfix_hole n k mh) idx
  | Case_pred ci p c brs =>
    Case_pred ci (lift_predicate_hole n k p) (lift n k c)
      (map_branches_k (lift n) Datatypes.id k brs)
  | Case_discr ci p brs =>
    Case_discr ci (map_predicate_k Datatypes.id (lift n) k p)
      (map_branches_k (lift n) Datatypes.id k brs)
  | Case_branch ci p c bh =>
    Case_branch ci (map_predicate_k Datatypes.id (lift n) k p) (lift n k c)
      (lift_branches_hole n k bh)
  | Proj p => Proj p
  | Prod_l na B => Prod_l na (lift n (S k) B)
  | Prod_r na A => Prod_r na (lift n k A)
  | Lambda_ty na b => Lambda_ty na (lift n (S k) b)
  | Lambda_bd na A => Lambda_bd na (lift n k A)
  | LetIn_bd na B t => LetIn_bd na (lift n k B) (lift n (S k) t)
  | LetIn_ty na b t => LetIn_ty na (lift n k b) (lift n (S k) t)
  | LetIn_in na b B => LetIn_in na (lift n k b) (lift n k B)
  | PrimArray_ty l v def => PrimArray_ty l (map (lift n k) v) (lift n k def)
  | PrimArray_def l v ty => PrimArray_def l (map (lift n k) v) (lift n k ty)
  | PrimArray_val l bef aft def ty =>
    PrimArray_val l (map (lift n k) bef) (map (lift n k) aft) (lift n k def)
      (lift n k ty)
  end.

Fixpoint lift_stack n k (π : stack) : stack :=
  match π with
  | [] => []
  | se :: π => lift_stack_entry n (#|stack_context π| + k) se :: lift_stack n k π
  end.

Lemma length_fix_context_alt l : #|fix_context_alt l| = #|l|.
Proof. by rw /fix_context_alt List.length_rev mapi_length. Qed.

Lemma lift_fill_hole n k t se :
  lift n k (fill_hole t se) =
  fill_hole (lift n (#|stack_entry_context se| + k) t) (lift_stack_entry n k se).
Proof.
  case: se => /= //; try by move=> *; rw lift_mkApps.
  - by move=> [[m1 [na b ra|na ty ra]] m2] idx;
      rw /= map_app /= ?length_fix_context_alt ?length_app /= ?length_map.
  - by move=> [[m1 [na b ra|na ty ra]] m2] idx;
      rw /= map_app /= ?length_fix_context_alt ?length_app /= ?length_map.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs /=.
    + by rw /map_predicate_k /= map_app.
    + by rw inst_case_context_length.
  - by move=> ci p c [[b1 []] b2] bctx; rw /= map_app inst_case_context_length.
  - by move=> l bef aft def ty; rw /= /map_array_model /mapu_array_model /= map_app.
Qed.

Lemma lift_zipc n k t π :
  lift n k (zipc t π) =
  zipc (lift n (#|stack_context π| + k) t) (lift_stack n k π).
Proof.
  elim: π k t => [|se π ih] k t //=.
  by rw ih lift_fill_hole /stack_context /= length_app Nat.add_assoc.
Qed.

(** ** Scoping of a stack

    A well-scoped [zipc t π] has a well-scoped hole [t] and a well-scoped
    hole context, and the context of the hole commutes with lifting. *)

Lemma on_free_vars_shiftnP0 P t : on_free_vars (shiftnP 0 P) t = on_free_vars P t.
Proof. exact: on_free_vars_ext (shiftnP0 P). Qed.

Lemma on_free_vars_mfix_hole P t mh :
  forallb (test_def (on_free_vars P)
    (on_free_vars (shiftnP #|fill_mfix_hole mh t| P))) (fill_mfix_hole mh t) ->
  [× on_free_vars (shiftnP #|mfix_hole_context mh| P) t,
     on_free_vars_ctx P (mfix_hole_context mh) &
     forall n k, mfix_hole_context (lift_mfix_hole n k mh) =
                 lift_context n k (mfix_hole_context mh)].
Proof.
  case: mh => [[m1 [na b ra|na ty ra]] m2] /=.
  - by rw forallb_app /= /test_def /= on_free_vars_shiftnP0
      => /andP[_ /andP[/andP[-> _] _]].
  - set d := {| dname := na; dtype := ty; dbody := t; rarg := ra |}.
    have e : map def_sig m1 ++ (na, ty) :: map def_sig m2 =
             map def_sig (m1 ++ d :: m2) by rw map_app.
    rw e -fix_context_fix_context_alt => h; split.
    + rw fix_context_length.
      by move: h; rw forallb_app /= /test_def /= => /andP[_ /andP[/andP[_ ->] _]].
    + by apply: on_free_vars_fix_context; apply: forallb_All.
    + move=> n k.
      by rw -lift_fix_context fix_context_fix_context_alt !map_map map_app /= length_app.
Qed.

Lemma on_free_vars_predicate_hole P t ph :
  [&& forallb (on_free_vars P) (pparams (fill_predicate_hole ph t)),
      on_free_vars (shiftnP #|pcontext (fill_predicate_hole ph t)| P)
        (preturn (fill_predicate_hole ph t)) &
      test_context_k (fun k => on_free_vars (closedP k xpredT))
        #|pparams (fill_predicate_hole ph t)| (pcontext (fill_predicate_hole ph t))] ->
  [× on_free_vars (shiftnP #|predicate_hole_context ph| P) t,
     on_free_vars_ctx P (predicate_hole_context ph) &
     forall n k, predicate_hole_context (lift_predicate_hole n k ph) =
                 lift_context n k (predicate_hole_context ph)].
Proof.
  case: ph => [p1 p2 u ctx ret|pars u ctx] /=.
  - by rw forallb_app /= on_free_vars_shiftnP0 => /and3P[/andP[_ /andP[-> _]] _ _].
  - move=> /and3P[hpars ht hctx]; split.
    + by rw inst_case_context_length.
    + exact: on_free_vars_ctx_inst_case_context.
    + move=> n k; rw -rename_context_lift_context rename_inst_case_context_wf //.
      by congr inst_case_context; apply: map_ext => x; rw lift_rename.
Qed.

Lemma on_free_vars_branches_hole P t p bh :
  forallb (on_free_vars P) (pparams p) ->
  forallb (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
      #|pparams p| (bcontext br) && on_free_vars (shiftnP #|bcontext br| P) (bbody br))
    (fill_branches_hole bh t) ->
  [× on_free_vars (shiftnP #|branches_hole_context p bh| P) t,
     on_free_vars_ctx P (branches_hole_context p bh) &
     forall n k, branches_hole_context (map_predicate_k Datatypes.id (lift n) k p)
                   (lift_branches_hole n k bh) =
                 lift_context n k (branches_hole_context p bh)].
Proof.
  case: bh => [[b1 [bctx]] b2] /= hpars.
  rw forallb_app /= => /andP[_ /andP[/andP[hctx ht] _]]; split.
  - by rw inst_case_context_length.
  - exact: on_free_vars_ctx_inst_case_context.
  - move=> n k; rw -rename_context_lift_context rename_inst_case_context_wf //.
    by congr inst_case_context; apply: map_ext => x; rw lift_rename.
Qed.

Lemma on_free_vars_fill_hole P t se :
  on_free_vars P (fill_hole t se) ->
  [× on_free_vars (shiftnP #|stack_entry_context se| P) t,
     on_free_vars_ctx P (stack_entry_context se) &
     forall n k, stack_entry_context (lift_stack_entry n k se) =
                 lift_context n k (stack_entry_context se)].
Proof.
  have hctx1 d : on_free_vars_ctx P [d] = on_free_vars_decl P d.
  { rw /on_free_vars_ctx /= andb_true_r.
    exact: on_free_vars_decl_proper (shiftnP0 P) _ _ erefl. }
  case: se => /=; rw ?on_free_vars_shiftnP0.
  all: try by move=> *; rtoProp; split.
  - by move=> mh _; exact: on_free_vars_mfix_hole.
  - by move=> mh _; exact: on_free_vars_mfix_hole.
  - move=> ci ph c brs /and5P[h1 h2 h3 _ _].
    by apply: on_free_vars_predicate_hole; rw h1 h2 h3.
  - by move=> ci p c bh /and5P[h1 _ _ _ h5]; exact: on_free_vars_branches_hole.
  - by move=> na A /andP[hA ht]; split => //; rw hctx1.
  - by move=> na A /andP[hA ht]; split => //; rw hctx1.
  - move=> na b B /and3P[hb hB ht]; split => //.
    by rw hctx1 /on_free_vars_decl /test_decl /= hb hB.
  - by move=> ? ? ? /= h; cbn in h; rtoProp; split.
  - by move=> ? ? ? /= h; cbn in h; rtoProp; split.
  - by move=> ? ? ? ? ? h; cbn in h; rw forallb_app /= in h; rtoProp; split.
Qed.

Lemma on_free_vars_zipc P t π :
  on_free_vars P (zipc t π) ->
  [× on_free_vars (shiftnP #|stack_context π| P) t,
     on_free_vars_ctx P (stack_context π) &
     forall n k, stack_context (lift_stack n k π) =
                 lift_context n k (stack_context π)].
Proof.
  elim: π t => [|se π ih] t /=.
  - by move=> h; split => //; rw on_free_vars_shiftnP0.
  - move=> /ih [h1 h2 h3]; have [h4 h5 h6] := on_free_vars_fill_hole _ _ _ h1.
    rw /stack_context /= -/(stack_context π) -/(stack_context (lift_stack _ _ π)).
    split.
    + by rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ P)).
    + rw -[_ ++ _]/(stack_context π ,,, stack_entry_context se).
      by rw on_free_vars_ctx_app h2.
    + move=> n k; rw -/(stack_context (lift_stack n k π)) h3 h6.
      rw -[_ ++ stack_context π]/(stack_context π ,,, stack_entry_context se).
      by rw lift_context_app.
Qed.

(** ** Lifting a change of annotations *)

Lemma relevance_step_lift n k t u :
  relevance_step t u -> relevance_step (lift n k t) (lift n k u).
Proof.
  case=> [na na' A b|na na' A B|na na' b B b'|ci ci' p c brs e1 e2
         |mfix mfix' idx h|mfix mfix' idx h] /=; try by constructor.
  - rw -(All2_length h); constructor.
    apply: All2_map; apply: (All2_impl h) => d d' [e1 e2 e3].
    by rw /relevance_def /= e1 e2 e3.
  - rw -(All2_length h); constructor.
    apply: All2_map; apply: (All2_impl h) => d d' [e1 e2 e3].
    by rw /relevance_def /= e1 e2 e3.
Qed.

(** ** Weakening *)

Section Weakening.
Context {cf : checker_flags} (Σ : global_env_ext) {wfΣ : wf Σ}.

Lemma convSpecη_weakening Γ Γ' Δ t u :
  is_closed_context (Γ ,,, Γ') -> is_closed_context (Γ ,,, Δ) ->
  is_open_term (Γ ,,, Δ) t -> is_open_term (Γ ,,, Δ) u ->
  Σ ;;; Γ ,,, Δ |- t =η u ->
  Σ ;;; Γ ,,, Γ' ,,, lift_context #|Γ'| 0 Δ |- lift #|Γ'| #|Δ| t =η lift #|Γ'| #|Δ| u.
Proof.
  move=> hΓ' hΔ ht hu h; move: hΔ ht hu; move eΞ: (Γ ,,, Δ) h => Ξ h.
  elim: h Δ eΞ => {Ξ t u} [Ξ t u hs|Ξ na A t|Ξ t u hr|Ξ t u _ ih
                          |Ξ t u v hcl hmid _ ih1 _ ih2|Ξ π t u _ ih] Δ eΞ; subst Ξ => hΔ ht hu.
  - (* convSpec: MetaRocq's weakening, through the algorithmic conversion *)
    apply: convη_spec; apply: cumulAlgo_cumulSpec.
    apply: weakening_ws_cumul_pb => //.
    exact: convSpec_convAlgo_curry.
  - (* eta: [lift] commutes with [lift0 1] *)
    rw /= -Nat.add_1_r -(permute_lift t #|Γ'| #|Δ| 1 0); last exact: convη_eta.
    exact: Nat.le_0_l.
  - by apply: convη_rel; apply: relevance_step_lift.
  - by apply: convη_sym; apply: ih.
  - apply: (convη_trans _ _ _ (lift #|Γ'| #|Δ| u)).
    + exact: is_closed_context_lift.
    + exact: is_open_term_lift.
    + exact: ih1.
    + exact: ih2.
  - (* congruence: the lifted stack, whose context is the lifted context *)
    have [ht1 ht2 ht3] := on_free_vars_zipc _ _ _ ht.
    have [hu1 _ _] := on_free_vars_zipc _ _ _ hu.
    have hl : #|Δ ,,, stack_context π| = #|stack_context π| + #|Δ| by rw length_app.
    have := ih (Δ ,,, stack_context π).
    rw !app_context_assoc hl => /(_ erefl).
    have eo x : on_free_vars (shiftnP #|stack_context π| (shiftnP #|Γ ,,, Δ| xpred0)) x =
                is_open_term (Γ ,,, Δ ,,, stack_context π) x.
    { by rw (on_free_vars_ext _ _ _ (shiftnP_add _ _ _)) [#|Γ ,,, Δ ,,, _|]length_app. }
    rw -!eo on_free_vars_ctx_app hΔ ht2 ht1 hu1 => /(_ erefl erefl erefl) h.
    rw !lift_zipc; apply: convη_ctx.
    by move: h; rw lift_context_app Nat.add_0_r ht3 app_context_assoc.
Qed.

Lemma convSpecη_lift0 Γ Γ' t u :
  is_closed_context (Γ ,,, Γ') -> is_open_term Γ t -> is_open_term Γ u ->
  Σ ;;; Γ |- t =η u -> Σ ;;; Γ ,,, Γ' |- lift0 #|Γ'| t =η lift0 #|Γ'| u.
Proof.
  move=> hΓ'; have := hΓ'; rw on_free_vars_ctx_app => /andP[hΓ _].
  exact: (convSpecη_weakening Γ Γ' []).
Qed.

End Weakening.
