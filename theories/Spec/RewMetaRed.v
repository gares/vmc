(** * Reduction and conversion facts of the extended system, without typing

    Proofs of the fields of the former hypothesis record [rew_meta_base] about [redx] and
    [ws_cumul_pb_x] that need no typing:
    - [ws_x_red] ([rmb_ws_red]): a well-scoped cumulativity gives common
      reducts up to [compare_term] (MetaRocq's [ws_cumul_pb_red]); by
      induction, no confluence needed;
    - [red_ws_x] ([rmb_red_ws_cumul]): a reduction is a cumulativity
      ([PCUICWellScopedCumulativity.red_ws_cumul_pb]);
    - the inversions of [redx] at a product, an applied inductive and a
      sort ([invert_redx_prod], [invert_redx_mkApps_tInd],
      [invert_redx_sort]; MetaRocq's [invert_red_prod],
      [invert_red_mkApps_tInd], [invert_red_sort]), and at an applied
      symbol that no rule rewrites ([invert_redx_axiom]); a [red1x] step
      is a [red1] step or a rule step under a context ([rew1]), and the
      latter is a parallel rule step ([prew]) whose inversions are in
      RewPar.v;
    - inversions of [eq_term_upto_univ_napp] per term former
      ([eq_napp_prod_l], ..., [eq_mkApps_ind_l/r]);
    - commutation of [redx] with [eq_term_upto_univ] ([redx_eq_term_l],
      [redx_eq_term_r]; MetaRocq's [red_eq_term_upto_univ_l/r]); it
      needs the condition [rr_eq_term] of [rew_rules_ok] (rules are
      compatible with equality up to universes, see below), which the
      integer rules satisfy ([RewPrim.prim_rules_eq_term]);
    - transitivity ([ws_x_trans], [rmb_ws_trans]; MetaRocq's
      [ws_cumul_pb_trans]), from confluence ([RewConfluence.redx_confluent])
      on the middle term: it needs [noevar] premises;
    - context irrelevance of [redx] ([context_pres_let_bodies_redx],
      MetaRocq's [PCUICRedTypeIrrelevance.context_pres_let_bodies_red]):
      a rule step does not read its context; no premise on the rules.

    ** Two corrections to [rmb_ws_trans]

    - Confluence holds only without existential variables. With
      [t := ?e[c]], [u := (λx. ?e[x]) c], [v := ?e[c']] where [c ⇝ c'] is a
      rule step on literals (e.g. [add 1 2 ⇝ 3] of [RewPrim.prim_rules]):
      [u ⇝ t] (beta) and [u ⇝* v] (rule, then beta), so [t ~ u] and
      [u ~ v]; but [t] and [v] only reduce to themselves ([red1] reduces
      in evar arguments only by [red1], and [c] has no [red1] step) and
      are not [compare_term]-related. Hence the premises
      [noevar_env Σ], [noevar_ctx Γ], [noevar u].
    - The rules must be compatible with [compare_term]: [rew_rules_ok]
      allows a rule [f@{l1} ⇝ c] without the rule [f@{l2} ⇝ c] for two
      monomorphic levels [l1], [l2] (substitution and universe
      instantiation keep the rule set as it is); with the constraint
      [l1 = l2], [c ~ f@{l1}] (reduction) and [f@{l1} ~ f@{l2}]
      ([compare_term]), but [c] and [f@{l2}] are irreducible and not
      related. Hence the condition [rr_eq_term] of [rew_rules_ok]
      ([RewRules.rew_rules_eq_term]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICInduction PCUICConfluence PCUICRedTypeIrrelevance PCUICNormal
     PCUICGlobalEnv PCUICUnivSubstitutionConv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewPar RewParConfl RewEvar RewCommute RewConfluence
  PrimRed RewPrim.
Import ListNotations.

Set Default Goal Selector "!".


Lemma mkApps_tInd_not_prod i u args na A B : mkApps (tInd i u) args <> tProd na A B.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

Lemma mkApps_tInd_not_sort i u args s : mkApps (tInd i u) args <> tSort s.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

Lemma mkApps_tInd_not_tConst i u args kn ui args' :
  mkApps (tInd i u) args <> mkApps (tConst kn ui) args'.
Proof. by move=> /mkApps_eq_inj /(_ isT isT) [e _]. Qed.

(** ** Rule steps alone; context irrelevance (no premise on the rules) *)

Section NoHyp.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma rew1_red1x (Σ : global_env) Γ t u : rew1 Σ Γ t u -> Σ ;;; Γ |- t ⇝x u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ π t u _ ih].
  - exact: red1x_rew.
  - exact: red1x_ctx.
Qed.

(** As [PCUICRedTypeIrrelevance.context_pres_let_bodies_red1]. *)
Lemma context_pres_let_bodies_red1x (Σ : global_env_ext) Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' ->
  Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ' |- t ⇝x u.
Proof.
  move=> hp /red1x_red1_rew1 [h|h].
  - by apply: red1x_red1; exact: context_pres_let_bodies_red1 hp h.
  - by apply: rew1_red1x; exact: rew1_ctx_irr h.
Qed.

(** As [PCUICRedTypeIrrelevance.context_pres_let_bodies_red]. *)
Lemma context_pres_let_bodies_redx (Σ : global_env_ext) Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' ->
  Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ' |- t ⇝x* u.
Proof.
  move=> hp; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; exact: context_pres_let_bodies_red1x hp h.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

End NoHyp.

Section RedMeta.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma ws_open (Σ : global_env_ext) pb Γ t u : ws_cumul_pb_x pb Σ Γ t u ->
  [/\ is_closed_context Γ, is_open_term Γ t & is_open_term Γ u].
Proof. by case=> [? ? HΓ Ht Hu _|? ? ? HΓ Ht Hu _ _ _|? ? ? HΓ Ht Hu _ _ _]; split. Qed.


(** ** Common reducts ([rmb_ws_red]) *)

Lemma ws_x_red (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> ws_cumul_pb_x pb Σ Γ t u ->
    ∑ v v', [× Σ ;;; Γ |- t ⇝x* v, Σ ;;; Γ |- u ⇝x* v' &
      compare_term Σ (global_ext_constraints Σ) pb v v'].
Proof.
move=> _; elim=> {t u}
  [t u _ _ _ h|t u v _ _ _ _ r _ [v1 [v2 [h1 h2 h3]]]|t u v _ _ _ _ _ [v1 [v2 [h1 h2 h3]]] r].
- by exists t, u; split => //; exact: rt_refl.
- by exists v1, v2; split => //; exact: rt_trans (rt_step r) h1.
- by exists v1, v2; split => //; exact: rt_trans (rt_step r) h2.
Qed.

(** The converse, as [PCUICWellScopedCumulativity.ws_cumul_pb_alt]. *)
Lemma red_compare_ws_x (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u v v' :
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  Σ ;;; Γ |- t ⇝x* v -> Σ ;;; Γ |- u ⇝x* v' ->
  compare_term Σ (global_ext_constraints Σ) pb v v' -> ws_cumul_pb_x pb Σ Γ t u.
Proof.
move=> hΓ ht hu hv hv' hc.
have ov := redx_open HR Σ (wfΣ := wfΣ) Γ t v hΓ ht hv.
have ov' := redx_open HR Σ (wfΣ := wfΣ) Γ u v' hΓ hu hv'.
apply clos_rt_rt1n_iff in hv; elim: hv ht hc ov => {t} [t|t t1 t2 r _ ih] ht hc ov.
- apply clos_rt_rt1n_iff in hv'; elim: hv' hu hc ov' => {u} [u|u u1 u2 r _ ih] hu hc ov'.
  + exact: wsx_compare.
  + have hu1 := red1x_open HR Σ (wfΣ := wfΣ) Γ u u1 r hΓ hu.
    by apply: wsx_red_r (ih hu1 hc ov') r.
- have ht1 := red1x_open HR Σ (wfΣ := wfΣ) Γ t t1 r hΓ ht.
  by apply: wsx_red_l r (ih ht1 hc ov).
Qed.

(** ** A reduction is a cumulativity ([rmb_red_ws_cumul]) *)

Lemma red_ws_x (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u :
    rew_env Σ -> is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝x* u ->
    ws_cumul_pb_x pb Σ Γ t u.
Proof.
move=> _ hΓ ht h.
have hu := redx_open HR Σ (wfΣ := wfΣ) Γ t u hΓ ht h.
apply: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ pb t u u u hΓ ht hu h); first exact: rt_refl.
reflexivity.
Qed.

(** ** Inversions of the extended reduction *)

(** A rule step under a context is a parallel rule step
    ([RewParConfl.rew1_prew]), hence a sequence of rule steps. *)
Lemma prew_redx (Σ : global_env) Γ t u : prew Σ t u -> Σ ;;; Γ |- t ⇝x* u.
Proof. by move=> h; apply: rews_redx; apply: prew_rews. Qed.

Lemma All2_prew_redx (Σ : global_env) Γ l l' :
  All2 (prew Σ) l l' -> All2 (redx Σ Γ) l l'.
Proof. by move=> h; apply: (All2_impl h) => x y; apply: prew_redx. Qed.

Lemma All2_redx_refl (Σ : global_env) Γ l : All2 (redx Σ Γ) l l.
Proof. by elim: l => [|x l ih]; constructor => //; exact: rt_refl. Qed.

Lemma OnOne2_red1_All2_redx (Σ : global_env) Γ l l' :
  OnOne2 (red1 Σ Γ) l l' -> All2 (redx Σ Γ) l l'.
Proof.
elim=> {l l'} [x y l r|x l l' _ ih].
- by constructor; [exact: rt_step (red1x_red1 _ _ _ _ r)|exact: All2_redx_refl].
- by constructor; [exact: rt_refl|exact: ih].
Qed.

Lemma All2_redx_trans (Σ : global_env) Γ l l' l'' :
  All2 (redx Σ Γ) l l' -> All2 (redx Σ Γ) l' l'' -> All2 (redx Σ Γ) l l''.
Proof.
move=> h; elim: h l'' => {l l'} [|x y l l' r _ ih] l'' h'; first exact: h'.
inversion h' as [|? z ? l1 r' h'']; subst.
by constructor; [exact: rt_trans r r'|exact: ih].
Qed.

(** One step from a product. *)
Lemma red1x_prod_inv (HR : rew_rules_ok R) (Σ : global_env) Γ na A B T :
  rew_env Σ -> Σ ;;; Γ |- tProd na A B ⇝x T ->
  ∑ A' B', [× T = tProd na A' B', Σ ;;; Γ |- A ⇝x* A' & Σ ;;; Γ ,, vass na A |- B ⇝x* B'].
Proof.
move=> hE /red1x_red1_rew1 [h|h].
- depelim h; solve_discr.
  + by exists N1, B; split; [|exact: rt_step (red1x_red1 _ _ _ _ h)|exact: rt_refl].
  + by exists A, N2; split; [|exact: rt_refl|exact: rt_step (red1x_red1 _ _ _ _ h)].
- have /prew_tProd_inv [A' [B' [-> hA hB]]] := rew1_prew HR Σ Γ _ _ hE h.
  by exists A', B'; split => //; apply: prew_redx.
Qed.

(** One step from a sort (none, in fact). *)
Lemma red1x_sort_inv (HR : rew_rules_ok R) (Σ : global_env) Γ s T :
  rew_env Σ -> Σ ;;; Γ |- tSort s ⇝x T -> T = tSort s.
Proof.
move=> hE /red1x_red1_rew1 [h|h].
- by depelim h; solve_discr.
- exact: (@prew_atom_inv _ Σ (tSort s) T I (rew1_prew HR Σ Γ _ _ hE h)).
Qed.

(** One step from an applied inductive type. *)
Lemma red1x_mkApps_tInd_inv (HR : rew_rules_ok R) (Σ : global_env) Γ ind u args T :
  rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x T ->
  ∑ args', (T = mkApps (tInd ind u) args') × All2 (redx Σ Γ) args args'.
Proof.
move=> hE /red1x_red1_rew1 [h|h].
- have [args' [-> ha]] := red1_mkApps_tInd_inv Σ Γ ind u args T h.
  by exists args'; split => //; apply: OnOne2_red1_All2_redx.
- have hp := rew1_prew HR Σ Γ _ _ hE h.
  have [f' [args' [-> hf ha]]] := prew_mkApps_inv Σ (tInd ind u) args T isT (fun _ _ => ltac:(discriminate)) hp.
  rw (@prew_atom_inv _ Σ (tInd ind u) f' I hf).
  by exists args'; split => //; apply: All2_prew_redx.
Qed.

(** Parallel rule steps from an applied symbol that no rule rewrites:
    congruence only. *)
Lemma prew_mkApps_axiom (Σ : global_env) kn ui args t :
  (forall ui' args' u', rew_step Σ (mkApps (tConst kn ui') args') u' -> False) ->
  prew Σ (mkApps (tConst kn ui) args) t ->
  ∑ args', (t = mkApps (tConst kn ui) args') × All2 (prew Σ) args args'.
Proof.
move=> hn; elim/(@rev_ind term): args t => [|a args ih] t /=.
- move=> /prew_tConst_inv [->|hr]; first by exists [].
  by case: (hn _ [] _ hr).
- rw mkApps_app /= => /prew_tApp_inv [[f'' [a' [-> h1 h2]]]|].
  + have [args' [-> ha]] := ih _ h1.
    exists (args' ++ [a']); rw mkApps_app; split => //.
    by apply: All2_app => //; constructor.
  + move=> [kn' [ui' [args1 [args1' [E ha hr]]]]].
    have [[ekn eui] eargs] := mkApps_snoc_decompose (tConst kn ui) _ _ _ _ _ isT E.
    subst kn'; by case: (hn _ _ _ hr).
Qed.

(** One step from an applied symbol without body that no rule rewrites
    (an axiom, e.g. a primitive type). *)
Lemma red1x_mkApps_axiom_inv (HR : rew_rules_ok R) (Σ : global_env) Γ kn ui args T :
  rew_env Σ -> no_body Σ kn ->
  (forall ui' args' u', rew_step Σ (mkApps (tConst kn ui') args') u' -> False) ->
  Σ ;;; Γ |- mkApps (tConst kn ui) args ⇝x T ->
  ∑ args', (T = mkApps (tConst kn ui) args') × All2 (redx Σ Γ) args args'.
Proof.
move=> hE hb hn /red1x_red1_rew1 [h|h].
- have [args' [-> ha]] := red1_mkApps_tConst Σ Γ kn ui args T hb h.
  by exists args'; split => //; apply: OnOne2_red1_All2_redx.
- have [args' [-> ha]] := prew_mkApps_axiom Σ kn ui args T hn (rew1_prew HR Σ Γ _ _ hE h).
  by exists args'; split => //; apply: All2_prew_redx.
Qed.

(** Multi-step inversions. *)

Lemma invert_redx_mkApps_tInd_gen (HR : rew_rules_ok R) (Σ : global_env) Γ ind u args T :
  rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x* T ->
  ∑ args', (T = mkApps (tInd ind u) args') × All2 (redx Σ Γ) args args'.
Proof.
move=> hE h; move E: (mkApps (tInd ind u) args) h => t0 h.
elim: h args E => {t0 T} [x y r|x|x y z _ ih1 _ ih2] args E; subst x.
- exact: red1x_mkApps_tInd_inv HR Σ Γ _ _ _ _ hE r.
- by exists args; split => //; apply: All2_redx_refl.
- have [args1 [? h1]] := ih1 _ erefl; subst y.
  have [args2 [-> h2]] := ih2 _ erefl.
  by exists args2; split => //; apply: All2_redx_trans h1 h2.
Qed.

Lemma invert_redx_axiom (HR : rew_rules_ok R) (Σ : global_env) Γ kn ui args T :
  rew_env Σ -> no_body Σ kn ->
  (forall ui' args' u', rew_step Σ (mkApps (tConst kn ui') args') u' -> False) ->
  Σ ;;; Γ |- mkApps (tConst kn ui) args ⇝x* T ->
  ∑ args', (T = mkApps (tConst kn ui) args') × All2 (redx Σ Γ) args args'.
Proof.
move=> hE hb hn h; move E: (mkApps (tConst kn ui) args) h => t0 h.
elim: h args E => {t0 T} [x y r|x|x y z _ ih1 _ ih2] args E; subst x.
- exact: red1x_mkApps_axiom_inv HR Σ Γ _ _ _ _ hE hb hn r.
- by exists args; split => //; apply: All2_redx_refl.
- have [args1 [? h1]] := ih1 _ erefl; subst y.
  have [args2 [-> h2]] := ih2 _ erefl.
  by exists args2; split => //; apply: All2_redx_trans h1 h2.
Qed.

Lemma invert_redx_sort_gen (HR : rew_rules_ok R) (Σ : global_env) Γ s T :
  rew_env Σ -> Σ ;;; Γ |- tSort s ⇝x* T -> T = tSort s.
Proof.
move=> hE h; move E: (tSort s) h => t0 h.
elim: h E => {t0 T} [x y r|x|x y z _ ih1 _ ih2] E; subst x => //.
- exact: red1x_sort_inv HR Σ Γ _ _ hE r.
- by move: (ih1 erefl) => Ey; subst y; exact: ih2.
Qed.

(** [rmb_invert_redx_sort] *)
Lemma invert_redx_sort (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ s T :
    rew_env Σ -> Σ ;;; Γ |- tSort s ⇝x* T -> T = tSort s.
Proof. exact: invert_redx_sort_gen HR Σ Γ s T. Qed.

(** [rmb_invert_redx_mkApps_tInd] *)
Lemma invert_redx_mkApps_tInd (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u args T :
    rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x* T ->
    ∑ args', (T = mkApps (tInd ind u) args') × All2 (redx Σ Γ) args args'.
Proof. exact: invert_redx_mkApps_tInd_gen HR Σ Γ ind u args T. Qed.

Lemma All2_fold_pres_refl' Γ : All2_fold (fun _ _ => pres_let_bodies) Γ Γ.
Proof. by elim: Γ => [|[na [b|] ty] Γ IH]; constructor. Qed.

(** The product inversion changes the context of the codomain: a
    reduction of the codomain is under the reduced domain
    ([context_pres_let_bodies_redx]: reduction only depends on the
    let-bodies of the context). *)
Lemma redx_vass_irr (Σ : global_env_ext) Γ na na' A A' t u :
  Σ ;;; Γ ,, vass na' A' |- t ⇝x* u -> Σ ;;; Γ ,, vass na A |- t ⇝x* u.
Proof.
apply: context_pres_let_bodies_redx.
by constructor; [exact: All2_fold_pres_refl'|exact: tt].
Qed.

(** [rmb_invert_redx_prod] *)
Lemma invert_redx_prod (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ na A B T :
    rew_env Σ -> Σ ;;; Γ |- tProd na A B ⇝x* T ->
    ∑ A' B', [× T = tProd na A' B', Σ ;;; Γ |- A ⇝x* A' & Σ ;;; Γ ,, vass na A |- B ⇝x* B'].
Proof.
move=> hE h; move E: (tProd na A B) h => t0 h.
elim: h A B E => {t0 T} [x y r|x|x y z _ ih1 _ ih2] A B E; subst x.
- exact: red1x_prod_inv HR Σ Γ _ _ _ _ hE r.
- by exists A, B; split; [|exact: rt_refl|exact: rt_refl].
- have [A1 [B1 [? hA1 hB1]]] := ih1 _ _ erefl; subst y.
  have [A2 [B2 [-> hA2 hB2]]] := ih2 _ _ erefl.
  exists A2, B2; split; [by []|exact: rt_trans hA1 hA2|].
  exact: rt_trans hB1 (redx_vass_irr _ _ _ _ _ _ _ _ hB2).
Qed.

End RedMeta.

(** ** Commutation of the rules with equality up to universes ([rr_eq_term]) *)

Section PrewEq.
Context `{R : rew_rules} (HReq : rew_rules_eq_term) (Σ Σ' : global_env)
  (cu : conv_pb -> Universe.t -> Universe.t -> Prop) (cs : conv_pb -> sort -> sort -> Prop)
  (rcu : RelationClasses.Reflexive (cu Conv)) (rcs : RelationClasses.Reflexive (cs Conv))
  (scu : forall pb, RelationClasses.subrelation (cu Conv) (cu pb))
  (scs : forall pb, RelationClasses.subrelation (cs Conv) (cs pb)).

Local Abbreviation eqt pb napp := (eq_term_upto_univ_napp Σ' cu cs pb napp).

Definition prew_eq_P t u : Type :=
  forall pb napp t', eqt pb napp t t' -> ∑ u', prew Σ t' u' × eqt pb napp u u'.

Local Abbreviation P' := (fun t u => (prew Σ t u × prew_eq_P t u)%type).

Lemma prew_eq_atom t : prew_eq_P t t.
Proof. by move=> pb napp t' h; exists t'; split; [exact: prew_refl|]. Qed.

Lemma All2_prew_eq_zip l l1 l' :
  All2 P' l l1 -> All2 (eqt Conv 0) l l' ->
  ∑ l'', All2 (prew Σ) l' l'' × All2 (eqt Conv 0) l1 l''.
Proof.
move=> h; elim: h l' => {l l1} [|x y l l1 [_ ih1] _ ih] l' h'.
- by inversion h'; subst; exists []; split; constructor.
- inversion h' as [|? z ? l2 hz h'']; subst.
  have [z' [hz1 hz2]] := ih1 _ _ _ hz.
  have [l'' [h1 h2]] := ih _ h''.
  by exists (z' :: l''); split; constructor.
Qed.

Lemma All2_prew_eq_brs (brs brs1 brs' : list (branch term)) :
  All2 (fun br br1 => (bcontext br = bcontext br1) × P' (bbody br) (bbody br1)) brs brs1 ->
  eq_branches (eqt Conv 0) brs brs' ->
  ∑ brs'', All2 (fun br br' => (bcontext br = bcontext br') × prew Σ (bbody br) (bbody br'))
      brs' brs'' × eq_branches (eqt Conv 0) brs1 brs''.
Proof.
move=> h; elim: h brs' => {brs brs1} [|x y l l1 [ec [_ ih1]] _ ih] brs' h'.
- by inversion h'; subst; exists []; split; constructor.
- inversion h' as [|? z ? l2 [hctx hz] h'']; subst.
  have [b' [hb1 hb2]] := ih1 _ _ _ hz.
  have [l'' [h1 h2]] := ih _ h''.
  exists ({| bcontext := bcontext z; bbody := b' |} :: l''); split; constructor => //.
  by split => //=; rw -ec.
Qed.

Lemma All2_prew_eq_mfix (mfix mfix1 mfix' : mfixpoint term) :
  All2 (fun d d1 => P' d.(dtype) d1.(dtype) × P' d.(dbody) d1.(dbody) ×
    (d.(dname) = d1.(dname)) × (d.(rarg) = d1.(rarg))) mfix mfix1 ->
  eq_mfixpoint (eqt Conv 0) mfix mfix' ->
  ∑ mfix'', All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix' mfix'' ×
    eq_mfixpoint (eqt Conv 0) mfix1 mfix''.
Proof.
move=> h; elim: h mfix' => {mfix mfix1} [|x y l l1 [[_ iht] [[_ ihb] [en er]]] _ ih] mfix' h'.
- by inversion h'; subst; exists []; split; constructor.
- inversion h' as [|? z ? l2 [ht [hb [hr hn]]] h'']; subst.
  have [t' [ht1 ht2]] := iht _ _ _ ht.
  have [b' [hb1 hb2]] := ihb _ _ _ hb.
  have [l'' [h1 h2]] := ih _ h''.
  exists ({| dname := dname z; dtype := t'; dbody := b'; rarg := rarg z |} :: l'').
  split; constructor => //=.
  by rw -en -er.
Qed.

Lemma prew_eq_term_l t u : prew Σ t u -> prew_eq_P t u.
Proof.
move=> h; apply: (prew_rect_all Σ prew_eq_P) h => {t u}; try by move=> *; apply: prew_eq_atom.
- move=> kn ui args args' u ha hr pb napp t' h.
  have [u0 [l' [[h1 h2] ->]]] := eq_term_upto_univ_napp_mkApps_l_inv _ _ _ _ _ _ _ _ h.
  have [ui' [-> hui]] := eq_napp_const_l _ _ _ _ _ _ _ _ h1.
  have [l'' [hp he]] := All2_prew_eq_zip _ _ _ ha h2.
  have hl : eqt Conv 0 (mkApps (tConst kn ui) args') (mkApps (tConst kn ui') l'').
  { by apply: eq_term_upto_univ_napp_mkApps => //; constructor. }
  have [u'' [hr' hu]] := HReq Σ Σ' cu cs _ _ _ rcu rcs hr hl.
  exists u''; split; first exact: prew_rule hp hr'.
  exact: (eq_term_upto_univ_leq Σ' cu cs pb 0 napp (scu pb) (scs pb) (Nat.le_0_l _) _ _ hu).
- move=> na A A' B B' [_ ihA] [_ ihB] pb napp t' h.
  have [na' [A1 [B1 [-> hn hA hB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ h.
  have [A2 [hA1 hA2]] := ihA _ _ _ hA.
  have [B2 [hB1 hB2]] := ihB _ _ _ hB.
  by exists (tProd na' A2 B2); split; constructor.
- move=> na A A' b b' [_ ihA] [_ ihb] pb napp t' h.
  have [na' [A1 [b1 [-> hn hA hb]]]] := eq_napp_lambda_l _ _ _ _ _ _ _ _ _ h.
  have [A2 [hA1 hA2]] := ihA _ _ _ hA.
  have [b2 [hb1 hb2]] := ihb _ _ _ hb.
  by exists (tLambda na' A2 b2); split; constructor.
- move=> na d d' A A' b b' [_ ihd] [_ ihA] [_ ihb] pb napp t' h.
  have [na' [d1 [A1 [b1 [-> hn hd hA hb]]]]] := eq_napp_letin_l _ _ _ _ _ _ _ _ _ _ h.
  have [d2 [hd1 hd2]] := ihd _ _ _ hd.
  have [A2 [hA1 hA2]] := ihA _ _ _ hA.
  have [b2 [hb1 hb2]] := ihb _ _ _ hb.
  by exists (tLetIn na' d2 A2 b2); split; constructor.
- move=> f f' a a' [_ ihf] [_ iha] pb napp t' h.
  have [f1 [a1 [-> hf ha]]] := eq_napp_app_l _ _ _ _ _ _ _ _ h.
  have [f2 [hf1 hf2]] := ihf _ _ _ hf.
  have [a2 [ha1 ha2]] := iha _ _ _ ha.
  by exists (tApp f2 a2); split; constructor.
- move=> ci p p1 c c1 brs brs1 hpar hu hctx [_ ihret] [_ ihc] hbrs pb napp t' h.
  have [p' [c' [brs' [-> [hpar' [hu' [hctx' hret']]] hc hb]]]] :=
    eq_napp_case_l _ _ _ _ _ _ _ _ _ _ h.
  have [pars'' [hp1 hp2]] := All2_prew_eq_zip _ _ _ hpar hpar'.
  have [ret'' [hr1 hr2]] := ihret _ _ _ hret'.
  have [c'' [hc1 hc2]] := ihc _ _ _ hc.
  have [brs'' [hb1 hb2]] := All2_prew_eq_brs _ _ _ hbrs hb.
  pose p'' := {| pparams := pars''; puinst := puinst p'; pcontext := pcontext p';
                 preturn := ret'' |}.
  exists (tCase ci p'' c'' brs''); split.
  + exact: (prew_case Σ ci p' p'' c' c'' brs' brs'' hp1 erefl erefl hr1 hc1 hb1).
  + constructor => //.
    by rw /eq_predicate /= -hu -hctx.
- move=> pr c c1 [_ ihc] pb napp t' h.
  have [c' [-> hc]] := eq_napp_proj_l _ _ _ _ _ _ _ _ h.
  have [c'' [hc1 hc2]] := ihc _ _ _ hc.
  by exists (tProj pr c''); split; constructor.
- move=> mfix mfix1 idx hm pb napp t' h.
  have [mfix' [-> hm']] := eq_napp_fix_l _ _ _ _ _ _ _ _ h.
  have [mfix'' [h1 h2]] := All2_prew_eq_mfix _ _ _ hm hm'.
  by exists (tFix mfix'' idx); split; constructor.
- move=> mfix mfix1 idx hm pb napp t' h.
  have [mfix' [-> hm']] := eq_napp_cofix_l _ _ _ _ _ _ _ _ h.
  have [mfix'' [h1 h2]] := All2_prew_eq_mfix _ _ _ hm hm'.
  by exists (tCoFix mfix'' idx); split; constructor.
- move=> p p1 hp pb napp t' h.
  have [p' [-> hp']] := eq_napp_prim_l _ _ _ _ _ _ _ h.
  case: hp hp' => [i|f|s|a a1 hu [_ ihd] [_ iht] hv] hp'.
  + by exists (tPrim p'); split; [exact: prew_refl|constructor].
  + by exists (tPrim p'); split; [exact: prew_refl|constructor].
  + by exists (tPrim p'); split; [exact: prew_refl|constructor].
  + depelim hp'.
    have [d'' [hd1 hd2]] := ihd _ _ _ e.
    have [t'' [ht1 ht2]] := iht _ _ _ e0.
    have [v'' [hv1 hv2]] := All2_prew_eq_zip _ _ _ hv a2.
    pose a'' := {| array_universe := array_universe a'; array_type := t'';
                   array_default := d''; array_value := v'' |}.
    exists (tPrim (primArray; primArrayModel a'')); split.
    * by constructor; constructor.
    * by constructor; constructor => //=; rw -hu.
Qed.

End PrewEq.

(** The same on the right, by flipping the relations. *)
Lemma prew_eq_term_r `{R : rew_rules} (HReq : rew_rules_eq_term) (Σ Σ' : global_env)
  (cu : conv_pb -> Universe.t -> Universe.t -> Prop) (cs : conv_pb -> sort -> sort -> Prop) :
  RelationClasses.Reflexive (cu Conv) -> RelationClasses.Reflexive (cs Conv) ->
  (forall pb, RelationClasses.subrelation (cu Conv) (cu pb)) ->
  (forall pb, RelationClasses.subrelation (cs Conv) (cs pb)) ->
  forall t u, prew Σ t u -> forall pb napp t', eq_term_upto_univ_napp Σ' cu cs pb napp t' t ->
  ∑ u', prew Σ t' u' × eq_term_upto_univ_napp Σ' cu cs pb napp u' u.
Proof.
move=> rcu rcs scu scs t u h pb napp t' e.
pose fu := fun pb x y => cu pb y x; pose fs := fun pb x y => cs pb y x.
have e' : eq_term_upto_univ_napp Σ' fu fs pb napp t t'.
{ by apply: (eq_term_upto_univ_napp_flip _ cu fu cs fs) e => x y. }
have [u' [h1 h2]] := prew_eq_term_l HReq Σ Σ' fu fs (fun x => rcu x) (fun x => rcs x)
  (fun pb x y hxy => scu pb y x hxy) (fun pb x y hxy => scs pb y x hxy) t u h pb napp t' e'.
exists u'; split => //.
by apply: (eq_term_upto_univ_napp_flip _ fu cu fs cs) h2 => x y.
Qed.

(** ** Commutation of [redx] with equality up to universes

    MetaRocq's [red_eq_term_upto_univ_l/r] (PCUICConfluence.v): a [red1]
    step by [red1_eq_term_upto_univ_l/r], a rule step under a context as
    a parallel rule step ([prew_eq_term_l/r]). *)
Section RedxEq.
Context `{R : rew_rules} (HR : rew_rules_ok R) (HReq : rew_rules_eq_term)
  (Σ Σ' : global_env) (hE : rew_env Σ)
  {cu : conv_pb -> Universe.t -> Universe.t -> Prop} {cs : conv_pb -> sort -> sort -> Prop}
  {pb : conv_pb}
  {preorder_univ_conv : RelationClasses.PreOrder (cu Conv)}
  {preorder_univ_pb : RelationClasses.PreOrder (cu pb)}
  {preorder_sort_conv : RelationClasses.PreOrder (cs Conv)}
  {preorder_sort_pb : RelationClasses.PreOrder (cs pb)}
  {sub_univ : RelationClasses.subrelation (cu Conv) (cu pb)}
  {sub_sort : RelationClasses.subrelation (cs Conv) (cs pb)}
  {hsubst_univ : SubstUnivPreserving (cu Conv) (cu Conv)}
  {hsubst_sort_conv : SubstUnivPreserving (cu Conv) (cs Conv)}
  {hsubst_sort_pb : SubstUnivPreserving (cu Conv) (cs pb)}
  (scu : forall pb, RelationClasses.subrelation (cu Conv) (cu pb))
  (scs : forall pb, RelationClasses.subrelation (cs Conv) (cs pb)).

Lemma redx_eq_term_l Γ u v u' :
  eq_term_upto_univ Σ' cu cs pb u u' -> Σ ;;; Γ |- u ⇝x* v ->
  ∑ v', (Σ ;;; Γ |- u' ⇝x* v') × eq_term_upto_univ Σ' cu cs pb v v'.
Proof.
move=> e r; elim: r u' e => {u v} [x y r|x|x y z _ ih1 _ ih2] u' e.
- case/red1x_red1_rew1: r => r.
  + have [v' [r' e']] := red1_eq_term_upto_univ_l (Σ := Σ) (Σ' := Σ') cu cs pb 0 Γ x y u'
      _ _ _ _ _ _ _ _ _ e r.
    by exists v'; split => //; exact: rt_step (red1x_red1 _ _ _ _ r').
  + have [v' [hp' e']] := prew_eq_term_l HReq Σ Σ' cu cs _ _ scu scs x y
      (rew1_prew HR Σ Γ _ _ hE r) pb 0 u' e.
    by exists v'; split => //; exact: prew_redx.
- by exists u'; split => //; exact: rt_refl.
- have [v1 [r1 e1]] := ih1 _ e.
  have [v2 [r2 e2]] := ih2 _ e1.
  by exists v2; split => //; exact: rt_trans r1 r2.
Qed.

Lemma redx_eq_term_r Γ u v u' :
  eq_term_upto_univ Σ' cu cs pb u' u -> Σ ;;; Γ |- u ⇝x* v ->
  ∑ v', (Σ ;;; Γ |- u' ⇝x* v') × eq_term_upto_univ Σ' cu cs pb v' v.
Proof.
move=> e r; elim: r u' e => {u v} [x y r|x|x y z _ ih1 _ ih2] u' e.
- case/red1x_red1_rew1: r => r.
  + have [v' [r' e']] := red1_eq_term_upto_univ_r (Σ := Σ) (Σ' := Σ') (cmp_universe := cu)
      (cmp_sort := cs) (pb := pb) (napp := 0) (Γ := Γ) _ _ _ _ _ _ _ _ _ e r.
    by exists v'; split => //; exact: rt_step (red1x_red1 _ _ _ _ r').
  + have [v' [hp' e']] := prew_eq_term_r HReq Σ Σ' cu cs _ _ scu scs x y
      (rew1_prew HR Σ Γ _ _ hE r) pb 0 u' e.
    by exists v'; split => //; exact: prew_redx.
- by exists u'; split => //; exact: rt_refl.
- have [v1 [r1 e1]] := ih1 _ e.
  have [v2 [r2 e2]] := ih2 _ e1.
  by exists v2; split => //; exact: rt_trans r1 r2.
Qed.

End RedxEq.

(** ** Transitivity ([rmb_ws_trans], corrected: see the header) *)

Lemma ws_x_trans `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R)
    (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb t u v :
    rew_env Σ -> noevar_env Σ -> noevar_ctx Γ -> noevar u ->
    ws_cumul_pb_x pb Σ Γ t u -> ws_cumul_pb_x pb Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t v.
Proof.
move=> hE hΣe hΓe hue h1 h2.
have [hΓ ht hu] := ws_open _ _ _ _ _ h1.
have [_ _ hv] := ws_open _ _ _ _ _ h2.
have [t1 [u1 [ht1 hu1 c1]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h1.
have [u2 [v2 [hu2 hv2 c2]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h2.
have [w [hw1 hw2]] := redx_confluent HR Σ (wfΣ := wfΣ) Γ u u1 u2 hE hΣe hΓe hΓ hu hue hu1 hu2.
have scu : forall pb', RelationClasses.subrelation (compare_universe Σ Conv)
    (compare_universe Σ pb') by move=> pb'; tc.
have scs : forall pb', RelationClasses.subrelation (compare_sort Σ Conv)
    (compare_sort Σ pb') by move=> pb'; tc.
have [t2 [ht2 c1']] := redx_eq_term_r HR (rr_eq_term HR) Σ Σ hE (pb := pb) scu scs Γ u1 w t1 c1 hw1.
have [v3 [hv3 c2']] := redx_eq_term_l HR (rr_eq_term HR) Σ Σ hE (pb := pb) scu scs Γ u2 w v2 c2 hw2.
apply: (red_compare_ws_x HR Σ (wfΣ := wfΣ) Γ pb t v t2 v3 hΓ ht hv).
- exact: rt_trans ht1 ht2.
- exact: rt_trans hv2 hv3.
- by transitivity w.
Qed.
