(** * Eta postponement with auxiliary rules: rule steps of the virtual term

    [vr_rule_proof]: a rule step of a
    virtual reduct [M̃] of [M] gives a virtual reduct of [M]. The
    reductions of the arguments of the redex are gathered in [M]; a
    literal argument of [M̃] comes from the same literal ([vrc_prim]), an
    array from an array of the same universe and length; the gathered
    term is an instance of the same patterns ([re_pattern]), hence a
    redex with the same right-hand side, instantiated by related pieces
    ([vr_subst_proof]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICSubstitution PCUICClosed.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewMetaCumulWs EtaDefs EtaPostponeGen EtaPostponeGenSimHead
     EtaPostponeGenSubst.
From VMC.Spec Require EtaCRMin.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Lemma rpat_fills_open (Γ : context) ps xss : rpat_inst ps xss ->
  forallb (is_open_term Γ) (map2 rpat_fill ps xss) -> forallb (is_open_term Γ) (concat xss).
Proof.
  elim=> [|p xs ps1 xss1 e _ ih] //= /andP [h1 /ih h2]; rw forallb_app h2 andb_true_r.
  case: p e h1 => [|i|f|u n] /=; case: xs => [|x [|y vs]] //=.
  - by move=> _ ->.
  - by move=> _ /andP [/andP [-> ->] ->].
Qed.

Section Inv.
Context `{R : rew_rules} (Σ : global_env).

Lemma vr_node_inv Γ a t : vr Σ Γ a t -> (forall na A b, t <> tLambda na A b) ->
  ∑ a0, (Σ ;;; Γ |- a ⇝x* a0) × vrc (vr Σ) Γ a0 t.
Proof.
  case=> [Γ0 M0 m u r' r _ _ _ _ /(_ eta_ann eta_dom r) //|Γ0 M0 M1 M2 h c _].
  by exists M1.
Qed.

Lemma vr_prim_node_inv Γ a p : vr Σ Γ a (tPrim p) ->
  ∑ p0, (Σ ;;; Γ |- a ⇝x* tPrim p0) × onPrims (vr Σ Γ) eq p0 p.
Proof.
  move=> /vr_node_inv /(_ ltac:(discriminate)) [a1 [h c]].
  move e: (tPrim p) c => t c; case: c e h => // p0 p' o [->] h.
  by exists p0.
Qed.

Lemma vr_rpat_fill_inv Γ p xs a0 : #|xs| = rpat_arity p -> vr Σ Γ a0 (rpat_fill p xs) ->
  ∑ xs0, [× Σ ;;; Γ |- a0 ⇝x* rpat_fill p xs0, #|xs0| = rpat_arity p & All2 (vr Σ Γ) xs0 xs].
Proof.
  case: p => [|i|f|u n] /=.
  - case: xs => [|x [|? ?]] //= _ h.
    by exists [a0]; split; [exact: rt_refl|done|constructor].
  - case: xs => // _ /vr_prim_node_inv [p0 [h o]].
    depelim o.
    by exists []; split.
  - case: xs => // _ /vr_prim_node_inv [p0 [h o]].
    depelim o.
    by exists []; split.
  - case: xs => [|ty [|d vs]] //= [hn] /vr_prim_node_inv [p0 [h o]].
    depelim o.
    case: a e v v0 a1 h => u0 ty0 d0 vs0 /= -> h1 h2 hv h.
    exists (ty0 :: d0 :: vs0); split => //=.
    + by rw (All2_length hv) hn.
    + by repeat constructor.
Qed.

Lemma vr_rpat_fills_inv Γ ps xss l0 : rpat_inst ps xss ->
  All2 (vr Σ Γ) l0 (map2 rpat_fill ps xss) ->
  ∑ xss0, [× All2 (redx Σ Γ) l0 (map2 rpat_fill ps xss0), rpat_inst ps xss0 &
    All2 (All2 (vr Σ Γ)) xss0 xss].
Proof.
  move=> hi; elim: hi l0 => [|p xs ps1 xss1 e _ ih] [|a0 l0] //= ha; depelim ha.
  - by exists []; split; constructor.
  - have [xs0 [h0 e0 hx]] := vr_rpat_fill_inv _ _ _ _ e v.
    have [xss0 [hl hi0 hxx]] := ih _ ha.
    by exists (xs0 :: xss0); split; constructor.
Qed.

End Inv.

Section Rule.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R)
  (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ)
  (Δ : context) (M : term) (hΔ : is_closed_context Δ) (hM : is_open_term Δ M).

Lemma vr_rule_proof t u : rew_step Σ t u -> vr Σ Δ M t -> vr Σ Δ M u.
Proof.
  move=> h hv.
  have [kn [ui [ps [xss [r [et eu hi hne hall]]]]]] := re_pattern HE Σ _ _ hE h.
  subst t u.
  have [h0 [args0 [hred hh ha]]] := vr_mkApps_inv_proof HR HE Σ hE Δ M hΔ hM _ _ hv.
  have [a0 [hr0 c]] := vr_node_inv Σ _ _ _ hh (fun _ _ _ => ltac:(discriminate)).
  have {c} ? : a0 = tConst kn ui by move eq: (tConst kn ui) c => t c; case: c eq.
  subst a0.
  have [xss0 [hred' hi0 hxx]] := vr_rpat_fills_inv Σ _ _ _ _ hi ha.
  have hred1 : Σ ;;; Δ |- M ⇝x* mkApps (tConst kn ui) (map2 rpat_fill ps xss0).
  { apply: rt_trans hred _; exact: redx_mkApps. }
  have hred2 : Σ ;;; Δ |- M ⇝x* subst0 (concat xss0) r.
  { apply: rt_trans hred1 _; exact: rew_step_redx (hall _ hi0). }
  have ho1 := redx_open HR Σ (wfΣ := wfΣ) Δ _ _ hΔ hM hred1.
  have ho2 := redx_open HR Σ (wfΣ := wfΣ) Δ _ _ hΔ hM hred2.
  apply: (vr_redx_l Σ _ _ _ _ hred2).
  move: ho1; rw on_free_vars_mkApps => /andP [_ ho1].
  have hs := rpat_fills_open _ _ _ hi0 ho1.
  have ha' : All2 (vr Σ Δ) (concat xss0) (concat xss) by exact: All2_concat.
  move: (concat xss0) (concat xss) hs ha' ho2 => s s' hs ha' ho2.
  set Ξ := repeat vdom #|s|.
  have hsub : untyped_subslet Δ s Ξ.
  { by rw /Ξ; elim: (s) => [|x l ih] /=; constructor. }
  have hΞ : is_closed_context (Δ ,,, Ξ ,,, []).
  { rw /= on_free_vars_ctx_app hΔ /= /Ξ; elim: #|s| => [|n ih] //=.
    by rw on_free_vars_ctx_snoc ih. }
  have hr : is_open_term (Δ ,,, Ξ ,,, []) r.
  { move: ho2; rw !is_open_term_closedn /= length_app /Ξ repeat_length => ho2.
    by have := closedn_subst_eq' s #|Δ| 0 r; rw Nat.add_0_r Nat.add_comm; apply. }
  move: (vr_subst_proof HR Σ (wfΣ := wfΣ) hE Δ Ξ [] s s' r r hsub hs hΞ hr ha' (vr_refl _ _ _)).
  by rw subst_context_nil.
Qed.

End Rule.
