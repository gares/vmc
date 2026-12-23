(** * Eta postponement with auxiliary rules

    [postpone_prod_gen_proof] (P in EtaInvFinal.v): a typed type [T] whose erasure reduces in the erased system [xes] to a
    product reduces to a product. Invariant ([pinv N]) along the
    reduction [erase_dom T ⇝ … ⇝ N]: a virtual reduct [M̃] of [T]
    ([vr Σ Γ T M̃], EtaPostponeGen.v) with [px N M̃] ([M̃] is an
    eta-expansion of [N]). [T] itself is never reduced: the virtual
    reducts record their reductions node by node. [M̃] is hereditarily
    safe ([vr_hsafe_gen]: its reducts are virtual reducts of [T],
    [vr_redx_gen], and those are safe, [vr_safe_all]).
    - An eta step of [N] keeps [px] ([px_eta1]).
    - An extended step of [N] without auxiliary rule is lifted to [M̃]
      ([EtaPostponeLift.px_lift_red1x]), which stays a virtual reduct of
      [T] ([vr_redx_gen]).
    - An auxiliary step is lifted to steps of [M̃] and replacements of
      subterms by regions ([px_lift_aux], [vr_radd]).
    At the end [N] is a product. [M̃] is not a lambda ([vr_lambda_sort]),
    so it is a product ([px_tProd_inv]), and a product virtual reduct of
    [T] is a product reduct of [T] ([vr_prod_inv]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICRedTypeIrrelevance.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingClosed RewMeta RewMetaProved RewMetaSRAll
     RewMetaInv EtaDefs EtaBasic EtaConfl EtaCR EtaSafe EtaSafeTyped EtaPostponeBase
     EtaPostponeSpine EtaPostponeLift EtaPostponeGen EtaPostponeGenRadd
     EtaPostponeGenSim EtaPostponeGenSafe EtaPostponeGenAux.
Import ListNotations.

Set Default Goal Selector "!".

Section Postpone.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HT : rew_rules_typed R)
  (HE : rew_rules_eta R).

Let HR : rew_rules_ok R := rm_ok MB.

(** A reduct of a sort is the sort. *)
Lemma redx_sort (Σ : global_env) Γ s u : rew_env Σ -> Σ ;;; Γ |- tSort s ⇝x* u -> u = tSort s.
Proof.
  move=> hE.
  have h1 : forall Γ0 t u, Σ ;;; Γ0 |- t ⇝x u -> t = tSort s -> False.
  { move=> Γ0 t u0; elim=> {Γ0 t u0} [Γ0 t u0 h|Γ0 t u0 h|Γ0 π t u0 _ ih] e; subst.
    - by depelim h; solve_discr.
    - have [kn [ui [args [cb [e _ _]]]]] := rr_head HR Σ _ _ hE h.
      by case: args e => [|a l] //= /(f_equal isApp); rw isApp_mkApps.
    - case: π e ih => [|se π] /= e ih; first by apply: ih.
      have hz : forall π0 x, zipc x π0 = tSort s -> x = tSort s.
      { elim=> [|se0 π0 ihπ] x //= /ihπ.
        by case: se0 => //=; repeat match goal with x : mfix_hole |- _ => destruct x as [[? []] ?]
          | x : branches_hole |- _ => destruct x as [[? []] ?]
          | x : predicate_hole |- _ => destruct x end. }
      by move/hz: e; case: se. }
  move=> h; move E: (tSort s) h => x h; elim: h E => [y z h|y|y z w _ ih1 _ ih2] E; subst.
  - by case: (h1 _ _ _ h erefl).
  - by [].
  - by move: (ih1 erefl) ih2 => -> /(_ erefl).
Qed.

Lemma pres_let_bodies_refl Γ : All2_fold (fun _ _ => pres_let_bodies) Γ Γ.
Proof.
  elim: Γ => [|d Γ ih]; constructor => //.
  by rw /pres_let_bodies; case: (decl_body d).
Qed.

Section Gen.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ).

Lemma vr_redx_gen Γ M M1 M1' : is_closed_context Γ -> is_open_term Γ M ->
  vr Σ Γ M M1 -> Σ ;;; Γ |- M1 ⇝x* M1' -> vr Σ Γ M M1'.
Proof.
  move=> hΓ hM + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hv //.
  - exact: (vr_red1x_proof HR HE Σ Γ Γ M x y hE hΓ hM (cvr_refl Σ Γ) hv h).
  - exact: ih2 (ih1 hv).
Qed.

Lemma vr_hsafe_gen Γ M M1 T : Σ ;;; Γ |-x M : T -> vr Σ Γ M M1 -> hsafe Σ Γ M1.
Proof.
  move=> hM hv M1' r.
  have [hΓ ho _] := typing_x_closed Σ Γ M _ hE hM.
  apply: safe_all_safe.
  apply: (vr_safe_all_proof MB HT HE Σ Γ Γ M M1' T hE (pres_let_bodies_refl Γ) hM).
  exact: vr_redx_gen hv r.
Qed.

Lemma vr_lambda_sort Γ T s na A b : Σ ;;; Γ |-x T : tSort s -> vr Σ Γ T (tLambda na A b) -> False.
Proof.
  move=> hT hv; move E: (tLambda na A b) hv => t hv.
  case: hv E hT => {Γ T t} [Γ T m u r' r hr ha _ _|Γ T M0 M1 hr c] E hT.
  - have hm := rsr_subject_reduction (rew_sr_proof MB HT) Σ wfΣ Γ T m _ hE hT hr.
    have [na2 [D2 [B2 r2]]] := re_aux_prod HE Σ Γ m _ _ wfΣ hE hm ha.
    by move: (redx_sort Σ Γ s _ hE r2).
  - subst M1; move E': (tLambda na A b) c => t c.
    case: c E' hr => // na0 A0 A1 b0 b1 _ _ _ hr.
    have hm := rsr_subject_reduction (rew_sr_proof MB HT) Σ wfΣ Γ T _ _ hE hT hr.
    exact: (typing_x_lambda_sort_proof MB Σ (wfΣ := wfΣ) Γ _ _ _ s hE hm).
Qed.

Lemma vr_prod_inv Γ T na A B : vr Σ Γ T (tProd na A B) ->
  ∑ na' A' B', Σ ;;; Γ |- T ⇝x* tProd na' A' B'.
Proof.
  move E: (tProd na A B) => t hv.
  case: hv E => {Γ T t} [Γ T m u r' r _ _ _ _|Γ T M0 M1 hr c] E //.
  subst M1; move E': (tProd na A B) c => t c.
  by case: c E' hr => // na0 A0 A1 B0 B1 _ _ _ hr; exists na0, A0, B0.
Qed.

End Gen.

Section Inv.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ) (Γ : context) (T : term) (s : sort)
  (hT : Σ ;;; Γ |-x T : tSort s).

Definition pinv (N : term) : Type := ∑ M1, [× vr Σ Γ T M1, px N M1 & inv Γ N].

Lemma pinv_step N N' : pinv N -> xe1 Σ Γ N N' -> pinv N'.
Proof.
  have [hΓ hTo _] := typing_x_closed Σ Γ T _ hE hT.
  move=> + hx; case: hx => [t u h|t u h] [M1 [hv hp hi]].
  - have hi' : inv Γ (erase_dom u).
    { apply: (xer1_inv HE HR Σ hE (wf_noevar_env (Σ := Σ)) Γ t) => //.
      - exact: typing_x_noevar_ctx hT.
      - by exists u. }
    have hs := vr_hsafe_gen Σ (wfΣ := wfΣ) hE Γ T M1 _ hT hv.
    case: hi => [_ hn ho].
    case: (red1xp_split_proof HR HE Σ Γ t u hE h) => [h1|[v [hpa ev]]].
    + have hc : crel Γ Γ.
      { clear; elim: Γ => [|d Γ' ih]; constructor => //.
        by case: (decl_body d) => // b; exists b; split => //; exact: px_refl. }
      have [M1' [r1 p1]] := px_lift_red1x HR HE Σ Γ Γ t u M1 hE hΓ ho hn hc h1 hp hs.
      exists M1'; split => //.
      * exact: vr_redx_gen hv r1.
      * exact: px_erase_l p1.
    + have ha : asafe Σ M1 by move=> w hw; apply: hs; exact: hw Γ.
      have [M2 [M1' [r1 hr p1]]] := px_lift_aux_proof HR HE Σ t v M1 hE hpa hp ha.
      exists M1'; split => //.
      * have hv2 := vr_redx_gen Σ (wfΣ := wfΣ) hE Γ T M1 M2 hΓ hTo hv (r1 Γ).
        exact: (vr_radd_proof HR HE Σ Γ T M2 M1' hE hΓ hTo hv2 hr).
      * by rw -ev; exact: px_erase_l p1.
  - exists M1; split => //.
    + exact: px_eta1 hp h.
    + exact: peta_inv hi (eta1_peta_proof _ _ h).
Qed.

Lemma pinv_steps N N' : pinv N -> xes Σ Γ N N' -> pinv N'.
Proof.
  move=> + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: pinv_step hx h.
  - exact: ih2 (ih1 hx).
Qed.

End Inv.

Lemma postpone_prod_gen_proof (Σ : global_env_ext) {wfΣ : wf Σ} Γ T s na A B :
  rew_env Σ -> Σ ;;; Γ |-x T : tSort s -> xes Σ Γ (erase_dom T) (tProd na A B) ->
  exists na' A' B', ∥ Σ ;;; Γ |- T ⇝x* tProd na' A' B' ∥.
Proof.
  move=> hE hT h.
  have hi : pinv Σ Γ T (erase_dom T).
  { exists T; split.
    - exact: vr_refl.
    - exact: px_erase_dom.
    - case: (typing_x_closed Σ Γ T _ hE hT) => _ ho _; split.
      + exact: erased_erase_dom.
      + exact: noevar_erase_dom (typing_x_noevar_term _ _ _ _ hT).
      + exact: is_open_term_erase_dom. }
  have [M1 [hv hp _]] := pinv_steps Σ hE Γ T s hT _ _ hi h.
  have hl : ~~ isLambda M1.
  { case: M1 hv {hp} => //= na1 D1 b1 hv.
    case: (vr_lambda_sort Σ (wfΣ := wfΣ) hE Γ T s na1 D1 b1 hT hv). }
  have [na' [A' [B' [E _]]]] := px_tProd_inv na A B M1 hp hl; subst M1.
  have [na2 [A2 [B2 r]]] := vr_prod_inv Σ Γ T na' A' B' hv.
  by exists na2, A2, B2; constructor.
Qed.

End Postpone.
