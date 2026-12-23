(** * Confluence of the erased system (4): Hindley–Rosen

    The extended steps followed by the erasure ([xers]) are confluent on
    erased terms with no existential variable ([xers_confluent]): a path
    of [xers] from the erasure of [s] is matched by steps at minimal
    arity from [s] ([xers_min], by [EtaCRSim.red1xp_min] and
    [EtaCRLift.redx_min_lift]), which are confluent
    ([RewConfluence.redx_confluent] for [EtaCRMin.rules_min_ok]) and
    erase back into [xers] ([EtaCRSim.redx_min_xers]). With eta
    ([etas_confluent_proof]) and the strip lemma of their commutation
    ([xer1_peta_proof], lifted to [xers] by [xers_peta]), the union is
    confluent ([xes_confluent_proof], [diamond_confl_inv]
    on [xers] and parallel eta). The invariant: erased, no existential
    variable, scoped. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICOnFreeVars
     PCUICTyping PCUICReduction.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewConfluence RewMetaInv EtaDefs EtaBasic
     EtaDom EtaConfl EtaCommute EtaCRMin EtaCRSim EtaCRLift.
From VMC.Util Require Import Lists.
Import ListNotations.

Set Default Goal Selector "!".

Section CR.
Context `{R : rew_rules} {cf : checker_flags} (HE : rew_rules_eta R) (HR : rew_rules_ok R)
  (Σ0 : global_env) {wfΣ0 : wf Σ0} (henv : @rew_env R Σ0) (hΣe : noevar_env Σ0).

Notation Rmin := (rules_min HE Σ0).

Let hok : rew_rules_ok Rmin := @rules_min_ok _ _ HE Σ0 HR henv wfΣ0.

(** ** Paths of [xers] as steps at minimal arity *)

Lemma xers_min Γ t u : noevar_ctx Γ -> xers Σ0 Γ t u ->
  forall s, erase_dom s = t -> noevar s -> ∑ z, @redx Rmin Σ0 Γ s z × erase_dom z = u.
Proof.
  move=> hΓe; elim=> {t u} [t u [u0 [h ->]]|t|t y u _ ih1 _ ih2] s E hs.
  - have [z [hz ez]] := red1xp_min HE HR Σ0 henv _ _ _ h.
    have hΓ : ctx_er Γ Γ by [].
    have Et : erase_dom t = erase_dom s by rw -E erase_dom_idem.
    have [z' [hz' ez']] := redx_min_lift HE HR Σ0 henv _ _ _ hΣe hz _ _ hΓe hΓ Et hs.
    by exists z'; split => //; rw ez' ez.
  - by exists s; split; [exact: rt_refl|].
  - have [z1 [h1 e1]] := ih1 _ E hs.
    have hz1 : noevar z1 by apply: redx_min_noevar h1.
    have [z2 [h2 e2]] := ih2 _ e1 hz1.
    by exists z2; split => //; exact: rt_trans h1 h2.
Qed.

(** ** The invariant *)

Definition inv (Γ : context) t : Prop := [/\ erased t, noevar t & is_open_term Γ t].

Lemma xer1_inv Γ t u : noevar_ctx Γ -> is_closed_context Γ -> inv Γ t -> xer1 Σ0 Γ t u ->
  inv Γ u.
Proof.
  move=> hΓe hΓ [_ hn ho] [u0 [h ->]].
  have [z [hz ez]] := red1xp_min HE HR Σ0 henv _ _ _ h.
  rw -ez; split.
  - exact: erased_erase_dom.
  - by apply: noevar_erase_dom; apply: redx_min_noevar hz.
  - apply: is_open_term_erase_dom.
    exact: (@redx_open Rmin cf hok (empty_ext Σ0) wfΣ0 Γ t z hΓ ho hz).
Qed.

Lemma xers_inv Γ t u : noevar_ctx Γ -> is_closed_context Γ -> inv Γ t -> xers Σ0 Γ t u ->
  inv Γ u.
Proof.
  move=> hΓe hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: xer1_inv hΓe hΓ hx h.
  - exact: ih2 (ih1 hx).
Qed.

Lemma peta_inv Γ t u : inv Γ t -> peta t u -> inv Γ u.
Proof.
  move=> [he hn ho] h; split.
  - exact: peta_erased h he.
  - exact: peta_noevar_proof h hn.
  - exact: peta_on_free_vars_proof h ho.
Qed.

(** ** Confluence of [xers] *)

Lemma xers_confluent Γ t u v : noevar_ctx Γ -> is_closed_context Γ -> inv Γ t ->
  xers Σ0 Γ t u -> xers Σ0 Γ t v -> ∑ w, xers Σ0 Γ u w × xers Σ0 Γ v w.
Proof.
  move=> hΓe hΓ [he hn ho] hu hv.
  have [z1 [h1 e1]] := xers_min _ _ _ hΓe hu t he hn.
  have [z2 [h2 e2]] := xers_min _ _ _ hΓe hv t he hn.
  have [w [hw1 hw2]] := @redx_confluent Rmin cf hok (empty_ext Σ0) wfΣ0 Γ t z1 z2 erefl hΣe hΓe hΓ
    ho hn h1 h2.
  exists (erase_dom w); split.
  - by rw -e1; apply: redx_min_xers hw1.
  - by rw -e2; apply: redx_min_xers hw2.
Qed.

(** ** Strip lemma of [xers] against parallel eta *)

Lemma xers_peta Γ t u v : noevar_ctx Γ -> is_closed_context Γ -> inv Γ t ->
  xers Σ0 Γ t u -> peta t v -> ∑ w, peta u w × xers Σ0 Γ v w.
Proof.
  move=> hΓe hΓ + h; elim: h v => {t u} [t u h|t|t y u h1 ih1 _ ih2] v ht hv.
  - case: ht => he hn ho.
    exact: (@xer1_peta_proof R cf HR HE Σ0 wfΣ0 Γ t u v henv hΓ ho he hn h hv).
  - by exists v; split; [|exact: rt_refl].
  - have [w1 [hw1 hv1]] := ih1 _ ht hv.
    have [w2 [hw2 hv2]] := ih2 _ (xers_inv _ _ _ hΓe hΓ ht h1) hw1.
    by exists w2; split => //; exact: rt_trans hv1 hv2.
Qed.

End CR.

(** ** Confluence of the erased system *)

Section Final.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma xes_confluent_proof (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t u v :
  rew_env Σ -> noevar_ctx Γ -> is_closed_context Γ -> is_open_term Γ t -> noevar t ->
  erased t -> xes Σ Γ t u -> xes Σ Γ t v -> ∑ w, xes Σ Γ u w × xes Σ Γ v w.
Proof.
  move=> henv hΓe hΓ ho hn he hu hv.
  have hΣe : noevar_env Σ by exact: wf_noevar_env.
  pose T x y := (@xers R Σ Γ x y + peta x y)%type.
  have Txes x y : T x y -> xes Σ Γ x y.
  { case=> h.
    - elim: h => [x0 y0 [u0 [h0 ->]]|x0|x0 y0 z0 _ ih1 _ ih2].
      + by apply: rt_step; apply: xe1_red.
      + exact: rt_refl.
      + exact: rt_trans ih1 ih2.
    - elim: (peta_etas_proof _ _ h) => [x0 y0 h0|x0|x0 y0 z0 _ ih1 _ ih2].
      + by apply: rt_step; apply: xe1_eta.
      + exact: rt_refl.
      + exact: rt_trans ih1 ih2. }
  have Tsxes x y : clos_refl_trans T x y -> xes Σ Γ x y.
  { elim=> [x0 y0 h|x0|x0 y0 z0 _ ih1 _ ih2]; [exact: Txes|exact: rt_refl|exact: rt_trans ih1 ih2]. }
  have xesT x y : xes Σ Γ x y -> clos_refl_trans T x y.
  { elim=> [x0 y0 [x1 y1 h|x1 y1 h]|x0|x0 y0 z0 _ ih1 _ ih2].
    - by apply: rt_step; left; apply: rt_step; exists y1.
    - by apply: rt_step; right; apply: eta1_peta_proof.
    - exact: rt_refl.
    - exact: rt_trans ih1 ih2. }
  have hI x y : inv Γ x -> T x y -> inv Γ y.
  { move=> hx [h|h].
    - exact: (@xers_inv R cf HE HR Σ wfΣ henv hΣe Γ x y hΓe hΓ hx h).
    - exact: peta_inv hx h. }
  have hdiam x y z : inv Γ x -> T x y -> T x z -> ∑ w, T y w × T z w.
  { move=> hx [hy|hy] [hz|hz].
    - have [w [h1 h2]] := @xers_confluent R cf HE HR Σ wfΣ henv hΣe Γ x y z hΓe hΓ hx hy hz.
      by exists w; split; left.
    - have [w [h1 h2]] := @xers_peta R cf HE HR Σ wfΣ henv hΣe Γ x y z hΓe hΓ hx hy hz.
      by exists w; split; [right|left].
    - have [w [h1 h2]] := @xers_peta R cf HE HR Σ wfΣ henv hΣe Γ x z y hΓe hΓ hx hz hy.
      by exists w; split; [left|right].
    - have [w [h1 h2]] := peta_diamond_proof _ _ _ hy hz.
      by exists w; split; right. }
  have ht : inv Γ t by split.
  have [w [h1 h2]] := diamond_confl_inv T (inv Γ) hI hdiam _ _ _ ht (xesT _ _ hu) (xesT _ _ hv).
  by exists w; split; apply: Tsxes.
Qed.

End Final.
