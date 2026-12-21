(** * Eta postponement: the typing facts of the expansion

    A typed term is hereditarily safe ([EtaPostponeLift.hsafe]): its
    reducts are typed (subject reduction, [RewMetaSRAll.rew_sr_proof]) and
    typed terms are safe ([EtaSafe.typing_x_safe_proof]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Spec Require Import RewRules RewTyping RewMeta RewMetaSRAll EtaDefs EtaSafe
     EtaPostponeLift.

Set Default Goal Selector "!".

Section Typed.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HT : rew_rules_typed R)
  (HE : rew_rules_eta R).

Lemma typed_hsafe (Σ : global_env_ext) {wfΣ : wf Σ} Γ t T :
  rew_env Σ -> Σ ;;; Γ |-x t : T -> hsafe Σ Γ t.
Proof.
  move=> hΣ ht u hu.
  apply: (typing_x_safe_proof MB HE Σ Γ u T hΣ).
  exact: rsr_subject_reduction (rew_sr_proof MB HT) Σ wfΣ Γ t u T hΣ ht hu.
Qed.

End Typed.
