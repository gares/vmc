(** * Weakening for the extended typing (replay of PCUICWeakeningTyp)

    The weakening of the local context for [RewTyping.typing_x], from the
    renaming lemma [RewMetaRenameTyp.typing_rename_x] applied to the
    weakening renaming [lift_renaming] (MetaRocq's [PCUICWeakeningTyp]:
    [weakening_wf_local], [weakening_typing], [weakening], same proofs).
    The syntactic facts are MetaRocq's ([PCUICWeakeningConv.weakening_renaming],
    [rename_context_lift_context]).

    [weakening_typing_x] and [weakening_x] are the statements of the
    former fields [rmb_weakening_typing] and [rmb_weakening] of
    the former hypothesis record [rew_meta_base] (RewMetaProved.v).
    Their premise [rew_env Σ] is not used. They take, as the renaming
    lemma does, the rule conditions [rew_rules_ok R] (for the renaming of
    the extended cumulativity, [RewMetaSubst.cumulSpecx_renameP]). *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICSigmaCalculus PCUICRenameDef PCUICRenameConv PCUICOnFreeVars PCUICWeakeningConv
  PCUICCumulativitySpec PCUICClosed PCUICClosedTyp.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewMetaRenameTyp.

Set Default Goal Selector "!".

Section Weakening.
Context `{R : rew_rules} {cf : checker_flags}.

(** The rule conditions, as in [RewMetaRenameTyp]. *)
Context (HR : rew_rules_ok R).

(** MetaRocq's [weakening_wf_local]. *)
Lemma weakening_wf_local_x {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' Γ''} :
  wf_local_x Σ (Γ ,,, Γ') ->
  wf_local_x Σ (Γ ,,, Γ'') ->
  wf_local_x Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ').
Proof.
  intros wfΓ' wfΓ''.
  pose proof (wf_local_rename_prop_x HR Σ (wfΣ := wfΣ) _ wfΓ') as X.
  eapply All_local_env_app_inv in X as [XΓ XΓ'].
  apply All_local_env_app => //.
  rw /lift_context.
  apply All_local_env_fold.
  eapply (All_local_env_impl_ind XΓ').
  intros Δ j IH H; simpl.
  eapply lift_typing_f_impl => //.
  2: intros ?? Hf; rw -/(lift_context #|Γ''| 0 Δ).
  2: rw Nat.add_0_r; rw !lift_rename; apply Hf.
  eapply (H xpredT).
  split.
  + apply All_local_env_app; auto.
    apply All_local_env_fold, IH.
  + apply weakening_renaming.
Qed.

(** [rmb_weakening_typing] (MetaRocq's [weakening_typing]). *)
Lemma weakening_typing_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' Γ'' t T :
  rew_env Σ -> wf_local_x Σ (Γ ,,, Γ'') -> Σ ;;; Γ ,,, Γ' |-x t : T ->
  Σ ;;; Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ' |-x lift #|Γ''| #|Γ'| t : lift #|Γ''| #|Γ'| T.
Proof.
  move=> _ wfext Ht.
  rw !lift_rename.
  apply: (typing_rename_x HR wfΣ _ _ Ht).
  - exact: weakening_wf_local_x (typing_gen_wf_local _ Ht) wfext.
  - exact: weakening_renaming.
Qed.

(** [rmb_weakening] (MetaRocq's [weakening]). *)
Lemma weakening_x (Σ : global_env_ext) {wfΣ : wf Σ} Γ Γ' t T :
  rew_env Σ -> wf_local_x Σ (Γ ,,, Γ') -> Σ ;;; Γ |-x t : T ->
  Σ ;;; Γ ,,, Γ' |-x lift0 #|Γ'| t : lift0 #|Γ'| T.
Proof.
  move=> HE hΓΓ' H.
  exact: (weakening_typing_x Σ (wfΣ := wfΣ) Γ [] Γ' t T HE hΓΓ' H).
Qed.

(** A MetaRocq-typed closed term, in any well-formed context. *)
Lemma closed_typing_x (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ) Γ t T :
  wf_local_x Σ Γ -> Σ ;;; [] |- t : T -> Σ ;;; Γ |-x t : T.
Proof.
  move=> wfΓ h.
  have ct := subject_closed (wfΣ := wfΣ) h; have cT := type_closed (wfΣ := wfΣ) h.
  have wfΓ' : wf_local_x Σ ([] ,,, Γ) by rw app_context_nil_l.
  have := weakening_x Σ (wfΣ := wfΣ) [] Γ t T HE wfΓ' (typing_typing_x Σ (wfΣ := wfΣ) _ _ _ h).
  by rw app_context_nil_l (lift_closed _ _ _ ct) (lift_closed _ _ _ cT).
Qed.

End Weakening.
