(** * Automation for the case on the atom of MAKESWITCHBLOCK and PROJ
    (c/src/vm_force.c: step_MAKESWITCHBLOCK, rocq_proj_accu, step_PROJ)

    Imported by vm_force.c for its proofs. Their preconditions state what
    each case needs under the tag of the atom ([t = Atom_cofix_tag → …]);
    [vm_tag_case] specializes these implications by the case the switch
    took. Their postcondition is a [co_run] (ModelCofix.v): the lemmas
    [co_run_y], [co_run_z_gc] and [co_run_z] build it from the
    postconditions of the cases. *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From stdpp Require Import relations.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelY ModelCofix Types Rules RulesMsb RulesProj.
Local Open Scope Z_scope.

(** The default cases: collections, then a step of [handler_y]. *)
Lemma co_run_y prog acc g op pc stk a e x h σ2 :
  (∃ h0, rtc (gc_step_full g) (St pc stk a e x h) (St pc stk a e x h0) ∧
     handler_y prog acc g op (St pc stk a e x h0) σ2) →
  co_run prog acc g op (St pc stk a e x h) σ2.
Proof.
  move=> [h0 [Hgc Hh]]. exists (St pc stk a e x h0), σ2. split_and!; [done| |exact: rtc_refl].
  left. by right.
Qed.

(** Forcing a cofixpoint: a step of [handler_z], then the collection of
    the check of APPLY. *)
Lemma co_run_z_gc prog acc g op σ pc2 stk2 a2 e2 x2 h H :
  handler_z prog acc g op σ (St pc2 stk2 a2 e2 x2 h) →
  collect (a2 :: e2 :: stk2 ++ ir_list g) h H →
  co_run prog acc g op σ (St pc2 stk2 a2 e2 x2 H).
Proof.
  move=> Hh Hc. exists σ, (St pc2 stk2 a2 e2 x2 h). split_and!; [exact: rtc_refl|by right|].
  apply: rtc_once. by split.
Qed.

(** An evaluated cofixpoint: a step of [handler_z]. *)
Lemma co_run_z prog acc g op σ σ2 :
  handler_z prog acc g op σ σ2 → co_run prog acc g op σ σ2.
Proof. move=> Hh. exists σ, σ2. split_and!; [exact: rtc_refl|by right|exact: rtc_refl]. Qed.

(** The stack of [rocq_makeswitchblock_save] after the push of the
    annotation, from the state of [rocq_makeswitchblock_default] (the
    matched accumulator already pushed). *)
Global Instance simpl_and_push_save_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (length stk) - 1)%nat = (c - S (S (length ws)))%nat) (ws = stk).
Proof. split => -> /=. lia. Qed.

(** [proj_pre_co] of an accumulator, introduced into the context of
    [rocq_proj_accu] as the facts on its atom. *)
Global Instance simpl_impl_proj_pre_co h b fs n pc x :
  SimplImplUnsafe true (proj_pre_co h b Closure_tag fs n pc x)
    (∃ bat t afs, fs !! 2%nat = Some (WPtr bat) ∧ h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧
     (t = Atom_cofix_tag → ∃ f bf k bl c, 1 ≤ pc ∧ b ≠ bat ∧ afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧
        0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
        Z.of_nat (length fs) ≤ 2 ^ 31 + 1 ∧ 0 ≤ x ≤ tagged_max) ∧
     (t = Atom_cofixevaluated_tag → ∃ r, 1 ≤ pc ∧ afs !! 1%nat = Some r)).
Proof. constructor => -[_ H]. exact: (H eq_refl). Qed.

(** The implications of the preconditions, specialized by the case of
    the switch on the tag (the context gives the tag as a number, or as
    its difference from the numbers of the other cases), and their
    conclusions destructed. *)
Ltac vm_tag_case :=
  repeat match goal with
  | H : ?t = ?T → _ |- _ =>
      first [ let E := fresh in
              assert (E : t = T) by (unfold Atom_cofix_tag, Atom_cofixevaluated_tag in *; lia);
              specialize (H E)
            | assert (t ≠ T) by (unfold Atom_cofix_tag, Atom_cofixevaluated_tag in *; lia); clear H ]
  | H : ?t ≠ ?T → _ |- _ =>
      first [ let E := fresh in
              assert (E : t ≠ T) by (unfold Atom_cofix_tag, Atom_cofixevaluated_tag in *; lia);
              specialize (H E)
            | assert (t = T) by (unfold Atom_cofix_tag, Atom_cofixevaluated_tag in *; lia); clear H ]
  end;
  repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

Ltac vm_co_prem :=
  first [ eassumption | reflexivity | operand_done | lia | (apply: lookup_lt_Some; eassumption)
        | (unfold Atom_cofix_tag, Atom_cofixevaluated_tag in *; lia)
        | (* a bytecode word at [Z.to_nat pc + k] given at [Z.to_nat (pc + k)] *)
          match goal with
          | |- ?l !! ?i = Some _ =>
              match goal with H : l !! ?j = Some _ |- _ => rw (_ : i = j); [exact H|lia] end
          end ].

(** The postcondition [co_run] from the postcondition of the case. *)
Ltac vm_co_post :=
  lazymatch goal with
  | H : ∀ _ : Z, handler_z _ _ _ _ _ _ |- _ =>
      first [ (apply: co_run_z_gc; [exact: H | eassumption]) | (apply: co_run_z; exact: H) ]
  | |- _ =>
      apply: co_run_y; first [ eassumption | (eexists; split; eassumption) | proj_final_tac | msb_final_tac ]
  end.

(** The side conditions of the case on the tag of the atom: the
    preconditions of the cases, and the postcondition. *)
Ltac force_cofix_tag_case_side :=
  vm_tag_case; subst;
  lazymatch goal with
  | |- co_run _ _ _ _ _ _ => vm_co_post
  | |- (_ < _)%nat → _ => intros; lia
  | |- ∃ _, _ => (repeat match goal with |- ∃ _, _ => eexists | |- _ ∧ _ => split end); vm_co_prem
  end.

(** [step_PROJ]: [proj_pre_co] by the case on [rocq_is_accu]. On an
    accumulator, the precondition of [rocq_proj_accu]; otherwise the tag
    is not [Closure_tag], the field read is in the block and the step is
    [handler_proj] (as [vm_proj_side], RulesProj.v). *)
Ltac proj_cofix_side :=
  first
    [ lazymatch goal with |- ∃ _, _ => (do 3 eexists); split_and!; vm_co_prem end
    | match goal with Hp : proj_pre_co _ _ _ _ _ _ _ |- _ => destruct Hp as [?HPn ?HPa] end;
      match goal with
      | Hb : ?h !! ?b = Some (Block ?tg _), Hacc : _ <$> ?h !! ?b ≠ Some true,
        HPn : ?tg ≠ Closure_tag → _ |- _ =>
          rw Hb in Hacc;
          let Htg := fresh "Htg" in
          (have Htg : tg ≠ Closure_tag by
             (move=> E; apply Hacc; subst tg; simpl; first [reflexivity | rw bool_decide_true]));
          specialize (HPn Htg);
          first [ lia | (apply: co_run_y; apply: handler_proj; eassumption) ]
      end
    | intros; lia ].

(** The side conditions of the cases, before Lithium's default solver
    (which spends tens of seconds on them): [sidecond_hook] of RulesMsb.v,
    and [force_cofix_tag_case_side] when the context has the implications of a
    precondition by tag. *)
Ltac sidecond_hook ::=
  try (solve [msb_code_side]);
  try (lazymatch goal with
       | |- ∃ _, collect _ _ _ ∧ _ => solve [makeswitchblock_collect_side]
       end);
  try (lazymatch goal with
       | |- ∃ _, _ ∧ handler_y _ _ _ MAKESWITCHBLOCK _ _ => solve [msb_final_tac]
       | |- vl_prog _ = vl_prog _ => solve [msb_proj_chain]
       | |- vl_code _ = vl_code _ => solve [msb_proj_chain]
       | |- vl_atoms _ = vl_atoms _ => solve [msb_proj_chain]
       | |- vl_gdp _ = vl_gdp _ => solve [msb_proj_chain]
       end);
  try (lazymatch goal with
       | H : _ = Atom_cofix_tag → _ |- ∃ _, _ => solve [force_cofix_tag_case_side]
       | H : _ = Atom_cofix_tag → _ |- co_run _ _ _ _ _ _ => solve [force_cofix_tag_case_side]
       end).
