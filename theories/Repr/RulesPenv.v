(** * Lithium rules and tactics for PUSHENVACCMANY (c/src/vm_ext.c, step_PUSHENVACCMANY)

    The loop [sp[i - 1] = Field(rocq_env, first + i)] fills the stack of the
    end of the step, [penv_stk], in a gap view ([stack_gap_tys] of
    [RulesExt2.v]), as PUSHACCMANY does; the words come from the fields of
    the environment block instead of the stack. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Util Require Import StdppLists.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelExt2 ModelY ModelFix ModelSwitch Types Rules RulesStack
  RulesSlice RulesClosure RulesExt RulesExt2.
Local Open Scope Z_scope.

(** ** The stack after the step *)
Lemma length_penv_stk first size fs a stk :
  0 ≤ first → 1 ≤ size → (Z.to_nat (first + 2 + size) ≤ length fs)%nat →
  length (penv_stk first size fs a stk) = (Z.to_nat size + length stk)%nat.
Proof. move=> ? ? ?. rw /penv_stk length_app length_take length_drop /=. lia. Qed.
#[export] Hint Rewrite length_penv_stk using lia : vg_len.

(** The loop step [sp[i - 1] = Field(rocq_env, first + i)]. *)
Lemma penv_stk_step first size fs a stk p w :
  0 ≤ first → (p < Z.to_nat size - 1)%nat → (Z.to_nat (first + 2 + size) ≤ length fs)%nat →
  fs !! (Z.to_nat first + 3 + p)%nat = Some w →
  <[p := w]> (penv_stk first size fs a stk) = penv_stk first size fs a stk.
Proof.
  move=> ? ? ? Hw. apply: list_insert_id. rw /penv_stk lookup_app_l ?length_take ?length_drop; [|lia].
  rw lookup_take_lt; [|lia]. rw lookup_drop -Hw. f_equal. lia.
Qed.

(** The last push [sp[size - 1] = accu]. *)
Lemma penv_stk_accu first size fs a stk p :
  0 ≤ first → 1 ≤ size → (Z.to_nat (first + 2 + size) ≤ length fs)%nat → p = (Z.to_nat size - 1)%nat →
  <[p := a]> (penv_stk first size fs a stk) = penv_stk first size fs a stk.
Proof.
  move=> ? ? ? ->. apply: list_insert_id. rw /penv_stk lookup_app_r ?length_take ?length_drop; [|lia].
  have -> : (Z.to_nat size - 1 - (Z.to_nat size - 1) `min` (length fs - Z.to_nat (first + 3)))%nat = 0%nat
    by lia.
  done.
Qed.

(** Entering the loop: the [size] new words are not written yet. *)
Lemma penv_stk_drop first size fs a stk n :
  0 ≤ first → 1 ≤ size → (Z.to_nat (first + 2 + size) ≤ length fs)%nat → n = Z.to_nat size →
  drop n (penv_stk first size fs a stk) = stk.
Proof. move=> ? ? ? ->. rw /penv_stk. apply: drop_app_cons_len. rw length_take length_drop. lia. Qed.

(** ** Side conditions *)
Ltac pe_norm := vm_compare_to_inequalities; vm_ptr_inj; vm_gap_total_lookups_rewrite; vm_env_fields_rewrite.

Ltac pe_ws := pe_norm; apply: penv_stk_step; [lia|rw ?length_drop; vm_gap_lia|rw ?length_drop; lia|rw ?lookup_drop ?length_drop; vm_lookup_lia].
Ltac pe_entry_drop := apply: penv_stk_drop; rw ?length_drop; lia.

Ltac pe_tys :=
  lazymatch goal with
  (* loop entry *)
  | |- tys_le (stack_tys _ _) (stack_gap_tys _ _ ?J _) =>
      apply: tys_le_eq; try (have -> : J = 0%nat by lia); pe_norm;
      apply: stack_tys_gap_entry; [pe_entry_drop|rw ?length_drop; vm_gap_lia|vm_gap_lia]
  (* loop step *)
  | |- tys_le (stack_gap_tys _ _ _ _) (stack_gap_tys _ _ _ _) =>
      apply: tys_le_gap_eq; [pe_ws|vm_gap_lia|vm_gap_lia]
  (* loop exit *)
  | |- tys_le (stack_gap_tys _ _ _ ?N) (stack_tys _ _) =>
      apply: tys_le_eq; (have -> : N = 0%nat by vm_gap_lia); rw stack_gap_full; [|vm_gap_lia]; f_equal;
      pe_norm; first [ done | rw penv_stk_accu; [done|lia|lia|rw ?length_drop; lia|vm_gap_lia] ]
  end.

Ltac pe_handler :=
  vm_compare_to_inequalities; vm_ptr_inj; vm_gap_total_lookups_rewrite;
  apply: handler_pushenvaccmany_env; [lia|vm_lookup_lia|vm_lookup_lia|lia|lia|done|lia|eassumption|eassumption|vm_lookup_lia|lia].

Ltac pushenvaccmany_side :=
  lazymatch goal with
  | |- tys_le _ _ => pe_tys
  | |- ∀ _, handler_y _ _ _ _ _ _ => move=> ?; pe_handler
  | |- handler_y _ _ _ _ _ _ => pe_handler
  | |- _ => first [ vm_gap_lia | vg_arith ]
  end.
