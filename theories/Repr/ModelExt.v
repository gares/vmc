(** * Handler lemmas for the further handlers of [Repr/Model.v] ([handler_x]),
    in the shape used by the C specifications of c/src/vm_ext.c, and the
    preconditions of those specifications derived from the handler relation. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.

Section lemmas.
  Context (prog : list Z).

  Lemma hx_constint_lookup pc stk a e x h n :
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    handler_x prog CONSTINT (St pc stk a e x h) (St (pc + 1) stk (WInt n) e x h).
  Proof. move=> ? ?. apply: hx_constint. by apply operand_lookup. Qed.

  Lemma hx_pushconstint_lookup pc stk a e x h n :
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    handler_x prog PUSHCONSTINT (St pc stk a e x h) (St (pc + 1) (a :: stk) (WInt n) e x h).
  Proof. move=> ? ?. apply: hx_pushconstint. by apply operand_lookup. Qed.
End lemmas.

Section appterm.
  Context (prog : list Z).

  Lemma hx_appterm_k_lookup op k pc stk b j e x x' h slot bl c :
    (op, k) ∈ [(APPTERM1, 1%nat); (APPTERM2, 2%nat); (APPTERM3, 3%nat)] →
    0 ≤ pc → prog !! Z.to_nat pc = Some slot → (k ≤ Z.to_nat slot ≤ length stk)%nat →
    0 ≤ j → h !! b = Some bl → bl.(blk_fields) !! Z.to_nat j = Some (WCode c) → x' = x + Z.of_nat k - 1 →
    handler_x prog op (St pc stk (ptr_word b j) e x h)
      (St c (take k stk ++ drop (Z.to_nat slot) stk) (ptr_word b j) (ptr_word b j) x' h).
  Proof.
    move=> Hop ? ? ? ? Hb Hf ->. apply: hx_appterm_k => //; first by apply operand_lookup.
    by apply: (closure_code_ptr_word (St pc stk (ptr_word b j) e x h) b j bl c).
  Qed.
End appterm.

(** ** Preconditions of the C specifications (c/src/vm_ext.h), derived from
    the handler relation and [c_ok]. Used by the dispatch loop. *)
Section pre.
  Context (prog : list Z).

  Lemma operand_inv i n : operand prog i = Some n → 0 ≤ i ∧ prog !! Z.to_nat i = Some n.
  Proof. rw /operand. case_bool_decide; [move=> ?; by split|done]. Qed.


End pre.

(** Decompose a membership in a small table of [(opcode, n)] pairs. *)
Ltac mem_inv H :=
  repeat (rw elem_of_cons in H; destruct H as [H|H]; [simplify_eq|]);
  try (rw elem_of_nil in H; done).

Ltac pre_inv :=
  match goal with
  | H : handler_x _ _ _ _ |- _ => inversion H; subst; clear H
  end;
  repeat match goal with
  | H : (_, _) ∈ _ |- _ => mem_inv H
  | H : operand _ _ = Some _ |- _ => apply operand_inv in H; destruct H
  | H : closure_code _ _ = Some _ |- _ =>
      apply closure_code_inv in H; destruct H as (? & ? & ? & ? & ? & ? & ?); subst
  end; simpl in *.

Section pre_lemmas.
  Context (prog : list Z).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_CONSTINT pc stk a e x h σ' :
    handler_x prog CONSTINT (St pc stk a e x h) σ' → c_ok prog CONSTINT (St pc stk a e x h) →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n.
  Proof.
    move=> Hh Hc. pre_inv. eexists. split_and!; [done|done|]. apply: Hc. by apply operand_lookup.
  Qed.
  Lemma pre_PUSHCONSTINT pc stk a e x h σ' :
    handler_x prog PUSHCONSTINT (St pc stk a e x h) σ' → c_ok prog PUSHCONSTINT (St pc stk a e x h) →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n.
  Proof.
    move=> Hh Hc. pre_inv. eexists. split_and!; [done|done|]. apply: Hc. by apply operand_lookup.
  Qed.

  Lemma pre_ENVACC_n op n pc stk a e x h σ' :
    (op, n) ∈ [(ENVACC0, 2%nat); (ENVACC1, 3%nat); (ENVACC2, 4%nat); (ENVACC3, 5%nat);
               (PUSHENVACC0, 2%nat); (PUSHENVACC1, 3%nat); (PUSHENVACC2, 4%nat); (PUSHENVACC3, 5%nat)] →
    handler_x prog op (St pc stk a e x h) σ' →
    ∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + n < length bl.(blk_fields))%nat.
  Proof.
    move=> Hop Hh. mem_inv Hop; pre_inv; exists be, 0, bl; split_and!; try done;
      (have := lookup_lt_Some _ _ _ ltac:(eassumption)); simpl; lia.
  Qed.

  Lemma pre_ENVACC op pc stk a e x h σ' :
    op = ENVACC ∨ op = PUSHENVACC →
    handler_x prog op (St pc stk a e x h) σ' → c_ok prog op (St pc stk a e x h) →
    ∃ n be k bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧
      2 + n < 2 ^ 31.
  Proof.
    move=> [->|->] Hh Hc; pre_inv; exists n, be, 0, bl; split_and!; try done;
      try (by apply: lookup_lt_Some); apply: Hc; by apply operand_lookup.
  Qed.

  Lemma pre_GETFIELD_n op n pc stk a e x h σ' :
    (op, n) ∈ [(GETFIELD0, 0%nat); (GETFIELD1, 1%nat)] →
    handler_x prog op (St pc stk a e x h) σ' →
    ∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (n < length bl.(blk_fields))%nat.
  Proof.
    move=> Hop Hh. mem_inv Hop; pre_inv; eexists _, _; split_and!; try done; by apply: lookup_lt_Some.
  Qed.

  Lemma pre_GETFIELD pc stk a e x h σ' :
    handler_x prog GETFIELD (St pc stk a e x h) σ' →
    ∃ n b bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat.
  Proof. move=> Hh. pre_inv. do 3 eexists; split_and!; try done; by apply: lookup_lt_Some. Qed.

  Lemma pre_POP pc stk a e x h σ' :
    handler_x prog POP (St pc stk a e x h) σ' →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat.
  Proof. move=> Hh. pre_inv. eexists; split_and!; done. Qed.

  Lemma pre_PUSHACC_n op n pc stk a e x h σ' :
    (op, n) ∈ [(PUSHACC1, 1%nat); (PUSHACC2, 2%nat); (PUSHACC3, 3%nat); (PUSHACC4, 4%nat);
               (PUSHACC5, 5%nat); (PUSHACC6, 6%nat); (PUSHACC7, 7%nat)] →
    handler_x prog op (St pc stk a e x h) σ' → (n ≤ length stk)%nat.
  Proof.
    move=> Hop Hh. mem_inv Hop; pre_inv; match goal with H : _ !! _ = Some _ |- _ =>
      apply lookup_lt_Some in H; simpl in H; lia end.
  Qed.

  Lemma pre_PUSHACC pc stk a e x h σ' :
    handler_x prog PUSHACC (St pc stk a e x h) σ' → c_ok prog PUSHACC (St pc stk a e x h) →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 1 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat.
  Proof.
    move=> Hh Hc. pre_inv. have ? : 1 ≤ n by apply: Hc; apply operand_lookup.
    eexists; split_and!; try done.
    match goal with H : _ !! _ = Some _ |- _ => apply lookup_lt_Some in H; simpl in H; lia end.
  Qed.

  Lemma pre_PUSH_RETADDR pc stk a e x h σ' :
    handler_x prog PUSH_RETADDR (St pc stk a e x h) σ' → c_ok prog PUSH_RETADDR (St pc stk a e x h) →
    ∃ ofs, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some ofs ∧ 0 ≤ pc + ofs ≤ Z.of_nat (length prog) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh [Hx Hc]. pre_inv. eexists; split_and!; try done; try lia;
      (edestruct Hc; [by apply operand_lookup|]); lia.
  Qed.

  Lemma pre_APPTERM1 pc stk a e x h σ' :
    handler_x prog APPTERM1 (St pc stk a e x h) σ' → c_ok prog APPTERM1 (St pc stk a e x h) →
    ∃ slot w1 rest b k bl c, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some slot ∧
      stk = w1 :: rest ∧ (1 ≤ Z.to_nat slot ≤ length stk)%nat ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
      0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv. destruct stk as [|w1 rest]; [simpl in *; lia|].
    do 7 eexists; split_and!; try done; lia.
  Qed.
  Lemma pre_APPTERM2 pc stk a e x h σ' :
    handler_x prog APPTERM2 (St pc stk a e x h) σ' → c_ok prog APPTERM2 (St pc stk a e x h) →
    ∃ slot w1 w2 rest b k bl c, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some slot ∧
      stk = w1 :: w2 :: rest ∧ (2 ≤ Z.to_nat slot ≤ length stk)%nat ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
      0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv. destruct stk as [|w1 [|w2 rest]]; [simpl in *; lia|simpl in *; lia|].
    do 8 eexists; split_and!; try done; lia.
  Qed.
  Lemma pre_APPTERM3 pc stk a e x h σ' :
    handler_x prog APPTERM3 (St pc stk a e x h) σ' → c_ok prog APPTERM3 (St pc stk a e x h) →
    ∃ slot w1 w2 w3 rest b k bl c, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some slot ∧
      stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ Z.to_nat slot ≤ length stk)%nat ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
      0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv.
    destruct stk as [|w1 [|w2 [|w3 rest]]]; [simpl in *; lia|simpl in *; lia|simpl in *; lia|].
    do 9 eexists; split_and!; try done; lia.
  Qed.
End pre_lemmas.
