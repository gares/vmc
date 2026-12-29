(** * The precondition of the C handler of SWITCH (c/src/vm_slice.c),
    derived from the L3 handler relation ([Repr/Model.v]) *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice.
Local Open Scope Z_scope.

(** The index into the jump table for a block of tag [tag]. *)
Definition switch_idx (tag : Z) : Z := if bool_decide (tag = Closure_tag) then 0 else tag.

(** What SWITCH needs, by the shape of the accumulator: an integer, or a
    block of the heap with a tag below 256; the jump target in the code. *)
Definition switch_pre (prog : list Z) (pc sizes : Z) (a : word) (h : gmap blk block) : Prop :=
  match a with
  | WInt n => ∃ ofs, 0 ≤ pc + 1 + n ∧ prog !! Z.to_nat (pc + 1 + n) = Some ofs ∧
                     0 ≤ pc + 1 + ofs ≤ Z.of_nat (length prog)
  | WPtr b => ∃ tag fs ofs, h !! b = Some (Block tag fs) ∧ 0 ≤ tag < 256 ∧
                     0 ≤ pc + 1 + (sizes ≫ 8) + switch_idx tag ∧
                     prog !! Z.to_nat (pc + 1 + (sizes ≫ 8) + switch_idx tag) = Some ofs ∧
                     0 ≤ pc + 1 + ofs ≤ Z.of_nat (length prog)
  | _ => False
  end.

Lemma pre_SWITCH prog pc0 stk a e x h σ' :
  handler prog SWITCH (St pc0 stk a e x h) σ' → c_ok prog SWITCH (St pc0 stk a e x h) →
  ∃ sizes, operand prog pc0 = Some sizes ∧ 0 ≤ sizes ∧ switch_pre prog pc0 sizes a h.
Proof.
  move=> Hh Hc. rw /c_ok /= in Hc. case: Hc => Hsz [Hat [Htag Hjmp]].
  have Hj := Hjmp _ Hh. vm_inv Hh;
    match goal with H : operand prog ?p = Some ?s |- _ => is_var p;
      case: (operand_inv _ _ _ H) => ??; exists s; split; [done|];
      split; [by apply: Hsz|] end.
  - (* block *)
    match goal with H : operand prog (pc0 + 1 + _ + _) = Some ?o |- _ =>
      case: (operand_inv _ _ _ H) => ??; exists tag, fs, o end.
    have [? ?] : 0 ≤ tag < 256 by apply: (Htag b tag fs).
    rw /switch_idx. simpl in Hj. split_and! => //; lia.
  - (* atom *) by case: (Hat tag).
  - (* integer *)
    match goal with H : operand prog (pc0 + 1 + _) = Some ?o |- _ =>
      case: (operand_inv _ _ _ H) => ??; exists o end.
    split_and! => //; simpl in Hj; lia.
Qed.

Section switch_handlers.
  Context (prog : list Z).

  Lemma handler_switch_block' pc stk b e x h sizes tag fs ofs k :
    0 ≤ pc → prog !! Z.to_nat pc = Some sizes → 0 ≤ sizes → h !! b = Some (Block tag fs) → tag < 256 →
    k = pc + 1 + (sizes ≫ 8) + switch_idx tag → 0 ≤ k → prog !! Z.to_nat k = Some ofs →
    handler prog SWITCH (St pc stk (WPtr b) e x h) (St (pc + 1 + ofs) stk (WPtr b) e x h).
  Proof.
    move=> ? ? ? ? ? -> ? ?.
    apply: (h_switch_block prog pc stk (WPtr b) e x h sizes b tag fs (switch_idx tag) ofs) => //;
      first [by apply operand_lookup | rw /parray_tag; lia].
  Qed.

  Lemma handler_switch_int' pc stk n e x h sizes ofs k :
    0 ≤ pc → prog !! Z.to_nat pc = Some sizes → k = pc + 1 + n → 0 ≤ k →
    prog !! Z.to_nat k = Some ofs →
    handler prog SWITCH (St pc stk (WInt n) e x h) (St (pc + 1 + ofs) stk (WInt n) e x h).
  Proof. move=> ? ? -> ? ?. apply: h_switch_int => //; by apply operand_lookup. Qed.
End switch_handlers.
