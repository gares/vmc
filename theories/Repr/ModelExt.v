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
