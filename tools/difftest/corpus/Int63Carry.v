(** Differential test, corpus 11: the ten operations on primitive
    integers whose result is a carry, a pair, or which take one or three
    arguments ([addc], [subc], [addcarryc], [subcarryc], [mulc],
    [diveucl], [diveucl_21], [head0], [tail0], [addmuldiv]).

    Their [Lprim] compiles as the binary operations of Int63.v: the
    arguments pushed right to left, the first one in the accumulator, then
    CHECK<OP>INT63 and the slot of the constant (vmbytegen.ml:820-843),
    whose global value the instruction applies with APPLY1, APPLY2 or
    APPLY3 when an argument is not an immediate (rocq_interp.c,
    [CheckPrimArgs]).

    Values: 2^62 = 4611686018427387904, 2^63-1 = 9223372036854775807. *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63.
Open Scope uint63_scope.

Axiom ax : int.
Definition five : int := 5.

(** * All arguments literals *)
VMCDiff "op_addc" (addc 9223372036854775807 1).
VMCDiff "op_addcarryc" (addcarryc 1 2).
VMCDiff "op_subc" (subc 0 1).
VMCDiff "op_subcarryc" (subcarryc 5 3).
VMCDiff "op_mulc" (mulc 9223372036854775807 9223372036854775807).
VMCDiff "op_diveucl" (diveucl 7 2).
VMCDiff "op_diveucl_zero" (diveucl 7 0).
VMCDiff "op_div21" (diveucl_21 1 0 3).
VMCDiff "op_div21_big" (diveucl_21 3 0 2).
VMCDiff "op_head0" (head0 1).
VMCDiff "op_head0_zero" (head0 0).
VMCDiff "op_tail0" (tail0 4611686018427387904).
VMCDiff "op_tail0_zero" (tail0 0).
VMCDiff "op_addmuldiv" (addmuldiv 3 5 4611686018427387904).
VMCDiff "op_addmuldiv_64" (addmuldiv 64 5 7).

(** * Arguments that are variables or constants: the fallback path
    (APPLY1, APPLY2, APPLY3) *)
VMCDiff "var_head0" (fun x : int => head0 x).
VMCDiff "var_addc" (fun x y : int => addc x y).
VMCDiff "var_mulc" (fun x : int => mulc x 2).
VMCDiff "var_div21" (fun x y z : int => diveucl_21 x y z).
VMCDiff "var_addmuldiv" (fun x : int => addmuldiv 1 x ax).
VMCDiffOpen 3 "open_div21" (fun x y z : int => diveucl_21 z y x).
VMCDiff "axiom_tail0" (tail0 ax).
VMCDiff "const_args" (diveucl five five).

(** * Partial applications ([expand_prim]) *)
VMCDiff "partial_head0" head0.
VMCDiff "partial_div21_1" (diveucl_21 1).
VMCDiff "partial_div21_2" (diveucl_21 1 2).
VMCDiff "partial_addmuldiv" addmuldiv.

(** * Results matched, projected, nested *)
VMCDiff "match_carry" (fun x y : int =>
  match addc x y with C0 s => s | C1 s => add s 1 end).
VMCDiff "match_pair" (fun x y : int => let (q, r) := diveucl x y in add q r).
VMCDiff "fst_mulc" (fun x : int => fst (mulc x x)).
VMCDiff "nested" (addmuldiv (head0 5) (tail0 8) (fst (diveucl 9 2))).

VMCDiffSummary.
