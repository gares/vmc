(** Differential test of the conversion test (scripts/convdiff.sh) on the
    ten operations on primitive integers whose result is a carry or a
    pair, or which take one or three arguments. On the VM side the result
    of [addc], ... is a block of tag 1 ([C0], [pair]) or 2 ([C1]) holding
    immediates (rocq_interp.c, [AllocCarry], [AllocPair]); on the model
    side the constructor of [kernel.ind_carry] or [kernel.ind_pair] applied
    to [int] and the integers (cClosure.ml, [mkCarry], [mkIntPair]).

    Values: 2^62 = 4611686018427387904, 2^63-1 = 9223372036854775807. *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63.
Open Scope uint63_scope.

Axiom ax : int.

(** * Carries *)
VMCConv "addc_c0" (addc 1 2) with (C0 3).
VMCConv "addc_c1" (addc 9223372036854775807 1) with (C1 0).
VMCConv "addcarryc_c1" (addcarryc 9223372036854775807 0) with (C1 0).
VMCConv "subc_c0" (subc 5 3) with (C0 2).
VMCConv "subc_c1" (subc 0 1) with (C1 9223372036854775807).
VMCConv "subcarryc_c1" (subcarryc 3 3) with (C1 9223372036854775807).
VMCConv "ne_carry_tag" (addc 1 2) with (C1 3).
VMCConv "ne_carry_val" (addc 1 2) with (C0 4).

(** * Pairs *)
VMCConv "mulc_max" (mulc 9223372036854775807 9223372036854775807)
  with (9223372036854775806, 1).
VMCConv "mulc_small" (mulc 3 5) with (0, 15).
VMCConv "diveucl" (diveucl 7 2) with (3, 1).
VMCConv "diveucl_zero" (diveucl 7 0) with (0, 7).
VMCConv "div21" (diveucl_21 1 0 3) with (3074457345618258602, 2).
VMCConv "div21_overflow" (diveucl_21 3 0 2) with (0, 0).
VMCConv "ne_pair" (diveucl 7 2) with (3, 2).

(** * One and three arguments *)
VMCConv "head0_1" (head0 1) with 62.
VMCConv "head0_0" (head0 0) with 63.
VMCConv "tail0_2_62" (tail0 4611686018427387904) with 62.
VMCConv "tail0_0" (tail0 0) with 63.
VMCConv "addmuldiv" (addmuldiv 3 5 4611686018427387904) with 44.
VMCConv "addmuldiv_64" (addmuldiv 64 5 7) with 0.

(** * Stuck on variables and axioms; partial applications; matches *)
VMCConv "stuck_same" (fun x y : int => addc x y) with (fun x y : int => addc x y).
VMCConv "ne_stuck" (fun x y : int => addc x y) with (fun x y : int => subc x y).
VMCConv "stuck_div21" (fun x : int => diveucl_21 x 1 2) with (fun x : int => diveucl_21 x 1 2).
VMCConv "axiom_head0" (head0 ax) with (head0 ax).
VMCConv "partial_eta3" (diveucl_21 1) with (fun y z : int => diveucl_21 1 y z).
VMCConv "match_carry" (match addc 9223372036854775807 1 with C0 s => s | C1 s => add s 10 end)
  with 10.
VMCConv "fst_pair" (fst (diveucl 9 2)) with 4.

VMCConvSummary.
