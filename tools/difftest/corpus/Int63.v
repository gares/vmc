(** Differential test, corpus 10: primitive integers ([Luint], [Lprim]).

    A literal is [Luint i] (genlambda.ml:760), compiled as a structured
    constant [Const_uint i]: GETGLOBAL (PUSHGETGLOBAL after a push) with a
    [uint] relocation, never a CONSTINT (vmemitcodes.ml:467-473). An
    application of a constant whose body is [Primitive op] is translated
    by [lambda_of_prim] (genlambda.ml:574-586): with exactly the arity of
    [op], [Lprim]; with fewer arguments, the eta-expansion [expand_prim]
    applied to them. [Lprim] of one of the 20 binary operations of
    [PrimOps.prim_op] compiles to its arguments (pushed right to left, the
    first one in the accumulator) and CHECK<OP>INT63 followed by the slot
    of the constant ([Kprim], vmbytegen.ml:820-843, vmemitcodes.ml:544),
    whose global value the instruction applies when an argument is not an
    immediate (rocq_interp.c, [CheckPrimArgs]).

    Every term is also translated by the model itself (the
    [[translation]] lines, trdiff.ml): the literals and the primitive
    constants are quoted as TemplateRocq quotes them (a [tPrim] literal,
    an axiom), with the table of primitive operations filled from Rocq's
    environment.

    The values used: 0, 1, 2, 2^62 = 4611686018427387904 (the least
    negative signed integer, [min_int]), 2^63-1 = 9223372036854775807 (the
    largest unsigned integer, -1 signed). *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63.
Open Scope uint63_scope.

Axiom ax : int.
Definition five : int := 5.
(** An alias of a primitive operation: genlambda follows the alias
    ([get_alias]) to the [Primitive] body but keeps the alias in [Lprim]
    (genlambda.ml:772-776). *)
Definition myadd := add.
Definition myadd2 := myadd.
(** A constant unfolded by genlambda ([Register Inline]). *)
Definition inc (x : int) : int := add x 1.
Register Inline inc.

Inductive two := T0 | T1.
Inductive pint := mkpint : int -> int -> pint.
Inductive ptwo := mkptwo : two -> two -> ptwo.
CoInductive istream := icons : int -> istream -> istream.
Set Primitive Projections.
Record ipair := mkipair { ifst : int; isnd : int }.
Unset Primitive Projections.

(** * Literals *)
VMCDiff "lit_0" 0.
VMCDiff "lit_1" 1.
VMCDiff "lit_2_62" 4611686018427387904.
VMCDiff "lit_max" 9223372036854775807.
VMCDiff "lit_pair" (0, 9223372036854775807).
VMCDiff "lit_block" (mkpint 3 4611686018427387904).
(** Pre-built blocks equal as machine values: the integer 0 and the
    constant constructor of tag 0 are the same immediate, so Rocq's
    relocation table gives the two blocks one relocation
    ([Vmvalues.eq_structured_values], vmvalues.ml:67-71). *)
VMCDiff "lit_block_shared" (fun n : nat => (n, mkpint 0 1, mkptwo T0 T1)).
VMCDiff "lit_block_shared2" (fun n : nat => (n, mkpint 0 1, mkpint 0 1)).
VMCDiff "lit_fun" (fun x : int => (x, 2)).

(** * All arguments literals, the 20 operations *)
VMCDiff "op_add" (add 9223372036854775807 1).
VMCDiff "op_sub" (sub 0 1).
VMCDiff "op_mul" (mul 4611686018427387904 2).
VMCDiff "op_div" (div 7 2).
VMCDiff "op_mod" (mod 7 2).
VMCDiff "op_divs" (divs 4611686018427387904 9223372036854775807).
VMCDiff "op_mods" (mods 4611686018427387904 9223372036854775807).
VMCDiff "op_lxor" (lxor 5 3).
VMCDiff "op_lor" (lor 5 3).
VMCDiff "op_land" (land 5 3).
VMCDiff "op_lsl" (lsl 1 62).
VMCDiff "op_lsr" (lsr 9223372036854775807 62).
VMCDiff "op_asr" (asr 4611686018427387904 1).
VMCDiff "op_eq" (eqb 1 1).
VMCDiff "op_lt" (ltb 1 2).
VMCDiff "op_le" (leb 2 1).
VMCDiff "op_lts" (ltsb 4611686018427387904 0).
VMCDiff "op_les" (lesb 9223372036854775807 0).
VMCDiff "op_compare" (compare 4611686018427387904 0).
VMCDiff "op_compares" (compares 4611686018427387904 0).

(** * Corner cases: division by zero, shifts by 0, 62, 63, 64 and more,
    signed overflow *)
VMCDiff "div_zero" (div 7 0).
VMCDiff "mod_zero" (mod 7 0).
VMCDiff "divs_zero" (divs 7 0).
VMCDiff "mods_zero" (mods 7 0).
VMCDiff "divs_overflow" (divs 4611686018427387904 9223372036854775807).
VMCDiff "lsl_0" (lsl 1 0).
VMCDiff "lsl_63" (lsl 1 63).
VMCDiff "lsl_64" (lsl 1 64).
VMCDiff "lsl_max" (lsl 1 9223372036854775807).
VMCDiff "lsr_63" (lsr 9223372036854775807 63).
VMCDiff "asr_62" (asr 4611686018427387904 62).
VMCDiff "asr_63" (asr 4611686018427387904 63).
VMCDiff "asr_64_pos" (asr 5 64).
VMCDiff "corners" (div 7 0, mod 7 0, lsl 1 63, asr 4611686018427387904 64,
  divs 4611686018427387904 9223372036854775807).

(** * Arguments that are variables or constants: the fallback path *)
VMCDiff "var_add" (fun x : int => add x 1).
VMCDiff "var_mul2" (fun x y : int => mul x y).
VMCDiff "var_args_order" (fun x y : int => sub y x).
VMCDiffOpen 1 "open_add" (fun x : int => add x x).
VMCDiffOpen 2 "open_cmp" (fun x y : int => compares x y).
VMCDiff "axiom_arg" (add ax 1).
VMCDiff "const_arg" (mul five five).
VMCDiff "nested" (add (mul 2 3) (sub 4 1)).
VMCDiff "nested_var" (fun x : int => lsl (land x 255) (lsr x 8)).

(** * Partial applications ([expand_prim]) *)
VMCDiff "partial_0" add.
VMCDiff "partial_1" (add 1).
VMCDiff "partial_var" (fun x : int => ltb x).
VMCDiff "partial_arg" ((fun f : int -> int -> int => f 1 2) mul).
VMCDiff "partial_arg1" ((fun f : int -> int => f 2) (lsl 1)).
VMCDiff "partial_pair" (add, compare).
(** Over-application is not well typed for these operations: their
    results (an integer, a boolean, a comparison) are not functions. *)

(** * Under binders, in matches and fixpoints *)
VMCDiff "branch" (fun b : bool => if b then add 1 2 else sub 1 2).
VMCDiff "scrut_bool" (fun x : int => if eqb x 0 then 1 else div 10 x).
VMCDiff "scrut_cmp" (fun x y : int =>
  match compare x y with Eq => 0 | Lt => sub y x | Gt => sub x y end).
VMCDiff "scrut_lit" (if ltb 1 2 then 3 else 4).
VMCDiff "return_type" (fun b : bool =>
  match b as b' return (if b' then int else bool) with true => add 1 2 | false => ltb 1 2 end).
VMCDiff "fix_acc" (fix f (n : nat) (acc : int) {struct n} : int :=
  match n with O => acc | S n => f n (add acc 1) end).
VMCDiff "fix_pow" (fun x : int => fix f (n : nat) : int :=
  match n with O => 1 | S n => mul x (f n) end).
VMCDiff "let_def" (let x := add 1 2 in mul x x).
VMCDiff "let_lit" (let x := 5 in add x x).
VMCDiff "block_arg" (fun x : int => (add x 1, x)).
VMCDiff "some_arg" (Some (add 1 2)).
VMCDiff "cofix_int" (cofix c (i : int) : istream := icons i (c (add i 1))).
VMCDiff "proj_int" (fun p : ipair => add (ifst p) (isnd p)).
VMCDiff "proj_lit" (ifst (mkipair 1 2)).

(** * Constants: aliases and inlined definitions *)
VMCDiff "alias" (myadd 1 2).
VMCDiff "alias2" (myadd2 1 2).
VMCDiff "alias_partial" (myadd 1).
VMCDiff "inline" (inc 41).
VMCDiff "inline_var" (fun x : int => inc (inc x)).

(** * Two of the ten other operations (more in Int63Carry.v) *)
VMCDiff "head0" (head0 1).
VMCDiff "addc" (addc 1 2).

VMCDiffSummary.
