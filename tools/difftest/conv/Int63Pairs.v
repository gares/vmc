(** Differential test of the conversion test (scripts/convdiff.sh,
    scripts/conv3diff.sh) on primitive integers. On the VM side a literal
    is an immediate ([Vmvalues.val_of_uint], 64-bit), read back by
    [whd_val] as [Vconst i] (vmvalues.ml:363) and compared by the case
    [Vconst i1, Vconst i2] of [conv_whd] (vconv.ml:91), the case of the
    constant constructors; an operation is CHECK<OP>INT63, which computes
    when both arguments are immediates and otherwise applies the global
    value of the constant, an accumulator ([Aconst]). On the model side
    the literals are quoted as [tPrim], the primitive constants as axioms
    (as TemplateRocq does), with the table of primitive operations filled
    from Rocq's environment ([Convdiff.prim_table]).

    The kernel's reductions (cbv, lazy, the standard conversion) compute
    the same results as the VM on the corner cases below (division and
    remainder by zero, shifts by 63 or more, [divs min_int (-1)]): they
    use [Uint63] (uint63_63.ml), of which the VM's C primitives
    (rocq_uint63_native.h) are the counterpart.

    Values: 2^62 = 4611686018427387904 ([min_int] signed),
    2^63-1 = 9223372036854775807 (-1 signed). The pairs named [_ill] are
    not well typed (terms of different types); the VM accepts some of them
    because an integer and a constant constructor can be the same
    immediate. *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63.
Open Scope uint63_scope.

Axiom ax : int.
Definition five : int := 5.
(** An alias of a primitive operation: Rocq does not compile it as an
    alias ([BCalias]) but as a definition whose body is the
    eta-expansion of the operation (vmbytegen.ml:997-1000). *)
Definition myadd := add.
CoInductive istream := icons : int -> istream -> istream.
Set Primitive Projections.
Record ipair := mkipair { ifst : int; isnd : int }.
Unset Primitive Projections.

(** * Literals against computed literals *)
VMCConv "lit_same" 5 with 5.
VMCConv "lit_add" (add 2 3) with 5.
VMCConv "lit_add_wrap" (add 9223372036854775807 1) with 0.
VMCConv "lit_sub_wrap" (sub 0 1) with 9223372036854775807.
VMCConv "lit_mul_wrap" (mul 4611686018427387904 2) with 0.
VMCConv "lit_div" (div 7 2) with 3.
VMCConv "lit_mod" (mod 7 2) with 1.
VMCConv "lit_bits" (land (lor 12 3) (lxor 5 1)) with 4.
VMCConv "lit_nested" (add (mul 2 3) (sub 4 1)) with 9.
VMCConv "lit_const" (mul five five) with 25.
VMCConv "lit_lsl_62" (lsl 1 62) with 4611686018427387904.
VMCConv "lit_asr_neg" (asr 9223372036854775807 1) with 9223372036854775807.

(** * Corner cases *)
VMCConv "div_zero" (div 7 0) with 0.
VMCConv "mod_zero" (mod 7 0) with 7.
VMCConv "divs_zero" (divs 7 0) with 0.
VMCConv "mods_zero" (mods 7 0) with 7.
VMCConv "divs_overflow" (divs 4611686018427387904 9223372036854775807) with 4611686018427387904.
VMCConv "mods_overflow" (mods 4611686018427387904 9223372036854775807) with 0.
VMCConv "lsl_63" (lsl 1 63) with 0.
VMCConv "lsl_64" (lsl 1 64) with 0.
VMCConv "lsr_max" (lsr 9223372036854775807 9223372036854775807) with 0.
VMCConv "asr_63_neg" (asr 4611686018427387904 63) with 9223372036854775807.
VMCConv "asr_64_pos" (asr 5 64) with 0.

(** * Booleans and comparisons (the registered [bool], [comparison]) *)
VMCConv "eqb_true" (eqb 3 3) with true.
VMCConv "ltb_false" (ltb 3 2) with false.
VMCConv "leb_eq" (leb 2 2) with true.
VMCConv "ltsb_neg" (ltsb 4611686018427387904 0) with true.
VMCConv "lesb_neg" (lesb 9223372036854775807 0) with true.
VMCConv "compare_gt" (compare 4611686018427387904 0) with Gt.
VMCConv "compares_lt" (compares 4611686018427387904 0) with Lt.
VMCConv "compare_eq" (compare 7 7) with Eq.
VMCConv "match_eqb" (if eqb 1 1 then 10 else 20) with 10.
VMCConv "match_cmp" (match compare 1 2 with Lt => 1 | _ => 0 end) with 1.

(** * Not convertible *)
VMCConv "ne_lit" 5 with 6.
VMCConv "ne_computed" (add 2 2) with 5.
VMCConv "ne_zero_max" 0 with 9223372036854775807.
VMCConv "ne_eqb" (eqb 1 2) with true.
VMCConv "ne_compare" (compares 4611686018427387904 0) with Gt.

(** * Variables and axioms: the fallback (accumulators) *)
VMCConv "stuck_same" (fun x : int => add x 1) with (fun x : int => add x 1).
VMCConv "stuck_inner" (fun x : int => add x (add 1 2)) with (fun x : int => add x 3).
(** No rule [add x 0 = x]: not convertible, for the standard conversion
    too. *)
VMCConv "ne_add_zero" (fun x : int => add x 0) with (fun x : int => x).
VMCConv "ne_add_comm" (fun x y : int => add x y) with (fun x y : int => add y x).
VMCConv "ne_ops" (fun x y : int => add x y) with (fun x y : int => sub x y).
VMCConv "axiom_same" (add ax 1) with (add ax 1).
VMCConv "ne_axiom_arg" (add ax 1) with (add ax 2).
VMCConv "ne_axiom_zero" (add ax 0) with ax.

(** * Partial applications, eta, aliases *)
VMCConv "partial_eta" (add 1) with (fun y : int => add 1 y).
VMCConv "partial_eta0" add with (fun x y : int => add x y).
VMCConv "partial_applied" ((fun f : int -> int -> int => f 4 5) mul) with 20.
VMCConv "alias_applied" (myadd 1 2) with 3.
VMCConv "alias_eta" myadd with add.

(** * Fixpoints, cofixpoints, projections, blocks *)
VMCConv "fix_count" ((fix f (n : nat) (acc : int) {struct n} : int :=
  match n with O => acc | S n => f n (add acc 1) end) 3%nat 0) with 3.
VMCConv "cofix_head" (match (cofix c (i : int) : istream := icons i (c (add i 1))) 5 with
  icons h _ => h end) with 5.
VMCConv "cofix_second" (match (cofix c (i : int) : istream := icons i (c (add i 1))) 5 with
  icons _ t => match t with icons h _ => h end end) with 6.
VMCConv "proj_lit" (ifst (mkipair (add 1 1) 0)) with 2.
VMCConv "block" (add 1 2, eqb 0 0) with (3, true).

(** * In types; cumulativity *)
VMCConv "type_index" (forall P : int -> Type, P (add 1 2)) with (forall P : int -> Type, P 3).
VMCConv "ne_type_index" (forall P : int -> Type, P (add 1 2)) with (forall P : int -> Type, P 4).
VMCConv "cumul_branch" (match ltb 1 2 return Type with true => Set | false => Prop end) with Set.
VMCConv "cumul_branch_type" (match ltb 1 2 return Type with true => Set | false => Prop end) with Type.
VMCConv "cumul_codomain" (int -> match eqb 0 0 return Type with true => Set | false => Prop end)
  with (int -> Type).

(** * An integer against a constant constructor of the same immediate:
    not well typed, so not writable as a pair of terms of the same type.
    The VM compares both as [Vconst] (vconv.ml:91). *)
VMCConv "mixed_true_ill" 0 with true.
VMCConv "mixed_false_ill" 1 with false.
VMCConv "mixed_eq_ill" 0 with Eq.
VMCConv "mixed_computed_ill" (ltb 1 2) with 0.
VMCConv "mixed_ne_ill" 1 with true.

VMCConvSummary.
