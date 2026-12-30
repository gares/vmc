(** Differential test of the conversion test (scripts/convdiff.sh,
    scripts/conv3diff.sh) on primitive arrays. On the VM side a literal
    is a [Parray] handle (MAKEBLOCK1 0 of its [Array] block, or a copy of
    a pre-built blob), an operation is CHECKCAMLCALL*, which calls the
    OCaml function of [Parray] unless a tested argument is an accumulator,
    and otherwise applies the global value of the constant (an
    accumulator); [Vconv] compares two handles by length, then the
    elements pairwise, then the defaults (vconv.ml:111-115). On the model
    side the literals are quoted as [tPrim], the six operations as axioms
    polymorphic in one universe (as TemplateRocq does), with the table of
    primitive operations filled from Rocq's environment
    ([Convdiff.prim_table]); [ConvFun] evaluates them with [ArrOps].

    The model evaluates on unary [nat]s: indices and sizes stay small here
    (the index [i] costs [i] steps, [make n] builds a list of [n]
    elements). tools/difftest/conv3/ArrayPairs.v has more pairs on
    literals and updated handles. *)

Declare ML Module "vmc.difftest-plugin".

From Corelib Require Import PrimInt63 PrimArray.

Axiom ax : array nat.
Axiom ai : int.
Axiom an : nat.

(** ** Literals *)

VMCConv "lit_blob" [| 1; 2 | 0 |] with [| 1; 2 | 0 |].
VMCConv "lit_blob_vs_built" [| 1; 2 | 0 |] with [| an; 2 | 0 |].
VMCConv "lit_built" [| an; an | an |] with [| an; an | an |].
VMCConv "lit_built_differ" [| an; O | an |] with [| an; an | an |].
VMCConv "lit_empty_types" [| | nat |] with [| | nat |].
VMCConv "lit_empty_default_differ" [| | nat |] with [| | bool |].
VMCConv "lit_sorts" [| Set | Set |] with [| Set | Set |].
VMCConv "lit_ints" [| 1; 9223372036854775807 | 0 |]%uint63 with [| 1; 9223372036854775807 | 0 |]%uint63.
VMCConv "lit_big" [| an; an; an; an; an; an; an; an; an; an | O |]
  with [| an; an; an; an; an; an; an; an; an; an | O |].
VMCConv "lit_nested3" [| [| [| an | O |] | [| | O |] |] | [| | [| | O |] |] |]
  with [| [| [| an | O |] | [| | O |] |] | [| | [| | O |] |] |].
VMCConv "lit_nested3_differ" [| [| [| an | O |] | [| | O |] |] | [| | [| | O |] |] |]
  with [| [| [| an | O |] | [| | O |] |] | [| | [| | 1 |] |] |].

(** ** Operations that compute *)

VMCConv "make_empty" (make 0%uint63 an) with [| | an |].
VMCConv "make_var_elem" (fun x : nat => make 2%uint63 x) with (fun y : nat => [| y; y | y |]).
VMCConv "get_in" (get [| an; O | 1 |] 0%uint63) with an.
VMCConv "get_out" (get [| an; O | 1 |] 2%uint63) with 1.
VMCConv "get_out_differ" (get [| an; O | 1 |] 2%uint63) with O.
VMCConv "default_lit" (default [| O | an |]) with an.
VMCConv "set_in" (set [| O; O | O |] 1 an) with [| O; an | O |].
VMCConv "set_out" (set [| O; O | O |] 7 an) with [| O; O | O |].
VMCConv "set_twice" (set (set [| O; O | O |] 0 an) 0 O) with [| O; O | O |].
VMCConv "copy_lit" (copy [| an | O |]) with [| an | O |].
VMCConv "length_lit" (length [| an; O; an | O |]) with 3%uint63.
VMCConv "length_differ" (length [| an; O; an | O |]) with 2%uint63.
VMCConv "length_make" (length (make 4%uint63 true)) with 4%uint63.
VMCConv "get_set_same" (get (set [| O; O | O |] 1 an) 1%uint63) with an.
VMCConv "get_set_other" (get (set [| O; O | O |] 1 an) 0%uint63) with O.
VMCConv "ops_chain" (fun x : nat => length (set (copy (make 3%uint63 x)) 0 (default (make 1%uint63 O))))
  with (fun _ : nat => 3%uint63).
VMCConv "op_in_elem" [| get [| an | O |] 0 | O |] with [| an | O |].
VMCConv "op_nested" (get (get [| [| an | O |] | [| | O |] |] 0) 0%uint63) with an.
VMCConv "op_int_index" (get [| O; an | O |] (add 0 1)) with an.

(** ** Operations stuck on accumulators *)

VMCConv "get_axiom" (get ax 0%uint63) with (get ax 0%uint63).
VMCConv "get_axiom_differ" (get ax 0%uint63) with (get ax 1%uint63).
VMCConv "get_axiom_index" (get [| an | O |] ai) with (get [| an | O |] ai).
VMCConv "set_axiom" (set ax 0 an) with (set ax 0 an).
VMCConv "set_axiom_differ" (set ax 0 an) with (set ax 0 O).
VMCConv "length_axiom" (length ax) with (length ax).
VMCConv "length_axiom_vs_lit" (length ax) with 0%uint63.
VMCConv "default_axiom" (default ax) with (default ax).
VMCConv "copy_axiom" (copy ax) with (copy ax).
VMCConv "copy_axiom_vs_axiom" (copy ax) with ax.
VMCConv "make_axiom_size" (make ai an) with (make ai an).
VMCConv "get_var" (fun (t : array nat) (i : int) => get t i) with (fun (t : array nat) (i : int) => get t i).
VMCConv "get_var_swap" (fun (t : array nat) (i : int) => get t i) with (fun (t : array nat) (i : int) => get t 0%uint63).
VMCConv "set_var" (fun (t : array nat) (v : nat) => set t 0 v) with (fun (t : array nat) (v : nat) => set t 0 v).
VMCConv "set_var_get" (fun t : array nat => get (set t 0 an) 0%uint63) with (fun _ : array nat => an).

(** ** Partial applications and eta *)

VMCConv "get_partial" (@get nat) with (fun t i => @get nat t i).
VMCConv "get_partial1" (@get nat [| an | O |]) with (fun i => get [| an | O |] i).
VMCConv "set_partial" (@set nat) with (fun t i v => @set nat t i v).
VMCConv "length_partial" (@length nat) with (fun t : array nat => length t).
VMCConv "make_partial_applied" ((@make nat 2) an) with [| an; an | an |].
VMCConv "get_partial_differ" (@get nat) with (fun t (_ : int) => @get nat t 0).
VMCConv "get_unapplied" (@get) with (fun (A : Type) (t : array A) (i : int) => @get A t i).

(** ** Polymorphic constants over [array@{u}] *)

Polymorphic Definition pget@{u} {A : Type@{u}} (t : array@{u} A) (i : int) : A := get t i.
Polymorphic Definition plit@{u} {A : Type@{u}} (a : A) : array@{u} A := [| a; a | a |].
Polymorphic Definition pset0@{u} {A : Type@{u}} (t : array@{u} A) (a : A) : array@{u} A := set t 0 a.
Universe w.

VMCConv "poly_get" (pget [| an; O | O |] 0%uint63) with an.
VMCConv "poly_lit" (plit an) with [| an; an | an |].
VMCConv "poly_set" (pset0 [| O | O |] an) with [| an | O |].
VMCConv "poly_stuck" (fun t : array nat => pget t 0%uint63) with (fun t : array nat => get t 0%uint63).
VMCConv "poly_inst" (@pget@{w} nat ax 0) with (@pget@{Set} nat ax 0).
VMCConv "lit_types_differ" [| nat | bool |] with [| nat | nat |].

(** ** In matches and fixpoints *)

VMCConv "match_on_get" (match get [| true | false |] 0 with true => O | false => 1 end) with O.
VMCConv "match_stuck" (fun t : array bool => match get t 0 with true => O | false => 1 end)
  with (fun t : array bool => match get t 0 with true => O | false => 1 end).
Fixpoint fill (n : nat) (t : array nat) : array nat :=
  match n with O => t | S m => fill m (set t (of_nat m) m) end
with of_nat (n : nat) : int := match n with O => 0 | S m => add (of_nat m) 1 end.
VMCConv "fix_fill" (fill 3 (make 3%uint63 an)) with [| 0; 1; 2 | an |].
VMCConv "fix_fill_differ" (fill 3 (make 3%uint63 an)) with [| 0; 1; 1 | an |].
VMCConv "fix_stuck" (fun n : nat => fill n [| | O |]) with (fun n => fill n [| | O |]).

(** ** Ill typed: an array against a product, the other value of tag 0
    of size 2 *)

VMCConv "array_vs_prod_ill" [| O | O |] with (nat -> nat).

VMCConvSummary.
