(** Word-level differential test of the conversion test
    (scripts/conv3diff.sh) on primitive arrays. A VM array is a [Parray]
    handle, which [whd_val] reads as [Varray] and [Vconv] compares by
    length, then the elements pairwise, then the defaults
    (vconv.ml:111-115). The model reads a handle as the abstract block
    [Block parray_tag (default :: elements)] of its logical value
    ([wv_array], [cw3_array] in theories/Refine/ConvL3.v). A literal is
    copied when it is evaluated (vmbytegen.ml:811-816), so each side has
    its own handle; [Parray.set] leaves the old handle as an [Updated]
    node, which the reader reroots. *)

From Corelib Require Import PrimInt63 PrimArray.

Declare ML Module "vmc.difftest-plugin".

Definition a0 : array nat := [| 1; 2 | 0 |].
Definition a1 : array nat := set a0 0%uint63 5.
Definition a2 : array nat := set a1 1%uint63 7.
Definition fa : array (nat -> nat) := [| fun x => x; fun x => S x | fun x => O |].
Axiom ax : array nat.

VMCConv "lit_same" [| 1; 2 | 0 |] with [| 1; 2 | 0 |].
VMCConv "lit_elem" [| 1; 2 | 0 |] with [| 1; 3 | 0 |].
VMCConv "lit_default" [| 1; 2 | 0 |] with [| 1; 2 | 4 |].
VMCConv "lit_length" [| 1; 2 | 0 |] with [| 1; 2; 0 | 0 |].
VMCConv "lit_empty" [| | 0 |] with [| | 0 |].
VMCConv "lit_empty_default" [| | 0 : nat |] with [| | 1 |].
VMCConv "lit_empty_vs_one" [| | 0 |] with [| 0 | 0 |].
VMCConv "make_lit" (make 3%uint63 true) with [| true; true; true | true |].
VMCConv "make_default" (make 2%uint63 0) with [| 0; 0 | 1 |].
VMCConv "set_lit" (set [| 1; 2 | 0 |] 0%uint63 5) with [| 5; 2 | 0 |].
VMCConv "set_out_of_bounds" (set [| 1; 2 | 0 |] 9%uint63 5) with [| 1; 2 | 0 |].
VMCConv "global_reroot" a0 with [| 1; 2 | 0 |].
VMCConv "global_updated" a1 with [| 5; 2 | 0 |].
VMCConv "global_updated_twice" a2 with [| 5; 7 | 0 |].
VMCConv "global_old_vs_new" a0 with a1.
VMCConv "global_new_vs_old" a2 with a0.
VMCConv "global_same" a1 with a1.
VMCConv "get_lit" (get [| 1; 2 | 0 |] 1%uint63) with 2.
VMCConv "get_default" (get a2 5%uint63) with 0.
VMCConv "copy" (copy a2) with [| 5; 7 | 0 |].
VMCConv "nested" [| [| 1 | 0 |] | [| | 0 |] |] with [| [| 1 | 0 |] | [| | 0 |] |].
VMCConv "nested_inner" [| [| 1 | 0 |] | [| | 0 |] |] with [| [| 2 | 0 |] | [| | 0 |] |].
VMCConv "nested_default" [| [| 1 | 0 |] | [| | 0 |] |] with [| [| 1 | 0 |] | [| | 1 |] |].
VMCConv "closures" fa with [| fun y => y; fun y => S y | fun _ => O |].
VMCConv "closures_differ" fa with [| fun y => y; fun y => y | fun _ => O |].
VMCConv "closures_default_differ" fa with [| fun y => y; fun y => S y | fun y => y |].
VMCConv "under_lambda" (fun x : nat => [| x; 1 | x |]) with (fun y : nat => [| y; 1 | y |]).
VMCConv "under_lambda_elem" (fun x : nat => [| x; 1 | x |]) with (fun y : nat => [| 1; y | y |]).
VMCConv "under_lambda_default" (fun x : nat => [| x | 0 |]) with (fun y : nat => [| y | y |]).
VMCConv "set_var" (fun x : nat => set [| 0; 0 | 0 |] 1%uint63 x) with (fun y : nat => [| 0; y | 0 |]).
VMCConv "get_var" (fun x : nat => get [| x; 0 | 0 |] 0%uint63) with (fun y : nat => y).
VMCConv "length_var" (fun a : array nat => length (set a 0%uint63 1)) with (fun a : array nat => length a).
VMCConv "var_vs_lit" (fun a : array nat => a) with (fun _ : array nat => [| | 0 |]).
VMCConv "var_same" (fun a : array nat => a) with (fun b : array nat => b).
VMCConv "axiom" ax with ax.
VMCConv "axiom_vs_lit" ax with [| | 0 |].
VMCConv "in_block" (Some [| 1 | 0 |]) with (Some [| 1 | 0 |]).
VMCConv "in_block_differ" (Some [| 1 | 0 |]) with (Some [| 2 | 0 |]).
VMCConv "applied_var" (fun f : array nat -> nat => f [| 1 | 0 |]) with (fun g : array nat -> nat => g [| 1 | 0 |]).
VMCConv "applied_var_differ" (fun f : array nat -> nat => f [| 1 | 0 |]) with (fun g : array nat -> nat => g [| 1 | 1 |]).
VMCConv "ints" [| 1; 2 | 3 |]%uint63 with [| 1; 2 | 3 |]%uint63.
VMCConv "ints_differ" [| 1; 2 | 3 |]%uint63 with [| 1; 2 | 4 |]%uint63.

VMCConvSummary.
