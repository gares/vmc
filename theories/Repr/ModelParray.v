(** * L3: primitive arrays (interface used by the C handlers)

    INTERFACE: placeholder, to be replaced by the L3 model. The names, types
    and argument orders below are those the specifications of the handlers
    CHECKCAMLCALL1, CHECKCAMLCALL2, CHECKCAMLCALL2_1, CHECKCAMLCALL3_1
    (c/src/vm_parray.h) and of the trusted wrappers [rocq_caml_call{1,2,3}_vm]
    (c/src/vm_state.h) use.

    - An array handle is a heap block of the pseudo-tag [parray_tag]
      [Block parray_tag (d :: l)] (the default, then the elements); in memory
      it is OCaml's [kind ref], a block of tag 0 and size 1.
    - The OCaml closure of an operation, a field of the global data, is a
      heap block [Block camlprim_tag [WInt (arr_index op)]].
    - [arr_words_ok h op ws]: the arguments [ws] of [op] are what the OCaml
      function expects (array handles, or for get/default/length/copy a
      constant literal; integers as [WInt]).
    - [arr_call_result op h1 ws w h2]: the OCaml function returns [w] on
      [ws] in the heap [h1] left by the collections of the call; [h2] is
      [h1] with the fresh block of the result, if any. *)
From refinedc.typing Require Import typing.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model Types.
Local Open Scope Z_scope.

(* INTERFACE: placeholder, to be replaced by the L3 model *)
Definition parray_tag : Z := 256.
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Definition camlprim_tag : Z := 257.

(* INTERFACE: placeholder, to be replaced by the L3 model *)
Parameter ocaml_prim_word : gmap blk block -> word -> arr_op -> Prop.
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Parameter arr_words_ok : gmap blk block -> arr_op -> list word -> Prop.
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Parameter arr_call_result : arr_op -> gmap blk block -> list word -> word -> gmap blk block -> Prop.

(** The memory of a handle at [a] of logical contents [l] and default [d]
    (the read-only header of tag 0 and size 1, and its field), and of the
    OCaml closure of [op] at [a]. *)
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Parameter parray_at : ∀ `{!typeG Σ}, loc → list word → word → iProp Σ.
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Parameter ocaml_prim_closure : ∀ `{!typeG Σ}, loc → arr_op → iProp Σ.

(** The header reads of [Is_accu]: tag 0 on a handle, [Closure_tag] on the
    closure of an operation. *)
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Axiom parray_at_hdr : ∀ `{!typeG Σ} a l d,
  parray_at a l d ⊢ block_hdr a 1 0 ∗ (block_hdr a 1 0 -∗ parray_at a l d).
(* INTERFACE: placeholder, to be replaced by the L3 model *)
Axiom ocaml_prim_closure_hdr : ∀ `{!typeG Σ} a op, ∃ n,
  ocaml_prim_closure a op ⊢ block_hdr a n Closure_tag ∗ (block_hdr a n Closure_tag -∗ ocaml_prim_closure a op).
