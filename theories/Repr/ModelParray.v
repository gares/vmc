(** * L3: primitive arrays

    [kernel/parray.ml] is not modelled. Its values are trusted through a
    logical specification, stated here in one place:

    - An array handle (OCaml's ['a Parray.t], a [kind ref]) is a heap block
      of the pseudo-tag [parray_tag], [Block parray_tag (d :: l)]: the
      default, then the elements of its logical value [(l, d)]. The block
      is immutable: [Parray] is persistent, every handle keeps its logical
      value whatever is done to the handles that share its internals
      (parray.ml:90-102: every reader reroots first). Its memory is the
      trusted resource [parray_at] (the read-only header of tag 0 and
      size 1; the internals belong to OCaml). The collector keeps alive and
      moves the words [d :: l] as fields: they are what the internals keep
      alive (the array of [Array (a, def)], or the diffs of [Updated]).
    - The OCaml closure of an operation, a field of the global data
      ([Vmsymtable.eval_caml_prim], vmsymtable.ml:213-219, 251-252), is a
      heap block of the pseudo-tag [camlprim_tag] holding the index of the
      operation ([ocaml_prim_word]); its memory is the trusted resource
      [ocaml_prim_closure] (a header of [Closure_tag]).
    - The arguments of an operation ([arr_words_ok]): an integer is an
      immediate, read as an unsigned 63-bit integer ([word_int]); an array
      is a handle, or, for the operations that only read it (get, default,
      length, copy), the three plain blocks of a literal
      ([arr_plain]: [Block 0 [k]], [k = Block 0 [ar; d]], [ar] a block of
      tag 0 or [Atom(0)]), which [reroot] leaves unchanged since its field
      is an [Array] (parray.ml:90-92), and which they only read.
    - The result ([arr_call_result]), [ArrOps.arr_eval] on these views
      (parray.ml:104-167): a fresh handle (make, copy, set in range), an
      element or the default (get, default), the length as an immediate,
      or the handle itself (set out of range, parray.ml:128).
    - [parray_adopt]: the three blocks of a literal that the VM builds
      (MAKEBLOCK2 0 of [ar] and [d], MAKEBLOCK1 0 of the handle), as
      [Parray] lays out [ref (Array (ar, d))], are a handle of [(l, d)]
      ([Parray.unsafe_of_obj]'s principle, parray.ml:85; the layout of
      vmbytegen.ml's literals, genlambda.ml:197-203). *)
From refinedc.typing Require Import typing.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model TypesBlock.
From VMC.Repr Require Export ParrayWords.
Local Open Scope Z_scope.

(** ** The trusted resources *)

(** [parray_at L a l d]: [a] is the address of a handle of logical value
    [(l, d)], whose words are read under the layout [L]. *)
Parameter parray_at : ∀ `{!typeG Σ}, vmlay → loc → list word → word → iProp Σ.
(** [ocaml_prim_closure a op]: [a] is the address of the OCaml closure of [op]. *)
Parameter ocaml_prim_closure : ∀ `{!typeG Σ}, loc → arr_op → iProp Σ.

(** The header reads of [Is_accu]: tag 0 and size 1 on a handle (a
    [ref], whose header OCaml never rewrites: parray.ml:96-98 and 127
    write its field only); [Closure_tag] on the closure of an operation
    (vmvalues.ml:672-677). *)
Axiom parray_at_hdr : ∀ `{!typeG Σ} L a l d,
  parray_at L a l d ⊢ block_hdr a 1 0 ∗ (block_hdr a 1 0 -∗ parray_at L a l d).
Axiom ocaml_prim_closure_hdr : ∀ `{!typeG Σ} a op, ∃ n,
  ocaml_prim_closure a op ⊢ block_hdr a n Closure_tag ∗ (block_hdr a n Closure_tag -∗ ocaml_prim_closure a op).

(** The memory of the block of the elements of a literal: none for [Atom(0)]. *)
Definition elems_own `{!typeG Σ} (L : vmlay) (war : word) (l : list word) : iProp Σ :=
  match war with
  | WPtr ar => ⌜ar ∈ dom L.(vl_addr)⌝ ∗ block_own L (addr_of L ar) (Block 0 l)
  | WAtom 0 => ⌜l = []⌝
  | _ => False
  end.

(** Adoption: the blocks [ref (Array (ar, d))] (parray.ml:82-87) of a
    literal are a handle of [(l, d)]. Its internals become OCaml's: the C
    keeps no resource on [k] nor on [ar] (and the model of the machine
    removes them from the heap, [ModelParrayStep.hpa_adopt], where no other
    word points to them). *)
Axiom parray_adopt : ∀ `{!typeG Σ} L a k war d l,
  block_own L a (Block 0 [WPtr k]) ∗ ⌜k ∈ dom L.(vl_addr)⌝ ∗
  block_own L (addr_of L k) (Block 0 [war; d]) ∗ elems_own L war l ⊢ |==> parray_at L a l d.
