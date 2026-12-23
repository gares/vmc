(** Extraction of the word-level conversion checker
    ([ConvL3Check.cv], theories/Test/ConvL3Check.v) for the Rocq build
    whose VM conversion test is the extracted one (README.md).

    As for the compiler (tools/vmcompiler/Extract.v), the Stdlib's
    [ExtrOcamlNatInt] and [ExtrOcamlZInt] map [nat], [positive], [N] and [Z]
    and their operations to OCaml's [int]; these mappings are trusted. The
    numbers of the checker (fuel, levels, code indices, tags, block
    identities) fit in an OCaml [int]. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt PArith PeanoNat.
From VMC.Test Require Import ConvL3Check.

Extraction Language OCaml.

(** The canonical names of the operations that [ExtrOcamlNatInt] maps
    only under their old names (see tools/vmcompiler/Extract.v). *)
Extract Constant PosDef.Pos.of_succ_nat => "(fun n -> n + 1)".
Extract Constant BinPos.Pos.of_succ_nat => "(fun n -> n + 1)".
Extract Constant Nat.add => "(+)".
Extract Constant Nat.sub => "(fun n m -> Stdlib.max 0 (n-m))".
Extract Constant Nat.mul => "( * )".
Extract Constant Nat.max => "(fun (n : int) m -> if n < m then m else n)".
Extract Constant Nat.min => "(fun (n : int) m -> if n < m then n else m)".
Extract Constant PeanoNat.Nat.add => "(+)".
Extract Constant PeanoNat.Nat.sub => "(fun n m -> Stdlib.max 0 (n-m))".
Extract Constant PeanoNat.Nat.mul => "( * )".
Extract Constant PeanoNat.Nat.max => "(fun (n : int) m -> if n < m then m else n)".
Extract Constant PeanoNat.Nat.min => "(fun (n : int) m -> if n < m then n else m)".

(** The names of blocks are the OCaml blocks themselves: the glue gives
    the checker the values of the live heap, and needs no table of
    names. This is possible because the checker does not compute with
    the names of blocks: it only passes them to [look] and to the
    primitives, and compares words with its parameter [weqb] (physical
    equality in the glue). The OCaml compiler checks it: any operation of
    [positive] applied to a name would not type-check against [Obj.t]. *)
Extract Constant VMC.Repr.Model.blk => "Obj.t".

(** Words and blocks are OCaml values (tools/vmconv/vmcheap.ml): an
    integer word is the immediate, a pointer word the block, an atom the
    static atom, and only code pointers, return addresses and inner
    pointers are boxed; a block is the heap block itself, whose fields are
    listed when the checker takes it apart. So reading a block of the heap
    copies nothing. Trusted, as the other mappings: [Vmcheap.match_word]
    must tell the six kinds of words apart, which it does because the
    boxes hold a marker that no block of the heap holds, and
    [Vmcheap.match_block] must list the fields as the model reads them. *)
Extract Inductive VMC.Repr.Model.word => "Obj.t"
  ["Vmcheap.wint" "Vmcheap.wptr" "Vmcheap.watom" "Vmcheap.wcode" "Vmcheap.wret" "Vmcheap.winfix"]
  "Vmcheap.match_word".
Extract Inductive VMC.Repr.Model.block => "Obj.t" ["Vmcheap.mk_block"] "Vmcheap.match_block".

Extraction "vmc_conv.ml" cv mk_sideops.
