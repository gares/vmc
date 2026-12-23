(** Extraction of the verified code that the Rocq build of
    scripts/vmbuild.sh runs in place of Rocq's own (variants extracted and
    vmc), with one set of mappings for both:

    - the compiler model (theories/Compile/), to [vmc_compiler.ml]:
      [Bytegen.compile] (the instructions of a lambda term) and
      [WriteEmit.to_memory_wo] (their words, relocations and the positions
      of the relocation slots). [to_memory_wo] is [Emit.to_memory]
      ([WriteEmit.to_memory_wo_ok']) computed in one pass over the
      instructions with back-patching, the words written in order in a
      write-once array, the positions of the labels in a primitive array
      and a hashed relocation table. [FastEmit.to_memory_one] is the same
      function with the words in a list, for comparison
      (VMC_EMITTER=list). The glue is in tools/vmcompiler/.
    - the word-level conversion checker ([ConvL3Check.cv],
      theories/Test/ConvL3Check.v), to [vmc_conv.ml]. The glue is in
      tools/vmconv/.

    Besides [ExtrOcamlBasic] (bool, list, prod, option, sumbool as OCaml's
    own types), the Stdlib's [ExtrOcamlNatInt] and [ExtrOcamlZInt] map
    [nat], [positive], [N] and [Z] and their operations to OCaml's [int];
    [ExtrOCamlInt63] and [ExtrOCamlPArray] map the primitive integers and
    arrays to the kernel's [Uint63] and [Parray]. All the mappings of this
    file are trusted. The numbers of the compiler (indices, stack sizes,
    labels, tags, 32-bit words) and of the checker (fuel, levels, code
    indices, tags) fit in an OCaml [int]. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt PArith BinInt
  PeanoNat ExtrOCamlInt63 ExtrOCamlPArray.
From VMC.Util Require Import WriteOnceArray.
From VMC.Compile Require Import Bytecodes Bytegen Emit FastEmit WriteEmit.
From VMC.Test Require Import ConvL3Check.

Extraction Language OCaml.

(** * Numbers *)

(** [Pos.of_succ_nat n] is [n + 1]; its definition recurses [n] times, and
    [Z.of_nat], [N.of_nat] and the keys of the labels go through it. *)
Extract Constant PosDef.Pos.of_succ_nat => "(fun n -> n + 1)".
Extract Constant BinPos.Pos.of_succ_nat => "(fun n -> n + 1)".

(** [ExtrOcamlNatInt] maps the old names [plus], [minus], [mult] and
    [max], which in Rocq 9 are aliases: the code uses the canonical names,
    which would otherwise be extracted as recursions on their first
    argument (time linear in the number). The same mappings, on the
    canonical names. *)
Extract Constant Nat.add => "(+)".
Extract Constant Nat.sub => "(fun n m -> Stdlib.max 0 (n-m))".
Extract Constant Nat.mul => "( * )".
Extract Constant Nat.max => "(fun (n : int) m -> if n < m then m else n)".
Extract Constant Nat.min => "(fun (n : int) m -> if n < m then n else m)".
Extract Constant Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".
Extract Constant Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".
(* the same functions as Stdlib's [PeanoNat.Nat] re-exports them (copies,
   with other names) *)
Extract Constant PeanoNat.Nat.add => "(+)".
Extract Constant PeanoNat.Nat.sub => "(fun n m -> Stdlib.max 0 (n-m))".
Extract Constant PeanoNat.Nat.mul => "( * )".
Extract Constant PeanoNat.Nat.max => "(fun (n : int) m -> if n < m then m else n)".
Extract Constant PeanoNat.Nat.min => "(fun (n : int) m -> if n < m then n else m)".
Extract Constant PeanoNat.Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".
Extract Constant PeanoNat.Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".

(** The comparisons of [positive] and [Z], which [ExtrOcamlZInt] leaves
    structural: each test would walk the bits of the numbers. The checker
    compares block tags (up to 255) on every block it reads. *)
Extract Constant Pos.eqb => "Stdlib.Int.equal".
Extract Constant Pos.eq_dec => "Stdlib.Int.equal".
Extract Constant Z.eqb => "Stdlib.Int.equal".
Extract Constant Z.leb => "(fun (x : int) y -> x <= y)".
Extract Constant Z.ltb => "(fun (x : int) y -> x < y)".
Extract Constant Z.eq_dec => "Stdlib.Int.equal".

(** * The compiler *)

(** [ExtrOCamlPArray] inlines the type of primitive arrays, which gives
    an ill-formed type ['a1 'a Parray.t] in the interface: keep it a type
    abbreviation instead. *)
Extraction NoInline PrimArray.array.

(** The index of a label in the array of [FastEmit.label_pos]: the label
    itself, as a primitive integer (Rocq's kernel module [Uint63]). *)
Extract Constant FastEmit.label_index => "Uint63.of_int".
(** The same for the position of a word. *)
Extract Constant WriteEmit.word_index => "Uint63.of_int".

(** The operations of the state monad of [Bytegen] are inlined, so that
    the extracted code does not build a closure at each step: the
    extraction then passes the state as an argument ([compile_lam] takes
    it as its sixth). OCaml's flambda does not do this by itself: it
    inlines [bind], but does not change the arity of the recursive
    [compile_lam], which returns a closure waiting for the state. *)
Extraction Inline Bytegen.ret Bytegen.bind Bytegen.get_fv Bytegen.set_fv Bytegen.get_max
  Bytegen.set_max Bytegen.new_label Bytegen.push_fun Bytegen.set_max_stack_size.

(** The array of [WriteEmit.to_memory_wo] (Util/WriteOnceArray.v) is a mutable
    array, the OCaml module [Wobuf] (tools/writeonce/wobuf/wobuf.ml). Trusted:
    see tools/writeonce/README.md. The monad is inlined. *)
Extract Constant Cells.t "'a" => "'a Wobuf.t".
Extract Constant Cells.make => "Wobuf.make".
Extract Constant Cells.push => "Wobuf.push".
Extract Constant Cells.length => "Wobuf.length".
Extract Constant Cells.read => "Wobuf.read".
Extract Constant Cells.to_array => "Wobuf.to_array".
Extraction Inline Writer.ret Writer.bind Writer.push Writer.length Writer.read Writer.run.

Extraction "vmc_compiler.ml" Bytegen.compile FastEmit.to_memory_one WriteEmit.to_memory_wo.

(** * The conversion checker *)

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
    copies nothing. [Vmcheap.match_word] must tell the six kinds of words
    apart, which it does because the boxes hold a marker that no block of
    the heap holds, and [Vmcheap.match_block] must list the fields as the
    model reads them. The compiler does not use these two types. *)
Extract Inductive VMC.Repr.Model.word => "Obj.t"
  ["Vmcheap.wint" "Vmcheap.wptr" "Vmcheap.watom" "Vmcheap.wcode" "Vmcheap.wret" "Vmcheap.winfix"]
  "Vmcheap.match_word".
Extract Inductive VMC.Repr.Model.block => "Obj.t" ["Vmcheap.mk_block"] "Vmcheap.match_block".

(** The checker reads the blocks of plain tags by position: their tag,
    their number of fields and their field [i], read in place. These three
    functions must agree with [Vmcheap.match_block]. *)
Extract Inlined Constant block_tag => "Vmcheap.block_tag".
Extract Inlined Constant block_size => "Vmcheap.block_size".
Extract Inlined Constant block_field => "Vmcheap.block_field".

Extraction "vmc_conv.ml" cv mk_sideops.
