(** Extraction of the compiler model (theories/Compile/) for the Rocq
    build whose bytecode compiler is the extracted one (README.md):
    [Bytegen.compile] (the instructions of a lambda term) and
    [WriteEmit.to_memory_wo] (their words, relocations and the positions of
    the relocation slots): [to_memory_wo] is [Emit.to_memory]
    ([WriteEmit.to_memory_wo_ok']) computed in one pass over the
    instructions with back-patching, the words written in order in a
    write-once array, the positions of the labels in a primitive array and a
    hashed relocation table. [FastEmit.to_memory_one] is the same function
    with the words in a list, for comparison (VMC_EMITTER=list).

    Besides [ExtrOcamlBasic] (bool, list, prod, option, sumbool as OCaml's
    own types), the Stdlib's [ExtrOcamlNatInt] and [ExtrOcamlZInt] map
    [nat], [positive], [N] and [Z] and their operations to OCaml's [int]:
    these mappings are trusted. The numbers of the compiler (indices, stack
    sizes, labels, tags, 32-bit words) fit in an OCaml [int]. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt PArith PeanoNat
  ExtrOCamlInt63 ExtrOCamlPArray.
From VMC.Util Require Import WriteOnceArray.
From VMC.Compile Require Import Bytecodes Bytegen Emit FastEmit WriteEmit.

Extraction Language OCaml.

(** [ExtrOCamlPArray] inlines the type of primitive arrays, which gives
    an ill-formed type ['a1 'a Parray.t] in the interface: keep it a type
    abbreviation instead. *)
Extraction NoInline PrimArray.array.

(** [Pos.of_succ_nat n] is [n + 1]; its definition recurses [n] times, and
    [Z.of_nat], [N.of_nat] and the keys of the labels go through it. A
    trusted mapping, as those of [ExtrOcamlNatInt]. *)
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

(** The index of a label in the array of [FastEmit.label_pos]: the label
    itself, as a primitive integer (Rocq's kernel module [Uint63]). Also
    trusted. The primitive integers and arrays themselves are extracted to
    the kernel's [Uint63] and [Parray] by [ExtrOCamlInt63] and
    [ExtrOCamlPArray]. *)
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

Extraction "vmc_compiler.ml" Bytegen.compile Bytegen.compile_link_at FastEmit.to_memory_one WriteEmit.to_memory_wo.
