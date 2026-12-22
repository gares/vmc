(** Extraction of the compiler model (theories/Compile/) for the Rocq
    build whose bytecode compiler is the extracted one (README.md):
    [Bytegen.compile] (the instructions of a lambda term) and
    [FastEmit.to_memory_tr] (their words, relocations and the positions of
    the relocation slots): [to_memory_tr] is [Emit.to_memory]
    ([FastEmit.to_memory_tr_ok]) with tail calls and a hashed relocation
    table.

    Besides [ExtrOcamlBasic] (bool, list, prod, option, sumbool as OCaml's
    own types), the Stdlib's [ExtrOcamlNatInt] and [ExtrOcamlZInt] map
    [nat], [positive], [N] and [Z] and their operations to OCaml's [int]:
    these mappings are trusted. The numbers of the compiler (indices, stack
    sizes, labels, tags, 32-bit words) fit in an OCaml [int]. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt PArith.
From VMC.Compile Require Import Bytecodes Bytegen Emit FastEmit.

Extraction Language OCaml.

(** [Pos.of_succ_nat n] is [n + 1]; its definition recurses [n] times, and
    [Z.of_nat], [N.of_nat] and the keys of the labels go through it. A
    trusted mapping, as those of [ExtrOcamlNatInt]. *)
Extract Constant PosDef.Pos.of_succ_nat => "(fun n -> n + 1)".
Extract Constant BinPos.Pos.of_succ_nat => "(fun n -> n + 1)".

(** The operations of the state monad of [Bytegen] are inlined, so that
    the extracted code does not build a closure at each step. *)
Extraction Inline Bytegen.ret Bytegen.bind Bytegen.get_fv Bytegen.set_fv Bytegen.get_max
  Bytegen.set_max Bytegen.new_label Bytegen.push_fun Bytegen.set_max_stack_size.

Extraction "vmc_compiler.ml" Bytegen.compile FastEmit.to_memory_tr.
