(** Extraction of the compiler model (theories/Compile/) for the Rocq
    build whose bytecode compiler is the extracted one (README.md):
    [Bytegen.compile] (the instructions of a lambda term),
    [Emit.to_memory] (their words and relocations) and [Emit.emit_code]
    (the items of a segment, from which the glue reads the positions of
    the relocation slots).

    Besides [ExtrOcamlBasic] (bool, list, prod, option, sumbool as OCaml's
    own types), the Stdlib's [ExtrOcamlNatInt] and [ExtrOcamlZInt] map
    [nat], [positive], [N] and [Z] and their operations to OCaml's [int]:
    these mappings are trusted. The numbers of the compiler (indices, stack
    sizes, labels, tags, 32-bit words) fit in an OCaml [int]. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From VMC.Compile Require Import Bytecodes Bytegen Emit.

Extraction Language OCaml.

Extraction "vmc_compiler.ml" Bytegen.compile Emit.to_memory Emit.emit_code.
