(** The extraction of ../Extract.v, but with [nat] and [Z] kept as unary
    and binary inductive types (only [ExtrOcamlBasic]): the extracted code
    computes exactly what the Rocq definitions compute, with no trusted
    mapping of numbers. Used by the variants extracted-nat and vmc-nat of
    scripts/vmbuild.sh, to measure the cost of these numbers. *)

From Stdlib Require Import Extraction ExtrOcamlBasic.
From VMC.Compile Require Import Bytecodes Bytegen Emit.

Extraction Language OCaml.

Extraction "vmc_compiler.ml" Bytegen.compile Emit.to_memory Emit.emit_code.
