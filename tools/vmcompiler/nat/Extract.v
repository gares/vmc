(** The extraction of the compiler of ../../extraction/Extract.v, but with [nat] and [Z] kept as unary
    and binary inductive types: the extracted code computes exactly what
    the Rocq definitions compute, with no trusted mapping of numbers (only
    [ExtrOcamlBasic], and the primitive integers and arrays mapped to the
    kernel's [Uint63] and [Parray]). Used by the variants extracted-nat and vmc-nat of
    scripts/vmbuild.sh, to measure the cost of these numbers. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlPArray.
From VMC.Util Require Import WriteOnceArray.
From VMC.Compile Require Import Bytecodes Bytegen Emit FastEmit WriteEmit.

Extraction Language OCaml.

(** [ExtrOCamlPArray] inlines the type of primitive arrays, which gives
    an ill-formed type ['a1 'a Parray.t] in the interface: keep it a type
    abbreviation instead. *)
Extraction NoInline PrimArray.array.

(** As in ../../extraction/Extract.v: the operations of the state monad of [Bytegen] are
    inlined. *)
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
