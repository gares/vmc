(** Extraction of the compiler model (theories/Compile/) and of the
    optimisation passes (theories/Lambda/Optimize.v) for the differential
    test against Rocq's bytecode compiler (tools/difftest/).

    Only [ExtrOcamlBasic] is used (bool, list, prod, option, sumbool as
    OCaml's own types): [nat] and [Z] stay unary/binary inductives, so the
    extracted code computes exactly what the Rocq definitions compute. *)

From Stdlib Require Import Extraction ExtrOcamlBasic.
From VMC.Lambda Require Import Syntax Optimize.
From VMC.Compile Require Import Bytecodes Bytegen Emit.

Extraction Language OCaml.

Extraction "vmc_model.ml" Bytegen.compile Emit.to_memory Emit.compile_program
  Optimize.optimize.
