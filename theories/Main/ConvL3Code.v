(** * The code at the entry of a closure, as the L3 conversion test reads it

    [vconv.ml] reads the code of a closure ([rocq_is_accumulate_code],
    [rocq_kind_of_closure], [rocq_closure_arity], rocq_values.c:27-60;
    Refine/ConvL3.v). For a closure of a compiled program related to an L1
    closure ([Sim.vrel]: [vr_clos], [vr_partial]), its code is not
    ACCUMULATE, its kind is [VCfun] and its arity is the L1 arity. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read.
From VMC.Lambda Require Import Syntax Eval Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section Code.
Variable (ge : glob_env).

Lemma vrel_clos_pos (R : rside) h v p info env w :
  rs_vrel ge R v (Values.Vclos (Values.Cpos p) info env) ->
  rrepr R h (Values.Vclos (Values.Cpos p) info env) w ->
  exists ρ n b, v = Vclos ρ n b /\ 0 < n /\
    is_accumulate (rs_prog ge R) p = false /\ kind_of_closure (rs_prog ge R) p = VCfun /\
    closure_arity (rs_prog ge R) p (2 + length env) = Some (Z.of_nat n).
Admitted.

End Code.
