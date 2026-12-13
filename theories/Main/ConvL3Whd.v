(** * Head normal forms of words read as L1 values

    [whd_val3] (Refine/ConvL3.v, [Vmvalues.whd_val]) on a word that
    represents an L1 value ready for the comparison ([conv_ready]) reads
    as that value ([whd_reads]); the stack of an accumulator is ready;
    the arity [rocq_closure_arity] reads from a closure is its L1 arity. *)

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

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Variables (ge : glob_env) (D : odec).

Lemma whd_val3_reads (R : rside) h w v k d :
  side_ok ge D R -> rreads ge R h w v -> conv_ready Σ k v ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R h d v.
Admitted.

Lemma accu_ready k a args lh lstk :
  conv_ready Σ k (Vaccu a args) -> whd_accu a args [] = (lh, lstk) ->
  Forall (zip_ready Σ k) lstk.
Admitted.

Lemma clos_arity_reads (R : rside) h f ρ n b a :
  side_ok ge D R -> rreads ge R h f (Vclos ρ n b) ->
  closure_arity3 (rs_side ge R) h f = Some a -> a = Z.of_nat n /\ 0 < n.
Admitted.

End Whd.
