(** * The re-entries of the L3 conversion test, read as L1 runs

    The L3 states the model of Refine/ConvL3.v builds from words
    ([apply_st], [type_st], [branch_st], with fresh variables
    [rel_accu] and branch arguments [branch_arg3]) represent the L2 states
    of Main/Reentry.v ([apply_state], [type_state], [branch_state]) built
    from the L2 values the words represent ([Repr.repr_state]: the
    hypothesis [Hload] of the re-entry lemmas). So a run of the C loop
    from them returns a word that reads as the L1 result of the
    re-entry, when that L1 run exists ([apply_reentry_l3],
    [type_reentry_l3], [branch_reentry_l3]); the final heap still loads
    the global data. *)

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

Section Reentry.
Variables (ge : glob_env) (D : odec).

Lemma reentry_apply (R : rside) h f vf k m h1 r w :
  side_ok ge D R -> rreads ge R h f vf -> rgd ge R h ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> apply_ok vf (fresh k m) w ->
  rreads ge R h1 r w /\ rgd ge R h1.
Admitted.

Lemma reentry_type (R : rside) h zw sw3 acc ci ρ pt brs xacc xz h1 r vt :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> rgd ge R h ->
  type_of_switch3 (rs_side ge R) h sw3 h1 r -> eval_ok ρ pt vt ->
  rreads ge R h1 r vt /\ rgd ge R h1.
Admitted.

Lemma read_annot_rtbl (R : rside) h zw sw3 acc ci ρ pt brs xacc xz rt tc :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rt = rtbl_z (ge_rtbl ge (ci_ind ci)).
Admitted.

Lemma reentry_branch (R : rside) h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r w :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc -> rgd ge R h ->
  (0 < ar -> tag < last_non_constant_constructor_tag) ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  run_switch_ok ρ brs (branch_arg k tag ar) w ->
  rreads ge R h1 r w /\ rgd ge R h1.
Admitted.

End Reentry.
