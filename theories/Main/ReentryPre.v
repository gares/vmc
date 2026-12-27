(** * The precondition of the C loop at a re-entry of the conversion test

    The conversion test re-enters the machine (vm.ml's [apply_*], the
    type and branch code of a stuck match, the types and bodies of
    fixpoints) at a code pointer read in a value, with a stack of values
    and return addresses. [vm_safe_pi_reentry]: the precondition
    [ModelInt63.vm_safe_pi] of such a run holds when its L2 start state
    halts by a run of the simulation ([Dyn.gstar]), when its code pointers
    are boundaries [B] of the code ([CodeBound.binv]) that pass the local
    check with an atom table of [na] entries, and when every boundary is
    an entry of the stack table ([StackCheck.entry_ok]), with
    [stack_threshold] free words above the stack ([CHECK_STACK(0)] at the
    entry of [rocq_interprete]).

    [binv_apply_state] ... [binv_cofix_body_state]: the start states of
    Main/Reentry*.v and Main/ConvM.v satisfy [binv] when their components
    do. *)
From Stdlib Require Import List ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Values Machine Capacity.
From VMC.Machine Require StackCheck CodeBound Dyn.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch Safe SimInt63 Boundary.
From VMC.Main Require Import Slice Reentry ReentryFix ConvM.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Local Open Scope Z_scope.

Section pre.
Variables (acc_pc : Z) (fw : nat -> Model.word).

Theorem vm_safe_pi_reentry (B : Z -> bool) {na} prog gd gdp m cap σ0 s0 sf :
  prog_acc acc_pc prog -> Boundary.prog_small prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  (forall q, B q = true -> CodeBound.lcheck B na gd prog q) ->
  (forall q, B q = true -> 0 <= q <= Z.of_nat (length prog)) ->
  (forall q, B q = true -> StackCheck.entry_ok (StackCheck.need_table prog) q = true) ->
  StackCheck.stack_ok prog gd = true -> forallb (CodeBound.vb B) gd = true ->
  CodeBound.binv B s0 ->
  Repr.repr_state acc_pc fw m σ0 s0 ->
  SimSwitch.repr_gd_n gd acc_pc fw gdp na m (Model.st_heap σ0) ->
  Dyn.gstar (off:=0) prog gd s0 sf -> step_rel prog gd sf (Halt sf) ->
  (length (st_sp s0) + stack_threshold <= cap)%nat ->
  ModelInt63.vm_safe_pi prog acc_pc gdp cap σ0.
Proof.
Admitted. (* INTERFACE: to prove *)
End pre.

Section binv.
Variable (B : Z -> bool).
Local Abbreviation vb := (CodeBound.vb B).
Local Abbreviation ib := (CodeBound.ib B).
Local Abbreviation cb := (CodeBound.cb B).
Local Abbreviation cp_ok := (CodeBound.cp_ok B).

Lemma binv_apply_state stop vf args rest σ :
  vb vf -> forallb vb args -> B stop -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (apply_state stop vf args rest σ).
Proof.
Admitted. (* INTERFACE: to prove *)

Lemma binv_type_state sw rest σ :
  cp_ok (sw_type_code sw) -> forallb vb (sw_stk sw) -> vb (sw_env sw) ->
  forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (type_state sw rest σ).
Proof.
Admitted. (* INTERFACE: to prove *)

Lemma binv_branch_state stop popstop sw tc arg rest σ :
  cp_ok (sw_code sw) -> forallb vb (sw_stk sw) -> vb (sw_env sw) -> vb arg ->
  (if tc then B stop else B (popstop #|sw_stk sw|)) -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (branch_state stop popstop sw tc arg rest σ).
Proof.
Admitted. (* INTERFACE: to prove *)

Lemma binv_fixtype_state tc et rest σ :
  cp_ok tc -> vb et -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (fixtype_state tc et rest σ).
Proof.
Admitted. (* INTERFACE: to prove *)

Lemma binv_cofix_body_state lpos stop lb rels fvs tcs rest σ :
  B (lpos lb) -> forallb vb rels -> forallb vb fvs -> forallb cp_ok tcs -> B stop ->
  forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (cofix_body_state lpos stop lb rels fvs tcs rest σ).
Proof.
Admitted. (* INTERFACE: to prove *)
End binv.
