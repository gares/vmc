From refinedc.typing Require Import typing.
From vmc.c.src.vm_ext Require Import generated_code.
From vmc.c.src.vm_ext Require Import generated_spec.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import ModelExt2.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import ModelSwitch.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesAccu.
From VMC.Repr Require Import RulesProj.
From VMC.Repr Require Import RulesForce.
From VMC.Repr Require Import RulesCoStep.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_step_MAKEACCU.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_MAKEACCU]. *)
  Lemma type_step_MAKEACCU (global_accumulate global_rocq_makeaccu_fill global_rocq_pop_frame : loc)  :
    global_locs !! "accumulate" = Some global_accumulate →
    global_rocq_makeaccu_fill ◁ᵥ global_rocq_makeaccu_fill @ function_ptr type_of_rocq_makeaccu_fill -∗
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_step_MAKEACCU global_accumulate global_rocq_makeaccu_fill global_rocq_pop_frame) (type_of_step_MAKEACCU ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_MAKEACCU" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s local_i local_sz.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKEACCU" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_acc_side.
    all: try by vm_ma_side.
    all: try by vm_blk_full_at.
    all: try by vm_blk_exit.
    all: try by vm_acc_exit.
    all: try by vm_compares; vm_ret_stack.
    all: try by vm_ret_eq.
    all: print_sidecondition_goal "step_MAKEACCU".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_MAKEACCU".
  Qed.
End proof_step_MAKEACCU.
