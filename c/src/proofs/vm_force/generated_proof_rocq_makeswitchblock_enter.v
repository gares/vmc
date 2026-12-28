From refinedc.typing Require Import typing.
From vmc.c.src.vm_force Require Import generated_code.
From vmc.c.src.vm_force Require Import generated_spec.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelInst.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import RulesForce.
From VMC.Repr Require Import RulesCoStep.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_force.c]. *)
Section proof_rocq_makeswitchblock_enter.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_makeswitchblock_enter]. *)
  Lemma type_rocq_makeswitchblock_enter (global_rocq_check_stack global_rocq_cofix_push_args : loc)  :
    global_rocq_check_stack ◁ᵥ global_rocq_check_stack @ function_ptr type_of_rocq_check_stack -∗
    global_rocq_cofix_push_args ◁ᵥ global_rocq_cofix_push_args @ function_ptr type_of_rocq_cofix_push_args -∗
    typed_function (impl_rocq_makeswitchblock_enter global_rocq_check_stack global_rocq_cofix_push_args) (type_of_rocq_makeswitchblock_enter ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_makeswitchblock_enter" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_nargs.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_enter" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by force_cofix_side.
    all: print_sidecondition_goal "rocq_makeswitchblock_enter".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_makeswitchblock_enter".
  Qed.
End proof_rocq_makeswitchblock_enter.
