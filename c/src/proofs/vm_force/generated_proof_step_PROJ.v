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
Section proof_step_PROJ.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_PROJ]. *)
  Lemma type_step_PROJ (global_rocq_is_accu global_rocq_proj_accu : loc)  :
    global_rocq_is_accu ◁ᵥ global_rocq_is_accu @ function_ptr type_of_rocq_is_accu -∗
    global_rocq_proj_accu ◁ᵥ global_rocq_proj_accu @ function_ptr type_of_rocq_proj_accu -∗
    typed_function (impl_step_PROJ global_rocq_is_accu global_rocq_proj_accu) (type_of_step_PROJ ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_PROJ" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_PROJ" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by is_accu_side.
    all: try by proj_cofix_side.
    all: print_sidecondition_goal "step_PROJ".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_PROJ".
  Qed.
End proof_step_PROJ.
