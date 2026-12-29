From refinedc.typing Require Import typing.
From vmc.c.src.vm_loop Require Import generated_code.
From vmc.c.src.vm_loop Require Import generated_spec.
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
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import ModelCofix.
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import RulesParraySpec.
From VMC.Repr Require Import LoopCofix.
From VMC.Repr Require Import LoopInt63.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Repr Require Import LoopParray.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_loop.c]. *)
Section proof_dispatch_4.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [dispatch_4]. *)
  Lemma type_dispatch_4 (global_rocq_bad_opcode global_rocq_check_stack global_step_APPLY global_step_ENVACC global_step_PUSHENVACC global_step_PUSHENVACC0 global_step_PUSHENVACC1 global_step_PUSHENVACC2 global_step_PUSHENVACC3 global_step_PUSHENVACCMANY global_step_PUSH_RETADDR : loc)  :
    global_rocq_bad_opcode ◁ᵥ global_rocq_bad_opcode @ function_ptr type_of_rocq_bad_opcode -∗
    global_rocq_check_stack ◁ᵥ global_rocq_check_stack @ function_ptr type_of_rocq_check_stack -∗
    global_step_APPLY ◁ᵥ global_step_APPLY @ function_ptr type_of_step_APPLY -∗
    global_step_ENVACC ◁ᵥ global_step_ENVACC @ function_ptr type_of_step_ENVACC -∗
    global_step_PUSHENVACC ◁ᵥ global_step_PUSHENVACC @ function_ptr type_of_step_PUSHENVACC -∗
    global_step_PUSHENVACC0 ◁ᵥ global_step_PUSHENVACC0 @ function_ptr type_of_step_PUSHENVACC0 -∗
    global_step_PUSHENVACC1 ◁ᵥ global_step_PUSHENVACC1 @ function_ptr type_of_step_PUSHENVACC1 -∗
    global_step_PUSHENVACC2 ◁ᵥ global_step_PUSHENVACC2 @ function_ptr type_of_step_PUSHENVACC2 -∗
    global_step_PUSHENVACC3 ◁ᵥ global_step_PUSHENVACC3 @ function_ptr type_of_step_PUSHENVACC3 -∗
    global_step_PUSHENVACCMANY ◁ᵥ global_step_PUSHENVACCMANY @ function_ptr type_of_step_PUSHENVACCMANY -∗
    global_step_PUSH_RETADDR ◁ᵥ global_step_PUSH_RETADDR @ function_ptr type_of_step_PUSH_RETADDR -∗
    typed_function (impl_dispatch_4 global_rocq_bad_opcode global_rocq_check_stack global_step_APPLY global_step_ENVACC global_step_PUSHENVACC global_step_PUSHENVACC0 global_step_PUSHENVACC1 global_step_PUSHENVACC2 global_step_PUSHENVACC3 global_step_PUSHENVACCMANY global_step_PUSH_RETADDR) (type_of_dispatch_4 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "dispatch_4" ([[[[[[[[[[[[[[prog0 lit0] acc0] gdp0] cap0] s0] L] pc1] stk] a] e] x] h] p] n]) => arg_s arg_op.
    prepare_parameters (prog0 lit0 acc0 gdp0 cap0 s0 L pc1 stk a e x h p n).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "dispatch_4" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_loop_pre_pa.
    all: try by vm_loop_post_pa.
    all: print_sidecondition_goal "dispatch_4".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "dispatch_4".
  Qed.
End proof_dispatch_4.
