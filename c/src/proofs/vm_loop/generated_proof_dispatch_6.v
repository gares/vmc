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
Section proof_dispatch_6.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [dispatch_6]. *)
  Lemma type_dispatch_6 (global_rocq_bad_opcode global_step_CLOSURE global_step_CLOSURECOFIX global_step_CLOSUREREC global_step_GRAB global_step_GRABREC global_step_RESTART global_step_RETURN : loc)  :
    global_rocq_bad_opcode ◁ᵥ global_rocq_bad_opcode @ function_ptr type_of_rocq_bad_opcode -∗
    global_step_CLOSURE ◁ᵥ global_step_CLOSURE @ function_ptr type_of_step_CLOSURE -∗
    global_step_CLOSURECOFIX ◁ᵥ global_step_CLOSURECOFIX @ function_ptr type_of_step_CLOSURECOFIX -∗
    global_step_CLOSUREREC ◁ᵥ global_step_CLOSUREREC @ function_ptr type_of_step_CLOSUREREC -∗
    global_step_GRAB ◁ᵥ global_step_GRAB @ function_ptr type_of_step_GRAB -∗
    global_step_GRABREC ◁ᵥ global_step_GRABREC @ function_ptr type_of_step_GRABREC -∗
    global_step_RESTART ◁ᵥ global_step_RESTART @ function_ptr type_of_step_RESTART -∗
    global_step_RETURN ◁ᵥ global_step_RETURN @ function_ptr type_of_step_RETURN -∗
    typed_function (impl_dispatch_6 global_rocq_bad_opcode global_step_CLOSURE global_step_CLOSURECOFIX global_step_CLOSUREREC global_step_GRAB global_step_GRABREC global_step_RESTART global_step_RETURN) (type_of_dispatch_6 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "dispatch_6" ([[[[[[[[[[[[[[[[prog0 lit0] acc0] gdp0] cap0] s0] L] pc1] stk] a] e] x] h] p] n] c0] n0]) => arg_s arg_op.
    prepare_parameters (prog0 lit0 acc0 gdp0 cap0 s0 L pc1 stk a e x h p n c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "dispatch_6" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_loop_pre_pa.
    all: try by vm_loop_post_pa.
    all: print_sidecondition_goal "dispatch_6".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "dispatch_6".
  Qed.
End proof_dispatch_6.
