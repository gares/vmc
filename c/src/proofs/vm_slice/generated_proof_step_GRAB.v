From refinedc.typing Require Import typing.
From vmc.c.src.vm_slice Require Import generated_code.
From vmc.c.src.vm_slice Require Import generated_spec.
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
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_step_GRAB.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_GRAB]. *)
  Lemma type_step_GRAB (global_rocq_grab_closure global_rocq_pop_frame : loc)  :
    global_rocq_grab_closure ◁ᵥ global_rocq_grab_closure @ function_ptr type_of_rocq_grab_closure -∗
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_step_GRAB global_rocq_grab_closure global_rocq_pop_frame) (type_of_step_GRAB ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_GRAB" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_required local_num_args.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GRAB" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_return_registers.
    all: try by vm_stack_lia.
    all: try by vm_return_frame_precondition.
    all: try by vm_normalize_lia.
    all: try by vm_compare_to_inequalities; vm_stack_pop_lia.
    all: try by vm_location_equal_lia.
    all: try by vm_block_fill_done.
    all: try by vm_collection_step.
    all: try by vm_compare_to_inequalities; vm_refine_context; apply: handler_grab_partial'; try eassumption; lia.
    all: try by vm_compare_to_inequalities; vm_refine_context; apply: handler_grab_partial_S; try eassumption; lia.
    all: try by apply: h_grab_enough; [apply: operand_lookup; [lia|eassumption] | vm_normalize_lia].
    all: print_sidecondition_goal "step_GRAB".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_GRAB".
  Qed.
End proof_step_GRAB.
