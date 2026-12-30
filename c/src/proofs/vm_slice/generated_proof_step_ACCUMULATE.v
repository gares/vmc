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
Section proof_step_ACCUMULATE.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_ACCUMULATE]. *)
  Lemma type_step_ACCUMULATE (global_rocq_accumulate_fill global_rocq_pop_frame : loc)  :
    global_rocq_accumulate_fill ◁ᵥ global_rocq_accumulate_fill @ function_ptr type_of_rocq_accumulate_fill -∗
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_step_ACCUMULATE global_rocq_accumulate_fill global_rocq_pop_frame) (type_of_step_ACCUMULATE ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_ACCUMULATE" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_size local_sz.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_return_registers.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by accumulate_side.
    all: try by accumulate_step.
    all: try by vm_block_filled_fields.
    all: print_sidecondition_goal "step_ACCUMULATE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_ACCUMULATE".
  Qed.
End proof_step_ACCUMULATE.
