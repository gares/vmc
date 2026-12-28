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
Section proof_step_CLOSURE.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CLOSURE]. *)
  Lemma type_step_CLOSURE (global_rocq_closure_alloc : loc)  :
    global_rocq_closure_alloc ◁ᵥ global_rocq_closure_alloc @ function_ptr type_of_rocq_closure_alloc -∗
    typed_function (impl_step_CLOSURE global_rocq_closure_alloc) (type_of_step_CLOSURE ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CLOSURE" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_nvars.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSURE" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by vm_compare_to_inequalities; vm_stack_pop_lia.
    all: try by vm_location_equal_lia.
    all: try by closure_block_filled.
    all: try by closure_collection_step.
    all: try by closure_step.
    all: try by closure_side.
    all: print_sidecondition_goal "step_CLOSURE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CLOSURE".
  Qed.
End proof_step_CLOSURE.
