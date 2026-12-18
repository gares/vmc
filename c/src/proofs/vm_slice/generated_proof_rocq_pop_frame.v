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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import LoopCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_rocq_pop_frame.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_pop_frame]. *)
  Lemma type_rocq_pop_frame (global_copy_alloc_id : loc)  :
    global_copy_alloc_id ◁ᵥ global_copy_alloc_id @ inline_function_ptr impl_copy_alloc_id -∗
    typed_function (impl_rocq_pop_frame global_copy_alloc_id) (type_of_rocq_pop_frame ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_pop_frame" ([[[[[[L pc0] stk] a] e] x] p]) => arg_s.
    prepare_parameters (L pc0 stk a e x p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_pop_frame" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_compares; vm_ret_stack.
    all: print_sidecondition_goal "rocq_pop_frame".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_pop_frame".
  Qed.
End proof_rocq_pop_frame.
