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
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_compares; vm_ret_stack.
    all: try by vm_loc_eq.
    all: try by vm_closure_exit.
    all: try by vm_gc_closure2.
    all: try by vm_closure_handler3.
    all: try by vm_closure_side.
    all: print_sidecondition_goal "step_CLOSURE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CLOSURE".
  Qed.
End proof_step_CLOSURE.
