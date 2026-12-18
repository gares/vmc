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
Section proof_step_RETURN.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_RETURN]. *)
  Lemma type_step_RETURN (global_rocq_pop_frame : loc)  :
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_step_RETURN global_rocq_pop_frame) (type_of_step_RETURN ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_RETURN" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_RETURN" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side.
    all: try by vm_refine_all; apply: handler_return_extra_ptr; first [eassumption | lia].
    all: try by vm_ptr_bound.
    all: try by vm_refine_all; rw -drop_drop; match goal with H : drop _ _ = _ |- _ => rw H end;                 apply: handler_return; first [eassumption | lia].
    all: try by vm_ret_stack.
    all: print_sidecondition_goal "step_RETURN".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_RETURN".
  Qed.
End proof_step_RETURN.
