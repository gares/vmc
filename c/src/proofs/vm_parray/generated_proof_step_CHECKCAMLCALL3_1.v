From refinedc.typing Require Import typing.
From vmc.c.src.vm_parray Require Import generated_code.
From vmc.c.src.vm_parray Require Import generated_spec.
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
From VMC.Repr Require Import RulesParraySpec.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesParray.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_parray.c]. *)
Section proof_step_CHECKCAMLCALL3_1.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CHECKCAMLCALL3_1]. *)
  Lemma type_step_CHECKCAMLCALL3_1 (global_rocq_arr_is_accu global_rocq_ccall3 global_rocq_ccall_jump3 : loc)  :
    global_rocq_arr_is_accu ◁ᵥ global_rocq_arr_is_accu @ function_ptr type_of_rocq_arr_is_accu -∗
    global_rocq_ccall3 ◁ᵥ global_rocq_ccall3 @ function_ptr type_of_rocq_ccall3 -∗
    global_rocq_ccall_jump3 ◁ᵥ global_rocq_ccall_jump3 @ function_ptr type_of_rocq_ccall_jump3 -∗
    typed_function (impl_step_CHECKCAMLCALL3_1 global_rocq_arr_is_accu global_rocq_ccall3 global_rocq_ccall_jump3) (type_of_step_CHECKCAMLCALL3_1 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CHECKCAMLCALL3_1" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CHECKCAMLCALL3_1" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try ccall_refine.
    all: try by vm_field_read.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by ccall_side.
    all: print_sidecondition_goal "step_CHECKCAMLCALL3_1".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CHECKCAMLCALL3_1".
  Qed.
End proof_step_CHECKCAMLCALL3_1.
