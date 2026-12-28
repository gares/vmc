From refinedc.typing Require Import typing.
From vmc.c.src.vm_fix Require Import generated_code.
From vmc.c.src.vm_fix Require Import generated_spec.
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
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesGrabrec.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_fix.c]. *)
Section proof_step_GRABREC.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_GRABREC]. *)
  Lemma type_step_GRABREC (global_rocq_grabrec_accumulator global_rocq_grabrec_env global_rocq_grabrec_partial global_rocq_is_accu : loc)  :
    global_rocq_grabrec_accumulator ◁ᵥ global_rocq_grabrec_accumulator @ function_ptr type_of_rocq_grabrec_accumulator -∗
    global_rocq_grabrec_env ◁ᵥ global_rocq_grabrec_env @ function_ptr type_of_rocq_grabrec_env -∗
    global_rocq_grabrec_partial ◁ᵥ global_rocq_grabrec_partial @ function_ptr type_of_rocq_grabrec_partial -∗
    global_rocq_is_accu ◁ᵥ global_rocq_is_accu @ function_ptr type_of_rocq_is_accu -∗
    typed_function (impl_step_GRABREC global_rocq_grabrec_accumulator global_rocq_grabrec_env global_rocq_grabrec_partial global_rocq_is_accu) (type_of_step_GRABREC ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_GRABREC" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s local_rec_pos.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GRABREC" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by grabrec_side.
    all: print_sidecondition_goal "step_GRABREC".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_GRABREC".
  Qed.
End proof_step_GRABREC.
