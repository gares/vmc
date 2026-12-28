From refinedc.typing Require Import typing.
From vmc.c.src.vm_cofix Require Import generated_code.
From vmc.c.src.vm_cofix Require Import generated_spec.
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
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesCofix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_cofix.c]. *)
Section proof_step_CLOSURECOFIX.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CLOSURECOFIX]. *)
  Lemma type_step_CLOSURECOFIX (global_rocq_closurecofix_rest : loc)  :
    global_rocq_closurecofix_rest ◁ᵥ global_rocq_closurecofix_rest @ function_ptr type_of_rocq_closurecofix_rest -∗
    typed_function (impl_step_CLOSURECOFIX global_rocq_closurecofix_rest) (type_of_step_CLOSURECOFIX ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CLOSURECOFIX" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s local_i local_size local_start local_nvars local_j local_p local_nfunc.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSURECOFIX" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_label_bounds_lia.
    all: try by cofix_step_side.
    all: print_sidecondition_goal "step_CLOSURECOFIX".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CLOSURECOFIX".
  Qed.
End proof_step_CLOSURECOFIX.
