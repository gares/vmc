From refinedc.typing Require Import typing.
From vmc.c.src.vm_ext Require Import generated_code.
From vmc.c.src.vm_ext Require Import generated_spec.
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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesAccu.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_step_SUBSTINSTANCE.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_SUBSTINSTANCE]. *)
  Lemma type_step_SUBSTINSTANCE (global_rocq_subst_instance_vm : loc)  :
    global_rocq_subst_instance_vm ◁ᵥ global_rocq_subst_instance_vm @ function_ptr type_of_rocq_subst_instance_vm -∗
    typed_function (impl_step_SUBSTINSTANCE global_rocq_subst_instance_vm) (type_of_step_SUBSTINSTANCE ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_SUBSTINSTANCE" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_tosubst.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_SUBSTINSTANCE" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_field_read.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by eapply handler_u_of_call; eassumption.
    all: print_sidecondition_goal "step_SUBSTINSTANCE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_SUBSTINSTANCE".
  Qed.
End proof_step_SUBSTINSTANCE.
