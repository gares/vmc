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
Section proof_rocq_ccall3.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_ccall3]. *)
  Lemma type_rocq_ccall3 (global_rocq_caml_call3_vm : loc)  :
    global_rocq_caml_call3_vm ◁ᵥ global_rocq_caml_call3_vm @ function_ptr type_of_rocq_caml_call3_vm -∗
    typed_function (impl_rocq_ccall3 global_rocq_caml_call3_vm) (type_of_rocq_ccall3 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_ccall3" ([[[[[[[[[L pc0] y] z] rest] a] e] x] h] p]) => arg_s local_arg1 local_f local_arg2.
    prepare_parameters (L pc0 y z rest a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_ccall3" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_field_read.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by vm_stack_pop_lia.
    all: try by ccall_side.
    all: print_sidecondition_goal "rocq_ccall3".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_ccall3".
  Qed.
End proof_rocq_ccall3.
