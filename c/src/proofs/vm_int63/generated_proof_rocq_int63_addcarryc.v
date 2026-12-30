From refinedc.typing Require Import typing.
From vmc.c.src.vm_int63 Require Import generated_code.
From vmc.c.src.vm_int63 Require Import generated_spec.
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
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesInt63.
From VMC.Repr Require Import RulesInt63G.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_int63.c]. *)
Section proof_rocq_int63_addcarryc.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_int63_addcarryc]. *)
  Lemma type_rocq_int63_addcarryc (global_rocq_u64_of_value global_rocq_value_of_u64 : loc)  :
    global_rocq_u64_of_value ◁ᵥ global_rocq_u64_of_value @ function_ptr type_of_rocq_u64_of_value -∗
    global_rocq_value_of_u64 ◁ᵥ global_rocq_value_of_u64 @ function_ptr type_of_rocq_value_of_u64 -∗
    typed_function (impl_rocq_int63_addcarryc global_rocq_u64_of_value global_rocq_value_of_u64) (type_of_rocq_int63_addcarryc ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_int63_addcarryc" ([[[[[[[[L pc1] y] rest] a] e] x] h] p]) => arg_s local_c local_swap_accu_sp_tmp__.
    prepare_parameters (L pc1 y rest a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_int63_addcarryc" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by int63g_body_side.
    all: print_sidecondition_goal "rocq_int63_addcarryc".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_int63_addcarryc".
  Qed.
End proof_rocq_int63_addcarryc.
