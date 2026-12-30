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
Section proof_uint63_mulc.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [uint63_mulc]. *)
  Lemma type_uint63_mulc (global_rocq_mulc_carry global_rocq_u64_of_value global_rocq_value_of_u64 : loc)  :
    global_rocq_mulc_carry ◁ᵥ global_rocq_mulc_carry @ function_ptr type_of_rocq_mulc_carry -∗
    global_rocq_u64_of_value ◁ᵥ global_rocq_u64_of_value @ function_ptr type_of_rocq_u64_of_value -∗
    global_rocq_value_of_u64 ◁ᵥ global_rocq_value_of_u64 @ function_ptr type_of_rocq_value_of_u64 -∗
    typed_function (impl_uint63_mulc global_rocq_mulc_carry global_rocq_u64_of_value global_rocq_value_of_u64) (type_of_uint63_mulc ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "uint63_mulc" ([[nx ny] lh]) => arg_x arg_y arg_h local_lx local_hy local_hr local_hx local_ly local_lr.
    prepare_parameters (nx ny lh).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "uint63_mulc" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by int63g_arith.
    all: print_sidecondition_goal "uint63_mulc".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "uint63_mulc".
  Qed.
End proof_uint63_mulc.
