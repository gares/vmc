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
Section proof_step_CHECKDIVEUCLINT63.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CHECKDIVEUCLINT63]. *)
  Lemma type_step_CHECKDIVEUCLINT63 (global_rocq_alloc_pair_sp global_rocq_int63_diveucl_0 global_rocq_int63_diveucl_c global_rocq_int63_diveucl_test global_rocq_prim_apply2 : loc)  :
    global_rocq_alloc_pair_sp ◁ᵥ global_rocq_alloc_pair_sp @ function_ptr type_of_rocq_alloc_pair_sp -∗
    global_rocq_int63_diveucl_0 ◁ᵥ global_rocq_int63_diveucl_0 @ function_ptr type_of_rocq_int63_diveucl_0 -∗
    global_rocq_int63_diveucl_c ◁ᵥ global_rocq_int63_diveucl_c @ function_ptr type_of_rocq_int63_diveucl_c -∗
    global_rocq_int63_diveucl_test ◁ᵥ global_rocq_int63_diveucl_test @ function_ptr type_of_rocq_int63_diveucl_test -∗
    global_rocq_prim_apply2 ◁ᵥ global_rocq_prim_apply2 @ function_ptr type_of_rocq_prim_apply2 -∗
    typed_function (impl_step_CHECKDIVEUCLINT63 global_rocq_alloc_pair_sp global_rocq_int63_diveucl_0 global_rocq_int63_diveucl_c global_rocq_int63_diveucl_test global_rocq_prim_apply2) (type_of_step_CHECKDIVEUCLINT63 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CHECKDIVEUCLINT63" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_b.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CHECKDIVEUCLINT63" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by int63g_step_side.
    all: print_sidecondition_goal "step_CHECKDIVEUCLINT63".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CHECKDIVEUCLINT63".
  Qed.
End proof_step_CHECKDIVEUCLINT63.
