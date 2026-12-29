From refinedc.typing Require Import typing.
From vmc.c.src.vm_loop Require Import generated_code.
From vmc.c.src.vm_loop Require Import generated_spec.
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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import ModelCofix.
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import RulesParraySpec.
From VMC.Repr Require Import LoopCofix.
From VMC.Repr Require Import LoopInt63.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Repr Require Import LoopParray.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_loop.c]. *)
Section proof_rocq_interprete_slice.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_interprete_slice]. *)
  Lemma type_rocq_interprete_slice (global_dispatch global_step_STOP : loc)  :
    global_dispatch ◁ᵥ global_dispatch @ function_ptr type_of_dispatch -∗
    global_step_STOP ◁ᵥ global_step_STOP @ function_ptr type_of_step_STOP -∗
    typed_function (impl_rocq_interprete_slice global_dispatch global_step_STOP) (type_of_rocq_interprete_slice ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_interprete_slice" ([[[[[[[[[L0 pc0] stk0] a0] e0] x0] h0] p] acc0] lit]) => arg_s local_curr_instr.
    prepare_parameters (L0 pc0 stk0 a0 e0 x0 h0 p acc0 lit).
    split_blocks ((
      <[ "#1" :=
        ∃ L : vmlay,
        ∃ pc1 : Z,
        ∃ stk : list word,
        ∃ a : word,
        ∃ e : word,
        ∃ x : Z,
        ∃ h : gmap blk block,
        arg_s ◁ₗ (p @ (&own (((L, pc1, stk, a, e, x)) @ (vm_state)))) ∗
        local_curr_instr ◁ₗ (uninit (it_layout i32)) ∗
        (vm_mem L (St pc1 stk a e x h)) ∗
        (vm_state_ptr p) ∗
        (global_with_type "rocq_sp" Own (uninit (void*))) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L0) (0) (256)))) ∗
        (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (vl_code L0) (acc0) (length (vl_prog L0))))) ∗
        (vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)) ∗
        ⌜vl_prog L = vl_prog L0⌝ ∗
        ⌜vl_atoms L = vl_atoms L0⌝ ∗
        ⌜vl_gdp L = vl_gdp L0⌝ ∗
        ⌜vl_code L = vl_code L0⌝ ∗
        ⌜reach_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_interprete_slice" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_interprete_slice" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_loop_pre_pa.
    all: try by vm_loop_post_pa.
    all: print_sidecondition_goal "rocq_interprete_slice".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_interprete_slice".
  Qed.
End proof_rocq_interprete_slice.
