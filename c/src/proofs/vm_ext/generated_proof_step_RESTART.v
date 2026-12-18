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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import ModelExt2.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import ModelSwitch.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesAccu.
From VMC.Repr Require Import RulesProj.
From VMC.Repr Require Import RulesForce.
From VMC.Repr Require Import RulesCoStep.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_step_RESTART.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_RESTART]. *)
  Lemma type_step_RESTART (global_rocq_ensure_stack : loc)  :
    global_rocq_ensure_stack ◁ᵥ global_rocq_ensure_stack @ function_ptr type_of_rocq_ensure_stack -∗
    typed_function (impl_step_RESTART global_rocq_ensure_stack) (type_of_step_RESTART ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_RESTART" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_num_args.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#1" :=
        ∃ L1 : vmlay,
        ∃ k : Z,
        ∃ be : blk,
        ∃ bl : block,
        arg_s ◁ₗ (p @ (&own (((L1, pc0, drop 3 (env_fields h e) ++ stk, a, e, x)) @ (vm_state)))) ∗
        local_num_args ◁ₗ ((Z.of_nat (length (env_fields h e)) - 3) @ (int (i32))) ∗
        local_i ◁ₗ ((k) @ (int (i32))) ∗
        ⌜e = WPtr be⌝ ∗
        ⌜h !! be = Some bl⌝ ∗
        ⌜(3 ≤ length bl.(blk_fields))%nat⌝ ∗
        ⌜Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31⌝ ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        ⌜0 ≤ k ≤ Z.of_nat (length bl.(blk_fields)) - 3⌝ ∗
        ⌜vl_prog L1 = vl_prog L⌝ ∗
        ⌜(vl_cap L ≤ vl_cap L1)%nat⌝ ∗
        ⌜vl_atoms L1 = vl_atoms L⌝ ∗
        ⌜vl_code L1 = vl_code L⌝ ∗
        ⌜vl_gdp L1 = vl_gdp L⌝ ∗
        (vl_code L1 ◁ₗ array code_ly (vl_prog L1 `at_type` int i32)) ∗
        (vl_stk L1 ◁ₗ array value_ly (stack_gap_tys L1 (drop 3 (env_fields h e) ++ stk) (Z.to_nat k) (length bl.(blk_fields) - 3 - Z.to_nat k))) ∗
        ⌜(length stk + length bl.(blk_fields) - 3 + 256 ≤ vl_cap L1)%nat⌝ ∗
        ⌜Z.of_nat (vl_cap L1) < stack_max⌝ ∗
        (heap_own L1 h)
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_RESTART" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_RESTART" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vg_solve.
    all: print_sidecondition_goal "step_RESTART".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_RESTART".
  Qed.
End proof_step_RESTART.
