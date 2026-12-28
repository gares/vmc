From refinedc.typing Require Import typing.
From vmc.c.src.vm_force Require Import generated_code.
From vmc.c.src.vm_force Require Import generated_spec.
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
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import RulesForce.
From VMC.Repr Require Import RulesCoStep.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_force.c]. *)
Section proof_rocq_cofix_push_args.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_cofix_push_args]. *)
  Lemma type_rocq_cofix_push_args (global_rocq_ensure_stack : loc)  :
    global_rocq_ensure_stack ◁ᵥ global_rocq_ensure_stack @ function_ptr type_of_rocq_ensure_stack -∗
    typed_function (impl_rocq_cofix_push_args global_rocq_ensure_stack) (type_of_rocq_cofix_push_args ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_cofix_push_args" ([[[[[[[[L pc0] stk] a] e] x] h] p] n]) => arg_s arg_nargs local_i.
    prepare_parameters (L pc0 stk a e x h p n).
    split_blocks ((
      <[ "#1" :=
        ∃ L1 : vmlay,
        ∃ k : Z,
        ∃ bm : blk,
        ∃ bl : block,
        arg_s ◁ₗ (p @ (&own (((L1, pc0, drop 3 (env_fields h a) ++ stk, a, e, x)) @ (vm_state)))) ∗
        arg_nargs ◁ₗ ((Z.of_nat (length (env_fields h a)) - 3) @ (int (u64))) ∗
        local_i ◁ₗ ((k) @ (int (u64))) ∗
        ⌜a = WPtr bm⌝ ∗
        ⌜h !! bm = Some bl⌝ ∗
        ⌜(3 ≤ length bl.(blk_fields))%nat⌝ ∗
        ⌜Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1⌝ ∗
        ⌜0 ≤ k ≤ Z.of_nat (length bl.(blk_fields)) - 3⌝ ∗
        ⌜vl_prog L1 = vl_prog L⌝ ∗
        ⌜(vl_cap L ≤ vl_cap L1)%nat⌝ ∗
        ⌜vl_atoms L1 = vl_atoms L⌝ ∗
        ⌜vl_code L1 = vl_code L⌝ ∗
        ⌜vl_gdp L1 = vl_gdp L⌝ ∗
        (vl_code L1 ◁ₗ array code_ly (vl_prog L1 `at_type` int i32)) ∗
        (vl_stk L1 ◁ₗ array value_ly (stack_gap_tys L1 (drop 3 (env_fields h a) ++ stk) (truncn k) (length bl.(blk_fields) - 3 - truncn k))) ∗
        ⌜(length stk + length bl.(blk_fields) - 2 + 256 ≤ vl_cap L1)%nat⌝ ∗
        ⌜Z.of_nat (vl_cap L1) < stack_max⌝ ∗
        (heap_own L1 h)
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_cofix_push_args" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_cofix_push_args" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_gap_side.
    all: try by force_cofix_side.
    all: print_sidecondition_goal "rocq_cofix_push_args".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_cofix_push_args".
  Qed.
End proof_rocq_cofix_push_args.
