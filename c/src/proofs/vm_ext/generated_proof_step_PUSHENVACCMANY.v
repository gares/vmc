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
Section proof_step_PUSHENVACCMANY.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_PUSHENVACCMANY]. *)
  Lemma type_step_PUSHENVACCMANY  :
    ⊢ typed_function impl_step_PUSHENVACCMANY (type_of_step_PUSHENVACCMANY ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_PUSHENVACCMANY" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_size local_first.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#1" :=
        ∃ f : Z,
        ∃ sz : Z,
        ∃ k : Z,
        ∃ be : blk,
        ∃ j : Z,
        ∃ bl : block,
        arg_s ◁ₗ (p @ (&own (((L, pc0 + 2, penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk, a, e, x)) @ (vm_state)))) ∗
        local_first ◁ₗ ((f + 2) @ (int (i32))) ∗
        local_size ◁ₗ ((sz) @ (int (i32))) ∗
        local_i ◁ₗ ((k) @ (int (i32))) ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some f⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some sz⌝ ∗
        ⌜0 ≤ f⌝ ∗
        ⌜1 ≤ sz⌝ ∗
        ⌜f + sz + 2 ≤ 2 ^ 31⌝ ∗
        ⌜1 ≤ k ≤ sz⌝ ∗
        ⌜e = ptr_word be j⌝ ∗
        ⌜0 ≤ j⌝ ∗
        ⌜h !! be = Some bl⌝ ∗
        ⌜(Z.to_nat (j + f + 2 + sz) ≤ length bl.(blk_fields))%nat⌝ ∗
        (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) ∗
        (vl_stk L ◁ₗ array value_ly (stack_gap_tys L (penv_stk f sz (env_fields h e) a stk) (Z.to_nat k - 1) (Z.to_nat sz - Z.to_nat k + 1))) ∗
        ⌜(length stk + Z.to_nat sz ≤ vl_cap L)%nat⌝ ∗
        (heap_own L h)
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_PUSHENVACCMANY" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_PUSHENVACCMANY" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by pe_solve.
    all: print_sidecondition_goal "step_PUSHENVACCMANY".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_PUSHENVACCMANY".
  Qed.
End proof_step_PUSHENVACCMANY.
