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
Section proof_step_APPTERM.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_APPTERM]. *)
  Lemma type_step_APPTERM  :
    ⊢ typed_function impl_step_APPTERM (type_of_step_APPTERM ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_APPTERM" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_slotsize local_nargs local_newsp.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#1" :=
        ∃ na : Z,
        ∃ sl : Z,
        ∃ k : Z,
        ∃ b : blk,
        ∃ j : Z,
        ∃ bl : block,
        ∃ c : Z,
        arg_s ◁ₗ (p @ (&own (((L, pc0 + 1, stk, a, e, x)) @ (vm_state)))) ∗
        local_nargs ◁ₗ ((na) @ (int (i32))) ∗
        local_slotsize ◁ₗ ((sl) @ (int (i32))) ∗
        local_i ◁ₗ ((k) @ (int (i32))) ∗
        local_newsp ◁ₗ (&own (array_ptr (value_ly) (vl_stk L) (Z.of_nat (stack_free L stk) + sl - na) (vl_cap L))) ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some na⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some sl⌝ ∗
        ⌜0 ≤ na ≤ sl⌝ ∗
        ⌜(Z.to_nat sl ≤ length stk)%nat⌝ ∗
        ⌜-1 ≤ k < na⌝ ∗
        ⌜a = ptr_word b j⌝ ∗
        ⌜0 ≤ j⌝ ∗
        ⌜h !! b = Some bl⌝ ∗
        ⌜bl.(blk_fields) !! Z.to_nat j = Some (WCode c)⌝ ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) ∗
        (vl_stk L ◁ₗ array value_ly (stack_gap_tys L (slide_ws stk (Z.to_nat (sl - na)) (Z.to_nat na) (Z.to_nat (k + 1))) 0 0)) ∗
        ⌜(length stk ≤ vl_cap L)%nat⌝ ∗
        (heap_own L h)
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_APPTERM" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_APPTERM" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vg_solve.
    all: print_sidecondition_goal "step_APPTERM".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_APPTERM".
  Qed.
End proof_step_APPTERM.
