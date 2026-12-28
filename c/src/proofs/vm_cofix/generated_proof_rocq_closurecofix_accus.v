From refinedc.typing Require Import typing.
From vmc.c.src.vm_cofix Require Import generated_code.
From vmc.c.src.vm_cofix Require Import generated_spec.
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
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesCofix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_cofix.c]. *)
Section proof_rocq_closurecofix_accus.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_accus]. *)
  Lemma type_rocq_closurecofix_accus (global_rocq_closurecofix_accu : loc)  :
    global_rocq_closurecofix_accu ◁ᵥ global_rocq_closurecofix_accu @ function_ptr type_of_rocq_closurecofix_accu -∗
    typed_function (impl_rocq_closurecofix_accus global_rocq_closurecofix_accu) (type_of_rocq_closurecofix_accus ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_accus" ([[[[[[[[[[[L pc0] stk] a] e] x] h] p] nf] acc] c0] n0]) => arg_s arg_nfunc local_i.
    prepare_parameters (L pc0 stk a e x h p nf acc c0 n0).
    split_blocks ((
      <[ "#1" :=
        ∃ L1 : vmlay,
        ∃ ws : list word,
        ∃ aw : word,
        ∃ H : gmap blk block,
        ∃ k : nat,
        arg_nfunc ◁ₗ (nf @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((L1, pc0, ws, aw, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem L1 (St pc0 ws aw e x H)) ∗
        (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗
        ⌜vl_prog L1 = vl_prog L⌝ ∗
        ⌜vl_cap L1 = vl_cap L⌝ ∗
        ⌜vl_atoms L1 = vl_atoms L⌝ ∗
        ⌜vl_gdp L1 = vl_gdp L⌝ ∗
        ⌜vl_code L1 = vl_code L⌝ ∗
        ⌜vl_stk L1 = vl_stk L⌝ ∗
        ⌜(k ≤ truncn nf)%nat⌝ ∗
        ⌜∃ bas, ws = (WPtr <$> bas) ++ stk ∧ length bas = k ∧                              accus_inv acc (e :: stk ++ ir_list (vl_gdp L)) h bas H⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_accus" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_accus" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by cofix_side.
    all: print_sidecondition_goal "rocq_closurecofix_accus".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_accus".
  Qed.
End proof_rocq_closurecofix_accus.
