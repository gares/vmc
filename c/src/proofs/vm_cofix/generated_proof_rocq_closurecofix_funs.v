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
Section proof_rocq_closurecofix_funs.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_funs]. *)
  Lemma type_rocq_closurecofix_funs (global_rocq_closurecofix_fun : loc)  :
    global_rocq_closurecofix_fun ◁ᵥ global_rocq_closurecofix_fun @ function_ptr type_of_rocq_closurecofix_fun -∗
    typed_function (impl_rocq_closurecofix_funs global_rocq_closurecofix_fun) (type_of_rocq_closurecofix_funs ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_funs" ([[[[[[[[[[[[[[[L pc0] bas] bt] ws2] a] e] x] h] p] nf] nv] sz] acc] c0] n0]) => arg_s arg_nfunc arg_nvars arg_size local_i.
    prepare_parameters (L pc0 bas bt ws2 a e x h p nf nv sz acc c0 n0).
    split_blocks ((
      <[ "#1" :=
        ∃ L1 : vmlay,
        ∃ aw : word,
        ∃ H : gmap blk block,
        ∃ k : nat,
        arg_nfunc ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_size ◁ₗ (sz @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((L1, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, aw, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem L1 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) aw e x H)) ∗
        (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗
        ⌜vl_prog L1 = vl_prog L⌝ ∗
        ⌜vl_cap L1 = vl_cap L⌝ ∗
        ⌜vl_atoms L1 = vl_atoms L⌝ ∗
        ⌜vl_gdp L1 = vl_gdp L⌝ ∗
        ⌜vl_code L1 = vl_code L⌝ ∗
        ⌜vl_stk L1 = vl_stk L⌝ ∗
        ⌜(k ≤ truncn nf)%nat⌝ ∗
        ⌜funs_imp acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas(e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) 0 h k H⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_funs" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_funs" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by cofix_funs_side.
    all: try by cofix_proj.
    all: print_sidecondition_goal "rocq_closurecofix_funs".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_funs".
  Qed.
End proof_rocq_closurecofix_funs.
