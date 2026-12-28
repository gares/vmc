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
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelInst.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesAccu.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_rocq_makeaccu_shr.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_makeaccu_shr]. *)
  Lemma type_rocq_makeaccu_shr (global_caml_alloc_shr global_caml_initialize : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    typed_function (impl_rocq_makeaccu_shr global_caml_alloc_shr global_caml_initialize) (type_of_rocq_makeaccu_shr ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_makeaccu_shr" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s arg_sz local_i.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#1" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_sz ◁ₗ ((x + 4) @ (int (u64))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (k - 3) stk, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - 3) stk) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(3 ≤ k ≤ truncn (x + 4))%nat⌝ ∗
        ⌜0 ≤ x⌝ ∗
        ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                              [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                              (take (k - 3) stk) (truncn (x + 4) - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeaccu_shr" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeaccu_shr" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by accumulate_side.
    all: try by vm_block_fill_next_shifted.
    all: try by vm_block_filled.
    all: try by accumulate_pop_stack_lia.
    all: try by makeaccu_side.
    all: try by vm_block_fill_done.
    all: try by accumulate_block_filled_lia.
    all: print_sidecondition_goal "rocq_makeaccu_shr".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_makeaccu_shr".
  Qed.
End proof_rocq_makeaccu_shr.
