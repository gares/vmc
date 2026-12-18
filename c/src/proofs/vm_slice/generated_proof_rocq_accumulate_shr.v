From refinedc.typing Require Import typing.
From vmc.c.src.vm_slice Require Import generated_code.
From vmc.c.src.vm_slice Require Import generated_spec.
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
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import LoopCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_rocq_accumulate_shr.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_accumulate_shr]. *)
  Lemma type_rocq_accumulate_shr (global_caml_alloc_shr global_caml_initialize : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    typed_function (impl_rocq_accumulate_shr global_caml_alloc_shr global_caml_initialize) (type_of_rocq_accumulate_shr ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_accumulate_shr" ([[[[[[[[L pc0] stk] a] e] x] h] p] n]) => arg_s arg_size arg_sz local_i.
    prepare_parameters (L pc0 stk a e x h p n).
    split_blocks ((
      <[ "#4" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_size ◁ₗ ((Z.of_nat n) @ (int (u64))) ∗
        arg_sz ◁ₗ ((Z.of_nat n + x + 1) @ (int (u64))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat⌝ ∗
        ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                              (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I                              (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      <[ "#1" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_size ◁ₗ ((Z.of_nat n) @ (int (u64))) ∗
        arg_sz ◁ₗ ((Z.of_nat n + x + 1) @ (int (u64))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(k ≤ length (env_fields h e))%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))                              (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_accumulate_shr" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_accumulate_shr" "#4".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_accumulate_shr" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_acc_side.
    all: try by vm_blk_step2.
    all: try by vm_blk_full.
    all: try by vm_acc_drop.
    all: print_sidecondition_goal "rocq_accumulate_shr".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_accumulate_shr".
  Qed.
End proof_rocq_accumulate_shr.
