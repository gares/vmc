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
From VMC.Repr Require Import Loop.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_step_ACCUMULATE.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_ACCUMULATE]. *)
  Lemma type_step_ACCUMULATE (global_caml_alloc_shr global_caml_initialize global_copy_alloc_id global_rocq_alloc_small : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_copy_alloc_id ◁ᵥ global_copy_alloc_id @ inline_function_ptr impl_copy_alloc_id -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_step_ACCUMULATE global_caml_alloc_shr global_caml_initialize global_copy_alloc_id global_rocq_alloc_small) (type_of_step_ACCUMULATE ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_ACCUMULATE" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_size local_sz.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#6" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_size ◁ₗ ((Z.of_nat (length (env_fields h e))) @ (int (u64))) ∗
        local_sz ◁ₗ ((Z.of_nat (length (env_fields h e)) + x + 1) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat⌝ ∗
        ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I                                (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      <[ "#3" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_size ◁ₗ ((Z.of_nat (length (env_fields h e))) @ (int (u64))) ∗
        local_sz ◁ₗ ((Z.of_nat (length (env_fields h e)) + x + 1) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(k ≤ length (env_fields h e))%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))                                (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      <[ "#13" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_size ◁ₗ ((Z.of_nat (length (env_fields h e))) @ (int (u64))) ∗
        local_sz ◁ₗ ((Z.of_nat (length (env_fields h e)) + x + 1) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat⌝ ∗
        ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I                                (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      <[ "#10" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_size ◁ₗ ((Z.of_nat (length (env_fields h e))) @ (int (u64))) ∗
        local_sz ◁ₗ ((Z.of_nat (length (env_fields h e)) + x + 1) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗
        ⌜(k ≤ length (env_fields h e))%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))                                (length (env_fields h e) + Z.to_nat (x + 1) - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#6".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#3".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#13".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_ACCUMULATE" "#10".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_acc_side.
    all: try by vm_acc_handler.
    all: try by vm_blk_step2.
    all: try by vm_acc_exit.
    all: print_sidecondition_goal "step_ACCUMULATE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_ACCUMULATE".
  Qed.
End proof_step_ACCUMULATE.
