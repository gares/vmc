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
Section proof_step_MAKEBLOCK.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_MAKEBLOCK]. *)
  Lemma type_step_MAKEBLOCK (global_caml_atom_table global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc)  :
    global_locs !! "caml_atom_table" = Some global_caml_atom_table →
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_step_MAKEBLOCK global_caml_atom_table global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small) (type_of_step_MAKEBLOCK ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_MAKEBLOCK" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_wosize local_block local_tag.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#8" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ ws : Z,
        ∃ tag : Z,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)) @ (vm_state)))) ∗
        local_block ◁ₗ ((WPtr b) @ (vmword (vmlay_set_addr L A))) ∗
        local_wosize ◁ₗ (ws @ (int (u64))) ∗
        local_tag ◁ₗ (tag @ (int (u32))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some ws⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some tag⌝ ∗
        ⌜Max_young_wosize < ws⌝ ∗
        ⌜ws ≠ 0⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(1 ≤ k ≤ Z.to_nat ws)%nat⌝ ∗
        ⌜(Z.to_nat ws - 1 ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) ws tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k)))
    ]> $
      <[ "#4" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ ws : Z,
        ∃ tag : Z,
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)) @ (vm_state)))) ∗
        local_block ◁ₗ ((WPtr b) @ (vmword (vmlay_set_addr L A))) ∗
        local_wosize ◁ₗ (ws @ (int (u64))) ∗
        local_tag ◁ₗ (tag @ (int (u32))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some ws⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some tag⌝ ∗
        ⌜0 < ws ≤ Max_young_wosize⌝ ∗
        ⌜ws ≠ 0⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(1 ≤ k ≤ Z.to_nat ws)%nat⌝ ∗
        ⌜(Z.to_nat ws - 1 ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) ws tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKEBLOCK" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKEBLOCK" "#8".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKEBLOCK" "#4".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_mb_side.
    all: try by vm_mb_handler.
    all: print_sidecondition_goal "step_MAKEBLOCK".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_MAKEBLOCK".
  Qed.
End proof_step_MAKEBLOCK.
