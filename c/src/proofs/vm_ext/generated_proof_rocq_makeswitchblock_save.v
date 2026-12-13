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
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import ModelExt2.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import ModelSwitch.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_rocq_makeswitchblock_save.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_makeswitchblock_save]. *)
  Lemma type_rocq_makeswitchblock_save (global_caml_atom_table global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc)  :
    global_locs !! "caml_atom_table" = Some global_caml_atom_table →
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_rocq_makeswitchblock_save global_caml_atom_table global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small) (type_of_rocq_makeswitchblock_save ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_makeswitchblock_save" ([[[[[[[[[[L pc0] an] w] rest] c] e] x] h] p] sz]) => arg_s arg_sz local_i.
    prepare_parameters (L pc0 an w rest c e x h p sz).
    split_blocks ((
      <[ "#9" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)) @ (vm_state)))) ∗
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜0 < sz ≤ Max_young_wosize⌝ ∗
        ⌜sz ≠ 0⌝ ∗
        ⌜sz + 5 ≤ 2 ^ 31⌝ ∗
        ⌜collect (c :: e :: (an :: w :: rest) ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 ≠ WInt 1 ∧ (3 + Z.to_nat sz ≤ length rest)%nat⌝ ∗
        ⌜(k ≤ Z.to_nat sz)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (drop 3 rest)) (Z.to_nat sz - k)))
    ]> $
      <[ "#5" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)) @ (vm_state)))) ∗
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜0 < sz ≤ Max_young_wosize⌝ ∗
        ⌜sz ≠ 0⌝ ∗
        ⌜sz + 5 ≤ 2 ^ 31⌝ ∗
        ⌜collect (c :: e :: (an :: w :: rest) ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 = WInt 1 ∧ (Z.to_nat sz ≤ length rest)%nat⌝ ∗
        ⌜(k ≤ Z.to_nat sz)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k rest) (Z.to_nat sz - k)))
    ]> $
      <[ "#18" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)) @ (vm_state)))) ∗
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜Max_young_wosize < sz⌝ ∗
        ⌜sz ≠ 0⌝ ∗
        ⌜sz + 5 ≤ 2 ^ 31⌝ ∗
        ⌜collect (c :: e :: (an :: w :: rest) ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 ≠ WInt 1 ∧ (3 + Z.to_nat sz ≤ length rest)%nat⌝ ∗
        ⌜(k ≤ Z.to_nat sz)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (drop 3 rest)) (Z.to_nat sz - k)))
    ]> $
      <[ "#14" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)) @ (vm_state)))) ∗
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)) ∗
        (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗
        ⌜Max_young_wosize < sz⌝ ∗
        ⌜sz ≠ 0⌝ ∗
        ⌜sz + 5 ≤ 2 ^ 31⌝ ∗
        ⌜collect (c :: e :: (an :: w :: rest) ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 = WInt 1 ∧ (Z.to_nat sz ≤ length rest)%nat⌝ ∗
        ⌜(k ≤ Z.to_nat sz)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k rest) (Z.to_nat sz - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#9".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#5".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#18".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#14".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_mb_side.
    all: try by vm_sv_side.
    all: print_sidecondition_goal "rocq_makeswitchblock_save".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_makeswitchblock_save".
  Qed.
End proof_rocq_makeswitchblock_save.
