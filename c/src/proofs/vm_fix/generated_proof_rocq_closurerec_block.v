From refinedc.typing Require Import typing.
From vmc.c.src.vm_fix Require Import generated_code.
From vmc.c.src.vm_fix Require Import generated_spec.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesGrabrec.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_fix.c]. *)
Section proof_rocq_closurerec_block.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurerec_block]. *)
  Lemma type_rocq_closurerec_block (global_caml_initialize global_rocq_closurerec_alloc : loc)  :
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_closurerec_alloc ◁ᵥ global_rocq_closurerec_alloc @ function_ptr type_of_rocq_closurerec_alloc -∗
    typed_function (impl_rocq_closurerec_block global_caml_initialize global_rocq_closurerec_alloc) (type_of_rocq_closurerec_block ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurerec_block" ([[[[[[[[[[[L pc0] w] stk] a] e] x] h] ps] nf] nv] st]) => arg_s arg_nfuncs arg_nvars arg_start local_i local_p.
    prepare_parameters (L pc0 w stk a e x h ps nf nv st).
    split_blocks ((
      <[ "#6" :=
        ∃ A : gmap blk loc,
        ∃ bc : blk,
        ∃ h2 : gmap blk block,
        ∃ j : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_start ◁ₗ (st @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, drop j stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        local_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1 + Z.of_nat j)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1 + Z.of_nat j) (Z.to_nat (nf * 3 + nv))))) ∗
        (vm_state_ptr ps) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop j stk) (WPtr bc) e x h2)) ∗
        ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! bc = None⌝ ∗
        ⌜bc ∈ dom A⌝ ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜0 ≤ st < nf⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗
        ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗
        ⌜(j ≤ Z.to_nat nv)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * Z.to_nat nf - 1) stk j (Z.to_nat nv) w))
    ]> $
      <[ "#10" :=
        ∃ A : gmap blk loc,
        ∃ bc : blk,
        ∃ h2 : gmap blk block,
        ∃ j : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_start ◁ₗ (st @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, drop j stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        local_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1 + Z.of_nat j)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1 + Z.of_nat j) (Z.to_nat (nf * 3 + nv))))) ∗
        (vm_state_ptr ps) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop j stk) (WPtr bc) e x h2)) ∗
        ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! bc = None⌝ ∗
        ⌜bc ∈ dom A⌝ ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜0 ≤ st < nf⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗
        ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗
        ⌜(j ≤ Z.to_nat nv)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * Z.to_nat nf - 1) stk j (Z.to_nat nv) w))
    ]> $
      <[ "#1" :=
        ∃ A : gmap blk loc,
        ∃ bc : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_start ◁ₗ (st @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        local_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * Z.of_nat k - 1)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * Z.of_nat k - 1) (Z.to_nat (nf * 3 + nv))))) ∗
        (vm_state_ptr ps) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗
        ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! bc = None⌝ ∗
        ⌜bc ∈ dom A⌝ ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜0 ≤ st < nf⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗
        ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗
        ⌜(1 ≤ k ≤ Z.to_nat nf)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * k - 1) stk 0 (Z.to_nat nv) w))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_block" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_block" "#6".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_block" "#10".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_block" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_crec_side.
    all: print_sidecondition_goal "rocq_closurerec_block".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurerec_block".
  Qed.
End proof_rocq_closurerec_block.
