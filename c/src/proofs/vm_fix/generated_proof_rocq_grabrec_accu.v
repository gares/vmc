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
From VMC.Repr Require Import ModelInst.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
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
Section proof_rocq_grabrec_accu.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_grabrec_accu]. *)
  Lemma type_rocq_grabrec_accu (global_accumulate global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame : loc)  :
    global_locs !! "accumulate" = Some global_accumulate →
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_rocq_grabrec_accu global_accumulate global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame) (type_of_rocq_grabrec_accu ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_grabrec_accu" ([[[[[[[[[[[L pc0] stk] a] e] x] h] p] sz] acc] c0] n0]) => arg_s arg_sz local_i local_block.
    prepare_parameters (L pc0 stk a e x h p sz acc c0 n0).
    split_blocks ((
      <[ "#7" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ j : nat,
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (j - 3) stk, a, e, x)) @ (vm_state)))) ∗
        local_block ◁ₗ ((WPtr b) @ (vmword (vmlay_set_addr L A))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (j - 3) stk) a e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(3 ≤ j)%nat⌝ ∗
        ⌜(j - 3 ≤ truncn (sz - 3))%nat⌝ ∗
        ⌜3 ≤ sz⌝ ∗
        ⌜(truncn (sz - 3) ≤ length stk)%nat⌝ ∗
        ⌜∃ c e' x' rest, drop (truncn (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗
        (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗
        ⌜c0 = vl_code L⌝ ∗
        ⌜n0 = length (vl_prog L)⌝ ∗
        ⌜(0 < length (vl_prog L))%nat⌝ ∗
        ⌜0 ≤ (vl_code L).2⌝ ∗
        ⌜(vl_code L).2 + 4 * length (vl_prog L) < max_int i64⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                    [uninit value_ly; uninit value_ly; a @ vmword (vmlay_set_addr L A)] (take (j - 3) stk) (truncn (sz - 3) - (j - 3))))
    ]> $
      <[ "#3" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ j : nat,
        arg_sz ◁ₗ (sz @ (int (u64))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (u64))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, drop (j - 3) stk, a, e, x)) @ (vm_state)))) ∗
        local_block ◁ₗ ((WPtr b) @ (vmword (vmlay_set_addr L A))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop (j - 3) stk) a e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(3 ≤ j)%nat⌝ ∗
        ⌜(j - 3 ≤ truncn (sz - 3))%nat⌝ ∗
        ⌜3 ≤ sz⌝ ∗
        ⌜(truncn (sz - 3) ≤ length stk)%nat⌝ ∗
        ⌜∃ c e' x' rest, drop (truncn (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗
        (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗
        ⌜c0 = vl_code L⌝ ∗
        ⌜n0 = length (vl_prog L)⌝ ∗
        ⌜(0 < length (vl_prog L))%nat⌝ ∗
        ⌜0 ≤ (vl_code L).2⌝ ∗
        ⌜(vl_code L).2 + 4 * length (vl_prog L) < max_int i64⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                                    [uninit value_ly; uninit value_ly; a @ vmword (vmlay_set_addr L A)] (take (j - 3) stk) (truncn (sz - 3) - (j - 3))))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_accu" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_accu" "#7".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_accu" "#3".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_return_frame_precondition.
    all: try by vm_normalize_lia.
    all: try by accumulate_side.
    all: try by vm_block_fill_next_shifted.
    all: try by vm_block_filled.
    all: try by accumulate_pop_stack_lia.
    all: try by vm_block_fill_start.
    all: try by vm_block_fill_start_from_field3.
    all: try by vm_block_fill_done.
    all: try by accumulate_block_filled_lia.
    all: try by vm_compare_to_inequalities; vm_stack_pop_lia.
    all: try by vm_return_frame_lia.
    all: print_sidecondition_goal "rocq_grabrec_accu".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_grabrec_accu".
  Qed.
End proof_rocq_grabrec_accu.
