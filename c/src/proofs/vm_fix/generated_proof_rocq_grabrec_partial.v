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
Section proof_rocq_grabrec_partial.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_grabrec_partial]. *)
  Lemma type_rocq_grabrec_partial (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    global_rocq_pop_frame ◁ᵥ global_rocq_pop_frame @ function_ptr type_of_rocq_pop_frame -∗
    typed_function (impl_rocq_grabrec_partial global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame) (type_of_rocq_grabrec_partial ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_grabrec_partial" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_num_args.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#7" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        local_num_args ◁ₗ ((1 + x) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        ⌜3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        ⌜∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ truncn (1 + x))%nat⌝ ∗
        ⌜(truncn (1 + x) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (truncn (1 + x) - k)))
    ]> $
      <[ "#3" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        local_num_args ◁ₗ ((1 + x) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        ⌜3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        ⌜∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ truncn (1 + x))%nat⌝ ∗
        ⌜(truncn (1 + x) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (truncn (1 + x) - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_partial" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_partial" "#7".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_grabrec_partial" "#3".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_return_frame_precondition.
    all: try by vm_normalize_lia.
    all: try by vm_block_fill_next.
    all: try by vm_block_fill_start.
    all: try by vm_block_filled.
    all: try by vm_block_fill_done.
    all: try by vm_location_equal_lia.
    all: try by vm_compare_to_inequalities; vm_stack_pop_lia.
    all: try by vm_return_frame_lia.
    all: print_sidecondition_goal "rocq_grabrec_partial".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_grabrec_partial".
  Qed.
End proof_rocq_grabrec_partial.
