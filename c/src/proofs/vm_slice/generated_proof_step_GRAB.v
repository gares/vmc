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
Section proof_step_GRAB.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_GRAB]. *)
  Lemma type_step_GRAB (global_caml_alloc_shr global_caml_initialize global_copy_alloc_id global_rocq_alloc_small : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_copy_alloc_id ◁ᵥ global_copy_alloc_id @ inline_function_ptr impl_copy_alloc_id -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_step_GRAB global_caml_alloc_shr global_caml_initialize global_copy_alloc_id global_rocq_alloc_small) (type_of_step_GRAB ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_GRAB" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_required local_num_args.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#9" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ req : Z,
        local_required ◁ₗ uninit (it_layout i32) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 1, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        local_num_args ◁ₗ ((1 + x) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x h2)) ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some req⌝ ∗
        ⌜x < req⌝ ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat (1 + x))%nat⌝ ∗
        ⌜(Z.to_nat (1 + x) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k)))
    ]> $
      <[ "#5" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ req : Z,
        local_required ◁ₗ uninit (it_layout i32) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 1, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (u64))) ∗
        local_num_args ◁ₗ ((1 + x) @ (int (u64))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x h2)) ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some req⌝ ∗
        ⌜x < req⌝ ∗
        ⌜0 ≤ x ≤ tagged_max⌝ ∗
        ⌜collect (a :: e :: stk ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat (1 + x))%nat⌝ ∗
        ⌜(Z.to_nat (1 + x) ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GRAB" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GRAB" "#9".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GRAB" "#5".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_blk_step.
    all: try by vm_compares; vm_ret_stack.
    all: try by vm_loc_eq.
    all: try by vm_blk_exit.
    all: try by vm_gc.
    all: try by vm_compares; vm_refine_all; apply: handler_grab_partial'; try eassumption; lia.
    all: try by vm_compares; vm_refine_all; apply: handler_grab_partial_S; try eassumption; lia.
    all: try by vm_blk_entry.
    all: try by apply: h_grab_enough; [apply: operand_lookup; [lia|eassumption] | vm_side2].
    all: print_sidecondition_goal "step_GRAB".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_GRAB".
  Qed.
End proof_step_GRAB.
