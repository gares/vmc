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
Section proof_rocq_closurecofix_shr.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_shr]. *)
  Lemma type_rocq_closurecofix_shr (global_caml_alloc_shr global_caml_initialize : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    typed_function (impl_rocq_closurecofix_shr global_caml_alloc_shr global_caml_initialize) (type_of_rocq_closurecofix_shr ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_shr" ([[[[[[[[[[[[L pc0] ws1] w] ws2] a] e] x] h] p] nf] nv] sz]) => arg_s arg_nfunc arg_nvars arg_size local_j.
    prepare_parameters (L pc0 ws1 w ws2 a e x h p nf nv sz).
    split_blocks ((
      <[ "#4" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : Z,
        arg_nfunc ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_size ◁ₗ (sz @ (int (i32))) ∗
        local_j ◁ₗ ((k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜nf = Z.of_nat (length ws1)⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜(truncn nv ≤ length ws2)%nat⌝ ∗
        ⌜sz = (nf + nv + 3)%Z⌝ ∗
        ⌜sz ≤ max_int i32⌝ ∗
        ⌜nf + 1 ≤ k ≤ nf + nv + 1⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (cofix_ctys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (truncn (k - nf - 1)) ws2) (truncn (nf + nv + 1 - k)) (w @ vmword (vmlay_set_addr L A))))
    ]> $
      <[ "#1" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_nfunc ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        arg_size ◁ₗ (sz @ (int (i32))) ∗
        local_j ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗
        ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜nf = Z.of_nat (length ws1)⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜(truncn nv ≤ length ws2)%nat⌝ ∗
        ⌜sz = (nf + nv + 3)%Z⌝ ∗
        ⌜sz ≤ max_int i32⌝ ∗
        ⌜(k ≤ length ws1)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k ws1) (truncn sz - 2 - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_shr" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_shr" "#4".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_shr" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by vm_block_fill_next.
    all: try by vm_block_fill_start.
    all: try by cofix_blk.
    all: print_sidecondition_goal "rocq_closurecofix_shr".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_shr".
  Qed.
End proof_rocq_closurecofix_shr.
