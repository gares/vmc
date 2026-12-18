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
Section proof_rocq_closure_alloc.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closure_alloc]. *)
  Lemma type_rocq_closure_alloc (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_rocq_closure_alloc global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small) (type_of_rocq_closure_alloc ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closure_alloc" ([[[[[[[[L pc0] stk] a] e] x] h] p] nv]) => arg_s arg_nvars local_i.
    prepare_parameters (L pc0 stk a e x h p nv).
    split_blocks ((
      <[ "#6" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜2 + nv < 2 ^ 31⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat nv)%nat⌝ ∗
        ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k)))
    ]> $
      <[ "#2" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜2 + nv < 2 ^ 31⌝ ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat nv)%nat⌝ ∗
        ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closure_alloc" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closure_alloc" "#6".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closure_alloc" "#2".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_blk_step.
    all: try by vm_blk_entry.
    all: try by vm_blk_full.
    all: print_sidecondition_goal "rocq_closure_alloc".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closure_alloc".
  Qed.
End proof_rocq_closure_alloc.
