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
Section proof_step_CLOSURE.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CLOSURE]. *)
  Lemma type_step_CLOSURE (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_step_CLOSURE global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small) (type_of_step_CLOSURE ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CLOSURE" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_nvars.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      <[ "#8" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ nv : Z,
        ∃ ofs : Z,
        ∃ S : list word,
        local_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 1, S, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) S (WPtr b) e x h2)) ∗
        ⌜S = if bool_decide (nv > 0)%Z then a :: stk else stk⌝ ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some nv⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs⌝ ∗
        ⌜collect (a :: e :: S ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat nv)%nat⌝ ∗
        ⌜(Z.to_nat nv ≤ length S)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k S) (Z.to_nat nv - k)))
    ]> $
      <[ "#4" :=
        ∃ A : gmap blk loc,
        ∃ b : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        ∃ nv : Z,
        ∃ ofs : Z,
        ∃ S : list word,
        local_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (p @ (&own (((vmlay_set_addr L A, pc0 + 1, S, WPtr b, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr p) ∗
        (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) S (WPtr b) e x h2)) ∗
        ⌜S = if bool_decide (nv > 0)%Z then a :: stk else stk⌝ ∗
        ⌜vl_prog L !! Z.to_nat pc0 = Some nv⌝ ∗
        ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs⌝ ∗
        ⌜collect (a :: e :: S ++ [vl_gdp L]) h h2⌝ ∗
        ⌜h2 !! b = None⌝ ∗
        ⌜b ∈ dom A⌝ ∗
        ⌜(k ≤ Z.to_nat nv)%nat⌝ ∗
        ⌜(Z.to_nat nv ≤ length S)%nat⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗
        (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k S) (Z.to_nat nv - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSURE" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSURE" "#8".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSURE" "#4".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_blk_step.
    all: try by vm_compares; vm_ret_stack.
    all: try by vm_loc_eq.
    all: try by vm_closure_exit.
    all: try by vm_gc_closure2.
    all: try by vm_closure_handler2.
    all: try by vm_blk_entry.
    all: try by vm_closure_side.
    all: print_sidecondition_goal "step_CLOSURE".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CLOSURE".
  Qed.
End proof_step_CLOSURE.
