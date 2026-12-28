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
Section proof_rocq_closurerec_types.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurerec_types]. *)
  Lemma type_rocq_closurerec_types (global_caml_alloc_shr global_rocq_alloc_small : loc)  :
    global_caml_alloc_shr ◁ᵥ global_caml_alloc_shr @ function_ptr type_of_caml_alloc_shr -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_rocq_closurerec_types global_caml_alloc_shr global_rocq_alloc_small) (type_of_rocq_closurerec_types ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurerec_types" ([[[[[[[[L pc0] stk] a] e] x] h] ps] nf]) => arg_s arg_nfuncs local_i.
    prepare_parameters (L pc0 stk a e x h ps nf).
    split_blocks ((
      <[ "#2" :=
        ∃ A : gmap blk loc,
        ∃ bt : blk,
        ∃ h2 : gmap blk block,
        ∃ k : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bt, e, x)) @ (vm_state)))) ∗
        (vm_state_ptr ps) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bt) e x h2)) ∗
        ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗
        ⌜h2 !! bt = None⌝ ∗
        ⌜bt ∈ dom A⌝ ∗
        ⌜(k ≤ truncn nf)%nat⌝ ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗
        ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) bt) nf Abstract_tag) ∗
        (addr_of (vmlay_set_addr L A) bt ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) []                              (take k (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))) (truncn nf - k)))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_types" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_types" "#2".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_side.
    all: print_sidecondition_goal "rocq_closurerec_types".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurerec_types".
  Qed.
End proof_rocq_closurerec_types.
