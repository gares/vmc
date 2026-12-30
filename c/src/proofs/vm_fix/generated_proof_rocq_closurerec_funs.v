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
Section proof_rocq_closurerec_funs.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurerec_funs]. *)
  Lemma type_rocq_closurerec_funs  :
    ⊢ typed_function impl_rocq_closurerec_funs (type_of_rocq_closurerec_funs ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurerec_funs" ([[[[[[[[[[[[L A] bc] h2] pc0] w] stk] e] x] ps] nf] nv] o]) => arg_s arg_nfuncs arg_nvars arg_p local_i.
    prepare_parameters (L A bc h2 pc0 w stk e x ps nf nv o).
    split_blocks ((
      <[ "#1" :=
        ∃ k : nat,
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat k) @ (int (i32))) ∗
        arg_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * Z.of_nat k - 1)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * Z.of_nat k - 1) (truncn (nf * 3 + nv))))) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜0 ≤ pc0⌝ ∗
        ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗
        ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗
        (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗
        ⌜(1 ≤ k ≤ truncn nf)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * k - 1) stk 0 (truncn nv) w))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_funs" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_funs" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_side.
    all: print_sidecondition_goal "rocq_closurerec_funs".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurerec_funs".
  Qed.
End proof_rocq_closurerec_funs.
