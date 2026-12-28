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
Section proof_rocq_closurerec_fvs.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurerec_fvs]. *)
  Lemma type_rocq_closurerec_fvs (global_caml_initialize : loc)  :
    global_caml_initialize ◁ᵥ global_caml_initialize @ function_ptr type_of_caml_initialize -∗
    typed_function (impl_rocq_closurerec_fvs global_caml_initialize) (type_of_rocq_closurerec_fvs ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurerec_fvs" ([[[[[[[[[[[[[L A] bc] h2] pc0] w] stk] e] x] ps] o] n] nf] nv]) => arg_s arg_p arg_nfuncs arg_nvars local_i.
    prepare_parameters (L A bc h2 pc0 w stk e x ps o n nf nv).
    split_blocks ((
      <[ "#6" :=
        ∃ j : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, drop j stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        arg_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1 + Z.of_nat j)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1 + Z.of_nat j) (truncn (nf * 3 + nv))))) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop j stk) (WPtr bc) e x h2)) ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜(truncn nv ≤ length stk)%nat⌝ ∗
        ⌜(j ≤ truncn nv)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk j (truncn nv) w))
    ]> $
      <[ "#2" :=
        ∃ j : nat,
        arg_nfuncs ◁ₗ (nf @ (int (i32))) ∗
        arg_nvars ◁ₗ (nv @ (int (i32))) ∗
        local_i ◁ₗ ((Z.of_nat j) @ (int (i32))) ∗
        arg_s ◁ₗ (ps @ (&own (((vmlay_set_addr L A, pc0, drop j stk, WPtr bc, e, x)) @ (vm_state)))) ∗
        arg_p ◁ₗ ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1 + Z.of_nat j)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1 + Z.of_nat j) (truncn (nf * 3 + nv))))) ∗
        (vm_mem (vmlay_set_addr L A) (St pc0 (drop j stk) (WPtr bc) e x h2)) ∗
        ⌜0 < nf⌝ ∗
        ⌜0 ≤ nv⌝ ∗
        ⌜nf * 3 + nv < 2 ^ 31⌝ ∗
        ⌜(truncn nv ≤ length stk)%nat⌝ ∗
        ⌜(j ≤ truncn nv)%nat⌝ ∗
        (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                              (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk j (truncn nv) w))
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_fvs" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_fvs" "#6".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_fvs" "#2".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_side.
    all: print_sidecondition_goal "rocq_closurerec_fvs".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurerec_fvs".
  Qed.
End proof_rocq_closurerec_fvs.
