From refinedc.typing Require Import typing.
From vmc.c.src.vm_int63 Require Import generated_code.
From vmc.c.src.vm_int63 Require Import generated_spec.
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
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesInt63.
From VMC.Repr Require Import RulesInt63G.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_int63.c]. *)
Section proof_uint63_div21_aux.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [uint63_div21_aux]. *)
  Lemma type_uint63_div21_aux (global_rocq_div21_step global_rocq_u64_of_value global_rocq_value_of_u64 : loc)  :
    global_rocq_div21_step ◁ᵥ global_rocq_div21_step @ function_ptr type_of_rocq_div21_step -∗
    global_rocq_u64_of_value ◁ᵥ global_rocq_u64_of_value @ function_ptr type_of_rocq_u64_of_value -∗
    global_rocq_value_of_u64 ◁ᵥ global_rocq_value_of_u64 @ function_ptr type_of_rocq_value_of_u64 -∗
    typed_function (impl_uint63_div21_aux global_rocq_div21_step global_rocq_u64_of_value global_rocq_value_of_u64) (type_of_uint63_div21_aux ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "uint63_div21_aux" ([[[nxh nxl] ny] lq]) => arg_xh arg_xl arg_y arg_ql local_i local_q local_nl local_nh.
    prepare_parameters (nxh nxl ny lq).
    split_blocks ((
      <[ "#1" :=
        ∃ i0 : Z,
        ∃ nh1 : Z,
        ∃ nl1 : Z,
        ∃ q1 : Z,
        arg_xh ◁ₗ ((2 * nxh + 1) @ (int (i64))) ∗
        arg_xl ◁ₗ ((2 * nxl + 1) @ (int (i64))) ∗
        arg_ql ◁ₗ (lq @ (&own (uninit (value_ly)))) ∗
        local_i ◁ₗ (i0 @ (int (i32))) ∗
        local_nh ◁ₗ (nh1 @ (int (u64))) ∗
        local_nl ◁ₗ (nl1 @ (int (u64))) ∗
        local_q ◁ₗ (q1 @ (int (u64))) ∗
        arg_y ◁ₗ ((uint63_of_value (2 * ny + 1)) @ (int (i64))) ∗
        ⌜0 ≤ i0 ≤ 63⌝ ∗
        ⌜div21_loop (Z.to_nat (63 - i0)) (uint63_of_value (2 * ny + 1)) nh1 nl1 q1 =                         div21_loop 63 (uint63_of_value (2 * ny + 1)) (uint63_of_value (2 * nxh + 1)) (uint63_of_value (2 * nxl + 1)) 0⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "uint63_div21_aux" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "uint63_div21_aux" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by int63g_arith.
    all: print_sidecondition_goal "uint63_div21_aux".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "uint63_div21_aux".
  Qed.
End proof_uint63_div21_aux.
