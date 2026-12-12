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
From VMC.Repr Require Import Loop.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_dispatch_7.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [dispatch_7]. *)
  Lemma type_dispatch_7 (global_rocq_bad_opcode global_step_CONST0 global_step_CONST1 global_step_CONST2 global_step_CONST3 global_step_CONSTINT global_step_GETFIELD global_step_GETFIELD1 global_step_PUSHCONST0 : loc)  :
    global_rocq_bad_opcode ◁ᵥ global_rocq_bad_opcode @ function_ptr type_of_rocq_bad_opcode -∗
    global_step_CONST0 ◁ᵥ global_step_CONST0 @ function_ptr type_of_step_CONST0 -∗
    global_step_CONST1 ◁ᵥ global_step_CONST1 @ function_ptr type_of_step_CONST1 -∗
    global_step_CONST2 ◁ᵥ global_step_CONST2 @ function_ptr type_of_step_CONST2 -∗
    global_step_CONST3 ◁ᵥ global_step_CONST3 @ function_ptr type_of_step_CONST3 -∗
    global_step_CONSTINT ◁ᵥ global_step_CONSTINT @ function_ptr type_of_step_CONSTINT -∗
    global_step_GETFIELD ◁ᵥ global_step_GETFIELD @ function_ptr type_of_step_GETFIELD -∗
    global_step_GETFIELD1 ◁ᵥ global_step_GETFIELD1 @ function_ptr type_of_step_GETFIELD1 -∗
    global_step_PUSHCONST0 ◁ᵥ global_step_PUSHCONST0 @ function_ptr type_of_step_PUSHCONST0 -∗
    typed_function (impl_dispatch_7 global_rocq_bad_opcode global_step_CONST0 global_step_CONST1 global_step_CONST2 global_step_CONST3 global_step_CONSTINT global_step_GETFIELD global_step_GETFIELD1 global_step_PUSHCONST0) (type_of_dispatch_7 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "dispatch_7" ([[[[[[[[[[[prog0 cap0] s0] L] pc1] stk] a] e] x] h] p] n]) => arg_s arg_op.
    prepare_parameters (prog0 cap0 s0 L pc1 stk a e x h p n).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "dispatch_7" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_loop_pre.
    all: try by vm_loop_post.
    all: print_sidecondition_goal "dispatch_7".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "dispatch_7".
  Qed.
End proof_dispatch_7.
