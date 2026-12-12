From refinedc.typing Require Import typing.
From vmc.c.src.vm_slice Require Import generated_code.
From vmc.c.src.vm_slice Require Import generated_spec.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import Loop.
From VMC.Repr Require Import Rules.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
Section proof_rocq_interprete_slice.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_interprete_slice]. *)
  Lemma type_rocq_interprete_slice (global_rocq_bad_opcode global_rocq_check_stack global_step_ACC0 global_step_APPLY global_step_PUSH global_step_STOP : loc)  :
    global_rocq_bad_opcode ◁ᵥ global_rocq_bad_opcode @ function_ptr type_of_rocq_bad_opcode -∗
    global_rocq_check_stack ◁ᵥ global_rocq_check_stack @ function_ptr type_of_rocq_check_stack -∗
    global_step_ACC0 ◁ᵥ global_step_ACC0 @ function_ptr type_of_step_ACC0 -∗
    global_step_APPLY ◁ᵥ global_step_APPLY @ function_ptr type_of_step_APPLY -∗
    global_step_PUSH ◁ᵥ global_step_PUSH @ function_ptr type_of_step_PUSH -∗
    global_step_STOP ◁ᵥ global_step_STOP @ function_ptr type_of_step_STOP -∗
    typed_function (impl_rocq_interprete_slice global_rocq_bad_opcode global_rocq_check_stack global_step_ACC0 global_step_APPLY global_step_PUSH global_step_STOP) (type_of_rocq_interprete_slice ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_interprete_slice" ([[[[[[[L0 pc0] stk0] a0] e0] x0] h0] p]) => arg_s local_curr_instr.
    prepare_parameters (L0 pc0 stk0 a0 e0 x0 h0 p).
    split_blocks ((
      <[ "#1" :=
        ∃ L : vmlay,
        ∃ pc1 : Z,
        ∃ stk : list word,
        ∃ a : word,
        ∃ e : word,
        ∃ x : Z,
        ∃ h : gmap blk block,
        arg_s ◁ₗ (p @ (&own (((L, pc1, stk, a, e, x)) @ (vm_state)))) ∗
        local_curr_instr ◁ₗ (uninit (it_layout i32)) ∗
        (vm_mem L (St pc1 stk a e x h)) ∗
        (global_with_type "rocq_sp" Own (uninit (void*))) ∗
        ⌜vl_prog L = vl_prog L0⌝ ∗
        ⌜(vl_cap L0 ≤ vl_cap L)%nat⌝ ∗
        ⌜rtc (vm_step (vl_prog L0)) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h)⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_interprete_slice" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_interprete_slice" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_loop_pre.
    all: try by vm_loop_post.
    all: print_sidecondition_goal "rocq_interprete_slice".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_interprete_slice".
  Qed.
End proof_rocq_interprete_slice.
