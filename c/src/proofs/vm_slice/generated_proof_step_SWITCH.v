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
Section proof_step_SWITCH.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_SWITCH]. *)
  Lemma type_step_SWITCH  :
    ⊢ typed_function impl_step_SWITCH (type_of_step_SWITCH ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_SWITCH" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_index local_index_int local_sizes.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_SWITCH" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by apply: rtc_refl.
    all: try by vm_switch_side.
    all: try by vm_switch_handler.
    all: print_sidecondition_goal "step_SWITCH".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_SWITCH".
  Qed.
End proof_step_SWITCH.
