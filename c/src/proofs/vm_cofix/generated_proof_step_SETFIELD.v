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
Section proof_step_SETFIELD.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_SETFIELD]. *)
  Lemma type_step_SETFIELD (global_caml_modify : loc)  :
    global_caml_modify ◁ᵥ global_caml_modify @ function_ptr type_of_caml_modify -∗
    typed_function (impl_step_SETFIELD global_caml_modify) (type_of_step_SETFIELD ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_SETFIELD" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_SETFIELD" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by (try move=> ?); apply: handler_setfield; first [eassumption|done|lia|(apply: operand_lookup; eassumption)].
    all: print_sidecondition_goal "step_SETFIELD".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_SETFIELD".
  Qed.
End proof_step_SETFIELD.
