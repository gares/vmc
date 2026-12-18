From refinedc.typing Require Import typing.
From vmc.c.src.vm_ext Require Import generated_code.
From vmc.c.src.vm_ext Require Import generated_spec.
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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesExt.
From VMC.Repr Require Import ModelExt2.
From VMC.Repr Require Import RulesExt2.
From VMC.Repr Require Import ModelSwitch.
From VMC.Repr Require Import RulesPenv.
From VMC.Repr Require Import RulesSave.
From VMC.Repr Require Import RulesMsb.
From VMC.Repr Require Import RulesAccu.
From VMC.Repr Require Import RulesProj.
From VMC.Repr Require Import RulesForce.
From VMC.Repr Require Import RulesCoStep.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_step_GETFIELD.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_GETFIELD]. *)
  Lemma type_step_GETFIELD  :
    ⊢ typed_function impl_step_GETFIELD (type_of_step_GETFIELD ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_GETFIELD" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_GETFIELD" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side.
    all: try by apply: hx_getfield; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup].
    all: print_sidecondition_goal "step_GETFIELD".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_GETFIELD".
  Qed.
End proof_step_GETFIELD.
