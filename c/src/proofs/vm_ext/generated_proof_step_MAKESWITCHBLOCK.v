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
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section proof_step_MAKESWITCHBLOCK.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_MAKESWITCHBLOCK]. *)
  Lemma type_step_MAKESWITCHBLOCK (global_rocq_makeswitchblock_accu global_rocq_makeswitchblock_cofix global_rocq_makeswitchblock_save global_rocq_makeswitchblock_wrappers : loc)  :
    global_rocq_makeswitchblock_accu ◁ᵥ global_rocq_makeswitchblock_accu @ function_ptr type_of_rocq_makeswitchblock_accu -∗
    global_rocq_makeswitchblock_cofix ◁ᵥ global_rocq_makeswitchblock_cofix @ function_ptr type_of_rocq_makeswitchblock_cofix -∗
    global_rocq_makeswitchblock_save ◁ᵥ global_rocq_makeswitchblock_save @ function_ptr type_of_rocq_makeswitchblock_save -∗
    global_rocq_makeswitchblock_wrappers ◁ᵥ global_rocq_makeswitchblock_wrappers @ function_ptr type_of_rocq_makeswitchblock_wrappers -∗
    typed_function (impl_step_MAKESWITCHBLOCK global_rocq_makeswitchblock_accu global_rocq_makeswitchblock_cofix global_rocq_makeswitchblock_save global_rocq_makeswitchblock_wrappers) (type_of_step_MAKESWITCHBLOCK ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_MAKESWITCHBLOCK" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s local_annot local_sz local_block local_typlbl local_swlbl.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKESWITCHBLOCK" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: print_sidecondition_goal "step_MAKESWITCHBLOCK".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_MAKESWITCHBLOCK".
  Qed.
End proof_step_MAKESWITCHBLOCK.
