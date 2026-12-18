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
Section proof_rocq_proj_accu.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_proj_accu]. *)
  Lemma type_rocq_proj_accu (global_rocq_proj_cofixeval global_rocq_proj_default global_rocq_proj_force : loc)  :
    global_rocq_proj_cofixeval ◁ᵥ global_rocq_proj_cofixeval @ function_ptr type_of_rocq_proj_cofixeval -∗
    global_rocq_proj_default ◁ᵥ global_rocq_proj_default @ function_ptr type_of_rocq_proj_default -∗
    global_rocq_proj_force ◁ᵥ global_rocq_proj_force @ function_ptr type_of_rocq_proj_force -∗
    typed_function (impl_rocq_proj_accu global_rocq_proj_cofixeval global_rocq_proj_default global_rocq_proj_force) (type_of_rocq_proj_accu ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_proj_accu" ([[[[[[[[[[L pc0] stk] a] e] x] h] p] acc] c0] n0]) => arg_s.
    prepare_parameters (L pc0 stk a e x h p acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_proj_accu" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_co_side.
    all: print_sidecondition_goal "rocq_proj_accu".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_proj_accu".
  Qed.
End proof_rocq_proj_accu.
