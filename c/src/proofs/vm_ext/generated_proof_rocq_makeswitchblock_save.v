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
Section proof_rocq_makeswitchblock_save.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_makeswitchblock_save]. *)
  Lemma type_rocq_makeswitchblock_save (global_caml_atom_table global_rocq_makeswitchblock_save_shr global_rocq_makeswitchblock_save_small : loc)  :
    global_locs !! "caml_atom_table" = Some global_caml_atom_table →
    global_rocq_makeswitchblock_save_shr ◁ᵥ global_rocq_makeswitchblock_save_shr @ function_ptr type_of_rocq_makeswitchblock_save_shr -∗
    global_rocq_makeswitchblock_save_small ◁ᵥ global_rocq_makeswitchblock_save_small @ function_ptr type_of_rocq_makeswitchblock_save_small -∗
    typed_function (impl_rocq_makeswitchblock_save global_caml_atom_table global_rocq_makeswitchblock_save_shr global_rocq_makeswitchblock_save_small) (type_of_rocq_makeswitchblock_save ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_makeswitchblock_save" ([[[[[[[[[[L pc0] an] w] rest] c] e] x] h] p] sz]) => arg_s arg_sz.
    prepare_parameters (L pc0 an w rest c e x h p sz).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_makeswitchblock_save" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_mb_side.
    all: try by vm_sv_side.
    all: print_sidecondition_goal "rocq_makeswitchblock_save".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_makeswitchblock_save".
  Qed.
End proof_rocq_makeswitchblock_save.
