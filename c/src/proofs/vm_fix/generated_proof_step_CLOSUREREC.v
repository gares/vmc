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
Section proof_step_CLOSUREREC.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_CLOSUREREC]. *)
  Lemma type_step_CLOSUREREC (global_rocq_closurerec_block global_rocq_closurerec_types : loc)  :
    global_rocq_closurerec_block ◁ᵥ global_rocq_closurerec_block @ function_ptr type_of_rocq_closurerec_block -∗
    global_rocq_closurerec_types ◁ᵥ global_rocq_closurerec_types @ function_ptr type_of_rocq_closurerec_types -∗
    typed_function (impl_step_CLOSUREREC global_rocq_closurerec_block global_rocq_closurerec_types) (type_of_step_CLOSUREREC ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_CLOSUREREC" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_i local_nfuncs local_start local_nvars local_p.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_CLOSUREREC" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_side2.
    all: try by vm_crec_side.
    all: print_sidecondition_goal "step_CLOSUREREC".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_CLOSUREREC".
  Qed.
End proof_step_CLOSUREREC.
