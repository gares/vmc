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
Section proof_rocq_closurecofix_clos.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_clos]. *)
  Lemma type_rocq_closurecofix_clos (global_rocq_closurecofix_shr global_rocq_closurecofix_small : loc)  :
    global_rocq_closurecofix_shr ◁ᵥ global_rocq_closurecofix_shr @ function_ptr type_of_rocq_closurecofix_shr -∗
    global_rocq_closurecofix_small ◁ᵥ global_rocq_closurecofix_small @ function_ptr type_of_rocq_closurecofix_small -∗
    typed_function (impl_rocq_closurecofix_clos global_rocq_closurecofix_shr global_rocq_closurecofix_small) (type_of_rocq_closurecofix_clos ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_clos" ([[[[[[[[[[[[[L pc0] ws1] w] ws2] a] e] x] h] p] nf] nv] sz] i]) => arg_s arg_nfunc arg_nvars arg_size arg_i.
    prepare_parameters (L pc0 ws1 w ws2 a e x h p nf nv sz i).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_clos" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by cofix_close.
    all: try by cofix_lbl.
    all: print_sidecondition_goal "rocq_closurecofix_clos".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_clos".
  Qed.
End proof_rocq_closurecofix_clos.
