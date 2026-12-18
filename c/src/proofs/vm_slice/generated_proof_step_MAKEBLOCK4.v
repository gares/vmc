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
Section proof_step_MAKEBLOCK4.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_MAKEBLOCK4]. *)
  Lemma type_step_MAKEBLOCK4 (global_rocq_alloc_small : loc)  :
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_step_MAKEBLOCK4 global_rocq_alloc_small) (type_of_step_MAKEBLOCK4 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_MAKEBLOCK4" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_block local_tag.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_MAKEBLOCK4" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by split.
    all: try by apply: (handler_makeblock_n _ _ [w1; w2; w3]); [vm_in|..].
    all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [w1; w2; w3]); [simpl; lia|vm_pop_ix].
    all: print_sidecondition_goal "step_MAKEBLOCK4".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_MAKEBLOCK4".
  Qed.
End proof_step_MAKEBLOCK4.
