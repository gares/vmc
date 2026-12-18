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
Section proof_step_APPLY4.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [step_APPLY4]. *)
  Lemma type_step_APPLY4  :
    ⊢ typed_function impl_step_APPLY4 (type_of_step_APPLY4 ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "step_APPLY4" ([[[[[[[L pc0] stk] a] e] x] h] p]) => arg_s local_arg3 local_arg1 local_arg2 local_arg4.
    prepare_parameters (L pc0 stk a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "step_APPLY4" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_solve.
    all: try by vm_arith.
    all: try by apply: (handler_apply_k_ptr _ _ [_; _; _; _]); [vm_in|..].
    all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _; _; _] [_; _; _; _; _; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].
    all: print_sidecondition_goal "step_APPLY4".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "step_APPLY4".
  Qed.
End proof_step_APPLY4.
