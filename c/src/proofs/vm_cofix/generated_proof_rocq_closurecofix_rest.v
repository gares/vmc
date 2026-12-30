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
Section proof_rocq_closurecofix_rest.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_rest]. *)
  Lemma type_rocq_closurecofix_rest (global_rocq_closurecofix_accus global_rocq_closurecofix_funs global_rocq_closurerec_types : loc)  :
    global_rocq_closurecofix_accus ◁ᵥ global_rocq_closurecofix_accus @ function_ptr type_of_rocq_closurecofix_accus -∗
    global_rocq_closurecofix_funs ◁ᵥ global_rocq_closurecofix_funs @ function_ptr type_of_rocq_closurecofix_funs -∗
    global_rocq_closurerec_types ◁ᵥ global_rocq_closurerec_types @ function_ptr type_of_rocq_closurerec_types -∗
    typed_function (impl_rocq_closurecofix_rest global_rocq_closurecofix_accus global_rocq_closurecofix_funs global_rocq_closurerec_types) (type_of_rocq_closurecofix_rest ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_rest" ([[[[[[[[[[[[[L pc0] stk] a] e] x] h] p] nf] nv] st] acc] c0] n0]) => arg_s arg_nfunc arg_nvars arg_start local_size local_p.
    prepare_parameters (L pc0 stk a e x h p nf nv st acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_rest" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_label_bounds_lia.
    all: try by cofix_rest_side.
    all: try by cofix_rest_post.
    all: try by cofix_stack_le.
    all: try by cofix_proj.
    all: print_sidecondition_goal "rocq_closurecofix_rest".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_rest".
  Qed.
End proof_rocq_closurecofix_rest.
