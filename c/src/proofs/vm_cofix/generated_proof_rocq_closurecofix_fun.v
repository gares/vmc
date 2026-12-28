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
Section proof_rocq_closurecofix_fun.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurecofix_fun]. *)
  Lemma type_rocq_closurecofix_fun (global_caml_modify global_rocq_alloc_small global_rocq_closurecofix_clos : loc)  :
    global_caml_modify ◁ᵥ global_caml_modify @ function_ptr type_of_caml_modify -∗
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    global_rocq_closurecofix_clos ◁ᵥ global_rocq_closurecofix_clos @ function_ptr type_of_rocq_closurecofix_clos -∗
    typed_function (impl_rocq_closurecofix_fun global_caml_modify global_rocq_alloc_small global_rocq_closurecofix_clos) (type_of_rocq_closurecofix_fun ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurecofix_fun" ([[[[[[[[[[[[[[[[L pc0] bas] bt] ws2] a] e] x] h] p] nf] nv] sz] i] acc] c0] n0]) => arg_s arg_nfunc arg_nvars arg_size arg_i local_block.
    prepare_parameters (L pc0 bas bt ws2 a e x h p nf nv sz i acc c0 n0).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurecofix_fun" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by cofix_fun_post.
    all: try by cofix_proj.
    all: try by apply: tys_le_eq; reflexivity.
    all: print_sidecondition_goal "rocq_closurecofix_fun".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurecofix_fun".
  Qed.
End proof_rocq_closurecofix_fun.
