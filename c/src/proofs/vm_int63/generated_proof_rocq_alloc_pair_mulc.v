From refinedc.typing Require Import typing.
From vmc.c.src.vm_int63 Require Import generated_code.
From vmc.c.src.vm_int63 Require Import generated_spec.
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
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import Rules.
From VMC.Repr Require Import RulesSlice.
From VMC.Repr Require Import RulesClosure.
From VMC.Repr Require Import RulesStack.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import RulesInt63.
From VMC.Repr Require Import RulesInt63G.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_int63.c]. *)
Section proof_rocq_alloc_pair_mulc.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_alloc_pair_mulc]. *)
  Lemma type_rocq_alloc_pair_mulc (global_rocq_alloc_small : loc)  :
    global_rocq_alloc_small ◁ᵥ global_rocq_alloc_small @ function_ptr type_of_rocq_alloc_small -∗
    typed_function (impl_rocq_alloc_pair_mulc global_rocq_alloc_small) (type_of_rocq_alloc_pair_mulc ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_alloc_pair_mulc" ([[[[[[[[[L pc1] w1] w2] rest] a] e] x] h] p]) => arg_s.
    prepare_parameters (L pc1 w1 w2 rest a e x h p).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_alloc_pair_mulc" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by int63g_alloc_side.
    all: print_sidecondition_goal "rocq_alloc_pair_mulc".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_alloc_pair_mulc".
  Qed.
End proof_rocq_alloc_pair_mulc.
