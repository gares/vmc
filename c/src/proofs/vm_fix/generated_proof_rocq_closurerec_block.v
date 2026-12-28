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
From VMC.Repr Require Import ModelInst.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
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
Section proof_rocq_closurerec_block.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [rocq_closurerec_block]. *)
  Lemma type_rocq_closurerec_block (global_rocq_closurerec_alloc global_rocq_closurerec_funs global_rocq_closurerec_fvs : loc)  :
    global_rocq_closurerec_alloc ◁ᵥ global_rocq_closurerec_alloc @ function_ptr type_of_rocq_closurerec_alloc -∗
    global_rocq_closurerec_funs ◁ᵥ global_rocq_closurerec_funs @ function_ptr type_of_rocq_closurerec_funs -∗
    global_rocq_closurerec_fvs ◁ᵥ global_rocq_closurerec_fvs @ function_ptr type_of_rocq_closurerec_fvs -∗
    typed_function (impl_rocq_closurerec_block global_rocq_closurerec_alloc global_rocq_closurerec_funs global_rocq_closurerec_fvs) (type_of_rocq_closurerec_block ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "rocq_closurerec_block" ([[[[[[[[[[[L pc0] w] stk] a] e] x] h] ps] nf] nv] st]) => arg_s arg_nfuncs arg_nvars arg_start local_i local_p.
    prepare_parameters (L pc0 w stk a e x h ps nf nv st).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "rocq_closurerec_block" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: try by vm_stack_lia.
    all: try by vm_normalize_lia.
    all: try by closurerec_side.
    all: print_sidecondition_goal "rocq_closurerec_block".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "rocq_closurerec_block".
  Qed.
End proof_rocq_closurerec_block.
