(** * The precondition of the C dispatch loop for compiled programs

    [vm_safe_full_compiled]: for a typed term [t] translated to [lam] and
    compiled to [P] (the hypotheses of [Slice.slice_theorem_full]), an L3
    state [σ0] loading the initial L2 state and the global data satisfies
    [Safe.vm_safe_full], the hypothesis of the dispatch loop for the full
    machine (Refine/Safe.v), provided the code passes the static stack
    check ([StackCheck.stack_ok]), the loaded state satisfies its
    invariant with the initial capacity [cap] ([StackCheck.inv]), and the L2
    run from the initial state satisfies [Safe.l2_ok] ([rocq_extra_args]
    in range, PUSHACCMANY copying values and the conditions [l2_instr] of
    Refine/Progress.v). L2 safety, the other
    premise of [Safe.vm_safe_full_of_l2], comes from the L1–L2 simulation
    ([compile_program_correct_typed]), and [gd_tailcall] from
    [Slice.compile_program_tailcall]. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Lambda Require Import Syntax Translate Eval Otr Denote Optimize OptimizeCorrect.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Safe.
From VMC.Main Require Import Slice.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section SliceSafe.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).

Theorem vm_safe_full_compiled gdp cap t σ T lam ρ v sp a envv x σ0
    (Htrans : vm_lambda_of_term Σ t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam ρ envv)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw σ0 (mkState (Cpos 0) sp a envv x))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x) cap)
    (Hl2 : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s ->
             Safe.l2_ok (pg_code P) s) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have [_ Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak
  t σ T lam ρ v sp a envv x Htrans Hterm Hsubst Htyped Hwf_lam Hfv.
apply: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc Hprog_int32
          (compile_program_tailcall ge lam) (compile_program_noinfix ge lam) cap σ0 _ Hload Hgd _ Hstk Hinit Hl2).
move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
Qed.

End SliceSafe.
