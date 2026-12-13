(** * The precondition of the C dispatch loop for compiled programs

    [vm_safe_full_compiled]: for a typed term [t] translated to [lam] and
    compiled to [P] (the hypotheses of [Slice.slice_theorem_full]), an L3
    state [σ0] loading the initial L2 state and the global data satisfies
    [Safe.vm_safe_full], the hypothesis of the dispatch loop for the full
    machine (Refine/Safe.v), provided the code passes the static stack
    check ([StackCheck.stack_ok]), the loaded state satisfies its
    invariant with the initial capacity [cap] ([StackCheck.inv]), and
    [rocq_extra_args] fits in a tagged integer on the states of the L2
    run ([Progress.l2_extra], a resource bound: it counts arguments on the
    stack). The other dynamic conditions ([Safe.l2_dyn_ok]: PUSHACCMANY
    copying values, [Boundary.l2_dyn] of [l2_instr]) hold on the run of
    compiled code ([compile_program_dyn_typed], Machine/Dyn.v,
    [Safe.l2_dyn_ok_of_dyn]). The static conditions of [l2_instr]
    hold at the instruction boundaries of compiled code
    ([Static.compiled_lcheck], [Safe.l2_ok_of_bound]), given the bound
    [Boundary.prog_small] on the words of the code, [StaticSyn.wf_branches]
    (PUSHFIELDS has a positive operand), and loaded values with no code
    pointer into the program ([CodeBound.nocode]). L2 safety, the other
    premise of [Safe.vm_safe_full_of_l2], comes from the L1–L2 simulation
    ([compile_program_correct_typed]), and [gd_tailcall] from
    [Slice.compile_program_tailcall]. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Compile Require StaticSyn Static.
From VMC.Lambda Require Import Syntax Translate Eval Otr Denote Optimize OptimizeCorrect.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Safe Boundary.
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
    (Hwfb : StaticSyn.wf_branches lam)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw σ0 (mkState (Cpos 0) sp a envv x))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x))
    (Hextra : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s ->
             VMC.Refine.Progress.l2_extra s) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have [_ Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak
  t σ T lam ρ v sp a envv x Htrans Hterm Hsubst Htyped Hwf_lam Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hextra (compile_program_dyn_typed Σ wfΣ Γ ge ak t σ T lam ρ v sp a envv x Htrans Hterm Hsubst Htyped Hwf_lam Hfv)).
exact: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc (Boundary.prog_small_int32 _ Hsmall)
          (compile_program_tailcall ge lam) (compile_program_noinfix ge lam) cap σ0 _ Hload Hgd Hsafe'
          Hstk Hinit Hl2).
Qed.

End SliceSafe.
