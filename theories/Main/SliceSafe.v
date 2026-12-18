(** * The precondition of the C dispatch loop for compiled programs

    [vm_safe_full_compiled]: for a typed term [t] translated to [lam] and
    compiled to [P] (the hypotheses of [Slice.slice_theorem_full]), an L3
    state [σ0] loading the initial L2 state and the global data satisfies
    [Safe.vm_safe_full], the hypothesis of the dispatch loop for the full
    machine (Refine/Safe.v), provided the code passes the static stack
    check ([StackCheck.stack_ok]), the loaded state satisfies its
    invariant with the initial capacity [cap] ([StackCheck.inv]), the
    code passes the static check of Machine/Pending.v ([Pending.depth_ok],
    decidable: the pending arguments are on the stack), and the loaded
    [rocq_extra_args] counts words of the loaded stack ([x ≤ length sp]).
    Then [rocq_extra_args] is at most the stack size on the reachable L2
    states ([Pending.pending_run]), hence below [Types.stack_max], which
    bounds the ghost capacity of the loop's runs (the stack array fits in
    memory), and so fits in a tagged integer ([Progress.l2_extra]). The
    other dynamic conditions ([Safe.l2_dyn_ok]: PUSHACCMANY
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
    [Slice.compile_program_tailcall] (given [Slice.const_gd_ok] on the
    global data of the constants, [Hgdc]).

    Hypotheses on the global constants: [Hmk] ([masks_ok Σ]: no compiled
    body has a mask of unused parameters, or [Σ] has a constant constructor
    of tag 0, Denote.v), [Hcs] (the loaded global data of every constant the program
    names is related to its L1 value, [const_slots], on the linked
    code image [P], see Slice.v), [Hvb] (the code pointers of the global
    data of the constants point to instruction boundaries of the image,
    the premise of [Static.globals_vb]: closures into the code of the
    linked bodies satisfy it), [Hlk] ([Static.link_wf]: the linked bodies
    satisfy the compiler's side conditions, as [Hwf_lam] and [Hwfb] for
    the program, so that the static checks of Compile/Static.v cover
    their code). [vm_safe_full_compiled_nolink] is the statement with no
    linked body. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound Pending Dyn.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Compile Require StaticSyn Static.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect
  Ctable CtableSound.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Safe Boundary.
From VMC.Main Require Import Slice.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World0.
Import ListNotations.

Section SliceSafe.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hmk : masks_ok Σ).
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Hypothesis (Hgdc : const_gd_ok ge).

Theorem vm_safe_full_compiled gdp cap t σ T lam ρ v sp a envv x σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hlk : Static.link_wf ge)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x []) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x []))
    (Hdepth : Pending.depth_ok (pg_code P) (pg_globals P) = true)
    (Hx0 : (x <= length sp)%nat) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
have Hcc := ccode_soundness Σ wfΣ.
have Halias := ccode_alias_ok Σ wfΣ.
have [_ Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak Hcc Halias Hmk
  t σ T lam ρ v sp a envv x Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hdyn := compile_program_dyn_typed Σ wfΣ Γ ge ak Hcc Halias Hmk t σ T lam ρ v sp a envv x
  Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s -> Safe.l2_pending s.
  move=> s Hs q Hq.
  apply: (Pending.pending_run _ _ _ _ Hdepth (Pending.dinv_init _ _ _ Hdepth Hnocode erefl Hx0) _ Hs q Hq).
  move=> t1 Ht1. exact: Dyn.dyn_pam (Hdyn t1 Ht1).
exact: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc (Boundary.prog_small_int32 _ Hsmall)
          (compile_program_tailcall ge Hgdc lam) (compile_program_noinfix ge Hgdc lam) cap σ0 _ Hload Hgd Hsafe'
          Hstk Hinit Hl2 Hpend).
Qed.
*)

(** The statement before the linking of constant bodies: with no linked
    body ([ge_link ge = []]) the code image is the program's code alone. *)
Corollary vm_safe_full_compiled_nolink (Hnl : ge_link ge = []) gdp cap t σ T lam ρ v sp a envv x σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x []) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x []))
    (Hdepth : Pending.depth_ok (pg_code P) (pg_globals P) = true)
    (Hx0 : (x <= length sp)%nat) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have Hlk : Static.link_wf ge by rw /Static.link_wf Hnl.
exact: vm_safe_full_compiled Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs Hvb Hprog_acc Hwfb Hlk
  Hsmall Hload Hgd Hstk Hinit Hnocode Hdepth Hx0.
Qed.

End SliceSafe.
