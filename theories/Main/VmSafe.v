(** * The precondition of the C loop holds of a program that ran

    [Top.vm_ran] assumes that the C loop was called on the loaded program
    and returned. The loop has a precondition, [LoopCofix.vm_safe_co]: at
    every state of the run, an instruction can be executed and the stack has
    room. This file proves it on the state [σ0] that the loader builds
    ([Load.load_mem]) and that the run starts from:
    - [vm_ran_safe_open]: from a run ([Top.vm_ran]) and from the checks of
      the code ([ProgCheck.code_check], [StaticSyn.wf_branches]) and of the
      linked constants, for a term in a context [Γ] and a machine
      environment [envv] that holds the free variables and no pointer into
      the code;
    - [vm_safe_check_open]: the same for the concrete OCaml side of
      VmCheck.v, with the checks of the linker and of the loader;
    - [vm_ran_safe] and [vm_safe_check]: the same for a closed term.
    The only hypotheses that are not computations are that [Σ] is well
    formed and that the term is well typed. Test/SafeApplicable.v applies
    [vm_safe_check] and [vm_safe_check_open].

    The run is used for one thing: the lambda code of the term evaluates,
    because the run stops ([Halting.side_eval]) and the code of a well-typed
    term does not go wrong ([Progress.vm_not_wrong]). [Main.side_pre_co] then
    gives the precondition, for any initial capacity [cap] of at least 256
    words: what [rocq_interprete] makes free before it calls the loop. *)

From Stdlib Require Import List ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosedTyp.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram Link Progress.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model LoopCofix.
From VMC.Refine Require Repr Load ProgCheck.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice Main Halting ReadySwitch ConvL3Read World Top VmRan VmCheck.
From Stdlib Require Import ssreflect ssrfun ssrbool.

(** A value with no pointer into the code passes the stack check. *)
Lemma v_ok_nocode T v : CodeBound.vb (fun _ => false) v -> StackCheck.v_ok T v.
Proof.
have Hl fs : list_all value (fun v => CodeBound.vb (fun _ => false) v -> StackCheck.v_ok T v) fs ->
    forallb (CodeBound.vb (fun _ => false)) fs -> forallb (StackCheck.v_ok T) fs.
{ by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->]. }
elim/value_ind: v => //=.
- by move=> [q|] info fs IH //=; exact: Hl _ IH.
- move=> cps fs IH i /andP [Hc H]; apply/andP; split; last exact: Hl _ IH H.
  by elim: cps Hc => [|[q|] cps IHc] //=.
Qed.

Section SafeRun.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Hmk : masks_ok Σ).

Theorem vm_ran_safe_open ge D Γ t T R N envv σ0 σ1 r cap
    (P := compile_program ge (rs_lam R))
    (Hty : Σ ;;; Γ |- t : T)
    (Hran : vm_ran Σ ge D Γ t R σ0 σ1 r)
    (Hfv : fv_loaded ge (rs_ak R) [] (rs_lam R) (rel_env #|Γ|) envv)
    (Henv : CodeBound.vb (fun _ => false) envv = true)
    (Hplain : forallb (Load.plain (rs_fw R)) (pg_globals P) = true)
    (Hplaine : Load.plain (rs_fw R) envv = true)
    (Hmem : Load.load_mem (rs_acc R) (rs_fw R) (pg_globals P) N envv = (rs_gdp R, σ0))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge (rs_lam R)) (ge_const_val ge kn))
    (Hlk : Static.link_wf ge)
    (Hwfb : StaticSyn.wf_branches (rs_lam R) = true)
    (Hcode : ProgCheck.code_check (pg_code P) (pg_globals P) = true)
    (Hcap : 256 <= cap) :
  LoopCofix.vm_safe_co (pg_code P) (rs_acc R) (rs_gdp R) cap σ0.
Proof.
case: Hran => Htr Hwf _ Hside Hrun Hfin.
have [Hload [Hgd _]] := Load.load_state _ _ _ N envv _ _ Hplain Hplaine Hmem.
have [Hsmall Hstk] := ProgCheck.code_check_ok _ _ Hcode.
have Hcs := so_const_slots _ _ _ _ Hside.
have Hgdc := so_const_gd _ _ _ _ Hside.
have Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge (rs_lam R)) (rs_ak R) noslot
    (ccode Σ) [] [] by exact: store_invW_snap0.
have Hterm : exists v, Eval.eval (ccode Σ) (rel_env #|Γ|) (rs_lam R) v.
  have Hnw := vm_not_wrong Σ wfΣ (ccode_soundness Σ wfΣ) (ccode_consts Σ wfΣ) (ccode_alias_ok Σ wfΣ)
    Hmk Γ t T _ Htr Hty (vm_lambda_consts _ _ _ _ Htr).
  apply: (side_eval ge (rs_ak R) _ (rs_fw R) (ccode Σ) Hgdc _ _ _ [] (Vint 0) envv 0 [] [] _ σ0 σ1 r
    _ Hnw Hfv Hcs Hsto (so_acc _ _ _ _ Hside) (so_int32 _ _ _ _ Hside) Hload Hgd Hrun Hfin).
  by rw length_rel_env.
have Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) [] (Vint 0) envv 0 []) cap.
  by apply: (StackCheck.inv_init _ _ [] _ _ 0 cap Hstk) => //; exact: v_ok_nocode.
apply: (side_pre_co Σ wfΣ Hmk ge Hgdc Γ t (rs_lam R) (rs_ak R) _ (rs_fw R) _ cap [] (Vint 0) envv 0 []
  [] Repr.no_cells σ0 _ _ Htr Hwf Hterm Hfv Hcs Hsto Hvb (so_acc _ _ _ _ Hside) Hwfb Hlk Hsmall Hload Hgd
  Hstk Hinit _).
- by apply: wt_in_of; exists T.
- exact: (subject_is_open_term (wfΣ := wfΣ) Hty).
- by [].
- by [].
Qed.

(** The same for the environment [ge] of VmCheck.v, as
    [VmCheck.vm_ran_exec_open] and [VmCheck.vm_ran_check_open], whose
    computations are shared: [Hlink], [Hload] and [Hmem]. [ge], [P], [gdp]
    and [σ0] are variables with an equation, so that applying the theorem
    does not unfold a large program. *)
Theorem vm_safe_check_open cs ids ss M ge P Γ t T lam tab vals efuel fuel N envv gdp σ0 σ1 r
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hty : Σ ;;; Γ |- t : T)
    (Hge : ge = link_env (genv cs ids ss M Σ) tab vals) (HP : P = compile_program ge lam)
    (Hlink : link_check_on P efuel fuel (genv cs ids ss M Σ) tab vals #|Γ| lam = true)
    (Hfv : fv_loaded ge ak [] lam (rel_env #|Γ|) envv)
    (Henv : CodeBound.vb (fun _ => false) envv = true)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) envv = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N envv = (gdp, σ0))
    (Hwfb : StaticSyn.wf_branches lam = true)
    (Hcode : ProgCheck.code_check (pg_code P) (pg_globals P) = true)
    (Hran : vm_ran Σ ge (dec cs ids ss) Γ t R σ0 σ1 r) :
  forall cap, 256 <= cap -> LoopCofix.vm_safe_co (pg_code P) (accumulate_pos P) gdp cap σ0.
Proof.
subst ge; move: Hlink; rw (link_check_on_ok _ _ _ _ _ _ _ _ HP) => Hlink; subst P => cap Hcap.
have [_ [_ [_ [Hplain Hplaine]]]] := Load.load_check_ok _ _ _ _ _ Hload.
exact: (vm_ran_safe_open _ (dec cs ids ss) Γ t T R N envv σ0 σ1 r cap Hty Hran Hfv Henv Hplain Hplaine Hmem
  (link_check_vb _ _ _ _ _ _ _ Hlink) (link_check_link_wf _ _ _ _ _ _ _ Hlink) Hwfb Hcode Hcap).
Qed.

(** The two theorems for a closed term: the machine environment is the
    integer 0. *)
Corollary vm_ran_safe ge D t T R N σ0 σ1 r cap
    (P := compile_program ge (rs_lam R))
    (Hty : Σ ;;; [] |- t : T)
    (Hran : vm_ran Σ ge D [] t R σ0 σ1 r)
    (Hplain : forallb (Load.plain (rs_fw R)) (pg_globals P) = true)
    (Hmem : Load.load_mem (rs_acc R) (rs_fw R) (pg_globals P) N (Vint 0) = (rs_gdp R, σ0))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge (rs_lam R)) (ge_const_val ge kn))
    (Hlk : Static.link_wf ge)
    (Hwfb : StaticSyn.wf_branches (rs_lam R) = true)
    (Hcode : ProgCheck.code_check (pg_code P) (pg_globals P) = true)
    (Hcap : 256 <= cap) :
  LoopCofix.vm_safe_co (pg_code P) (rs_acc R) (rs_gdp R) cap σ0.
Proof.
exact: (vm_ran_safe_open ge D [] t T R N (Vint 0) σ0 σ1 r cap Hty Hran
  (fv_loaded_closed _ _ _ _ _ (vr_wf _ _ _ _ _ _ _ _ _ Hran)) erefl Hplain erefl Hmem Hvb Hlk Hwfb Hcode Hcap).
Qed.

Corollary vm_safe_check cs ids ss M ge P t T lam tab vals efuel fuel N gdp σ0 σ1 r
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hty : Σ ;;; [] |- t : T)
    (Hge : ge = link_env (genv cs ids ss M Σ) tab vals) (HP : P = compile_program ge lam)
    (Hlink : link_check_on P efuel fuel (genv cs ids ss M Σ) tab vals 0 lam = true)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) (Vint 0) = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N (Vint 0) = (gdp, σ0))
    (Hwfb : StaticSyn.wf_branches lam = true)
    (Hcode : ProgCheck.code_check (pg_code P) (pg_globals P) = true)
    (Hran : vm_ran Σ ge (dec cs ids ss) [] t R σ0 σ1 r) :
  forall cap, 256 <= cap -> LoopCofix.vm_safe_co (pg_code P) (accumulate_pos P) gdp cap σ0.
Proof.
exact: (vm_safe_check_open cs ids ss M ge P [] t T lam tab vals efuel fuel N (Vint 0) gdp σ0 σ1 r Hty Hge HP
  Hlink (fv_loaded_closed _ _ _ _ _ (link_check_on_wf _ _ _ _ _ _ _ _ Hlink)) erefl Hload Hmem Hwfb Hcode Hran).
Qed.
End SafeRun.
