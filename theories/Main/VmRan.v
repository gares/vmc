(** * The memory hypotheses of the top theorem hold of a concrete program

    [Top.vm_conv_sound] takes, for each side, a memory state [σ0] loaded
    with the program, and a run of the memory-level machine from [σ0] to a
    final state ([vr_load], [vr_run], [vr_final] of [Top.vm_ran]).
    [vm_ran_load] gives all three, with the empty snapshot [World.snap0],
    from two computations of Refine/Load.v: [load_check] (the code, the
    global data and the environment) and [run_check] (the run of the
    abstract machine). The other fields of [vm_ran] are its hypotheses.
    The run computed is one of the machine with primitive arrays
    ([ModelParrayStep.vm_step_pa]); it adopts the array literals of the
    code, which needs two more computations: the check of the literals
    ([ProgCheck.lit_check]) and an environment with no code pointer
    ([CodeBound.vb]).

    The state [σ0] and the roots [gdp] of the global data are those that
    [Load.load_mem] computes. *)
(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine CodeBound.
From VMC.Machine Require Import PrimInt.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr Load ProgCheck AdoptInv.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice ConvL3Read World Top.
From VMC.Main Require Reentry.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Spec Require Import PrimRed.
Set Warnings "already-declared-rewrite-hint-db".

Section PrimTable.
Context `{PT : prim_table}.

Section Ran.
Context {cf : checker_flags} (Σ : global_env_ext) (ge : glob_env) (D : odec).
Context {UB : univs_bounded Σ}.

Lemma store_invW_snap0 c gd lpos ak sl G :
  store_invW ge c gd lpos ak sl G (sn_W snap0) (sn_sto snap0).
Proof. by rw /store_invW /=; constructor. Qed.

(** [N] is the length of the atom table of the loaded state [σ0]. The result
    [r] represents the accumulator of the state [s'] in which the abstract
    machine halts; the final state and its global data are represented
    too, for the re-entries of the conversion test. *)
Theorem vm_ran_load Γ t lam ak acc fw stop popstop envv N fuel s' gdp σ0
    (R := mk_rside lam ak acc fw gdp stop popstop)
    (P := compile_program ge lam)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf : wf_lam #|Γ| lam)
    (Hfv : fv_loaded ge ak (sn_W snap0) lam (rel_env #|Γ|) envv)
    (Hside : side_ok ge D (ccode Σ) R)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) acc envv = true)
    (Hmem : Load.load_mem acc fw (pg_globals P) N envv = (gdp, σ0))
    (Hrun : Load.run_check fuel (pg_code P) (pg_globals P)
              (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) envv 0 nil) = Some s')
    (Hlit : ProgCheck.lit_check (pg_code P) (pg_globals P) = true)
    (Henv : CodeBound.vb (fun _ => false) envv = true)
    (Hmode : ge_univ ge = Global) :
  exists σ1 r m',
    vm_ran Σ ge D Γ t R σ0 σ1 r /\
    Repr.repr_val acc fw m' (Model.st_heap σ1) (Machine.st_accu s') r /\
    Repr.repr_state acc fw m' σ1 s' /\
    repr_gd acc fw (pg_globals P) gdp m' (Model.st_heap σ1).
Proof.
have [Hacc [Hi [Ht [Hpg Hpe]]]] := Load.load_check_ok _ _ _ _ _ Hload.
have [Hst0 [Hh0 Hside0]] := Load.run_check_ok _ _ _ _ _ Hrun.
have [Hs0 [Hg0 _]] := Load.load_state acc fw _ N envv _ _ Hpg Hpe Hmem.
have Hnc : CodeBound.nocode (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) envv 0 nil).
  by rw /CodeBound.nocode /= Henv.
have Hinv := AdoptInv.adopt_inv_run _ _ _ _ _ _ _ Hacc Hi Ht Hlit Hs0 Hg0 erefl Hnc
  (AdoptInv.load_mem_wf_ptrs _ _ _ _ _ _ _ Hpg Hpe Hmem) (Reentry.halt_safe _ _ _ _ Hst0 Hh0)
  (fun t Ht => proj2 (proj2 (Hside0 t Ht))).
have [σ1 [r [m' [[Hs [Hg HN]] [Hst [Hfin H]]]]]] := Load.load_mem_run _ _ _ fw N _ _ _ _ _ Hload Hrun Hmem Hinv.
exists σ1, r, m'; split; last by [].
split => //.
exists nil, (Values.Vint 0), envv, 0, snap0.
by split; last (split; first exact: store_invW_snap0).
Qed.

End Ran.

End PrimTable.
