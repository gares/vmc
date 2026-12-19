(** * The memory hypotheses of the top theorem hold of a concrete program

    [Top.vm_conv_sound] takes, for each side, a memory state [σ0] loaded
    with the program, and a run of the memory-level machine from [σ0] to a
    final state ([vr_load], [vr_run], [vr_final] of [Top.vm_ran]).
    [vm_ran_load] gives all three, with the empty snapshot [World.snap0],
    from two computations of Refine/Load.v: [load_check] (the code, the
    global data and the environment) and [run_check] (the run of the
    abstract machine). The other fields of [vm_ran] are its hypotheses.

    The word [rs_gdp] of the global data comes with the memory state: the
    side is known up to it, and [side_ok], which does not mention it, is
    asked for every choice. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Load.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice ConvL3Read World Top.
From Stdlib Require Import ssreflect ssrfun ssrbool.

Section VmRan.
Context {cf : checker_flags} (Σ : global_env_ext) (ge : glob_env) (D : odec).

Lemma store_invW_snap0 c gd lpos ak sl G :
  store_invW ge c gd lpos ak sl G (sn_W snap0) (sn_sto snap0).
Proof. by rw /store_invW /=; constructor. Qed.

(** [N] is the length of the atom table of the loaded state. The result
    [r] represents the accumulator of the state [s'] in which the abstract
    machine halts; the final state and its global data are represented
    too, for the re-entries of the conversion test. *)
Theorem vm_ran_load Γ t lam ak acc fw stop popstop envv N fuel s'
    (R := fun gdp => mk_rside lam ak acc fw gdp stop popstop)
    (P := compile_program ge lam)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf : wf_lam #|Γ| lam)
    (Hfv : fv_loaded ge ak (sn_W snap0) lam (rel_env #|Γ|) envv)
    (Hside : forall gdp, side_ok ge D (ccode Σ) (R gdp))
    (Hfw : forall k, exists z, fw k = Model.WInt z)
    (Hload : Load.load_check (pg_code P) (pg_globals P) acc envv = true)
    (Hrun : Load.run_check fuel (pg_code P) (pg_globals P)
              (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) envv 0 nil) = Some s') :
  exists gdp σ0 σ1 r m',
    vm_ran Σ ge D Γ t (R gdp) σ0 σ1 r /\
    Load.atbl_size acc fw gdp N (Model.st_heap σ0) /\
    Repr.repr_val acc fw m' (Model.st_heap σ1) (Machine.st_accu s') r /\
    Repr.repr_state acc fw m' σ1 s' /\
    repr_gd acc fw (pg_globals P) gdp m' (Model.st_heap σ1).
Proof.
have [gdp [σ0 [σ1 [r [m' [[Hs [Hg HN]] [Hst [Hfin H]]]]]]]] := Load.load_run _ _ _ fw N _ _ _ Hfw Hload Hrun.
exists gdp, σ0, σ1, r, m'; split; last by split.
split => //; exists nil, (Values.Vint 0), envv, 0, snap0.
by split; last (split; first exact: store_invW_snap0).
Qed.

End VmRan.
