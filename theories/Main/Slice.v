(** * The slice theorem: from an L3 run (the C interpreter) to PCUIC

    A well-typed, primitive-free term [t] (under a substitution [σ], as in
    [eval_sound]) is translated to the lambda IR and optimised as the VM
    does ([vm_lambda_of_term]: [lambda_of_term], then the pre-built values
    and [Genlambda.optimize], Lambda/Optimize.v; L1),
    compiled ([compile_program], L2 bytecode) and loaded in an L3 state
    [σ0] representing the initial L2 state. If the interpreter returns a
    word [r], i.e. an L3 run [rtc (vstep prog) σ0 σ1] reaches a state that
    is [final] with result [r] (exactly the postcondition of
    [rocq_interprete_slice] in c/src/vm_loop.c), then

    - L2 runs from the initial state to STOP, with an accumulator [w]
      represented by [r];
    - [w] is related by [vrel] to the L1 value [v] of the term;
    - [t] reduces in PCUIC to a term [t'] denoted by [v].

    Composition:
    - L1 → L2 ([compile_program_correct_typed], Compile/SimTyped.v): the
      compiled program reaches STOP with [vrel v w], and L2 is safe (every
      reachable state steps). The latter discharges the L2-safety premise
      of the L3 → L2 refinement.
    - L3 → L2 ([vm_run_refine], Refine/SimExt.v): the L3 run is matched by
      an L2 run to a halted state whose accumulator is represented by [r].
    - L2 determinism ([star_halt_det], Compile/SimProgram.v): the two L2
      runs end in the same halted state, so [r] represents [w].
    - L1 → L0 ([eval_sound_otr], Lambda/Denote.v, with [vm_lambda_otr],
      Lambda/OptimizeCorrect.v: the optimised code is code for [t]).

    ** The L3 step relation is a parameter

    [slice_gen] is stated for any L3 step relation [vstep] whose runs refine
    L2 runs ([runs_refine], the shape of [vm_run_refine]).
    [slice_theorem] instantiates it with [Model.vm_step] (the handlers of
    the slice and [handler_x], plus collections). [vm_step] has no handler
    yet for MAKESWITCHBLOCK, BRANCH, ENSURESTACKCAPACITY and PUSHENVACCMANY,
    which the compiler emits (BRANCH and MAKESWITCHBLOCK for matches,
    ENSURESTACKCAPACITY for large stack frames). For programs containing
    them an L3 run of [vm_step] stops before such an opcode and never
    reaches [final] at a later STOP: [slice_theorem] remains true, but it is
    only informative for programs that avoid them. Once [vm_step_full]
    (Model.v) and its refinement lemma exist, [slice_gen] is re-instantiated
    with them, with no change to this proof.

    ** Hypotheses (all explicit) and what discharges them

    - [wf Σ], [Htyped : Σ ;;; Γ |- subst σ 0 t : T],
      [Hsubst : Forall2 (denote Σ) ρ σ]:
      as in [eval_sound]; the VM relies on well-typedness (a match
      dispatches on the tag alone). Part of the main theorem's statement.
    - [Htrans : vm_lambda_of_term Σ t = Some lam]: the translation succeeds
      and [lam] is the optimised code the VM compiles. It is defined on
      the fragment described at the head of Lambda/Translate.v and returns
      [None] elsewhere (primitives, matches with a let-in in the context of
      a branch or of the predicate, ...), so it implies the fragment (in
      particular primitive-freeness).
    - [Hwf_lam : wf_lam #|ρ| lam] (Compile/SimCompile.v): the compiler's own side
      conditions (immediate constant tags, sizes that fit the operands of
      SWITCH, scoping). A hypothesis of every compiler theorem;
      discharged later from the well-formedness of the inductive
      declarations in [Σ] and the translation. (Rocq 9.3.0's PUSHACCMANY
      also required that no [Llet] has a variable as its definition; the
      target, Rocq 9.3.1, and so the verified C, have the upstream fix,
      rocq-prover/rocq PR #22931, see c/DISCREPANCIES.md row 137.)
    - [Hterm : eval ρ lam v] (L1 termination): the simulation is forward
      (L1 evaluation ⇒ L2 run), so the L1 value must exist. Discharged
      later either by the converse simulation (an L2 run to STOP comes from
      an L1 evaluation; done in Compile/SimBack.v), or from normalization of well-typed terms
      (MetaRocq's normalization assumption) together with an L1 progress
      lemma (a well-typed translated term does not get stuck).
    - [Hfv : fv_loaded lam ρ envv]: the free variables of the program ([pg_fv]) are in the fields
      of [rocq_env] from field 2, related to the environment [ρ]. This is
      the calling convention of compiled code ([Vmbytegen.compile]); it is
      vacuous for closed terms ([slice_closed]).
    - [Hload : repr_state σ0 (mkState (Cpos 0) sp a envv x [])]: the L3
      loading of the program: pc at 0, and stack, accumulator, environment
      and extra arguments representing the L2 ones. This is what the caller
      of the interpreter sets up (rocq_interprete's prologue in the VM).
    - [Hrun : rtc (vstep prog) σ0 σ1] and [Hfinal : final prog σ1 r]: the
      postcondition of [rocq_interprete_slice] (c/src/vm_loop.c), with
      [prog = vl_prog L0].
    - [Hrefine : runs_refine vstep prog gd] ([slice_gen] only): the
      refinement lemma of the step relation; [vm_step_runs_refine] for
      [vm_step].
    - For [vm_step] ([slice_theorem]), the hypotheses of Refine/Sim.v:
      [Hprog_acc : prog_acc prog] (some position [acc_pc] of the loaded bytecode holds
      ACCUMULATE: the static [accumulate] code, which L3 does not
      distinguish; to be removed when Model.v represents it) and
      [Hprog_int32 : prog_int32 prog] (every word is an int32). At the C
      level [prog_int32] holds for [vl_prog L0], whose words are stored in
      an [int i32] array (Repr/Types.v); for [pg_code P] it is a check on
      the concrete program (operands and label offsets fit in 32 bits).

    The atom-key map [ak] (of [vrel]), the foreign-word map [fw] and
    [acc_pc] (of [repr_val]) are free parameters.

    ** Global constants: the linked code image

    [P := compile_program ge lam] is the code image the interpreter runs:
    the program's code at position 0, followed by the code of the bodies
    of the constants the linker loads ([ge_link ge], Bytegen.v's
    [image_segments], as [Vmsymtable.slot_for_getglobal] runs them), with
    one global data table. [Hcs] ([const_slots], the loader
    hypothesis: the global data slot of a defined constant holds a value
    [vrel]-related to the L1 value of its body, that of a constant without
    body its accumulator) is stated on this image, so it can hold for
    constants whose value points into their own code (a closure): with
    [ge_link ge = []] the image is the program alone, where it holds only
    for values with no code pointer. [Hgdc] ([const_gd_ok]) asks that the
    field 1 of these values is not OCaml data, which holds of the values of
    the VM, fixpoints ([Vinfix]) included.

    ** The C link

    RefinedC proves the C dispatch loop [rocq_interprete_slice] against its
    specification (c/src/proofs/vm_loop/generated_proof_rocq_interprete_slice.v),
    but the RefinedC project ([vmc.c.src.vm_loop]) depends on this library
    ([VMC]), so that lemma cannot be
    imported here. The link is therefore stated at the level of the
    postcondition: [Hrun] and [Hfinal] are two of its pure conjuncts
    ([{rtc (vm_step_pi (vl_prog L0) acc0 (vl_gdp L0)) σ0 σ1}],
    [{final (vl_prog L0) σ1 a}]), and the result [a] is the word [r]: the
    loop's run is a [ModelInt63.vm_step_pi] run, the run of
    [slice_theorem_co].
    Calling the function also needs its precondition [ModelInt63.vm_safe_pi
    (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) σ0] (Repr/ModelInt63.v,
    Repr/LoopInt63.v: L3 progress within [loop_ops_pi], stack capacity,
    [c_ok_pi]); that is a hypothesis of the C function, not of this
    theorem, discharged from L2 safety by Refine/SimInt63.v's
    [vm_safe_pi_of_l2] (Main/SliceSafe.v's [vm_safe_pi_compiled]). The
    precondition [vm_safe_full] of the machine without cofixpoints
    (Repr/Loop.v) implies it ([LoopInt63.vm_safe_full_pi]), and the
    loop's run is then also a run of [vm_step_full]
    ([LoopInt63.reach_pi_full]), the run of [slice_theorem_full]. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICReduction PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Compile Require SimBack.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect
  CtableSound.
From VMC.Machine Require Opcodes Dyn.
From VMC.Repr Require Model ModelCofix ModelInt63.
From VMC.Refine Require Repr.
From VMC.Refine Require Sim SimExt SimSwitch SimFull SimCofix SimInt63.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** A run from a halted state stays there. *)
Lemma star_from_halt c gd s s' :
  star c gd s s' -> step_rel c gd s (Halt s) -> s' = s.
Proof.
case=> [//|s0 s2 s3 Hst _] Hh.
by have := step_rel_det _ _ _ _ _ Hst Hh.
Qed.

(** The values the linker puts in the global data slots of constants
    ([ge_const_val]) are, like the other global data, not blocks with a
    foreign field 1 (Refine/'s [gd_tailcall]): the fields of the values of
    the VM are values, only those of the atoms are OCaml data. The value of
    a constant may be a fixpoint, a pointer into a block of mutually
    recursive closures ([Vinfix]). *)
Definition const_gd_ok (ge : glob_env) : Prop :=
  forall kn k, field (ge_const_val ge kn) 1 <> Some (Vforeign k).

(** ** ACCUMULATE in the runs of compiled code

    The L2–L3 refinement of ACCUMULATE (Refine/Sim.v) assumes
    [Dyn.accu_env_ok] of its environment: a cell of the store, or an
    immutable accumulator whose atom is not a cofixpoint atom. In a run
    of compiled code the environment of ACCUMULATE is the accumulator
    being applied, which the simulation relates to an L1 accumulator
    ([Sim.vr_accu]: the atom is not a cofixpoint atom,
    [Sim.arelW_not_cofix]) or to a cofixpoint ([Sim.vr_cofix]: a cell;
    [Sim.snapW]: never ACCUMULATE's environment, it is its result).
    The runs of the simulation ([Dyn.gstar]) meet it: it is a case of
    [Dyn.dyn] ([Sim.vrel_accu_env_ok]).

    For a run that halts, every state of the run is a state of the
    simulation ([accu_ok_of_halt]). Without L1 termination, from L1
    progress ([~ SimBack.wrong]): a run to an ACCUMULATE that fails the
    condition ([SimBack.bad]) is a finished run for the converse
    simulation ([SimBack.final]), so L1 evaluates, and the run of the
    simulation, which passes through the same state, meets [Dyn.dyn]
    there ([accu_ok_of_not_bad], [not_bad_of_dyn]).

    The statements below ([_accu_ok]) say it for each kind of run of
    this directory, with the hypotheses of the simulation of that run. *)

(** [Sim.accu_ok] from [Dyn.dyn], whose ACCUMULATE condition is
    [Dyn.accu_env_ok]. *)
Lemma accu_ok_of_dyn c gd s0 :
  (forall s, star c gd s0 s -> Dyn.dyn c s) -> VMC.Refine.Sim.accu_ok c gd s0.
Proof. by move=> H s Hs p Hd; exact: (H s Hs _ _ Hd). Qed.

(** A run of the simulation that halts. *)
Lemma accu_ok_of_halt {off} c gd s0 sf :
  Dyn.gstar (off:=off) c gd s0 sf -> step_rel c gd sf (Halt sf) -> VMC.Refine.Sim.accu_ok c gd s0.
Proof. by move=> Hs Hh; apply: accu_ok_of_dyn; exact: Dyn.gstar_halt_dyn Hs Hh. Qed.

(** A run that never reaches an ACCUMULATE failing the condition
    ([SimBack.bad]). *)
Lemma accu_ok_of_not_bad c gd s0 :
  (forall s, star c gd s0 s -> ~ SimBack.bad c s) -> VMC.Refine.Sim.accu_ok c gd s0.
Proof.
move=> H s Hs p Hd.
case: (SimBack.accu_env_ok_dec (st_env s)) => // Hn.
by case: (H s Hs); exists p.
Qed.

(** A state reached by a run that the simulation also reaches, and from
    which every state meets [Dyn.dyn], is not [bad]. *)
Lemma not_bad_of_dyn c gd s0 s :
  (forall s', star c gd s0 s' -> Dyn.dyn c s') -> star c gd s0 s -> ~ SimBack.bad c s.
Proof. by move=> H Hs; apply: SimBack.dyn_not_bad; exact: H. Qed.

Section AccuOk.
Variables (ge : glob_env) (lam : lambda) (ak : nat -> nat) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.

(** The run need not terminate: it is enough that L1 does not go wrong
    ([SimBack.wrong]), as in [SimBack.compile_program_terminates]. *)
Lemma compile_program_accu_ok_nw ρ sp a envv x W sto :
  wf_lam #|ρ| lam -> ~ SimBack.wrong G noslot ρ lam -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W sto ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  VMC.Refine.Sim.accu_ok (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
Proof.
(* A run to a [bad] state is a finished run ([SimBack.final]): then L1
   evaluates, and the run of the simulation meets [Dyn.dyn] everywhere. *)
move=> Hwf Hnw Hρ P Hcs Hσ HFV.
apply: accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := SimBack.compile_program_terminates ge lam ak G ρ sp a envv x s W sto Hwf Hnw Hρ Hcs Hσ
  HFV Hs (SimBack.final_bad _ _ _ Hb).
exact: (not_bad_of_dyn _ _ _ _
  (compile_program_dyn ge lam ak G ρ v sp a envv x W sto Hwf Hv Hρ Hcs Hσ HFV) Hs Hb).
Qed.

Lemma compile_program_accu_ok ρ v sp a envv x W sto :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W sto ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  VMC.Refine.Sim.accu_ok (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
Proof.
move=> Hwf Hok; exact: compile_program_accu_ok_nw Hwf ((SimBack.eval_ok_not_wrong G).1 _ _ _ Hok).
Qed.

End AccuOk.

Section Slice.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v),
    in which the proofs type the reducts of the term. *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).
Local Abbreviation eval := (eval (ccode Σ)).

(** ** Refinement of L3 runs, for a step relation [vstep]

    The shape of [SimExt.vm_run_refine], [SimSwitch.vm_run_full_refine]
    and [SimCofix.vm_run_co_refine]: an L3 run from a state representing
    an L2 state [s] for a location map [m], ending in a [final] state
    with result [r], is matched by an L2 run from [s] to a halted state
    [s'], which the final L3 state represents for a location map [m']
    (the cells of the store of [s'] included, [Repr.rs_store]) and whose
    accumulator [r] represents; provided L2 is safe from [s] and every
    ACCUMULATE of the run meets [Dyn.accu_env_ok].

    [ld m h] is what the step relation needs of the heap besides
    [repr_state], kept along the run: nothing for [vm_step], the loaded
    global data ([repr_gd]) for [vm_step_full] and [vm_step_co]. *)
Definition runs_refine (ld : Repr.locmap -> mheap -> Prop)
    (vstep : list Z -> Model.state -> Model.state -> Prop)
    (prog : code) (gd : list Values.value) : Prop :=
  forall m σ0 σ1 s r,
    Repr.repr_state acc_pc fw m σ0 s -> ld m (Model.st_heap σ0) ->
    relations.rtc (vstep prog) σ0 σ1 ->
    Model.final prog σ1 r -> Sim.safe prog gd s -> Sim.accu_ok prog gd s ->
    exists s' m', star prog gd s s' /\ step_rel prog gd s' (Halt s') /\
      Repr.repr_state acc_pc fw m' σ1 s' /\ ld m' (Model.st_heap σ1) /\
      Repr.repr_val acc_pc fw m' (Model.st_heap σ1) (st_accu s') r.

(** ** Named hypotheses *)

(** The calling convention of compiled code: the free variables [pg_fv]
    of the program are in the fields of [rocq_env] from field 2, related to
    the L1 environment [ρ], in the world [W] of the store the run starts
    with. *)
Definition fv_loaded (W : world) (lam : lambda) (ρ : list Eval.value) (envv : Values.value) : Prop :=
  let P := compile_program ge lam in
  forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
    exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
      vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0.

(** The hypotheses of Refine/Sim.v on the loaded bytecode. *)
Definition prog_acc (prog : list Z) : Prop :=
  Model.operand prog acc_pc = Some (Z.of_nat (Opcodes.opcode_number Opcodes.ACCUMULATE)).
Definition prog_int32 (prog : list Z) : Prop :=
  Forall (fun w => (- 2 ^ 31 <= w < 2 ^ 31)%Z) prog.

(** ** The slice theorem, for any L3 step relation whose runs refine L2

    The run starts with a store [sto] of cofixpoint cells, which the
    world [W] describes ([Hsto]) and the location map [m] places in the
    heap ([Hload]); [W = []], [sto = []] and [m = Repr.no_cells] for a
    machine that starts with no cell. It ends in a world [W'] that
    extends [W], with the store of [s'] and a location map [m']. *)
Theorem slice_gen (ld : Repr.locmap -> mheap -> Prop)
    (vstep : list Z -> Model.state -> Model.state -> Prop)
    t σ T lam ρ v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hrefine : runs_refine ld vstep (pg_code P) (pg_globals P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hld : ld m (Model.st_heap σ0))
    (Hrun : relations.rtc (vstep (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ ld m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have Hcc := @ccode_soundness PT _ Σ wfΣ.
have Halias := @ccode_alias_ok PT _ Σ wfΣ.
pose proof (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Htyped) as HtypedX.
have [[W' [w [s2 [HW [Hs2 [Hvw [Hsto2 [Ew Hh2]]]]]]]] Hsafe] :=
  compile_program_correct_typed Σ wfΣ Γ ge ak
  Hcc Halias Hmk HPT (MB := MB) (SR := SR) (CB := CB) (UB := UB) (GG := GG) t σ T lam ρ v sp a envv x W sto Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hsto Hfv.
have Hsafe' : Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hok := eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT (MB := MB) (SR := SR) (CB := CB) _ _ _ _ _ _ Hterm
  (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans) Hsubst HtypedX.
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok
  (denote_cur_inst Σ _ _ Hsubst) Hcs Hsto Hfv.
have [s3 [m' [Hs3 [Hh3 [Hr3 [Hld3 Hv3]]]]]] := Hrefine _ _ _ _ _ Hload Hld Hrun Hfinal Hsafe' Hacc.
have E : s2 = s3.
  exact: star_from_halt (star_halt_det _ _ _ _ _ Hs3 Hs2 Hh2) Hh3.
subst s3.
have [t' [Hred Hden]] :=
  eval_sound_otr Σ wfΣ Γ Hcc Hmk HPT (MB := MB) (SR := SR) (CB := CB) ρ lam v t σ T Hterm
    (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans) Hsubst HtypedX.
subst w; exists W', m', s2, (st_accu s2), t'.
by do 10 (split => //).
Qed.

(** ** Instance: the L3 interpreter [Model.vm_step] *)

Lemma vm_step_runs_refine (prog : code) gd :
  prog_acc prog -> prog_int32 prog -> runs_refine (fun _ _ => True) Model.vm_step prog gd.
Proof.
move=> Hacc H32 m σ0 σ1 s r Hr _ Hrun Hfin Hsafe Hok.
have [s' [m' [Hs [Hh [Hr' Hv]]]]] :=
  SimExt.vm_run_refine prog gd acc_pc fw Hacc H32 σ0 σ1 s r Hr Hrun (VMC.Refine.Sim.adopt_free_any _ _ _) Hfin Hsafe Hok.
by exists s', m'.
Qed.

(** The slice theorem, for runs of [vm_step]. *)
Theorem slice_theorem t σ T lam ρ v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hrun : relations.rtc (Model.vm_step (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have [W' [m' [s' [w [t' [HW [Hs [Hh [Ew [Hr [_ H]]]]]]]]]]] :=
  slice_gen (fun _ _ => True) Model.vm_step t σ T lam ρ v sp a envv x W sto m σ0 σ1 r
    Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs Hsto
    (vm_step_runs_refine _ _ Hprog_acc Hprog_int32) Hload I Hrun Hfinal.
by exists W', m', s', w, t'.
Qed.

(** ** Closed terms

    With the empty environment the compiled program has no free variables
    ([compile_lam_scope] with bound 0), so [Hfv] holds whatever [rocq_env]
    is. *)
Lemma fv_loaded_closed W lam envv : wf_lam 0 lam -> fv_loaded W lam [] envv.
Proof.
move=> Hwf P q j; rw /P /compile_program /compile.
case Ecl: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [code0 st] /=.
case: to_memory => [code relocs] /= Hq; exfalso.
have := compile_lam_scope ge empty_comp_env lam 0 [Kstop] init_cstate code0 st 0 ge_global_eq Hwf Ecl
  ltac:(by []).
have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
by move=> /Forall_forall /(_ _ Hin) /=; lia.
Qed.

(** The world only grows: the free variables stay loaded. *)
Lemma fv_loaded_mono W W' lam ρ envv : wle W W' -> fv_loaded W lam ρ envv -> fv_loaded W' lam ρ envv.
Proof.
move=> HW H P q j Hq; have [v0 [w0 [H1 [H2 H3]]]] := H q j Hq; exists v0, w0; do 2 (split => //).
exact: vrelW_mono HW H3.
Qed.

Corollary slice_closed t T lam v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hterm : eval [] lam v)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hrun : relations.rtc (Model.vm_step (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have Htyped' : Σ ;;; Γ |- subst [] 0 t : T by rw subst_empty.
have := slice_theorem t [] T lam [] v sp a envv x W sto m σ0 σ1 r Htrans (Forall2_nil _) Htyped'
  Hwf_lam Hterm (fv_loaded_closed W lam envv Hwf_lam) Hcs Hsto Hprog_acc Hprog_int32 Hload Hrun
  Hfinal.
by rw subst_empty.
Qed.

(** ** The full L3 machine [Model.vm_step_full] and the machine with
    cofixpoints [ModelCofix.vm_step_co]

    [vm_step_full prog acc gdp] adds MAKESWITCHBLOCK, BRANCH,
    PUSHENVACCMANY and ENSURESTACKCAPACITY ([handler_y]) to [vm_step];
    [vm_step_co prog acc gdp] adds to it the cofixpoint handlers
    ([handler_z]: CLOSURECOFIX, SETFIELD, MAKESWITCHBLOCK and PROJ on a
    cofixpoint accumulator). Both take two words the L3 state does not
    hold: [acc], the code pointer of the static [accumulate] code,
    instantiated with [acc_pc] (the position that represents
    [Caccumulate], see [prog_acc]); and [gdp], the roots
    ([rocq_global_data], [rocq_atom_tbl]), a free parameter.

    [ModelInt63.vm_step_pi prog acc gdp] adds to [vm_step_co] the handlers
    of the operations on primitive integers ([handler_i]).

    A run of [vm_step_full] is a run of [vm_step_co]
    ([ModelCofix.rtc_vm_step_full_co]), which is a run of [vm_step_pi]
    ([ModelInt63.rtc_vm_step_co_pi]): the theorems are proved for
    [vm_step_pi] ([slice_theorem_co], which keeps its name), the machine
    of the C loop [rocq_interprete_slice] (its postcondition gives a run
    of [vm_step_pi]), and stated again for [vm_step_full]
    ([slice_theorem_full]), the runs of the loop under the precondition
    [vm_safe_full] of the machine without cofixpoints
    ([LoopInt63.reach_pi_full]). A run of [vm_step_full] to [final] never
    builds nor forces a cofixpoint (it would stop at the instruction),
    but it may start with a store of cells and apply their
    accumulators.

    Their run refinements ([SimSwitch.vm_run_full_refine],
    [SimCofix.vm_run_co_refine], [SimInt63.vm_run_pi_refine]) have two hypotheses besides those of
    [vm_step]:
    - [repr_gd m h]: [gdp] points to a block representing the global data
      [pg_globals P], for the location map [m] of the state. It is stated
      on the initial heap ([Hgd], part of the L3 loading, like [Hload])
      and carried along runs with the location map (the [ld] of
      [runs_refine]).
    - [gd_tailcall]: field 1 of a global datum is never a foreign value;
      it holds for every compiled program ([compile_program_tailcall]). *)

(** [gd_tailcall] for compiled programs: a global datum is an
    [annot_switch] record, whose field 1 is an integer, an integer, the
    accumulator of a sort or an inductive type, whose field 1 is its info
    word [Val_int(2)], or a pre-built block, whose fields are integers or
    blocks. *)
Lemma globals_tailcall relocs i a k :
  nth_error (globals ge relocs) i = Some a -> field a 1 <> Some (Vforeign k).
Proof.
rw /globals nth_error_map.
have Hv c : Some (Emit.value_of_sconst c) <> Some (Vforeign k).
  by case: c => [t|tag args|ui] //=; rw /Emit.block_val; case: Nat.ltb.
case: nth_error => [[ann|[t|s|ind|v|ui|uu|bs]|kn|o]|] //= [<-] //.
2: by case: bs => [|c1 [|c bs]] //= E; exact: Hv c E.
case: v => [t|tag args|ui] //=; rw /Emit.block_val; case: Nat.ltb => /=.
- by case: args => [|c1 [|c args]] //= E; exact: Hv c E.
- by case: args => [|c args] //= E; exact: Hv c E.
Qed.

Lemma compile_program_tailcall lam i a k :
  nth_error (pg_globals (compile_program ge lam)) i = Some a -> field a 1 <> Some (Vforeign k).
Proof. rw /compile_program. case: to_memory => code relocs /=. exact: globals_tailcall. Qed.

(** The code image of a compiled program has the ACCUMULATE that
    [prog_acc] asks for: the last word of [Emit.static_code]. *)
Lemma compile_program_acc lam (P := compile_program ge lam) :
  Model.operand (pg_code P) (accumulate_pos P) =
    Some (Z.of_nat (Opcodes.opcode_number Opcodes.ACCUMULATE)).
Proof.
rw /P /accumulate_pos /compile_program. case: to_memory => code relocs /=.
rw /static_code 2!app_assoc; move: ((code ++ _) ++ _) => {}code.
rw -(VMC.Refine.Sim.fetch_operand (Machine.plain_code (code ++ _))) /Machine.fetch length_app /=.
case: Z.ltb_spec => ?; first lia.
have -> : Z.to_nat (Z.of_nat (length code + 1) - 1) = length code by lia.
by rw nth_error_app2 // Nat.sub_diag.
Qed.

(** [rocq_global_data] represents [gd] (SimSwitch.v), for the location
    map [m]. *)
Definition repr_gd (gd : list Values.value) (gdp : Model.iroots) (m : Repr.locmap) h : Prop :=
  SimSwitch.repr_gd gd acc_pc fw gdp m h.

Lemma vm_step_pi_runs_refine (prog : code) gd gdp :
  prog_acc prog -> prog_int32 prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  runs_refine (repr_gd gd gdp) (fun prog => ModelInt63.vm_step_pi prog acc_pc gdp) prog gd.
Proof.
move=> Hacc H32 Htc m σ0 σ1 s r Hr Hgd Hrun Hfin Hsafe Hok.
have [s' [m' [Hs [Hr' Hgd']]]] :=
  SimInt63.vm_star_pi_refine prog gd acc_pc fw gdp Hacc H32 Htc σ0 σ1 s Hr Hgd Hrun (VMC.Refine.Sim.adopt_free_any _ _ _) Hsafe Hok.
have [Hh Hv] := VMC.Refine.Sim.final_refine prog gd acc_pc fw Hacc _ _ _ Hr' Hfin.
by exists s', m'.
Qed.

Lemma vm_step_full_runs_refine (prog : code) gd gdp :
  prog_acc prog -> prog_int32 prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  runs_refine (repr_gd gd gdp) (fun prog => Model.vm_step_full prog acc_pc gdp) prog gd.
Proof.
move=> Hacc H32 Htc m σ0 σ1 s r Hr Hgd Hrun.
exact: (vm_step_pi_runs_refine prog gd gdp Hacc H32 Htc m σ0 σ1 s r Hr Hgd
  (ModelInt63.rtc_vm_step_co_pi _ _ _ _ _ (ModelCofix.rtc_vm_step_full_co _ _ _ _ _ Hrun))).
Qed.

(** The slice theorem for the machine with cofixpoints and primitive
    integers [vm_step_pi] (it contains [vm_step_co]), the
    postcondition of the C loop [rocq_interprete_slice]: it covers every
    opcode the compiler emits for the fragment, cofixpoints included. Besides the hypotheses of [slice_theorem]: [Hgd], the global
    data are loaded at [gdp] in the initial heap. The conclusion gives
    the world [W'], the location map [m'] and the store (of [s']) the run
    ends with: the final heap holds the cells of the store ([Repr.rs_store]
    of the [repr_state]) and still loads the global data. *)
Theorem slice_theorem_co gdp t σ T lam ρ v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelInt63.vm_step_pi (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
exact: (slice_gen (repr_gd (pg_globals P) gdp) (fun prog => ModelInt63.vm_step_pi prog acc_pc gdp)
  t σ T lam ρ v sp a envv x W sto m σ0 σ1 r Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs Hsto
  (vm_step_pi_runs_refine _ _ gdp Hprog_acc Hprog_int32 (compile_program_tailcall lam))
  Hload Hgd Hrun Hfinal).
Qed.

(** The same for the runs of [vm_step_full], the machine without the
    cofixpoint handlers: the runs of the C loop [rocq_interprete_slice]
    (c/src/vm_loop.c) started under [vm_safe_full]
    ([LoopInt63.reach_pi_full]). *)
Theorem slice_theorem_full gdp t σ T lam ρ v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
exact: (slice_theorem_co gdp t σ T lam ρ v sp a envv x W sto m σ0 σ1 r Htrans Hsubst Htyped
  Hwf_lam Hterm Hfv Hcs Hsto Hprog_acc Hprog_int32 Hload Hgd
  (ModelInt63.rtc_vm_step_co_pi _ _ _ _ _ (ModelCofix.rtc_vm_step_full_co _ _ _ _ _ Hrun)) Hfinal).
Qed.

Corollary slice_closed_co gdp t T lam v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hterm : eval [] lam v)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelInt63.vm_step_pi (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have Htyped' : Σ ;;; Γ |- subst [] 0 t : T by rw subst_empty.
have := slice_theorem_co gdp t [] T lam [] v sp a envv x W sto m σ0 σ1 r Htrans (Forall2_nil _)
  Htyped' Hwf_lam Hterm (fv_loaded_closed W lam envv Hwf_lam) Hcs Hsto Hprog_acc Hprog_int32 Hload
  Hgd Hrun Hfinal.
by rw subst_empty.
Qed.

Corollary slice_closed_full gdp t T lam v sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hterm : eval [] lam v)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists W' m' s' w t',
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
exact: (slice_closed_co gdp t T lam v sp a envv x W sto m σ0 σ1 r Htrans Htyped Hwf_lam Hterm
  Hprog_acc Hprog_int32 Hcs Hsto Hload Hgd (ModelInt63.rtc_vm_step_co_pi _ _ _ _ _ (ModelCofix.rtc_vm_step_full_co _ _ _ _ _ Hrun)) Hfinal).
Qed.

End Slice.

(** ** Snapshots

    What comes with a heap [h] so that its words can be read as values of
    the lambda language and run again: a world, a store and a location
    map ([snap], Main/World.v) such that the store satisfies the
    invariant of the world ([si_sto], for the function slots [sl] of the
    relation, see [Sim.vr_slot]), the heap holds the cells of the store
    ([si_cells]), the global data slots of the constants are related to
    their values in the world ([si_consts], the linking hypothesis
    [const_slotsW]: it holds in the world of the store the first run
    starts with, hence in the larger ones) and the heap loads the global
    data ([si_gd]). The state a run stops in gives one
    ([snap_inv_final]). *)
Section Snap.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word) (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variables (lam : lambda) (gdp : Model.iroots).

Record snap_inv (sl : nat -> Prop) (X : snap) (h : mheap) : Prop := {
  si_sto : store_invW ge (pg_code (compile_program ge lam)) (pg_globals (compile_program ge lam))
             (prog_lpos ge lam) ak sl G (sn_W X) (sn_sto X);
  si_cells : Repr.store_inv acc_pc fw (sn_m X) h (sn_sto X);
  si_consts : const_slotsW ge (pg_code (compile_program ge lam))
                (pg_globals (compile_program ge lam)) (prog_lpos ge lam) ak noslot G (sn_W X);
  si_gd : repr_gd acc_pc fw (pg_globals (compile_program ge lam)) gdp (sn_m X) h }.

(** A larger heap (the blocks vm.ml allocates before a re-entry). *)
Lemma snap_inv_weaken sl X h h' :
  stdpp.base.subseteq h h' -> snap_inv sl X h -> snap_inv sl X h'.
Proof.
move=> Hsub [H1 H2 H3 H4]; split => //.
- exact: Repr.store_inv_weaken Hsub H2.
- exact: SimSwitch.repr_gd_weaken Hsub H4.
Qed.

(** The snapshot of the state a run stops in. *)
Lemma snap_inv_final sl W W' m' σ1 s' :
  wle W W' ->
  const_slotsW ge (pg_code (compile_program ge lam)) (pg_globals (compile_program ge lam))
    (prog_lpos ge lam) ak noslot G W ->
  store_invW ge (pg_code (compile_program ge lam)) (pg_globals (compile_program ge lam))
    (prog_lpos ge lam) ak sl G W' (st_store s') ->
  Repr.repr_state acc_pc fw m' σ1 s' ->
  repr_gd acc_pc fw (pg_globals (compile_program ge lam)) gdp m' (Model.st_heap σ1) ->
  snap_inv sl (mk_snap W' (st_store s') m') (Model.st_heap σ1).
Proof.
move=> HW Hcs Hsto Hr Hgd; split => //=.
- exact: Repr.rs_store Hr.
- exact: const_slotsW_mono HW Hcs.
Qed.

End Snap.

End PrimTable.
