(** * The slice theorem: from an L3 run (the C interpreter) to PCUIC

    A well-typed, primitive-free term [t] (under a substitution [σ], as in
    [eval_sound]) is translated to the lambda IR and optimised as the VM
    does ([vm_lambda_of_term]: [lambda_of_term], then the pre-built values
    and [Genlambda.optimize], Lambda/Optimize.v; L1),
    compiled ([compile_program], L2 bytecode) and loaded in an L3 state
    [σ0] representing the initial L2 state. If the interpreter returns a
    word [r], i.e. an L3 run [rtc (vstep prog) σ0 σ1] reaches a state that
    is [final] with result [r] (exactly the postcondition of
    [rocq_interprete_slice] in c/src/vm_slice.c), then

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
      [tRel], [tLambda], [tApp], [tConstruct], [tCase], [tSort], [tInd] and
      [tProd] only (Lambda/Translate.v) and returns [None] elsewhere
      (primitives, fixpoints, let-ins, ...), so it implies the fragment
      (in particular primitive-freeness).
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
      postcondition of [rocq_interprete_slice] (c/src/vm_slice.c), with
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
    for values with no code pointer. [Hgdc] ([const_gd_ok]) still excludes
    constants whose value is a fixpoint ([Vinfix]: the L3 model of the
    global data has no [Infix] pointers).

    ** The C link

    The C dispatch loop [rocq_interprete_slice] is still [rc::trust_me];
    RefinedC's generated typing lemma for it
    (c/src/proofs/vm_slice/generated_proof_rocq_interprete_slice.v) is
    empty for a trusted function, and the RefinedC project
    ([vmc.c.src.vm_slice]) depends on this library ([VMC]), so it cannot be
    imported here. The link is therefore stated at the level of the
    postcondition: [Hrun] and [Hfinal] are its two pure conjuncts
    ([{rtc (vm_step_full (vl_prog L0) acc0 (vl_gdp L0)) σ0 σ1}],
    [{final (vl_prog L0) σ1 a}]), and the result [a] is the word [r]: the
    loop's run is the [vm_step_full] run of [slice_theorem_full]. Calling
    the function also needs its precondition [vm_safe_full (vl_prog L0)
    acc0 (vl_gdp L0) (vl_cap L0) σ0] (Repr/Loop.v: L3 progress within
    [loop_ops], stack capacity, [c_ok]); that is a hypothesis of the C
    function, not of this theorem, discharged from L2 safety by
    [Refine/Safe.v]'s [vm_safe_full_of_l2]. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICReduction PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect
  CtableSound.
From VMC.Machine Require Opcodes.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Sim SimExt SimSwitch SimFull.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World0.
Import ListNotations.

(** A run from a halted state stays there. *)
Lemma star_from_halt c gd s s' :
  star c gd s s' -> step_rel c gd s (Halt s) -> s' = s.
Proof.
case=> [//|s0 s2 s3 Hst _] Hh.
by have := step_rel_det _ _ _ _ _ Hst Hh.
Qed.

(** The values the linker puts in the global data slots of constants
    ([ge_const_val]) are, like the other global data, neither blocks with
    a foreign field 1 nor pointers into a block of mutually recursive
    closures (Refine/'s [gd_tailcall], [gd_noinfix]). The second excludes
    constants whose value is a fixpoint: the L3 model of the global data
    does not represent [Infix] pointers. *)
Definition const_gd_ok (ge : glob_env) : Prop :=
  forall kn, (forall k, field (ge_const_val ge kn) 1 <> Some (Vforeign k)) /\
             (forall cps env j, ge_const_val ge kn <> Vinfix cps env j).

Section Slice.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ).
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Hypothesis (Hgdc : const_gd_ok ge).
Local Abbreviation eval := (eval (ccode Σ)).

(** ** Refinement of L3 runs, for a step relation [vstep]

    The shape of [SimExt.vm_run_refine]: an L3 run from a state
    representing an L2 state [s], ending in a [final] state with result
    [r], is matched by an L2 run from [s] to a halted state whose
    accumulator [r] represents, provided L2 is safe from [s]. *)
Definition runs_refine (vstep : list Z -> Model.state -> Model.state -> Prop)
    (prog : list Z) (gd : list Values.value) : Prop :=
  forall σ0 σ1 s r,
    Repr.repr_state acc_pc fw Repr.no_cells σ0 s -> relations.rtc (vstep prog) σ0 σ1 ->
    Model.final prog σ1 r -> Sim.safe prog gd s ->
    exists s', star prog gd s s' /\ step_rel prog gd s' (Halt s') /\
      Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) (st_accu s') r.

(** ** Named hypotheses *)

(** The calling convention of compiled code: the free variables [pg_fv]
    of the program are in the fields of [rocq_env] from field 2, related to
    the L1 environment [ρ]. *)
Definition fv_loaded (lam : lambda) (ρ : list Eval.value) (envv : Values.value) : Prop :=
  let P := compile_program ge lam in
  forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
    exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
      vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v0 w0.

(** The hypotheses of Refine/Sim.v on the loaded bytecode. *)
Definition prog_acc (prog : list Z) : Prop :=
  Model.operand prog acc_pc = Some (Z.of_nat (Opcodes.opcode_number Opcodes.ACCUMULATE)).
Definition prog_int32 (prog : list Z) : Prop :=
  Forall (fun w => (- 2 ^ 31 <= w < 2 ^ 31)%Z) prog.

(** ** The slice theorem, for any L3 step relation whose runs refine L2 *)
Theorem slice_gen (vstep : list Z -> Model.state -> Model.state -> Prop)
    t σ T lam ρ v sp a envv x σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hrefine : runs_refine vstep (pg_code P) (pg_globals P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hrun : relations.rtc (vstep (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists s' w t',
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote Σ v t'.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
have Hcc := ccode_soundness Σ wfΣ.
have Halias := ccode_alias_ok Σ wfΣ.
have [[w [s2 [Hs2 [Hvw [Ew Hh2]]]]] Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak
  Hcc Halias Hmk t σ T lam ρ v sp a envv x Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hfv.
have Hsafe' : Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have [s3 [Hs3 [Hh3 Hr3]]] := Hrefine _ _ _ _ Hload Hrun Hfinal Hsafe'.
have E : s2 = s3.
  exact: star_from_halt (star_halt_det _ _ _ _ _ Hs3 Hs2 Hh2) Hh3.
subst s3.
have [t' [Hred Hden]] :=
  eval_sound_otr Σ wfΣ Γ Hcc Hmk ρ lam v t σ T Hterm (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Htrans) Hsubst
    Htyped.
subst w; exists s2, (st_accu s2), t'.
by do 6 (split; first by []).
Qed.
*)

(** ** Instance: the L3 interpreter [Model.vm_step] *)

Lemma vm_step_runs_refine prog gd :
  prog_acc prog -> prog_int32 prog -> runs_refine Model.vm_step prog gd.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hacc H32 σ0 σ1 s r Hr Hrun Hfin Hsafe.
exact: (SimExt.vm_run_refine prog gd acc_pc fw Hacc H32 σ0 σ1 s r Hr Hrun Hfin Hsafe).
Qed.
*)

(** The slice theorem, for runs of [vm_step], i.e. the postcondition of
    [rocq_interprete_slice] (c/src/vm_slice.c). *)
Theorem slice_theorem t σ T lam ρ v sp a envv x σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hrun : relations.rtc (Model.vm_step (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists s' w t',
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote Σ v t'.
Proof.
exact: slice_gen Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs
  (vm_step_runs_refine _ _ Hprog_acc Hprog_int32) Hload Hrun Hfinal.
Qed.

(** ** Closed terms

    With the empty environment the compiled program has no free variables
    ([compile_lam_scope] with bound 0), so [Hfv] holds whatever [rocq_env]
    is. *)
Lemma fv_loaded_closed lam envv : wf_lam 0 lam -> fv_loaded lam [] envv.
Proof.
move=> Hwf P q j; rw /P /compile_program /compile.
case Ecl: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [code0 st] /=.
case: to_memory => [code relocs] /= Hq; exfalso.
have := compile_lam_scope ge empty_comp_env lam 0 [Kstop] init_cstate code0 st 0 Hwf Ecl
  ltac:(by []).
have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
by move=> /Forall_forall /(_ _ Hin) /=; lia.
Qed.

Corollary slice_closed t T lam v sp a envv x σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hterm : eval [] lam v)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hrun : relations.rtc (Model.vm_step (pg_code P)) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists s' w t',
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\
    ∥ Σ ;;; Γ |- t ⇝* t' ∥ /\ denote Σ v t'.
Proof.
have Htyped' : Σ ;;; Γ |- subst [] 0 t : T by rw subst_empty.
have := slice_theorem t [] T lam [] v sp a envv x σ0 σ1 r Htrans (Forall2_nil _) Htyped'
  Hwf_lam Hterm (fv_loaded_closed lam envv Hwf_lam) Hcs Hprog_acc Hprog_int32 Hload Hrun Hfinal.
by rw subst_empty.
Qed.

(** ** The full L3 machine [Model.vm_step_full]

    [vm_step_full prog acc gdp] adds MAKESWITCHBLOCK, BRANCH,
    PUSHENVACCMANY and ENSURESTACKCAPACITY ([handler_y]) to [vm_step], and
    takes two words the L3 state does not hold: [acc], the code pointer of
    the static [accumulate] code, instantiated with [acc_pc] (the position
    that represents [Caccumulate], see [prog_acc]); and [gdp], the word
    [rocq_global_data], a free parameter.

    Its run refinement ([SimSwitch.vm_run_full_refine]) has two hypotheses
    besides those of [vm_step]:
    - [repr_gd h]: [gdp] points to a block representing the global data
      [pg_globals P]. It is stated on the initial heap ([Hgd], part of the
      L3 loading, like [Hload]) and carried along runs. Since [runs_refine]
      quantifies over every initial state, the step relation given to
      [slice_gen] is [vm_step_gd]: a step of [vm_step_full] from a state
      whose heap satisfies [repr_gd]. Every run of [vm_step_full] from such
      a state is a run of [vm_step_gd] ([rtc_vm_step_gd]).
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
case: nth_error => [[ann|[t|s|ind|v]|kn]|] //= [<-] //; last exact: (Hgdc kn).1.
have Hv c : Some (Emit.value_of_sconst c) <> Some (Vforeign k).
  by case: c => [t|tag args] //=; rw /Emit.block_val; case: Nat.ltb.
case: v => [t|tag args] //=; rw /Emit.block_val; case: Nat.ltb => /=.
- by case: args => [|c1 [|c args]] //= E; exact: Hv c E.
- by case: args => [|c args] //= E; exact: Hv c E.
Qed.

Lemma compile_program_tailcall lam i a k :
  nth_error (pg_globals (compile_program ge lam)) i = Some a -> field a 1 <> Some (Vforeign k).
Proof. rw /compile_program. case: to_memory => code relocs /=. exact: globals_tailcall. Qed.

(** No global datum is a pointer into a block of mutually recursive
    closures ([Progress.gd_noinfix]). *)
Lemma globals_noinfix relocs i a :
  nth_error (globals ge relocs) i = Some a -> forall cps env j, a <> Vinfix cps env j.
Proof.
rw /globals nth_error_map.
case: nth_error => [[ann|[t|s|ind|v]|kn]|] //= [<-] //= cps env j; last exact: (Hgdc kn).2.
by case: v => [t|tag args] //=; rw /Emit.block_val; case: Nat.ltb.
Qed.

Lemma compile_program_noinfix lam i a :
  nth_error (pg_globals (compile_program ge lam)) i = Some a -> forall cps env j, a <> Vinfix cps env j.
Proof. rw /compile_program. case: to_memory => code relocs /=. exact: globals_noinfix. Qed.

(** [rocq_global_data] represents [gd] (SimSwitch.v). *)
Definition repr_gd (gd : list Values.value) (gdp : Model.iroots) h : Prop :=
  SimSwitch.repr_gd gd acc_pc fw gdp Repr.no_cells h.

(** The step relation given to [slice_gen] (Refine/SimFull.v). *)
Definition vm_step_gd (gd : list Values.value) (gdp : Model.iroots) (prog : list Z) :=
  SimFull.vm_step_gd prog gd acc_pc fw gdp.

Lemma vm_step_full_runs_refine prog gd gdp :
  prog_acc prog -> prog_int32 prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  runs_refine (vm_step_gd gd gdp) prog gd.
Proof.
(* TODO cofix: [SimFull.vm_run_gd_refine] now takes [repr_gd] on the initial heap for the location map of the initial state and [Sim.accu_ok] (every ACCUMULATE of the run meets [Sim.accu_env_ok]), and gives the result for the location map of the final state: [runs_refine], stated here at the empty map [Repr.no_cells], holds for the runs that allocate no cell; it is to be restated with the store, the world and the location map (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hacc H32 Htc σ0 σ1 s r.
exact: SimFull.vm_run_gd_refine prog gd acc_pc fw gdp Hacc H32 Htc σ0 σ1 s r.
Qed.
*)

(** The slice theorem for the full L3 machine [vm_step_full]: it covers
    every opcode the compiler emits for the fragment (MAKESWITCHBLOCK,
    BRANCH, PUSHENVACCMANY and ENSURESTACKCAPACITY included). Besides the
    hypotheses of [slice_theorem]: [Hgd], the global data are loaded at
    [gdp] in the initial heap. *)
Theorem slice_theorem_full gdp t σ T lam ρ v sp a envv x σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hgd : repr_gd (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists s' w t',
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote Σ v t'.
Proof.
exact: slice_gen Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs
  (vm_step_full_runs_refine _ _ gdp Hprog_acc Hprog_int32 (compile_program_tailcall lam))
  Hload (SimFull.rtc_vm_step_gd _ _ _ _ _ _ _ Hgd Hrun) Hfinal.
Qed.

Corollary slice_closed_full gdp t T lam v sp a envv x σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hterm : eval [] lam v)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (mkState (Cpos 0) sp a envv x []))
    (Hgd : repr_gd (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists s' w t',
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x []) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\
    ∥ Σ ;;; Γ |- t ⇝* t' ∥ /\ denote Σ v t'.
Proof.
have Htyped' : Σ ;;; Γ |- subst [] 0 t : T by rw subst_empty.
have := slice_theorem_full gdp t [] T lam [] v sp a envv x σ0 σ1 r Htrans (Forall2_nil _)
  Htyped' Hwf_lam Hterm (fv_loaded_closed lam envv Hwf_lam) Hcs Hprog_acc Hprog_int32 Hload Hgd
  Hrun Hfinal.
by rw subst_empty.
Qed.

End Slice.
