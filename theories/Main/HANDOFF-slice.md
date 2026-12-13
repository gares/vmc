# Handoff: M1 slice theorem (`theories/Main/Slice.v`)

## Status
Proved, no `Admitted`. `Print Assumptions` of `slice_gen`, `slice_theorem` and
`slice_closed` is the same 36 axioms as `compile_program_correct_typed`:
MetaRocq's guard-checker axioms, functional extensionality and the Stdlib
primitive-type axioms (Uint63, Float, String). `scripts/rocq-timing.sh`: no
sentence over 2 s.

## Theorems
- `slice_gen vstep ...`: for any L3 step relation `vstep` whose runs
  refine L2 runs (`runs_refine`, the shape of `SimExt.vm_run_refine`).
- `vm_step_runs_refine`: `Model.vm_step` satisfies `runs_refine` under
  `prog_acc` and `prog_int32`.
- `slice_theorem`: `slice_gen` for `vm_step`, i.e. for the postcondition of
  `rocq_interprete_slice` (`rtc (vm_step prog) σ0 σ1`, `final prog σ1 r`).
- `slice_closed`: closed terms (`ρ = σ = []`); `fv_loaded` is then vacuous
  (`fv_loaded_closed`).

Conclusion (all three): an L2 run from the initial state to a halted state
`s'`, `w = st_accu s'`, `repr_val (st_heap σ1) w r`, `vrel v w`, and a `t'`
with `∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥` and `denote Σ v t'`.

## Remaining hypotheses (documented in the file header)
`Htrans`, `Hsubst`, `Htyped`, `Hwf_lam`, `Hterm` (L1 termination: the
simulation is forward), `Hfv`, `Hload` (L3 loading), `Hrun`/`Hfinal` (C
postcondition), `Hprog_acc`, `Hprog_int32` (Refine/Sim.v). L2 safety and the
identification of the two L2 runs are discharged inside the proof.

## The full machine `vm_step_full` (done)
- `slice_theorem_full gdp ...` / `slice_closed_full`: `slice_gen` instantiated
  with `vm_step_gd (pg_globals P) gdp`, i.e. steps of
  `Model.vm_step_full (pg_code P) acc_pc gdp` from states whose heap loads the
  global data at `gdp` (`repr_gd`). The hypotheses are those of
  `slice_theorem` plus `Hgd : repr_gd (pg_globals P) gdp (st_heap σ0)`, and
  `Hrun` is a run of `vm_step_full`; it is converted by
  `SimFull.rtc_vm_step_gd` (`repr_gd` is an invariant of `vm_step_full`:
  `SimFull.repr_gd_vm_step_full`). The detour through `vm_step_gd` is needed
  because `runs_refine` quantifies over every initial state.
- `acc` (the `accumulate` code pointer of `vm_step_full`) is `acc_pc`.
- `gd_tailcall` is discharged: `compile_program_tailcall` (from
  `globals_tailcall`: global data are `value_of_annot` records, field 1 an
  integer, or integers).
- `Print Assumptions slice_theorem_full`: the same 36 axioms as
  `slice_theorem`.

## The C loop's precondition (L2 → L3 progress)
- `SliceSafe.vm_safe_full_compiled`: under the hypotheses of
  `slice_theorem_full` (with `Hgd`) and `Hl2 : ∀ s reachable in L2 from the
  initial state, Safe.l2_ok (pg_code P) cap s`, the L3 initial state
  satisfies `Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0`. L2 safety
  comes from `compile_program_correct_typed` (so `Hterm` is needed here
  too).
- `vm_safe_full` is Loop.v's `vm_safe_def` with `vm_step_full`,
  `handler_full`, `loop_ops_full` (= `loop_ops` ++ PUSHACCMANY, APPTERM,
  RESTART, PUSHFIELDS, MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY,
  ENSURESTACKCAPACITY). Loop.v is unchanged: its `vm_safe` (on `vm_step`)
  cannot hold for programs reaching the four `handler_y` opcodes.
- What is not derived from L2 safety (`l2_ok`, Refine/Progress.v and
  Refine/Safe.v): stack capacity; `extra ≤ tagged_max`; GRAB at position
  ≥ 1; CLOSURE `2 + nvars < 2^31` (GRAB and CLOSURE allocate large
  blocks with `caml_alloc_shr` since the upstream fix of PR #22793) and
  label in the code; PUSH_RETADDR label in the code;
  SWITCH `sizes ≥ 0` and accu not an atom; PUSHFIELDS `n ≥ 1`;
  CONSTINT/PUSHCONSTINT `n ≥ 0`; ENVACC/PUSHENVACC `2 + n < 2^31`; PUSHACC
  `n ≥ 1`.

## Not done here
- The C link is at the postcondition level: the loop is `rc::trust_me`
  (its generated proof file is empty) and the RefinedC theory depends on
  `VMC`, so it cannot be imported in `theories/`.
- `l2_ok` is not discharged: the static parts need an analysis of the
  compiled code at instruction boundaries, the dynamic parts (stack
  capacity, `extra` bounds, no SWITCH on an atom) an invariant of the
  L1–L2 simulation or a model of the stack reallocation (M2).
