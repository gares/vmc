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

## Not done here
- The C precondition `vm_safe` (Repr/Loop.v) of `rocq_interprete_slice` is
  not derived: it needs an L2 → L3 progress lemma (L2 safety ⇒ an L3 step in
  `loop_ops` within `c_ok`, plus stack capacity).
- The C link is at the postcondition level: the loop is `rc::trust_me`
  (its generated proof file is empty) and the RefinedC theory depends on
  `VMC`, so it cannot be imported in `theories/`.
