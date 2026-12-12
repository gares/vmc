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

## Re-instantiating with `vm_step_full`
Once Model.v has `vm_step_full` (MAKESWITCHBLOCK, BRANCH,
ENSURESTACKCAPACITY, PUSHENVACCMANY) and its run refinement lemma, prove
`runs_refine vm_step_full prog gd` from it (as `vm_step_runs_refine`) and
apply `slice_gen`. Until then `slice_theorem` only says something about
programs that avoid those opcodes (an L3 `vm_step` run cannot pass them).

## Not done here
- The C precondition `vm_safe` (Repr/Loop.v) of `rocq_interprete_slice` is
  not derived: it needs an L2 → L3 progress lemma (L2 safety ⇒ an L3 step in
  `loop_ops` within `c_ok`, plus stack capacity).
- The C link is at the postcondition level: the loop is `rc::trust_me`
  (its generated proof file is empty) and the RefinedC theory depends on
  `VMC`, so it cannot be imported in `theories/`.
