# Refine (L3 -> L2) handoff notes

State (branch `refine-l3l2`):

- `Repr.v`: `repr_val` covers `Vcode cp` (pointer to an `Abstract_tag`
  block `[WCode c]`, as MAKESWITCHBLOCK builds it) and `Vretaddr cp`
  (the stack word `WRet c`, as MAKESWITCHBLOCK copies it). `Repr/GC.v`'s
  `repr_val_restrict` was extended for the two constructors.
- `Sim.v`: slice handlers (`handler_refine`), `step`/`star`/`run`.
  SWITCH on a `Vcode` is covered (block entry 251, as in L2).
- `SimExt.v`: `handler_x_refine` (all `handler_x` constructors),
  `step_all_refine`, `step_all_refine_rel`, `gc_step_refine` (via
  `GC.repr_state_restrict`), `vm_star_refine`, `vm_run_refine`
  (closed under the global context).

Open:
- MAKESWITCHBLOCK, BRANCH, ENSURESTACKCAPACITY, PUSHENVACCMANY have no
  L3 handler in Model.v yet; once added, extend `handler_x_refine`.
- `acc_pc` hypothesis (static `accumulate` code as a position of `prog`)
  remains until Model.v represents it explicitly.
