# Refine (L3 -> L2) handoff notes

State (branch `l3-switch`, on top of `refine-l3l2`):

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
- `SimSwitch.v`: `handler_y_refine` (MAKESWITCHBLOCK default case, BRANCH,
  PUSHENVACCMANY, ENSURESTACKCAPACITY), `step_full_refine(_rel)`,
  `gc_step_full_refine`, `vm_star_full_refine`, `vm_run_full_refine`
  (closed under the global context). The invariant `repr_gd h` (the word
  `gdp` of `rocq_global_data` points to a block representing L2's `gd`) is
  carried along runs: handlers only add fresh blocks
  (`handler_full_heap_sub`), `gc_step_full` roots `gdp`.
  New hypothesis `gd_tailcall`: field 1 of a global datum is never a
  `Vforeign` (L2 decides `Is_tailrec_switch` on values, L3/C on words).

Model.v (`handler_y`, `save_stack`, `handler_full`, `step_full`,
`gc_step_full`, `vm_step_full`) takes two parameters the L3 state lacks:
`acc` (the code pointer `accumulate`, instantiated with `acc_pc`) and `gdp`
(the word `rocq_global_data`, a `CAMLparam` root, hence a root of
`gc_step_full`; every `gc_step_full` is a `gc_step`).

Open:
- MAKESWITCHBLOCK's cofix cases (M2).
- The L3 MAKESWITCHBLOCK allocates its 4-5 blocks atomically; the C runs a
  possible collection at each allocation. A collection between them only
  removes blocks unreachable from the initial roots (plus `gdp`), so it can
  be moved before the handler; the C proof must show this (or L3 can be
  refined to interleave `collect`s).
- The C allocation spec (`rocq_alloc_small` in `c/src/vm_state.h`) collects
  with roots `a :: e :: stk` only; for `vm_step_full` the collection must
  also keep `rocq_global_data` (it is rooted by `CAMLparam2`).
- `acc_pc` hypothesis (static `accumulate` code as a position of `prog`)
  remains until Model.v represents it explicitly.
