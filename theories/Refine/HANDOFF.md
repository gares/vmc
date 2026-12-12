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

- `SimFull.v`: `repr_gd` is an invariant of `vm_step_full` alone
  (`repr_gd_vm_step_full`); `vm_step_gd` (steps of `vm_step_full` from a
  heap satisfying `repr_gd`), `rtc_vm_step_gd`, `vm_run_gd_refine` (no
  hypothesis on the initial heap): what Main/Slice.v instantiates
  `slice_gen` with.
- `Progress.v` (L2 → L3 progress): `progress` (if L2 steps from `s`, an L3
  state representing `s` is `final` or makes a `step_full` handler step;
  per opcode in `progress_pos`, the static `accumulate` code in
  `progress_acc`) and `progress_c_ok` (`c_ok` holds). Hypotheses on the L2
  state: `l2_instr` (SWITCH `sizes ≥ 0` and accu not an atom; PUSHFIELDS
  `n ≥ 1`; GRAB at position ≥ 1 and `extra + 4 ≤ Max_young_wosize`;
  CLOSURE free variables and label; PUSH_RETADDR label; CONSTINT and
  PUSHCONSTINT `≥ 0`; ENVACC/PUSHENVACC `2 + n < 2^31`; PUSHACC `n ≥ 1`) and
  `l2_extra` (`extra ≤ tagged_max`). Only SWITCH `sizes ≥ 0` and PUSHFIELDS
  `n ≥ 1` are needed for the handler step (L3 is more partial than L2
  there); the rest is for `c_ok`. MAKEBLOCK tags, APPLY counts, SWITCH
  block tags (< 256) and the SWITCH target (via L2 safety of the
  successor) are derived.
- `Safe.v`: `vm_safe_full` (Loop.v's `vm_safe_def` for `vm_step_full`,
  `handler_full`, `loop_ops_full`), `l2_ok` (stack capacity, `l2_extra`,
  `l2_instr`), `vm_safe_full_of_l2` (from a represented safe L2 state whose
  reachable states satisfy `l2_ok`). Main/SliceSafe.v instantiates it for
  compiled programs.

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
