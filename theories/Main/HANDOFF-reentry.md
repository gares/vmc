# Handoff: machine re-entries during conversion (branch `reentry`)

## Status
Proved, no `Admitted`. `scripts/rocq-timing.sh` on the changed files
(Sim.v, SimProgram.v, Reentry.v, ReentrySwitch.v, ConvM.v): no sentence over
2 s. `Print Assumptions`: `apply_reentry_l3`, `type_reentry_l3`,
`branch_reentry_l3` are closed; `conv_m_conv`, `conv_ok_m` use only the
Stdlib primitive types; `vm_conv_sound_m` has the same set as
`Main.vm_conv_sound`.

## Files
- `Main/Reentry.v`: the L2 states vm.ml starts the interpreter in:
  `apply_state` (`apply_varray`/`apply_arguments`, vm.ml:46-67),
  `type_state` (`type_of_switch`, vm.ml:109-113), `branch_state`
  (`apply_switch`, vm.ml:115-122), `vswitch_of` (the zipper block of
  MAKESWITCHBLOCK); code-fragment hypotheses `stop_at`/`popstop_at` (vm.ml's
  `stop`/`popstop_code`, rocq_fix_code.c:79-99: outside the program in the
  real VM, positions of the single code space here, like `acc_pc`).
  `halt_safe`, `l3_of_l2_halt`, `l3_full_of_l2_halt` (an L2 run that halts
  lifts through the refinement from any start state). `apply_reentry` (L2),
  `apply_reentry_l3`.
- `Main/ReentrySwitch.v`: `run_switch_ok`; `type_reentry`,
  `branch_reentry` (L2) and their `_l3` versions.
- `Main/ConvM.v`: `conv_val_with A E B` (Conv.v's `conv_val` with the
  re-entry premises abstracted), `conv_with_mono`, `conv_with_conv`;
  `machine_apply`/`machine_type`/`machine_branch` (every C run of the
  re-entry reads as the L1 result); `conv_val_m`, `conv_val_ok`;
  `conv_m_conv : conv_val_m -> conv_val`, `conv_ok_m : conv_val_ok ->
  conv_val_m`; `vm_conv_sound_m` (Main's theorem with `Hconv` on
  `conv_val_m`).

## Changed existing statements (Compile/Sim.v, SimProgram.v)
- `ar_switch` has two more premises: `#|saved| = sz` and `switch_code ...`
  (the branches and the return-type code of the stuck match are the compiled
  code at the switch's labels, with the facts `P_eval` needs).
- `P_eval` has one more premise: `forall k, tail_ret cont = Some k -> k = sz`
  (OCaml's `assert (Int.equal k sz)`, vmbytegen.ml:727, which the port
  drops; needed because a tail-position switch re-entry pushes exactly `sz`
  saved words above the STOP frame). Discharged at every call site.
- `case_spec` has two more conjuncts (return-type code; `tail_ret`).

## Open
- `conv_val_ok` vs `conv_val`: Conv.v's premises are `apply`/`eval`, not the
  `_ok` versions; `conv_ok_m` needs the `_ok` ones (block arities, from
  typing as in `Main.eval_ok_rel_env`). Deriving `conv_val_ok` from a
  `conv_val` derivation on well-typed sides is not done.
- The L3 states of the re-entries are hypotheses (`repr_state` of
  `apply_state` etc.); building them from the previous runs' final heaps
  and words is part of an L3 model of `vconv.ml` (part 1 of the gap), as is
  the comparison itself on words.
- `stop_at`/`popstop_at` are hypotheses on the code.
