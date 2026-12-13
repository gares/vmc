# Handoff: discharging the hypotheses of `vm_conv_sound_l3` (branch `conv-ready`)

PLAN.md box "Discharge the new hypotheses of `vm_conv_sound_l3`" (not ticked: fixpoints in
`conv3` and the word-level difftest remain).

## Status (at hand-back)
Committed and building: `so_annot` removal, `ReadyDefs.v`, `ReentryBack.v`, `ReadySwitch.v`,
`ConvL3Back.v`. Written but NOT yet compiled (untracked in the worktree): `ConvL3Typed.v`,
`MainL3Typed.v`; they wait for `ReadyClos.v` (helper agent a92f6c3e7f13c2ea3 still proving
`clos_reentry`, `typed_vready`; `clos_typed_weaken` is written). Everything below describes the
design; the parts in the uncompiled files are unverified.

## Done / designed
- **`so_annot`** is gone from `ConvL3Read.side_ok`. `Sim.switch_code` has one more conjunct,
  `Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci)`, proved at its construction site (`ar_switch`,
  `sim_case_accu`) from a new last conjunct of `Sim.case_spec`;
  `ConvL3Reentry.arel_switch_rtbl` reads it back. The statements of the main theorems are
  unchanged except that `side_ok` has one field less.
- **`conv_ready`** is no longer needed: `MainL3Typed.vm_conv_sound_l3_typed'` is
  `MainL3.vm_conv_sound_l3_typed` without `Hready1`, `Hready2` and without `Hterm1`, `Hterm2`
  (L1 termination of the two terms, as in `HaltingTyped`). The old theorems are kept.
  How (route (a) of the task, no normalization):
  - `Main/ReentryBack.v`: L2 → L1 for the re-entry states (`apply_back`, `type_back`,
    `branch_back`), by `SimBack.back`, as `compile_program_terminates`: an L2 run from
    `apply_state`/`type_state`/`branch_state` that stops gives the L1 run, unless L1 goes
    wrong (`~ wrong_apply`, `~ wrong`, `ReadyDefs.switch_safe`).
  - `Main/ConvL3Back.v`: the same from the L3 runs inside the `conv3` derivation
    (`Halting.vm_run_full_final`): `back_apply3`, `back_type3`, `back_branch3`.
  - `Main/ReadyDefs.v`: the invariant `vready K v` replacing `conv_ready`: every closure in
    `v` is `clos_typed` (its body, under fresh variables, is code for a well-typed term),
    every stuck match is `sw_typed` (the data of a well-typed match, `Denote.da_switch`) and
    stuck on an accumulator. `swok` (stuck matches on accumulators, and fixpoint argument
    bounds, everywhere, also inside accumulators: it implies `Progress.fixok`) is kept by
    evaluation (`eval_ok_swok`).
  - `Main/ReadyClos.v`: `clos_reentry` (applying a `clos_typed` closure to `m` fresh
    variables does not go wrong, and its value is `vready`), `clos_typed_weaken`,
    `typed_vready` (a value denoting a well-typed term is `vready`).
  - `Main/ReadySwitch.v`: `sw_type_reentry`, `sw_branch_reentry` (progress and typed
    values for the return type and for the branches on every constructor of `Conv.rtbl`),
    `sw_typed_weaken`.
  - `Main/ConvL3Typed.v`: `conv3_refines_typed` (= `conv3_refines` with `vready`);
    `rreads_fix` (no fixpoint is read from a word: `Refine/Repr.v` has no `Vinfix`);
    the tag bound of non-constant constructors from `wf_lam` of the compiled match
    (`arel_switch_nc`) and `sw_branch_reentry`.
  - `Main/MainL3Typed.v`: `vready_top` and `vm_conv_sound_l3_typed'`.

## Remaining hypotheses of `vm_conv_sound_l3_typed'`
`wf Σ`, `mono_inds Σ`, `eta_inv Σ`, typing of both terms with convertible types, translation,
`wf_lam`, `fv_loaded`, `side_ok` (code fragments `stop_at`/`popstop_at`, decoding of atom
payloads `so_rel_key`/`so_rel_fw`/`so_ind`/`so_sort`, `prog_acc`, `prog_int32`), `Hrtbl`
(loader: `ge`'s reloc tables are `Σ`'s, like `ge_sort_key`), the loading of both programs
(`repr_state`, `repr_gd`), the two C runs, and `Hconv3`.

## Caveats
- `rreads_fix` relies on L3 having no representation of fixpoints. When `Vinfix` is added
  to `Refine/Repr.v` (other branch), `whd_val3_reads_r`'s fixpoint case breaks: `conv3`
  will then need fixpoint rules (and `vready` a requirement on fixpoints).
