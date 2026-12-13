# Handoff: discharging the hypotheses of `vm_conv_sound_l3` (branch `conv-ready`)

PLAN.md box "Discharge the new hypotheses of `vm_conv_sound_l3`" (not ticked: fixpoints in
`conv3` and the word-level difftest remain).

## Status
Everything below is proved and builds, with no `Admitted`; `scripts/rocq-timing.sh` prints no
warning on the new and changed files. `Print Assumptions vm_conv_sound_l3_typed'`: MetaRocq's
base (functional extensionality, the guard checker, the primitive types), as before.

## Done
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
    `whd_val3_nofix`: a word that reads as a fixpoint has no head normal form in the model
    (a pointer to the code of function `i` of a block starts with GRABREC, so
    `kind_of_closure` is `VCfix`, or is a `WInfix` for `i > 0`; a partial application is a
    closure on the RESTART before GRABREC, `VCfix_partial`; `add_grabrec_entry`), so the
    comparison never reads a fixpoint value;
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
- The model `conv3` has no rule for fixpoints (`whd_val3` has none for `VCfix`,
  `VCfix_partial`): two terms whose values contain fixpoints at compared positions are never
  accepted. Extending `conv3` (and `ConvM.conv_val_with`) to fixpoints is the open part of the
  PLAN.md box; `vready` then needs a requirement on fixpoints (the bodies `mk_fix_body` builds).
- `Hrtbl` stays a loader hypothesis.
