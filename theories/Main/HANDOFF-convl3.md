# Handoff: conversion gap, part 1 (branch `conv-l3`)

M3 box "Conversion gap, part 1: an L3 model of `vconv.ml` on result words refining
`conv_val`". Status: model, refinement and main theorem proved, with no `Admitted`. Two new
explicit hypotheses remain open: `conv_ready` and `so_annot` (see Open below).
`scripts/rocq-timing.sh` on every new file: no sentence over 2 s.

## Files (all new; no existing file changed)
- `Refine/ConvL3.v`: the L3 model of `vconv.ml` on words, in heaps. It has no L1/L2 dependency.
  - Readings: `whd_val3` (`whd_val`), `whd_accu3`, `closure_arity` / `kind_of_closure` /
    `is_accumulate` (rocq_values.c:27-60, read from the code words), `read_switch` (the
    `vswitch` record), `read_annot` (`rtbl`, `tailcall`).
  - Re-entry states built as vm.ml builds them: `apply_st`, `type_st`, `branch_st`.
    Fresh variables are `rel_accu` (`val_of_rel`), branch arguments are `branch_arg3` (9.3.1).
    Runs are `run3` (rtc of `vm_step_full` to `final`).
  - The comparison: `conv3` / `conv_whd3` / `conv_fun3` / `conv_atom3` / `conv_stack3` /
    `conv_branches3` / `conv_args3`.
  - Parameters: `side` (code, `accumulate`, global data, vm.ml's `stop` / `popstop_code`), and
    `odec` (how OCaml reads atom payloads).
  - A value is a word together with the heap it was read from; the header justifies this and
    lists the deviations.
- `Main/ConvL3Read.v`: definitions for the refinement.
  - `conv_ready`: coinductive L1 readiness. The value is in the fragment, and every re-entry
    has an `_ok` L1 run, recursively.
  - `rside` / `rs_side`, `rreads`, `rgd`.
  - `side_ok`, the per-side hypotheses.
  - `whd_reads` / `atom_reads` / `zip_reads`.
- `Main/ConvL3Code.v`: `vrel_clos_pos`. A closure of the compiled program has code that is not
  ACCUMULATE, kind VCfun, and the L1 arity.
- `Main/ConvL3Whd.v`: `whd_val3_reads`, `accu_ready`, `clos_arity_reads`.
- `Main/ConvL3Reentry.v`:
  - `reentry_apply`, `reentry_type`, `read_annot_rtbl`, `reentry_branch`. The L3 re-entry
    states represent Reentry.v's L2 states (they discharge `Hload`); the runs read as the L1
    results via `*_reentry_l3`.
  - `rgd_rtc`.
  - `branch_reentry_gen`: `ReentrySwitch.branch_reentry` with `popstop_at` needed only for
    non-tail switches.
- `Main/ConvL3Sound.v`: `conv3_refines`. `conv3` plus readings plus `conv_ready` gives
  `ConvM.conv_val_m`.
- `Main/MainL3.v`: `vm_conv_sound_l3` (any `vm_inv R`) and `vm_conv_sound_l3_typed` (same type,
  under `wf`, `mono_inds`, `eta_inv`). `Hconv` is replaced by `Hconv3` (the L3 test accepts the
  two result words in the final heaps), together with `side_ok`, `Hrtbl` and `Hready`.

`Print Assumptions vm_conv_sound_l3` / `_typed`: MetaRocq's base, the same set as `Main.vm_conv_sound`.
`Print Assumptions conv3_refines`: the primitive types only.

## Deviations of the model (documented in ConvL3.v)
- Physical equality is not modelled.
- Fresh variables are numbered `k..k+m-1` (Conv.v's order).
- Eta on an accumulator applies the accumulator word itself; vm.ml's `apply_stack` rebuilds an
  equal accumulator.
- Products: only tag-0 blocks of size 2; the codomain must be a VCfun closure.
- Polymorphic universes and fixpoint/cofix/proj/primitive values have no rule.
- `rest` (the VM stack below a re-entry) is empty.

## Open
- **`conv_ready`** (`Hready1` / `Hready2`): L1 termination of the re-entries.
  - It should follow from typing plus normalization.
  - Or, with `~ wrong` in place of termination: from `SimBack.back` (its `B_apply` / `B_eval`
    motives) applied to the finite L2 runs given by `Halting.vm_run_full_final`, plus L1
    progress for re-entries (`Progress.not_wrong_all`'s third component, with the typing that
    `vm_inv` gives inside the soundness induction).
  - The `_ok` part (block arities) follows from typing as in `eval_ok_rel_env`.
  - Its fragment part needs: values of `eval_ok` have switch atoms over accumulators; no `Vfix`
    (fixpoints are not represented in L3 yet); fewer than 245 non-constant constructors.
- **`so_annot`**: the reloc table of a switch annotation is `ge_rtbl ge (ci_ind ci)`. This is
  true by construction (Bytegen.v:464/539) but not recorded in `Sim.switch_code`. Adding
  `Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci)` there means one new conjunct, proved at the
  single `ar_switch` site (Sim.v ~2755).
- **`Hrtbl`**: `ge`'s reloc tables are Σ's (`Conv.rtbl`); this is a loader hypothesis like
  `ge_sort_key`.
- **`stop_at` / `popstop_at`**: hypotheses on the code, as before; the real VM allocates these
  fragments outside the program.
- **Fixpoints**: `repr_val` has no `Vinfix` yet (another branch adds fixpoints to L3/C); the
  model has no rule for them; `conv_val_m` never compares them.
- **Trusted base**: Rocq's OCaml `vconv.ml` implements `conv3` on the words. The conversion
  difftest checks it at L1 level only; a word-level check is not done.
