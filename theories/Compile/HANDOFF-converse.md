# Handoff: discharging L1 termination (`Hterm`)

Branch `converse`. Status: DONE for the M3 box "Discharge L1 termination", with one explicit
hypothesis left in its place: L1 progress (`~ wrong ρ lam`). No `Admitted`.

## Files
- `theories/Compile/SimBack.v`: the converse simulation.
  - `wrong` / `wrong_args` / `wrong_apply`: big-step "goes wrong" for `eval_ok` (match on a
    closure, a product, a constructor without branch, a block of the wrong arity; application of
    a constructor/product; unbound variable).
  - `eval_ok_det`, `eval_ok_not_wrong`: `eval_ok` is deterministic and implies `~ wrong`
    (so `~ wrong` is weaker than the old `Hterm` + typing).
  - `final`, `fin n s` (the run from `s` stops within `n` steps), `fin_star`, `fin_step`,
    `fin_plus`, `fin_of_star`, `final_halt`, `final_stuck`.
  - `B_eval` / `B_args` / `B_apply`: the motives (preconditions of `P_eval`/`P_args`/`P_apply`
    plus `shape_ok` (stack shape below the frame, for returning continuations) and `fin n s`;
    conclusion: the term/arguments/application evaluate).
  - `back n`: the converse simulation. `compile_program_terminates`: whole program: a finite L2
    run from position 0 (STOP or stuck) + `~ wrong ρ lam` gives `eval_ok ρ lam v`.
- `theories/Main/Halting.v`:
  - `vm_run_full_final`: an L3 run of `vm_step_full` to `final` gives a finite L2 run, with no L2
    safety hypothesis (a state where L2 has no step ends the run).
  - `side_eval_ok`, `side_eval`: one side: C run returned => L1 evaluates.
  - `slice_theorem_full_halting`, `slice_closed_full_halting`, `vm_conv_sound_halting`,
    `vm_conv_sound_closed_halting`, `vm_conv_sound_m_halting`: the originals with `Hterm`
    replaced by `Hsafe1 : ~ wrong ρ lam`; the slice versions also conclude `eval ρ lam v`.
    They only call the originals (`slice_theorem_full`, `vm_conv_sound`, `vm_conv_sound_m`), so a
    change of their signatures (e.g. the `vm_inv` record) only needs the calls adjusted.

## Approach (choice (b), documented in SimBack.v's header)
Backward through the forward simulation, by determinism of L2: induction on the bound `n` of the
remaining run, then on the term (`B_eval`) or on the number of arguments (`B_apply`). Each case
replays the glue of the forward case of Sim.v up to the start of the next sub-evaluation; the
sub-evaluations already known to evaluate are run forward by `sim`, and `fin_star` carries the
bound. APPLY/APPTERM is a step before the entry state, so applications are evaluated at `n - 1`;
closure bodies at the same `n`; over-application continues with fewer arguments. No step-indexed
evaluator and no divergence simulation were needed.

## Why `~ wrong` is a hypothesis and not derived from typing
`otr`'s rule `o_lam` relates `Llam ids b` to any term whose application to fresh variables has
code `b`, e.g. `tRel 0 : nat` to `Llam [y] (Lapp (Lrel 1) [Lrel 0])`; a well-typed match on
`tRel 0` then has `otr`-code that matches on a closure (L1 stuck, the VM takes the accumulator
branch). `denote` is just as loose for closures, so `eval_sound`'s invariant gives no canonical
forms. Progress should hold for `vm_lambda_of_term` code; proving it needs a typed invariant on
L1 values (an L1 type-soundness result). The block-arity part of `wrong` alone could be derived
from typing as in `SimTyped.eval_ok_of_wt`.

## Checks
- `scripts/rocq-timing.sh theories/Compile/SimBack.v theories/Main/Halting.v`: no sentence over 2 s.
- `Print Assumptions`: `back`, `compile_program_terminates`, `eval_ok_not_wrong`: closed; the
  `_halting` theorems: the same axioms as `slice_theorem_full` / `vm_conv_sound` (MetaRocq base).
- Not done: `side_pre` (the loop's precondition) still needs `Hterm`: it is about calling the
  loop, before any run exists.

## Fixpoints (branch `fix-cofix`)
- `wrong`: a match on a `Vfix` has no branch (`no_branch`, as on a closure). New `wrong_apply`
  rules following `ok_apply_fix_*`: `wap_fix_nodef` (`nth_error defs i = None`), `wap_fix_rarg`
  (the recursive argument `nth_error (args ++ vs) (lf_rarg d)` exists and is `no_unfold`: neither
  `is_ctor_value` nor an accumulator; the VM unfolds on it, L1 is stuck: the documented
  deviation), `wap_fix_nolam` (constructor recursive argument, body not an `Llam`),
  `wap_fix_exact`, `wap_fix_over_body`, `wap_fix_over` (the unfolded body, or the application of
  its value to the remaining arguments, goes wrong; as `wap_exact`/`wap_over_body`/`wap_over`).
  `wap_fix_nodef`/`wap_fix_nolam` never fire on `wf_lam` code; `back` uses `wf_lam` instead.
- `eval_ok_det`, `eval_ok_not_wrong`: new cases for `ok_fix` and `ok_apply_fix_*`, closed by the
  tactics `unify_eqs` (identify `d`, the body, the recursive argument), `split_same` (two splits
  of `args ++ vs` at `#|ids|`) and `fix_contra`.
- `back`: `Lfix` evaluates at once (`ok_fix`); `back_apply_fix` replays `sim_apply_fix_*`:
  `vrel_fix_inv` gives `wf_lam` and `#|args| <= lf_rarg d`; partial / accumulator / unfold, then
  `fix_unfold_entry` and, by the number of arguments against `#|ids|`: grab, exact (body at the
  same `n` via `body_pre`), over (body, then `call_body` and the induction on the number of
  arguments: the rest is shorter than `vs` since `#|args| <= lf_rarg d < #|ids|`).
- `body_pre` is generalised like `call_body` (`body_at`/`env_at`, `fenv N pr`), so it serves
  closures (`clos_entry`) and unfolded fixpoints alike.
- Statements of `back`, `eval_ok_det`, `eval_ok_not_wrong`, `compile_program_terminates` and of
  Halting.v's theorems are unchanged (their meaning follows the extended `wrong`); Halting.v
  needed no change.
