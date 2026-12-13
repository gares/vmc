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
