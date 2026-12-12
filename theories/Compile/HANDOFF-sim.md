# Handoff: L1 -> L2 compiler simulation (M1)

Status: DONE. No `Admitted` in `theories/Compile/`. Build: `opam exec --switch=<repo> -- dune build --root .`.

## Files
- `SimEmit.v`: emission layer (`placed`, `step1`, `matchk`, `advance`, decoding).
- `SimCompile.v`: static compiler facts (`wf_lam`, `mono`, `sfx`, `compile_lam_case`, loops).
- `SimLabels.v`: `deflabels`; `compile_lam_labels`, `compile_labels`: the labels defined in the
  compiled segments are distinct (invariant `CL`, see the file header).
- `Sim.v`: relations and the simulation for code in context.
- `SimProgram.v`: assembled programs, whole-program correctness and L2 safety.
- `SimTyped.v`: `eval_ok_of_typed` (the block-arity premise of `eval_ok` follows from typing)
  and `compile_program_correct_typed`.

## Main results
- `Sim.sim`: mutual simulation for `eval_ok` / `eval_args_ok` / `apply_ok` with motives
  `P_eval`, `P_args`, `P_apply` (section `Rel`, parameters `ge c gd lpos ak`).
- `SimProgram.compile_program_correct`: from position 0 with the free variables in `rocq_env`,
  the machine reaches STOP with a representation of the value in `accu`.
- `SimProgram.compile_program_safe`: every reachable state makes a step; `run` halts.
- `SimTyped.compile_program_correct_typed`: same from `eval` + typing (+ `wf_lam`).
- `Print Assumptions`: `sim`, `compile_program_correct`, `compile_program_safe` are closed;
  the typed corollary uses MetaRocq's base (funext, guard checking, primitive axioms), as
  `eval_sound`.

## Design points (Sim.v)
- `entry a w args stk`: function entry state with a free accumulator `a`. The accumulator is
  dead at function entry; leaving it free lets the state GRAB/ACCUMULATE sees with all
  arguments at once stand for the entry of the partial application/accumulator applied to the
  remaining ones (needed for `apply_partial`/`apply_accu` with extra arguments).
- `done_ret`: after RETURN, either back in the caller or `exists a, norm (entry a w extras ..)`.
- `env_rel`: stack variables at `sp[sz - in_stack[i]]`, free variables at env field `2 + q`,
  with `1 <= j` for every `FVrel j` of the table.
- `mode`: how the branches of a match end (`Return k` tail, or `Branch l` through the frame
  pushed by PUSH_RETADDR); `case_spec` (inversion of the compiled match), `reach_switch`,
  `branch_post`, `branch_env`, `saved_ok` (saved stack of MAKESWITCHBLOCK).

## Remaining deviations / open items
- `wf_lam` (compiler side conditions: immediate constant tags, < 245 non-constant
  constructors, < 2^24 constant ones, block tags in [1, 245), non-empty binders/applications/
  blocks, scoping) is a hypothesis of the theorems.
- The switch-atom relation (`ar_switch`) records the SWITCH position and table sizes only;
  readback/conversion (M2) will likely need the compiled branches.
- `vrel` takes the atom-key map `ak` as a parameter (`Arel n` is `atom_id k` with `ak k = n`).
