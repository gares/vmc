# Handoff: return type of matches (M2 box "L1: compile the return type of matches")

Branch `case-type` (worktree `.claude/worktrees/case-type`), from main 27bd205.
Status: DONE. Full `dune build theories` passes, no `Admitted`, no step over 2 s
(`scripts/rocq-timing.sh`), `Print Assumptions` of `compile_program_correct_typed` and
`slice_theorem` unchanged (MetaRocq's base: funext, guard checking, primitive axioms);
`sim`, `compile_program_correct` closed. Summary in PLAN.md (Findings, "Return types of
matches, sorts, inductive types, products").

## What changed
- L1 `Syntax.v`: `Lcase ci pt scrut brs` (pt = return-type code), `Lsort s`, `Lind ind`,
  `Lprod dom codom` (codom = `Llam [na] B`, built without merging).
- `Eval.v`: atoms `Asort`, `Aind`, `Aswitch acc ci ρ pt brs`; products are `Vblock 0 [vd; vc]`;
  `eval_case_block` requires `0 < tag`; rules `eval_sort`, `eval_inductive`, `eval_prod`.
- `Translate.v`: tSort, tInd (empty instance), tProd, `lambda_of_pred` (predicate);
  `lot_spec`: `ls_case` (with `pt`), `ls_sort`, `ls_ind`, `ls_prod`.
- `Denote.v`: `cs_prod`, `den_prod`, `da_sort`, `da_ind`, `da_switch` tied to `lambda_of_pred`;
  `welltyped_prod_dom`; inversion lemmas `lot_Lsort_inv`, `lot_Lind_inv`, `lot_Lprod_inv`.
- Compiler: `Bytecodes.v` (`Const_sort`, `Const_ind`, `eqb_structured_constant`),
  `Bytegen.v` (return type compiled as vmbytegen; `glob_env` gets `ge_sort_key`, `ge_ind_key`),
  `Emit.v` (GETGLOBAL / PUSHGETGLOBAL; `value_of_const`, `globals ge`).
- L2 `Machine.v`: `Igetglobal`, `Ipushgetglobal` (+ `SR_getglobal`, `SR_pushgetglobal`); tests.
- Proofs: `SimEmit.v` (sections take `ge`; `sexec1 ge`; `decode_getglobal`,
  `decode_pushgetglobal`), `SimCompile.v` (`wf_lam`, `lambda_ind'`, static lemmas),
  `SimLabels.v` (`CL_mid` takes a list of function codes), `Sim.v` (`eval_ok`, `vrel`/`arel`,
  `sim_makeblock_gen`, `compile_lam_prod`, `sim_prod`, `sim_sort`, `sim_ind`),
  `SimProgram.v`, `SimTyped.v`. `Main/Slice.v` unchanged.

## Merge with main (M1 closure)
- L3 handlers `hy_getglobal`, `hy_pushgetglobal` in `Repr/Model.v` (`handler_y`), refinement in
  `Refine/SimSwitch.v`, progress in `Refine/Progress.v`, `loop_ops_full` in `Refine/Safe.v`;
  `globals_tailcall` in `Main/Slice.v` covers the sort/inductive accumulators.

## Open (for later work)
- L4: C proofs for GETGLOBAL, PUSHGETGLOBAL.
- `ar_switch` does not relate `pt` to the code at `typlbl` (readback/conversion will).
