# Handoff: return type of matches (M2 box "L1: compile the return type of matches")

Branch `case-type` (worktree `.claude/worktrees/case-type`), from main 27bd205.

## Plan / status
- [x] L1 syntax: `Lcase ci pt scrut brs` (pt = return-type code), `Lsort s`, `Lind ind`, `Lprod dom codom`.
- [x] L1 eval: atoms `Asort`, `Aind`, `Aswitch acc ci ρ pt brs`; products are `Vblock 0 [vd; vc]`;
      `eval_case_block` requires `0 < tag` (a match on a product is stuck).
- [x] Translate: tSort, tInd (empty instance only), tProd, predicate (`lambda_of_pred`).
- [x] Denote: `cs_prod`, `den_prod`, `da_sort`, `da_ind`, `da_switch` tied to `lambda_of_pred`; `eval_sound` re-proved.
- [ ] Compiler: Bytecodes (Const_sort, Const_ind), Bytegen (Lsort/Lind/Lprod, return type), Emit (GETGLOBAL/PUSHGETGLOBAL, foreign names in glob_env).
- [ ] L2: GETGLOBAL, PUSHGETGLOBAL + tests.
- [ ] Proofs: SimEmit, SimCompile, SimLabels, Sim, SimProgram, SimTyped, Slice.

## Design decisions
- Foreign names of the sort/inductive atoms in the global data come from the compilation
  environment (`glob_env` fields), see Bytegen.v / Emit.v.
