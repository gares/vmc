# Handoff: `Llet` and `Lval` (M2 box "L1: `Llet` and `Lval`")

Branch `llet-lval` (worktree `.claude/worktrees/llet-lval`), from main 9ff5c0e.
Status: DONE (box not ticked: to be reviewed). Full `dune build theories` passes, no `Admitted`,
no sentence over 2 s (`scripts/rocq-timing.sh`). Summary in PLAN.md (Findings, "`Llet` and
`Lval`, the VM's optimisation passes").

## What changed
- `Syntax.v`: `sconst` (`SCint`, `SCblock`), `Llet na d b`, `Lval c`.
- `Eval.v`: `value_of_sconst`, rules `eval_let`, `eval_val`.
- `Optimize.v` (new): `lval_pass`, `lift_lam`, substitutions (`sid`, `scons`, `slift`, `sliftn`,
  `sshift`), `csubst`, `can_subst`, `simplify`/`simplify_app`/`reduce_lapp` (fuel), `lsize`,
  `vm_fuel`, `occurrence`, `occur_once`, `is_value`, `remove_let`, `optimize`, `vm_lambda`,
  `vm_lambda_of_term`.
- `Otr.v` (new): `sred`, `sval_term`, `otr` (code for a term up to substitutive reduction),
  inversion lemmas, `otr_lam_cons`, `otr_lam_one`, `sconst_ind_all`, `lambda_ind_all`.
- `Denote.v`: `denote` with `otr` (closures: `den_clos ... : 0 < n -> otr (mkApps (lift0 n t)
  (rels n)) b -> ...`; `da_switch` with `otr` premises); `lot_otr`; `sval_denote`;
  `eval_sound_otr` (any code), `eval_sound` (translation) as a corollary. `clos_src` and the
  saturation lemmas are gone (`subst_saturate_gen` instead).
- `OptimizeCorrect.v` (new): `lval_pass_otr`, `csubst_otr`, `simplify_otr` (any fuel),
  `remove_let_otr`, `vm_lambda_otr`.
- Compiler: `Const_val` (Bytecodes.v), `push_local` and the `Llet`/`Lval` cases (Bytegen.v),
  `Emit.value_of_sconst` (Emit.v).
- Proofs: SimCompile (`wf_sconst`, `wf_lam`: `Llet` definition not an `Lrel`, `is_lrel`),
  SimLabels, SimEmit (`matchkp`, `advance_p`, window lemmas), Sim (`Post`/`PostN` with symbolic
  leading pops, `pend`, `sim_let`, `sim_val`, `vrel_sconst`), SimProgram (`eqb_sconst_eq`),
  SimTyped (`eval_ok_of_wt` over `otr`; `compile_program_correct_typed` on
  `vm_lambda_of_term`), Main/Slice.v and SliceSafe.v (`Htrans` on `vm_lambda_of_term`,
  `globals_tailcall` for pre-built blocks). Tests.v: tests 15-17.

## Open
- (Resolved, branch `pam-fix`.) The `wf_lam` condition "an `Llet`'s definition is not a
  variable" is gone: it excluded a real Rocq 9.3.0 bug (PUSHACCMANY reading unwritten slots,
  rocq-prover/rocq#22930); the verified C has the upstream fix (#22931, `c/DISCREPANCIES.md`
  row 137) and the simulation covers such lets.
- `simplify` with fuel `vm_fuel l` is believed to compute OCaml's result (fuel bounds the
  recursion depth); not proved. The differential test does not cover the passes yet.
- L4: C proofs of GETGLOBAL/PUSHGETGLOBAL (unchanged from case-type).
