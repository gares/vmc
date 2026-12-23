# VMC, round 6: primitive integers

*2026-12-19 to 2026-12-23. The theorems, the compiler and the verified C now cover Rocq's primitive integers and their 30 operations. The assumption on conversion with η is now proved. Pull requests #15 and #16, by Benjamin Grégoire.*

**State of the two pull requests.** #15 is in `main`. #16 was merged into the branch `prim-int`, not into `main`: `main` does not have it yet. The two together give exactly the files of `prim-int`, on which CI passed on 2026-12-23. In this report, "after #16" means that branch.

## Result

- **C code.** `c/src/vm_int63.c` has the 30 handlers `CHECK<OP>INT63`, verified with RefinedC, including the multiplication and the division on 128 bits. The verified loop runs them. **114 of the 141 instructions are verified; before, 84 were.**
- **Main theorem.** `Top.vm_conv_sound` now covers terms with integer literals and these operations. Its conclusion uses a conversion that also computes the operations on literals.
- **η is proved.** The hypothesis `eta_inv Σ` of rounds 4 and 5 is gone. The inversions of conversion with η are now a theorem (`EtaInvFinal.eta_inv_x_prim`). This improves the result for programs without integers too.
- **Lemmas in order (#16).** The generic lemmas are in `theories/Util`, and the others are next to the definition they are about. No model and no statement of a main theorem changes.

## Why the specification had to grow

MetaRocq has integer literals but no rule to compute with them: `1 + 2` is not convertible to `3`. We add one reduction rule for each operation.

MetaRocq's typing is not preserved by these new steps, because its own conversion does not know them. So we also extend the typing, and prove again what we need about it: confluence, substitution, validity and subject reduction. The proofs are done for any set of rules that satisfies some conditions, so that other primitive operations can use them. MetaRocq itself is not modified.

This is most of the work: `theories/Spec` goes from 1,444 to 34,337 lines.

Three statements that were first assumed turned out to be false. They were corrected and proved. One example is the transitivity of the extended conversion, which fails on terms with existential variables.

## What changed in the statement

| | Before | Now |
|---|---|---|
| Assumed and not proved | `wf Σ`, `eta_inv Σ` | `wf Σ`, `rew_guard prim_rules` |
| New hypotheses on the environment | | `ctors_bounded Σ`, `prim_consts_wf Σ`, `prim_table_wf Σ` |
| Relevance annotations in the conclusion | compared | not compared, as in Rocq's kernel |
| Axioms | 36 | 86 |

- **`rew_guard prim_rules`** states three of MetaRocq's axioms on the guard condition again, for the extended typing. It cannot be proved, because the guard condition of MetaRocq is abstract. It is a hypothesis, so `Print Assumptions` does not show it.
- **Relevance annotations.** The conclusion is a little weaker than before on this point.
- **Axioms.** The new ones are Rocq's axioms on primitive integers, and one of ours, `PrimOps.diveucl_21_ge`. It gives the result of `diveucl_21` in a case that Rocq's axioms left open. It is now also in Rocq (rocq-prover/rocq#23068), but not in the version that we use, 9.3.1.

## Size

Lines of Rocq in `theories/`, and of C in `c/src`.

| | Before | After #15 | After #16 |
|---|---|---|---|
| Util | – | – | 1,482 |
| Spec | 1,444 | 35,241 | 34,337 |
| Lambda | 16,287 | 18,057 | 17,671 |
| Compile | 22,032 | 22,939 | 22,516 |
| Machine | 5,126 | 5,777 | 5,909 |
| Refine | 8,320 | 9,474 | 9,263 |
| Repr | 11,321 | 15,096 | 14,764 |
| Main | 12,656 | 13,309 | 13,175 |
| **Total without tests** | **77,186** | **119,893** | **119,117** |
| Test | 4,427 | 4,512 | 4,512 |
| C code / headers | 2,629 / 3,199 | 3,825 / 4,330 | 3,825 / 4,330 |

## Checks

- **CI** passed on #15 and on #16: all the proofs, and the generated C proofs are the committed ones.
- **Reported by the pull requests, not run again for this report:**
  - 29 theorems checked for their axioms, all in the trusted base;
  - compiler against Rocq's: 468 terms, 467 identical, 1 skipped;
  - conversion test against Rocq's: 482 pairs, 480 agree, 1 known difference, 1 skipped.
- **No `Admitted`** in `theories/` or `c/src`.
- **Steps over 2 s:** five in #15, all in the computations of the tests, the slowest 2.7 s.

## Still open

1. **The main theorem is not yet applied to a program with integers.** All the programs in `theories/Test` use the empty table of operations (`no_prims`), for which `prim_table_wf Σ` always holds. We have not shown that this hypothesis holds for a real environment that declares `int` and its operations. A false hypothesis already made one of our theorems empty in round 4, so this comes first.
2. **The table of operations is trusted to be complete.** If an operation is missing from it, our compiler treats the operation as an axiom, while Rocq compiles it to its instruction.
3. **The conversion test on memory words** was run on 66 pairs with integers, with the handlers of Rocq and not the verified ones. The 28 pairs with carries and pairs of integers have no recorded run.
4. **Nothing was measured again:** neither the speed of the verified handlers for integers, nor the time to check the proofs one file at a time.
5. **Text to correct:** `README.md` and `docs/index.html` still say 84 instructions; `README.theorems.md` says that the loop does not reach the integer handlers; `c/PERF.md` lists primitive integers and cofixpoints as not verified.
6. **Not covered:** floats, arrays, strings, `SUBSTINSTANCE`, the readback of `vm_compute`, and constants whose value is a cofixpoint.

## Cost of the round

From the telemetry, 2026-12-19 06:13 to 2026-12-22 09:43 UTC (list-price estimates, not billed amounts). One session and 117 subagents, grouped by their descriptions, so the split is approximate.

| Work | USD (est.) | API calls | API time | Output tokens |
|---|---|---|---|---|
| Extended typing and its metatheory | 291 | 5,509 | 10.4 h | 4.15 M |
| Integers in the lambda language, compiler, machine, memory model and C | 290 | 5,457 | 8.7 h | 3.46 M |
| Conversion with η, relevance annotations | 254 | 4,562 | 9.9 h | 3.89 M |
| Main session | 103 | 867 | 1.8 h | 0.68 M |
| Merging with `main`, documentation | 32 | 737 | 0.9 h | 0.36 M |
| Generic lemmas (#16) | 26 | 570 | 0.7 h | 0.30 M |
| Tests of the Rocq MCP server | 3 | 139 | 0.2 h | 0.05 M |
| **Total** | **998** | 17,841 | 32.6 h | 12.89 M |

The commits of #16 made on 23 December are not counted: the telemetry in the repository stops before them. The cumulative estimate is about 3,740 USD, from the telemetry committed in the repository.

## Next

- Bring #16 into `main`.
- Apply the main theorem to a program with integers.
- Correct the text listed above, and measure again.
- Rebase the work on the extracted compiler (branch `extracted-compiler`), since the compiler changed.
