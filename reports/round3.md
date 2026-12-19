# VMC, round 3: specifications of the instructions that can be read on their own

*2026-12-19, afternoon and evening. The RefinedC specifications of the instructions now state what each instruction does. What is proved about the VM does not change. The cofixpoints (17 to 19 December) came between [round 2](round2.md) and this round, and have no report yet.*

## Result

A specification used to say only that the instruction makes a step of the memory model (`handler … OP …`), often with a result described as "some word `w`". To learn which word, a reviewer had to open the rules in `theories/Repr/Model.v`.

Now `ACC`, for instance, says that `n` is the operand at `pc` (`vl_operand L pc0 = Some n`) and that the accumulator becomes the stack word at position `n` (`stk !! truncn n = Some w`).

| Specifications (84 instructions) | Number |
|---|---|
| State their effect since this round | 55 |
| Already did | 23 |
| Still give only the model's step, because of their many cases: `SWITCH`, `GRABREC`, `CLOSUREREC`, `MAKESWITCHBLOCK`, `PROJ`, `CLOSURECOFIX` | 6 |

- **The C code is unchanged**; only annotations and comments differ. So are the statements of the main theorems.
- **Axioms:** unchanged, 36, all in the trusted base. No `Admitted`.

## Main choices

- **Keep the `handler` line, next to the facts.** It says the same as the lines before it, and the proof of the dispatch loop uses it as it is. We first tried to remove it from `ACC`: the specification was just as clear, but the loop then had to rebuild the step, with 16 more lines of tactics and larger proofs.
- **One instruction first.** `ACC` was the test for each choice, measured before going on to the others.
- **`operand` for the bytecode.** The specifications use the model's own definition, through the notation `vl_operand`, instead of a raw list lookup. It is `None` at negative positions, where `Z.to_nat` silently gives position 0. RefinedC needed one rule to see through it, and the lemmas that establish the preconditions were restated.
- **`truncn` for `Z.to_nat`,** the name of the MathComp function that does the same: 0 for negative numbers.
- **The facts are checked, not just written:** claiming position `n + 1` instead of `n` in `ACC` makes its proof fail.

## Cost for the proofs

CPU time, one file at a time, same machine (8 cores). Data: `logs/proof-timing/instr-specs/`.

| Change | Proofs measured | Before | After | |
|---|---|---|---|---|
| Explicit effects | all 158 C proof files, better of 2 rounds | 1069 s | 1079 s | +0.9% |
| – instructions whose specification changed | 52 | 227 s | 230 s | +1.5% |
| – dispatch loop | 17 | 161 s | 167 s | +3.8% |
| – everything else | 89 | 681 s | 681 s | 0.0% |
| `operand` in all the specifications | loop and `vm_slice`, 51 files, 1 round | 409 s | 416 s | +1.8% |

- **The loop pays most,** because its proofs carry the facts of every instruction they call.
- **Compiled proofs** grow by 0.7% with the explicit effects. Their size was not compared for `operand`.
- **One round is not enough to see 1%.** The same version of one directory (`vm_ext`) took 22 to 28% longer in the first round than in the second, which is why the first measurement was done twice, in opposite orders. The +1.8% for `operand` comes from a single round.
- **Steps over 10 s:** in the second round, the same two files before and after: `rocq_makeswitchblock_default` (11.9 s) and `CLOSURECOFIX` (10.4 s). In the first round `APPTERM` (51 to 53 s) and `PUSHENVACCMANY` (13 to 14 s) were over it too, in both versions, and `SWITCH` once (11.0 s): the instability already noted for `APPTERM` in rounds 1 and 2.

## A gap found in the main theorem

Found on the same day, while correcting the website, and not fixed yet. **The main theorems say nothing when the environment contains a constant defined directly as a fixpoint, such as `Nat.add`,** even if the compared terms do not use it.

- **Why:** two loader hypotheses then contradict each other. `const_slots` makes the stored value of the constant a fixpoint, and `const_gd_ok` excludes fixpoints from the stored values. A short Rocq lemma confirms it, without axioms.
- **What it affects:** most real developments, the Four Color Theorem included. The verified interpreter does run them; it is the theorem that does not apply.
- **Why it was missed:** the audit looks for axioms, not for hypotheses that cannot hold together.
- **Where it is stated:** `Top.v`, `README.theorems.md`, `README.md` and the website. Fixing it is the first item of the plan, with a check that the hypotheses can hold for an environment containing `Nat.add`.

## Also in this round

- **Continuous integration:** every pull request, and every push to `main`, builds and checks all the proofs, unless it only changes documentation or logs. The opam switch is cached. The first run, which also built the switch, took 57 minutes.
- **License:** LGPL 2.1 or later; the C code derived from Rocq stays under 2.1 only. A `README.md` for the repository.
- **Website:** BB(5) among the applications, and 84 of 141 instructions verified.

## Cost of the round

From the telemetry, 2026-12-19 14:17 to 21:19 (list-price estimates, not billed amounts). One session, no subagent.

| Work | USD (est.) | API calls | API time | Output tokens |
|---|---|---|---|---|
| Specifications | 33.2 | 205 | 20 min | 0.14 M |
| README, license, CI, website, the gap | 6.3 | 47 | 5 min | 0.04 M |
| **Total** | **39.5** | 252 | 25 min | 0.17 M |

The cumulative estimate is 2,647 USD, of which about 549 since round 2, mostly the cofixpoints. The clean-up of the proof scripts (#2) was another session, 6.6 USD.

## Next

- Constants defined as fixpoints in the main theorems (the gap above).
- Rename the tactics that mostly call `lia`, so that their names say so.
- Assess BB(5), then primitive integers.
