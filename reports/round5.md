# VMC, round 5: the Four Color test, and the C interpreter's precondition

*2026-12-20, night and morning. The main theorem is applied to a program of the Four Color Theorem. For this program and the two of [round 4](round4.md), we also prove that the C interpreter is called in a safe state. One of the checks that this needed on each program is now a theorem about the compiler. Pull requests #7, #8, #11, #12 and #13.*

## Result

- **`FourColor.cf001_sound`** (`theories/Test/TopApplicable.v`): the reducibility check of the first configuration of the Four Color Theorem, against `true`. 206 declarations, 176 linked constants, 19,704 words of bytecode, 127,403 VM instructions, run inside Rocq. The hypotheses left are the same as in round 4: `wf Σ` and `eta_inv Σ`.
- **`vm_safe_co` for the six programs of the tests** (`theories/Test/SafeApplicable.v`, two programs for each theorem): the state from which each run starts is one on which RefinedC guarantees the C code. The only hypothesis is `wf Σ`.
- **`compile_program_pending`** (`theories/Compile/SimProgram.v`): compiled code keeps the arguments counted by `rocq_extra_args` on the stack, for every program that evaluates.

Axioms: unchanged, 36, all in the trusted base. No `Admitted`. The statements of the main theorems did not change.

## An empty theorem, and how it is now avoided

The hypothesis `wf Σ` of `Fix.fix_sound`, one of the two results of round 4, was false: the theorem said nothing. The same would have happened with the Four Color program.

- **Cause.** MetaRocq does not reproduce Rocq's universes exactly. It quotes template-polymorphic types such as `list` as if they had one fixed universe, and it leaves out the declaration of some levels.
- **Correction.** `Test/SetUniv.v` puts `Set` in place of the universe levels. This changes the sorts, not the code that runs.
- **Test.** `Test/WfCheck.v` declares the environments of the three tests again in Rocq's kernel, with only the levels and constraints that they list. The kernel accepts all three. It rejects those of `Fix` and `FourColor` as MetaRocq quotes them. This is a test and not a proof of `wf Σ`.

**This matters beyond our tests:** the main theorem does not apply directly to the quoted environment of a program that has this problem.

## The C interpreter's precondition

RefinedC guarantees the C code only when it is called in a safe state. We prove that the state is safe from static checks of the bytecode.

1. **The gap of round 4** (#11). One check, `depth_ok`, rejected every program with a constant whose value is a fixpoint. It only followed the code reachable from the start of the program, and such a value points straight into the code of its constant. It now starts from these values too, and accepts the six programs.
2. **The check is gone** (#13). It showed that the waiting arguments are on the stack. The proof that compiled code simulates the source program now carries this property, so it holds without a check. The check and its proof (757 lines) are removed, and no theorem gains a hypothesis.

Two checks are left on each program: the size of its words (`prog_small`) and the stack capacity (`stack_ok`).

## The Four Color program in one file

The test first used the package `coq-fourcolor`, which brings MathComp, Hierarchy Builder and Elpi: building the tests required installing all of them. It needs about 190 definitions and no theorem about them. They are now in `theories/Test/Cf001.v`, and these packages are no longer installed (#12). CI gains little: when its package cache is empty, building it took 42 minutes with them and 38 without.

The copy was compared with the original in Rocq: same bytecode, word for word, and same global data. The comparison found two mistakes in earlier versions of the copy.

## Still open

- **`stack_ok` for compiled code:** planned for later. It needs a proof that the maximal stack size computed by the compiler is large enough.
- **The precondition for the re-entries of the conversion test** (applying a closure, running a branch). The new property of compiled code holds for these runs too, but the rest is not proved.
- **`wf Σ`:** tested, not proved.
- **Variables of the context with a body**, and **the comparison of our loader with the real one:** as in round 4.

## Also in this round

- **Website:** the item saying that the comparison of two fixpoints is not covered is removed, and the three test programs are named.
- **New rule in `CLAUDE.md`:** only the authors merge pull requests opened by others.
- **First outside contributions:** a correction of `c/PERF.md` (#9) and an issue with four offers (#10), not answered yet.

## Cost of the round

From the telemetry, 2026-12-20 00:17 to 10:35, with a pause from 03:05 to 08:47 (list-price estimates, not billed amounts). One session, three subagents.

| Work | USD (est.) | API calls | API time | Output tokens |
|---|---|---|---|---|
| Main session: kernel check, single file, reviews, merging, website, report | 16.0 | 178 | 20 min | 0.14 M |
| Compiled code keeps the pending arguments (#13) | 12.7 | 87 | 14 min | 0.11 M |
| Four Color test (#7) | 5.8 | 64 | 12 min | 0.08 M |
| `depth_ok` and the precondition of the tests (#11) | 4.1 | 37 | 7 min | 0.06 M |
| **Total** | **38.6** | 366 | 54 min | 0.39 M |

The cumulative estimate is 2,751 USD.

## Next

- Assess BB(5), then primitive integers.
