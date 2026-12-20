# VMC, round 4: the main theorem applies to real programs

*2026-12-19, evening and night. The main theorem was true, but its hypotheses could not all hold for most real programs, so it said nothing about them. It is now applied to two programs quoted from Rocq. The round started from the gap reported at the end of [round 3](round3.md).*

## Result

`theories/Test/TopApplicable.v` applies `Top.vm_conv_sound_same_type` to:

- **`Ring.ring_sound`:** the normalisation and comparison of (X + Y)² and X·X + 2·(X·Y) + Y·Y by the code of the `ring` tactic, against `true`. 49 declarations, 7,243 words of bytecode, 4,177 VM instructions.
- **`Fix.fix_sound`:** two different recursive functions on `nat`, `S (f p)` against `1 + g p`, compared without being applied. The comparison goes under the binders and through the branches of stuck matches.

> **Correction, 2026-12-20.** As merged in this round, `Fix.fix_sound` said nothing: its hypothesis `wf Σ` was false, because the environment that MetaRocq quoted did not declare some universe levels. This was found while applying the theorem to the Four Color Theorem, and fixed there (`theories/Test/SetUniv.v`). The other results of the test (the runs, the conversion test) did not depend on it. `Ring.ring_sound` is not affected: Rocq's kernel accepts its environment as quoted.

Everything about the VM, the compiler, the loader and the conversion test is proved, by computation. **Two hypotheses are left:** `wf Σ` (MetaRocq takes the guard condition as an axiom) and `eta_inv Σ` (standard properties of conversion with eta that MetaRocq lacks). Axioms: unchanged, 36, all in the trusted base. No `Admitted`.

## The gaps

All were in our model or in the statement. None is a bug of the VM or of Rocq's compiler.

| Gap | What was wrong | Fix |
|---|---|---|
| Constants whose value is a fixpoint (`Nat.add`) | a hypothesis on the global data excluded them | weaker hypothesis; the static check records the one fact that needed it |
| `ACCUMULATE` code | the VM allocates it outside the program; we looked for it inside, where the compiler model put none | at the end of the code image |
| `POP n; STOP` (return code of a branch of a stuck match) | the same | the same, for every `n` the program can need |
| `MAKEACCU n` (a recursive function replaced by a variable) | the same | the same, up to a number that the user of the theorem chooses |
| `let … in` written by the user | not translated: a constant using one was treated as having no body | translated |
| One set of constants for both sides | their values hold code positions, which depend on the size of the program | each side has its own compiler environment, with no relation assumed |

**Why they were missed:** the audit looks for axioms, and Rocq does not complain about hypotheses that no program satisfies. The first gap was found by reading. The others came from trying to apply the theorem.

## New, to apply the theorem to a program

- **A loader of constants and its checker** (`Compile/Link.v`). It runs the body of each constant, as Rocq does, and a proved checker accepts its result for a given program. This was an assumption before.
- **The initial memory** (`Refine/Load.v`) and **the memory-level machine as a function** (`Refine/Exec.v`; no collections, no cofixpoints).
- **All the hypotheses on one side from computations** (`Main/VmCheck.v`), and **the conversion test run in Rocq** (`Test/ConvL3Run.v`).

The ring test takes about 45 s. Eight of its steps are over our 2 s limit (14 s at most); all are computations on the program.

## Still open

- **The C interpreter's precondition for real programs.** RefinedC guarantees the C code only when it is called in a safe state. We prove that the state is safe from static checks of the bytecode, and one of them, `depth_ok`, rejects every program that links a constant whose value is a fixpoint: it only follows the code reachable from the start of the program. Both test programs are rejected. The theorems of `Top.v` do not use this check, but the link from the C code to their hypotheses is incomplete for such programs. The gap is older than this round.
- **The same precondition for the re-entries of the conversion test** (applying a closure, running a branch) is not proved.
- **Variables of the context with a body** (`x := t`): the VM loads their value, the theorem treats them as opaque.
- **The real loader is not compared with ours:** no test reads the global data of a running VM.

## Also in this round

- **Tactics renamed** (#5): 60 tactics of the C annotations now say which goal they close, with `lia` in the name when it does the main work (`vm_solve` is `vm_stack_lia`). Two unused ones deleted, two near-duplicates merged. Proof times did not change beyond noise on the 8 files measured.
- **`README.theorems.md`:** how each hypothesis is validated, and how stuck matches and fixpoints are compared.
- **Comparison with Rocq:** the compiler on 358 terms and the conversion test on 388 pairs, no unexplained difference; `let`s are now covered by both.
- **CI** also installs MetaRocq's quoting tool. A run takes 15 to 20 minutes with the cached switch.

## The Four Color Theorem as a test: the estimate

The plan is to apply the theorem to the reducibility check of one configuration. The job files take the real VM 1,627 s for 633 configurations, about 2.6 s each: 0.3 to 3 billion instructions, by a rough estimate. Our model runs about 36,000 per second inside Rocq, so an average configuration would take hours to a day. The test will therefore assume that the run returns `true`, observed outside Rocq on the real VM, and prove the rest. What then matters is the size of the code, which is measured first.

## Cost of the round

From the telemetry, 2026-12-19 21:19 to 2026-12-20 00:17 (list-price estimates, not billed amounts). One session, seven subagents.

| Work | USD (est.) | API calls | API time | Output tokens |
|---|---|---|---|---|
| Main session: merging, ring test, reviews, documentation | 28.2 | 283 | 30 min | 0.21 M |
| `MAKEACCU` and its test | 11.7 | 97 | 16 min | 0.13 M |
| `let … in` | 6.2 | 53 | 9 min | 0.07 M |
| `POP n; STOP` | 4.8 | 55 | 8 min | 0.06 M |
| Loader of constants | 4.5 | 40 | 9 min | 0.07 M |
| Initial memory and run | 4.3 | 41 | 8 min | 0.06 M |
| One environment per side | 2.9 | 22 | 4 min | 0.03 M |
| Renaming the tactics (Sonnet) | 2.4 | 98 | 4 min | 0.03 M |
| **Total** | **65.1** | 689 | 88 min | 0.65 M |

The cumulative estimate is 2,712 USD.

## Next

- The Four Color Theorem test, code size first.
- The C interpreter's precondition for real programs (`depth_ok`).
- Assess BB(5), then primitive integers.
