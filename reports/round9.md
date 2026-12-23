# VMC, round 9: Rocq with the verified conversion test

*2026-12-23. Rocq can now be built with the VM conversion test of VMC, extracted to OCaml, in place of its own `Vconv`. With the extracted compiler of round 7 and the verified C interpreter, the whole VM path in that build is code from the proof. Branch `extracted-conversion`, built on `extracted-compiler`.*

## Result

- **The conversion test that runs is the one that is proved.** The checker `cv` of `theories/Test/ConvL3Check.v` follows `conv3`, the model of `vconv.ml` on memory words of the main theorem. `cv_sound` proves that when it says "convertible", `conv3` holds. Before this round, the checker ran only in a differential test.
- **One build.** The variant `vmc` of `scripts/vmbuild.sh` now has the verified C interpreter, the extracted compiler and the extracted conversion test. The checker reads code words as opcode numbers, so it needs an interpreter without threaded code. The verified interpreter dispatches with a `switch`, so it qualifies.
- **A switch at run time.** `VMC_CONV` chooses the test:
  - `model`, the default: the checker;
  - `check`: both tests, and an error if they disagree;
  - `stock`: Rocq's test.
- **Values outside the model go to Rocq's test.** When the checker stops, Rocq's test gives the answer. This covers floats, arrays, strings, evars, section variables, and universe-polymorphic constants and inductive types.

## The checker reads the live heap

The checker is generic in how it reads a block of the heap, how it reads a code word, how it decodes the atoms, and how it runs the interpreter again. The glue, `tools/vmconv/vmcconv.ml`, gives it the running Rocq: the reading of blocks with `Obj`, Rocq's own decoders and comparison of universes, and the real interpreter for the re-entries.

The first version gave a number to each block that the checker met, as the differential test does, and kept the block in a table until the end of the test. Memory then grew with the whole size of the comparison, and a list of 20000 elements ran out of memory. Two changes to the checker fixed this, and its proof of soundness still holds:

- **Blocks are OCaml values.** The checker compared words for equality in one place, the search of a cofixpoint in its block. It now takes that equality as a parameter, `weqb`, assumed to reflect the equality of words. In the build, `weqb` is OCaml's physical equality, as in `vconv.ml`. The extraction then maps the type of block names to `Obj.t`, the blocks themselves. The OCaml compiler checks that the checker does no arithmetic on block names: it would not type-check on `Obj.t`.
- **The stack.** The checker now compares the last pair of fields of two blocks by a tail call. Before, the OCaml stack overflowed on a list of 20000 elements.

Last, the extraction represents the model's words and blocks by the OCaml values themselves (`tools/vmconv/vmcheap.ml`). An integer word is the immediate, a pointer word is the block, and a block is the heap block itself. So reading a block copies nothing. This cut the allocation by a third and needs no proof.

## Checks

- **Same answers as Rocq's test.** In `check` mode, all 2376 files of Rocq's test-suite pass, with the same results as stock Rocq. As in round 7, four files print a different output, and only in paths and timings.
- **Coverage.** The test-suite calls the VM conversion test 481 times. The checker answered 421 of them: 400 convertible, 21 not convertible. It stopped on 59 values outside the model, and Rocq's test answered them. Each time both answered, they gave the same answer.
- **The differential test** (`scripts/conv3diff.sh`) still finds no difference on any of its corpus files.
- **Proofs.** The whole development builds. `scripts/assumptions.sh` finds only the trusted base: 29 theorems, 86 axioms. No `Admitted`, and no proof step over 2 s.

## Performance

These are the workloads of `tools/vmconv/bench/`. Each lemma is proved with `vm_cast_no_check`, so the kernel runs the conversion test at `Qed`. Both tests were measured on the same values, in `check` mode.

| Workload | Rocq's test | extracted test | peak memory, Rocq's / extracted |
|---|---|---|---|
| A proof by reflection | the same `Qed` time | | 317 MB / 317 MB |
| 2000 small lemmas | the same time for the file | | 491 MB / 491 MB |
| Closed data: two lists of 3000 unary numbers | 0.11 s, 0.29 GB allocated | 0.49 s (4.4x), 1.44 GB (5.0x) | 355 MB / 356 MB |
| Open terms: two lists of 20000 elements stuck on a variable | 4.7 s, 12.8 GB allocated | 20.1 s (4.3x), 64.5 GB (5.0x) | 372 MB / 367 MB |

The times were measured on a quiet machine just before the last change
(the representation of `vmcheap.ml`), which cut a third of the
allocation; the machine was busy when that change was made, so its time
is to be measured again. The allocations are those of the last change.

When the conversion is a small part of the work, as in proofs by reflection, the extracted test costs nothing measurable. On the test-suite it takes 10–19 ms in all. When the comparison is the work, the extracted test takes about 4.4 times the time of Rocq's test, and allocates 5 times as much. It never uses more memory at a time.

The remaining cost is in the types of the checker. It takes the fields of a block as a list, and each reading is an `option`. Rocq's test reads the fields in place.

`tools/vmconv/RESULTS.md` gives the measurements of each step.

## A fix to the build of the verified interpreter

The build modes that compile the verified C into the same file as Rocq's interpreter (`hybrid-inline`, `hybrid-nosync`, `hybrid-regs`, and so `vmc`) no longer compiled after round 6. `vm_int63.c` defines its own copies of six `uint63_*` functions that Rocq's `rocq_uint63_native.h` also defines. `tools/vmbuild/gen_hybrid.py` now renames the verified copies around their `#include`. Rocq's own code keeps its own functions.

## What is trusted in addition

- The extraction, and its mappings: `nat` and `Z` to `int`, block names to `Obj.t`, and words and blocks to OCaml values (`vmcheap.ml`).
- The glue `vmcconv.ml`: the decoders of atoms, the comparison of sorts with Rocq's universe state, and the set-up of the interpreter runs.
- A patch to `kernel/vconv.ml`, which calls the glue.

## Still open

1. **Speed.** The extracted test still takes about 4.4 times the time of Rocq's test when the comparison is the work. Going further would need a checker that reads fields by position instead of as a list. That changes its types and its proof.
2. **The extraction keeps `nat` as OCaml's `int`.** There is no build of the conversion test with unary numbers, as there is for the compiler.
3. **The glue and the patch are trusted.** `check` mode tests them on the test-suite, but they are not proved.

## Cost of the round

The telemetry of this round is incomplete: it records the main session only from 14:43 UTC. The usage log of the session (`logs/claude-usage.jsonl`) has every call of the main session from 13:15 UTC: 123 API calls, 0.09 M output tokens, 27 M tokens read from the cache and 0.2 M written to it. So we give no total.
