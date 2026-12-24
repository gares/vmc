# VMC, round 7: Rocq with the verified compiler

*2026-12-22 to 2026-12-23. Rocq can now be built with the bytecode compiler of `theories/Compile`, extracted to OCaml, in place of its own compiler. It compiles the whole test-suite, with the same code as Rocq's compiler. Pull request #18, branch `extracted-compiler`.*

## Result

- **The compiler that runs is the one that is proved.** Before, the theorem was about a Rocq port of Rocq's compiler, and Rocq ran its own OCaml compiler. Now `scripts/vmbuild.sh` builds Rocq with the port, extracted to OCaml.
- **Two extractions.**
  - `extracted` maps `nat` and `Z` to OCaml's `int`. This is fast, but the mapping is trusted.
  - `extracted-nat` keeps unary numbers. It trusts no mapping of numbers, but it is slow.
- **Four new builds.** `extracted` and `extracted-nat` use Rocq's interpreter. `vmc` and `vmc-nat` use the same two compilers with the verified C interpreter.
- **A switch at run time.** `VMC_COMPILER` chooses the compiler:
  - `model`, the default: the extracted compiler;
  - `strict`: the extracted compiler, and an error for a term outside the model;
  - `check`: both compilers, and an error at the first difference;
  - `stock`: Rocq's compiler.
- **Terms outside the model go to Rocq's compiler.** These are floats, strings, arrays, universe polymorphism, evars and section variables. Primitive integers, added to the model in round 6, are compiled by the extracted compiler.

## A faster emitter, proved equal to the old one

The first extraction compiled the test-suite, but it was very slow. One file, `success/cbn2.v`, took 422 s against 0.44 s with Rocq's compiler. The emitter of `theories/Compile/Emit.v` is written to be easy to reason about. It searches the labels and the relocations in lists, so it is quadratic in the size of the code, and it is not tail recursive.

`theories/Compile/FastEmit.v` (911 lines) adds an emitter written for speed, `to_memory_one`. It works like Rocq's `Vmemitcodes.emit`:
- it makes one pass over the instructions;
- it writes 0 for each reference to a label, and fills in the offset at the end;
- it keeps the relocations in a hash table, and the positions of the labels in a primitive array.

**`to_memory_one_ok'` proves it equal to `Emit.to_memory`.** So the main theorem applies unchanged. `Print Assumptions` shows only the axioms of primitive integers and arrays. No step takes more than 2 s.

Two changes to the extraction needed no proof:
- the operations of the state monad of `Bytegen` are inlined;
- `Nat.max` and the other operations that the Stdlib's mapping misses are mapped to `int`.

## Checks

- **Same code as Rocq's compiler.** With the `int` extraction, in `check` mode, all 2376 files of Rocq's test-suite pass. In every file, both compilers give the same code and the same relocations for every term. Four files print different output, and only in paths and timings.
- **Coverage.** The extracted compiler compiles 41,313 terms. 1,995 go to Rocq's compiler.
- **Unary numbers.** With `extracted-nat`, 2374 files pass. The two `cbn2.v` files reach the time limit of 600 s.
- **No `Admitted`**, and no proof step over 2 s.

## Performance

**Compile time.** These are the CPU time and the allocated memory of the bytecode compiler alone, summed over the whole test-suite in `check` mode:

| | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|
| Time | 1.57 s | 5.5 s (3.5×) | 19.4 s (77×)* |
| Allocated memory | 1.9 GB | 4.6 GB (2.4×) | 55 GB (174×)* |
| Slowest term | 0.10 s | 0.41 s | 15.4 s* |

\* Without the two `cbn2.v` files.

On `cbn2.v` with the `int` extraction, the extracted compiler went from 422 s to about 1.4 s. Rocq's compiler takes 0.3–0.4 s on this file.

**Run time.** The code that runs is the same, so `vm_compute` is as fast as before. These are ratios to stock Rocq, median of 5 runs:

| binary | church | int63 | list_sort | nat_fib | open_terms |
|---|---|---|---|---|---|
| 1.00 | 0.99 | 0.98 | 1.00 | 1.00 | 1.00 |

**Where the remaining gap comes from.**
- `Bytegen.compile` alone takes about as long as all of Rocq's compiler (1.2 s against 1.6 s on the test-suite). It keeps the labels of the branches of a match in a list. Rocq keeps them in an array.
- The emitter builds the words as a list and reverses it at the end. Rocq writes each word once into a buffer.
- The relocation table is persistent.
- A write into a primitive array allocates two blocks in Rocq's implementation, so arrays do not help here.

`tools/vmcompiler/RESULTS.md` gives the measurements of each step.

## What is trusted in addition

- The extraction, and its mappings: `nat` and `Z` to `int` (in `extracted` only), and primitive integers and arrays to the kernel's `Uint63` and `Parray`.
- The glue, `tools/vmcompiler/vmcglue.ml`. It translates Rocq's lambda terms to the model, and the model's code back to Rocq's. One choice in it: an immediate inside a pre-built value is read as a constructor tag below 2^16, and as an integer otherwise. Main's test plugin makes the same choice.
- A small patch of Rocq's kernel, `tools/vmcompiler/rocq-kernel.patch`. It calls the glue, builds Rocq's code from the extracted words, and compares two codes for `check` mode.

## Still open

1. **Compile time.** Optimization is in progress. The extracted compiler is still 3.5× slower than Rocq's on the test-suite. The unary extraction is too slow for large terms.
2. **The verified interpreter was not measured again after the rebase.** Main changed the C code in round 6, so the `vmc` builds need to be built and tested again.
3. **The conversion test** is still Rocq's OCaml code. Only the compiler is extracted.
4. **The glue and the kernel patch are trusted.** `check` mode tests them on the test-suite, but they are not proved.
5. **The Four Color Theorem** was not compiled with these builds. The kernel's OCaml code differs, so the switch's compiled plugins and libraries do not load. Running it would need Stdlib, MathComp and the Four Color library to be compiled again on each build.

## Cost of the round

The telemetry of this round is incomplete: the collector recorded the main session only from 2026-12-22 22:18 UTC, 149 API calls for 14 USD (list-price estimate). The usage log of the session (`logs/claude-usage.jsonl`) has every call of the main session from 17:03 UTC: 286 API calls, 0.26 M output tokens, 57 M tokens read from the cache and 0.6 M written to it. The subagents, which wrote part of the proofs of `FastEmit.v`, are not in either record. So we give no total.

## Next

- Make the compiler faster. `Bytegen` needs an array for the labels of a match, and the emitter could write the words in place.
- Build and test the `vmc` builds again on top of round 6.
- Extract the conversion test.
