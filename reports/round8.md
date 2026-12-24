# VMC, round 8: the verified compiler writes its code in an array

*2026-12-23. The verified bytecode compiler, extracted to OCaml, built the code as a linked list and reversed it. It now writes each word once, in order, in a mutable array. The Rocq code stays purely functional, and the proof that it is the compiler of the main theorem still holds. Branch `write-once-emitter`, pull request #19, after #18.*

## Result

- **A write-once array, proved, that extracts to a mutable array.** `theories/Util/WriteOnceArray.v`. In a microbenchmark, writing one million integers is about 10 times faster than with a list that is reversed, and allocates 2 words per element instead of 6.
- **The emitter uses it.** `theories/Compile/WriteEmit.v`. `to_memory_wo_ok` proves that it gives the same words, relocations and slots as the emitter of round 7.
- **On the whole test-suite the extracted compiler goes from 3.7 to 2.8 times the time of Rocq's compiler.** The gain comes from two large files. On the others there is none (see [Performance](#performance)).

## The idea

A functional program cannot write in a buffer. Rocq has primitive arrays, but they are persistent: after a write, the old version can still be read. This has a cost: each write allocates two blocks. With them, the emitter would be slower than with a list.

The emitter does not need old versions. It writes the cells from the first to the last, and each one once. So we give it an interface that allows only this, the monad `Writer`:

| Operation | |
|---|---|
| `push x` | writes the next cell |
| `length` | the number of cells written |
| `read i` | the cell `i`, or `None` if it is not written |
| `run n d m` | creates an array with room for `n` cells, runs `m` on it, and copies the cells written to a primitive array |

- **In Rocq**, the state of the monad is a primitive array and a primitive integer that counts the cells written. The specification relates each program to a function on lists: `push` appends an element. `run_ok` says that `run` returns the array of that list.
- **At extraction**, the pair is replaced by a mutable OCaml array of 43 lines (`tools/writeonce/wobuf/wobuf.ml`), whose `push` changes the array in place.
- **Why this is correct:** the module is sealed, so the type of the monad is abstract and no operation returns the array. A program cannot keep an old version of it and write to it again. Rocq rejects a program that tries.
- **The monad costs nothing at run time.** The extraction inlines it, and the array becomes one more argument of the recursive function. Without the inlining, each step allocates closures: 19 words per element instead of 2.

## Two details

- **Labels.** A jump forward needs an offset that is not known yet, and Rocq's emitter patches its buffer later. A write-once array cannot be patched. The emitter writes 0, records the reference, and patches the array that `run` returns.
- **Size.** The array has a fixed size, so a first pass estimates it. We do not prove that the estimate is large enough. The program compares it with the number of words written, and uses the old emitter if it was too small. The theorem covers both cases.

## Performance

**These numbers are provisional.** Other work ran on the machine, and all the benchmarks will be done again.

*Microbenchmark*, ns per integer written, ranges over two runs:

| | n = 100 | n = 10,000 | n = 1,000,000 | words allocated |
|---|---|---|---|---|
| list, then reversed | 3.7–4.0 | 9.0–9.2 | 89–93 | 6 |
| Rocq's persistent arrays | 8.0–8.5 | 13–14 | 58–60 | 7 |
| write-once, not inlined | 12–13 | 14 | 19 | 19 |
| **write-once, inlined** | 3.6 | 6.8–9.1 | 8.6–9.2 | 2 |

*The extracted compiler on Rocq's test-suite*, ratio to Rocq's compiler, median of 3 runs. Both emitters are in the same build:

| | list (round 7) | write-once array |
|---|---|---|
| Time, all 2376 files | 3.7× | **2.8×** |
| Time, the two files `cbn2.v` | 4.1× | **3.0×** |
| Time, all the other files | 1.75× | 1.9× |
| Allocated memory, all files | 2.4× (4.56 GB) | **2.2×** (4.13 GB) |

- **Two files are about 90% of the total**, and the gain is there. They compile a `decide equality` on a large mutual inductive type.
- **On the small terms of the other files there is no gain**, and perhaps a small loss. Estimating the size, creating the array and copying it have a cost for each term.
- The code is the same as before, so the time of `vm_compute` does not change.

`tools/vmcompiler/RESULTS.md` and `tools/writeonce/README.md` give the details.

## Checks

- **Same code as Rocq's compiler.** All 2376 files of the test-suite pass in `check` mode, with both emitters.
- **The mutable array against the proved one.** They give the same results on 20,000 random programs, and a test checks that the extraction does not move a reading after a write.
- **Axioms.** `to_memory_wo_ok'` uses only the axioms of primitive integers and arrays. There is no `Admitted`.
- **Slow steps.** One `Qed` (`emitM_ok`) takes 2 to 3 s, over our threshold of 2 s.

## What is trusted in addition

- The mapping of the six names of the module `Cells` to `wobuf.ml`. In the extraction with unary numbers too.
- That programs use `Writer` and never `Cells`. Nothing enforces it.
- The mapping of `WriteEmit.word_index` to `Uint63.of_int` (in the `int` extraction).

## Still open

1. **Measure again** on an idle machine.
2. **Small terms.** The emitter could keep the list for them, or reuse the array.
3. **The rest of the gap.** The relocation table and the array of the labels are still persistent, and `Bytegen` updates a list by position. The table is not write-once, so it needs another interface.

## Cost of the round

Not counted: the telemetry of this session is not archived yet.
