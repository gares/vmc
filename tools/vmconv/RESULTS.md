# Results of the Rocq build with the extracted conversion test (2026-12-23)

The build is `scripts/vmbuild.sh vmc` at the Rocq 9.3.1 pin of `rocq/`:
the verified interpreter (as `hybrid-regs`), the extracted compiler
(`VMC_COMPILER=model`, the default) and the extracted conversion test.
All measurements were made on the same machine, an Intel Core Ultra 7
255HX.

## The test-suite in `check` mode

`VMC_CONV=check VMC_CONV_STATS=FILE scripts/vmtest.sh all vmc`: each VM
conversion test runs both the extracted checker and Rocq's `conv_val`,
on the same values, and any difference in their answers stops Rocq.

All 2376 files of Rocq's test-suite pass, with the same results as
stock Rocq. As with the extracted compiler alone, four files print a
different output, and only in paths and timings.

The test-suite calls the VM conversion test 481 times, in 77 Rocq
processes:

| Answer of the checker | Tests |
|---|---|
| convertible | 400 |
| not convertible | 21 |
| stopped on an atom outside the model (a universe-polymorphic constant or inductive type, an evar, a section variable) | 35 |
| stopped on a value it does not read (floats, arrays, strings) | 24 |

When the checker stops, Rocq's test answers. Each time both answered,
they gave the same answer.

These tests are small: the checker takes 13 ms in all (the slowest
test 1.6 ms) and allocates 15 MB, against 0.8 ms and 0.5 MB for Rocq's
test.

## Workloads

The four files of `bench/`, compiled with `rocq c` on the `vmc` build,
with `VMC_CONV=stock` (Rocq's test) and `VMC_CONV=model` (the checker).
The time of `Qed` and the peak memory of the process are medians of 3
runs.
The time and the allocation of the two tests on the same values come
from one run in `check` mode (`VMC_CONV_STATS`).

| Workload | `Qed`, Rocq's test | `Qed`, checker | Rocq's test alone | checker alone | peak memory, Rocq's / checker |
|---|---|---|---|---|---|
| `reflect.v` | 0.30 s | 0.30 s | – | 24 µs | 317 MB / 317 MB |
| `big_list.v` | 0.16 s | 0.94 s | 0.17 s, 0.29 GB | 0.94 s (5.4x), 2.7 GB (9.4x) | 356 MB / 916 MB |
| `open_list.v` | 0.17 s | 2.67 s | 0.11 s, 0.29 GB | 2.69 s (24x), 2.8 GB (9.5x) | 358 MB / 918 MB |
| `many.v` (whole file) | 1.87 s | 1.89 s | – | 31 ms for the 2000 tests | 492 MB / 491 MB |

When the conversion is a small part of the work, as in proofs by
reflection, where the comparison is `true` against `true`, the checker
costs nothing measurable. When the comparison is the work, the checker
is 5 times slower than Rocq's test on closed data and 24 times slower on
open terms.

## Where the time and the memory go

The checker names blocks by numbers (the `blk` of the memory model), not
by OCaml pointers. So the glue gives a number to each block that the
checker meets, and keeps the block in a table until the end of the test.
That table is a GC root, because the collector moves blocks. Then:

- **Memory grows with the whole size of the comparison.** Rocq's test
  keeps only the values that are still in use. The glue keeps every block
  it has read, and every result of the interpreter. On `open_list.v` with
  20000 elements instead of 3000, Rocq's test takes 4.5 s and the checker
  runs out of memory. Rocq's test itself is quadratic on this workload.
- **Each reading allocates.** The checker reads a block as a list of
  model words, and each field that is a pointer gets a new number.
- **The first version was much slower.** It kept the reading of each
  block in a hash table, as the differential test does, and searched
  the closures it had met in a list. `big_list.v` took 18.3 s instead
  of 0.94 s, and `open_list.v` with 20000 elements ran out of memory after
  169 s instead of 28 s. Reading a block again is correct, because the
  checker reads nothing that changes. The closures are now found by the
  address of their code, which is not in the OCaml heap.

A checker that worked on OCaml values directly would avoid the table.
For that, the type of blocks would have to be abstract in the checker,
with only equality and the reading of a block. That is a change to
`ConvL3Check.v` and to its proof of soundness.

## A fix to the one-file build modes

The modes of `tools/vmbuild/gen_hybrid.py` that put the verified files in
the same C file as Rocq's interpreter (`hybrid-inline`, `hybrid-nosync`,
`hybrid-regs` and the variants based on them, including `vmc`) no longer
compiled after primitive integers were verified. `vm_int63.c` defines its
own copies of six functions that Rocq's `rocq_uint63_native.h` also
defines (`uint63_addmuldiv`, `uint63_head0`, `uint63_tail0`,
`uint63_mulc`, `uint63_div21` and `uint63_div21_aux`). The generator now
renames the verified copies with `#define` around the `#include` of the
verified files. The verified handlers then call the verified copies, and
Rocq's own code keeps its own.
