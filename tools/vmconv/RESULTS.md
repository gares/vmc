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

These tests are small: the checker takes 10 ms in all (the slowest
test 1.2 ms) and allocates 14 MB, against 0.9 ms and 0.5 MB for Rocq's
test.

The differential test of the checker (`scripts/conv3diff.sh -r switch`,
which uses the same checker with numbered blocks) still finds no DIFF
on any of its corpus files, after the changes below; the only KNOWN
case is the one its README describes.

## Workloads

The four files of `bench/`, compiled with `rocq c` on the `vmc` build,
with `VMC_CONV=stock` (Rocq's test) and `VMC_CONV=model` (the checker).
The time of `Qed` and the peak memory of the process are medians of 3
runs. The time and the allocation of the two tests on the same values come
from one run in `check` mode (`VMC_CONV_STATS`).

| Workload | `Qed`, Rocq's test | `Qed`, checker | Rocq's test alone | checker alone | peak memory, Rocq's / checker |
|---|---|---|---|---|---|
| `reflect.v` | 0.30 s | 0.30 s | – | 19 µs | 317 MB / 317 MB |
| `big_list.v` | 0.16 s | 0.51 s | 0.11 s, 0.29 GB | 0.49 s (4.4x), 2.2 GB (7.5x) | 355 MB / 356 MB |
| `open_list.v` (20000 elements) | 5.07 s | 19.6 s | 4.7 s, 12.8 GB | 20.1 s (4.3x), 96.6 GB (7.5x) | 372 MB / 367 MB |
| `many.v` (whole file) | 1.81 s | 1.82 s | – | 12 ms for the 2000 tests | 491 MB / 491 MB |

When the conversion is a small part of the work, as in proofs by
reflection, where the comparison is `true` against `true`, the checker
costs nothing measurable. When the comparison is the work, the checker
takes about 4.4 times the time of Rocq's test and allocates 7.5 times
its memory, on closed data as on open terms. Its peak memory is the
same as with Rocq's test.

## How the checker reads the heap

The checker of `ConvL3Check.v` names blocks with the type `blk` of the
memory model. The extraction makes this type `Obj.t`, so a pointer word
holds the OCaml block itself. This is possible because the checker does
not compute with the names of blocks: it only passes them to `look` and
to the primitives. Two changes to the checker made this so; both keep
its proof of soundness:

- `current_cofix_c` compares words with a parameter `weqb`, assumed to
  reflect the equality of words. Before, it used a decidable equality,
  which compares the names of blocks as numbers. In the build, `weqb` is
  OCaml's physical equality, as in `vconv.ml`.
- `cargs` compares the last pair of fields of two blocks by a tail call.
  With 20000 elements in a list, the OCaml stack overflowed before.

The OCaml compiler checks the first point: an operation on numbers
applied to an `Obj.t` would not type-check.

The first two versions of the glue gave a number to each block the
checker met, and kept the block in a table until the end of the test.
That table is a GC root, because the collector moves blocks. So memory
grew with the whole size of the comparison, and each reading allocated
more. The figures of those versions, with `open_list.v` at 3000
elements:

| Version | `big_list.v`, checker alone | `open_list.v` (3000), checker alone | `open_list.v` (20000) |
|---|---|---|---|
| numbers, with a cache of the readings | 18.3 s | – | out of memory after 169 s |
| numbers, without the cache | 0.94 s (5.4x), peak 916 MB | 2.69 s (24x), peak 918 MB | out of memory after 28 s |
| OCaml blocks | 0.49 s (4.4x), peak 356 MB | 0.63 s (5.8x), peak 358 MB | 20.1 s (4.3x), peak 367 MB |

The remaining cost is in the readings: the checker reads each block as
a list of model words, which allocates a list cell and a word for each
field. Rocq's test reads the fields in place.

## Less allocation in the readers

`VMC_CONV_MEMPROF=1` samples the allocations of the checker. On
`big_list.v` the glue made two thirds of them: for each block read, a
copy of the block as a record (3 words) in a `Some` (2 words), a list of
its fields (3 words per field) and a box for each pointer field (2
words). The checker itself allocates `Some (W3block (t, fs))` (5 words).

`Extract.v` now extracts the model's words and blocks to `Obj.t`, with
the functions of `vmcheap.ml`: an integer word is the immediate, a
pointer word the block, and a block the heap block itself, whose fields
are listed when the checker takes it apart. The proofs do not change.

| Workload | Rocq's test | checker before | checker now |
|---|---|---|---|
| `big_list.v`, allocated | 0.29 GB | 2.16 GB (7.5x) | 1.44 GB (5.0x) |
| `open_list.v` (20000), allocated | 12.8 GB | 96.6 GB (7.5x) | 64.5 GB (5.0x) |

What is left for each block read is the list of its fields, the `Some`
of `look` and the checker's `Some (W3block (t, fs))`: they come from the
types of the checker and of `conv3`, which take the fields of a block as
a list.

Representing only the words in this way, and keeping the copy of the
block, saved 13% of the allocation: the copy is most of the cost. The
test-suite in `check` mode still passes (2376 files, the same 481 tests
and answers).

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

## Where the time goes, and three fixes

A CPU profile of the checker alone and of Rocq's test alone (the program
counter sampled every millisecond of CPU time, in the process of
`rocqworker`) explains most of the difference. On `open_list` (20000
elements) the checker took 19.2 s and Rocq's test 4.6 s. Almost no time is
spent in the interpreter: each element is a match stuck on the variable,
which keeps its argument, a unary number of size up to 20000. So the test
mostly compares chains of blocks with one field, about 2·10⁸ of them.

1. **The compiler flags.** With Rocq's flags (`-O3 -unbox-closures`),
   flambda gives the mutually recursive functions of the checker one
   environment of about 60 values: the parameters of `cv` and the fields of
   the two records of oracles. Every call copies all of them to the stack,
   and these copies took 80% of the time of `cwhd`. The checker and its
   heap readers are now a library of their own in Rocq's `kernel/`,
   compiled with `-Oclassic` (`kernel-vmcconv.dune`): 19.2 s became 10.5 s.
2. **The tag of a block.** OCaml 4.14's `Obj.tag` is a C function that
   first looks the pointer up in the page table. This takes half of the
   time of Rocq's own test, and 20% of the checker's, which read it three
   times per block. The checker now reads it with a C stub of its own
   (`vmcheap_stubs.c`, the header's tag, with no lookup), once per block.
   The comparisons of integers (`Z.eqb` and the others) are now OCaml's,
   instead of a walk on the bits of the numbers.
3. **Reading by position.** `cv` now compares two blocks of plain tags
   field by field, by position (`cfields` in `ConvL3Check.v`), with no
   list of the fields and no value built for the block. The extraction
   maps the tag, the size and the field `i` of a block to functions that
   read the OCaml block in place.

| Workload | checker before | checker after | Rocq's test |
|---|---|---|---|
| `open_list` (20000) | 19.2 s | 6.0 s | 4.6 s |
| `big_list` (time of `Qed`) | 0.49 s | 0.20 s | 0.17 s |

These times come from one run each, on a machine with other work (load
about 3): they are indicative. The test-suite in `check` mode passes
(2376 files; the same 481 tests and answers), with the compiler in `check`
mode too, and `scripts/conv3diff.sh -r switch` reports 0 DIFF.
