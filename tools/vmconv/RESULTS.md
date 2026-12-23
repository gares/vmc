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
| `reflect.v` | 0.31 s | 0.30 s | 3 µs | 18 µs | 318 MB / 318 MB |
| `big_list.v` | 0.16 s | 0.20 s | 0.10 s, 0.29 GB | 0.18 s (1.7x), 0.58 GB (2x) | 357 MB / 357 MB |
| `open_list.v` (20000 elements) | 4.56 s | 6.11 s | 4.46 s, 12.8 GB | 6.38 s (1.4x), 26.2 GB (2x) | 373 MB / 368 MB |
| `many.v` (whole file) | 1.77 s | 1.76 s | 2 ms for the 2000 tests | 8 ms for the 2000 tests | 493 MB / 492 MB |

These numbers were measured on an idle machine, after the three fixes of
the next section. When the conversion is a small part of the work, as in
proofs by reflection, where the comparison is `true` against `true`, the
checker costs nothing measurable. When the comparison is the work, the
`Qed` takes about 1.3 times as long with the checker as with Rocq's
test, and the checker allocates twice the memory of Rocq's test. The
peak memory of the process is the same. Before the fixes, the checker
took 4.4 times the time of Rocq's test and allocated 7.5 times its
memory.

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
