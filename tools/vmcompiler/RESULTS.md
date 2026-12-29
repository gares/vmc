# Results of the Rocq build with the extracted compiler (2026-12-22)

The builds are those of `scripts/vmbuild.sh` at the Rocq 9.3.1 pin of
`rocq/`. Each build also compiles Rocq's Corelib, with its own compiler: in
`extracted` and `vmc` the bodies of the Corelib constants are compiled by
the extracted compiler (the default mode, `model`), and the build succeeds.

## The VM test-suite in `check` mode

`VMC_COMPILER=check scripts/vmtest.sh vm extracted vmc extracted-nat vmc-nat`:
each term is compiled by both compilers, and any difference in the code or
in the relocations stops Rocq. All 169 files of the VM part of Rocq's
test-suite pass on the four builds, with the same results as stock Rocq.
The extracted compiler and Rocq's compiler produced the same code for every
term that the extracted compiler compiled.

The counts of compiled terms (`VMC_COMPILER_STATS`) are dominated by the
65 files of `primitive/` (primitive integers, floats and arrays), which are
outside the model. In the Rocq processes that met no primitive value, the
extracted compiler compiled 9928 terms (over the four builds) and Rocq's
compiler 928. These 928 terms use section variables, universe polymorphism
or evars.

A first run found a bug in the glue. Rocq pre-builds the constant blocks of
a term (`Lval`), and these can contain primitive integers as OCaml
immediates. The glue read them as constant constructors, which made huge
unary numbers (a stack overflow in `nat`) and, more importantly, would have
given the model a term outside its IR. The patch of `kernel/vmlambda.ml` now
records, for each pre-built value, whether it is made of constructors only,
and the glue sends the other terms to Rocq's compiler.

## Primitive arrays (2026-12-29)

The glue now gives the model the array literals (`Lparray`, with the
pre-built literals of Rocq as `Const_blob` relocations, mapped back to the
same OCaml values) and the six array operations (`Lcamlprim`, with their
`Reloc_caml_prim` relocations). `VMC_COMPILER=check scripts/vmtest.sh vm
extracted`: the 169 files pass, with the same results as stock Rocq. On the
11 files of `primitive/arrays/`, each run alone with `VMC_COMPILER_STATS`,
the extracted compiler compiled all 553 terms and Rocq's compiler none, with
the same code and relocations as Rocq's (the counts above predate this
change).

## The time and memory of the compilation

In `check` mode the glue compiles each term with both compilers in the
same process. It measures the CPU time (`Sys.time`) and the allocated memory
(`Gc.allocated_bytes`) of each compiler on the terms both compile
(`VMC_COMPILER_STATS`, summed by `stats.py`). The time of the extracted
compiler includes the glue; the table also gives the part spent in the
extracted code itself. The two extractions ran separately, so Rocq's
compiler has two measures on the whole test-suite; the ratios are to the
measure of the same run.

| Workload | Terms | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|---|
| VM test-suite (169 files) | 3812 | 0.016 s, 24 MB | 0.097 s (5.9x), 103 MB (4.3x) | 0.773 s (46x), 503 MB (21x) |
| whole test-suite (2376 files, without the 3 below) | about 30300 | 0.14–0.18 s, 179–216 MB | 1.04 s (5.7x), 840 MB (3.9x) | 104 s (724x), 2375 MB (13x) |
| `success/cbn2.v` alone | 164 | 0.44 s, 784 MB | 422 s (950x), 6075 MB (7.7x) | |

On the whole test-suite, the slowest term took 0.32 s with `int` (Rocq's
compiler: 0.03 s) and 89 s with unary numbers (Rocq's compiler: 0.0015 s).
With unary numbers the file `success/SchemeEquality.v` hits the time limit
of the test (it compiles in 3.5 s with `int`).

The extracted compiler is slower than Rocq's in every case, and its cost
grows faster than the size of the term. On `cbn2.v` (a `decide equality` on
a large mutual inductive type), the split of the 422 s is:
`Bytegen.compile` 1.2 s, `Emit.to_memory` 420 s, and the glue's second call
to `Emit.emit_code` (for the positions of the relocation slots) 1.3 s. The
cost is in the second pass of the emitter (`Emit.assemble`), which uses two
linear searches where Rocq uses constant-time tables: `assoc_label` looks
up every label reference in an association list of all the labels (Rocq: an
array), and `find_reloc` compares every relocation slot with all the earlier
relocations, with a deep equality (Rocq: a hash table). Both are quadratic
in the size of the code. `Bytegen.compile` itself is within a factor of 3 of
the whole of Rocq's compiler.

Three files of the whole test-suite (`success/SchemeEquality.v`,
`success/cbn2.v`, `output/cbn2.v`) overflow the stack of 8 MB with both
extractions: the extracted functions on lists (e.g. `Emit.assemble`,
`Emit.emit`) recurse once per word or instruction, where Rocq's emitter
writes into a buffer in a loop. With `ulimit -s unlimited` the three files
compile, and the code is the same as Rocq's (`check` mode). The other 2373
files pass, with the same results as stock Rocq.

The Four Color Theorem cannot be compiled on these builds against the
switch's libraries: a `.vo` file records the digest of each OCaml plugin it
loads (e.g. `Ltac.vo` that of `rocq-runtime.plugins.ltac`), the plugins of
these builds differ from the switch's because the kernel's OCaml code
differs, so the switch's MathComp does not load. Compiling it would need
Stdlib, MathComp and the Four Color library compiled again on the build.

## With the faster emitter (`FastEmit.to_memory_tr`)

The extraction now uses `FastEmit.to_memory_tr` instead of `Emit.to_memory`.
It is the same function (`to_memory_tr_ok`, proved, no axiom), written with
tail calls only and with the relocation table hashed into a `PositiveMap`
of buckets. It also returns the positions of the relocation slots, so the
glue no longer calls `Emit.emit_code` a second time. The `int` extraction
also maps `Pos.of_succ_nat` (the successor, defined by recursion on its
argument) to `n + 1`.

| Workload | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|
| `success/cbn2.v` alone | 0.31 s, 784 MB | 3.1 s (10x), 5.6 GB (7.1x); was 422 s | |
| whole test-suite (2376 files) | 1.36 s, 1.8 GB | 11.7 s (8.6x), 12 GB (6.6x) | 18.1 s (76x), 45 GB (164x), without the 2 files of `cbn2.v` |

On `cbn2.v` the time of the extracted code splits into `Bytegen.compile`
0.89 s, `to_memory_tr` 1.89 s and the conversion of the words 0.10 s. The
slowest term now takes 0.43 s (Rocq's compiler: 0.03 s); it took 53 s.

With the `int` extraction, all 2376 files of the test-suite pass in `check`
mode with the default stack of 8 MB, with the same results as stock Rocq.
With unary numbers, the two files `cbn2.v` reach the time limit of the test
(600 s); the other 2374 pass.

The whole test-suite now includes the three files that overflowed the stack
before, so its numbers are not comparable with the ones of the previous
section. The time of a compiler is measured in a process where the other
compiler also runs, so the garbage collector's work can be charged to
either: Rocq's compiler measured 1.36 s here and 0.24 s on the run with
unary numbers (without `cbn2.v`, whose two files account for 1.57 GB of its
allocation). Take the time ratios as orders of magnitude.

## Where the time and the memory go

With `VMC_COMPILER_PROFILE=1` the glue measures each phase of the extracted
code separately: `Bytegen.compile`, then the three passes of
`to_memory_tr` (emission of the items, map of the labels, assembly), run a
second time only to be measured. On `success/cbn2.v` (`int` extraction):

| Phase | time | allocated |
|---|---|---|
| `Bytegen.compile` | 1.30 s | 2628 MB |
| emission (`items_rev`) | 0.82 s | 921 MB |
| map of the labels (`label_map_tr`) | 0.67 s | 882 MB |
| assembly (`assemble_tr`) | 0.44 s | 309 MB |
| Rocq's whole compiler, for comparison | 0.29 s | 784 MB |

`Bytegen.compile` is written in a state monad, and the extracted code
built a closure and a new state at each step. `Extract.v` now inlines the
operations of the monad (`Extraction Inline`), which changes no definition
and no proof. After that, on the same file:

| Phase | time | allocated |
|---|---|---|
| `Bytegen.compile` | 0.33 s | 801 MB |
| emission | 0.62 s | 921 MB |
| map of the labels | 0.73 s | 882 MB |
| assembly | 0.49 s | 309 MB |

`Bytegen.compile` alone now costs about as much as the whole of Rocq's
compiler; the rest is the emitter. The map of the labels allocates because
each insertion into the `PositiveMap` copies a path of the tree; Rocq
writes the position of a label into an array. The emission builds the list
of items, which Rocq does not build: it writes the words into a buffer
directly.

Two more changes followed. First, the map of the labels is now an array:
`FastEmit.label_pos` finds the largest label, writes the position of each
label into a primitive array (`PArray`) and reads it back, and falls back
on the `PositiveMap` if the labels do not fit in an array
(`label_pos_ok`). Second, `Extract.v` now maps the operations on `nat`
that `ExtrOcamlNatInt` misses: the Stdlib defines them in `Nat` and
copies them into `PeanoNat.Nat`, and the extraction maps only the names
it is given. Before this, `Nat.max` was the recursive function on unary
numbers, and finding the largest label took 173 s on `cbn2.v`.

On `success/cbn2.v` (`int` extraction), the passes measured separately:

| Phase | time | allocated |
|---|---|---|
| `Bytegen.compile` | 0.25 s | 801 MB |
| emission (`items_rev`) | 0.97 s | 921 MB |
| largest label (`max_label`) | 0.04 s | 0 MB |
| array of the labels (`label_arr_tr`) | 0.06 s | 90 MB |
| `label_pos` as a whole | 0.11 s | 90 MB |
| assembly (`assemble_tr`) | 0.16 s | 309 MB |

Without the profiling, over 3 runs, the extracted compiler takes 1.8 s
(5.8x Rocq's 0.31 s) and allocates 2.9 GB (3.7x Rocq's 784 MB): it took
3.1 s and 5.6 GB before these two changes. The emission of the items is
now most of the time.

On the whole test-suite (`VMC_COMPILER=check scripts/vmtest.sh all`), with
the same caveat on the time of Rocq's compiler as above:

| Workload | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|
| whole test-suite (2376 files) | 1.37 s, 1.8 GB | 6.8 s (5.0x), 6.4 GB (3.5x); was 11.7 s, 12 GB | 19.1 s (91x), 54 GB (201x), without the 2 files of `cbn2.v` |

With the `int` extraction all 2376 files pass, with the same results as
stock Rocq; the output of four files differs only in the paths and times
that they print. With unary numbers the two files `cbn2.v` still reach the
time limit, and the other 2374 pass. Its slowest term takes 15 s, and
almost all its time is in `to_memory_tr` (17.3 s of 19 s): the arithmetic
on positions in unary numbers.

We also tried an emitter that does not build the list of all the items:
each pass (largest label, array of the labels, assembly) folds its step
function over the items while it emits them. It was proved equal to
`Emit.to_memory`, but it was slower: 2.1 s and 4.3 GB on `cbn2.v`,
against 1.8 s and 2.9 GB, because each pass emits the items again and the
generic fold allocates a list and a tuple at each step. It is not kept.

`FastEmit.emit_instr_rev` then conses the items of each instruction onto
the accumulator directly (`emit_instr_rev_ok`: it is
`rev_append (emit_instr i) acc`), and `emit_rev` does the same in its
peephole cases: before, each instruction built a small list that
`rev_append` copied. On `cbn2.v` the emission went from 0.97 s / 921 MB to
0.48 s / 687 MB (profiled), and the whole extracted compiler from 1.8 s /
2.9 GB (5.8x) to 1.65 s / 2.7 GB (5.4x), over 3 runs without the profile.

Finally `FastEmit.to_memory_one` does the work of `to_memory_tr` in one
pass over the instructions, as `Vmemitcodes.emit` does: `emit1` mirrors
`emit_rev` case by case, but advances the state of the assembly directly
(position, words, array of the labels, relocation table, slots), passed
as separate arguments so that the extracted code allocates nothing per
word but its cons. A reference to a label is written as 0 and recorded
as a patch (a record of its position, label and offset); `finish` writes
the offsets while it reverses the words. `to_memory_one_ok'` proves it
equal to `Emit.to_memory`, with the same axioms as `to_memory_tr_ok` (the
primitive integers and arrays). On `cbn2.v`, over 3 runs:

| | time | allocated |
|---|---|---|
| `to_memory_tr` | 1.07 s | 1.9 GB (the whole compiler: 2.7 GB) |
| `to_memory_one` | 0.82 s | 1.35 GB (the whole compiler: 2.15 GB) |
| the whole extracted compiler | 1.65 s → 1.38 s | 2.7 GB → 2.15 GB |

Profiled: the largest label 0.13 s, the pass over the instructions
0.39 s / 534 MB, `finish` 0.31 s / 248 MB, `Bytegen.compile` 0.28 s / 801
MB. Sampling the allocations of the pass (OCaml's `Gc.Memprof`) gives:
the references of the tables of `Kswitch` and `Kclosurerec` about a
quarter, the relocation table about a fifth, the array of the labels
77 MB (each `Parray.set` allocates two blocks), the rest the words.

On the whole test-suite (`int` extraction), all 2376 files pass in
`check` mode, with the same four output differences in paths and times:

| Workload | Rocq's compiler | extracted, `int` |
|---|---|---|
| whole test-suite (2376 files) | 1.74 s, 1.8 GB | 6.4 s (3.7x), 4.8 GB (2.6x); was 6.8 s (5.0x), 6.4 GB |

Three more changes:

- The pass no longer writes into the array of the labels: it collects
  the definitions of the labels in a list, and the array is built after
  the pass from that list, which is short. This removes the first pass
  over the instructions that found the largest label (about a tenth of
  the time of the extracted code over the test-suite).
- The glue builds the table of the constructors of an inductive type once
  per term: `Bytegen.compile` asks for it at each match on that type, and
  the glue rebuilt it each time (100 MB on `cbn2.v`).
- `Vmemitcodes.of_words` (the kernel patch) takes the list of the words
  and writes them into the buffer in one pass, without an intermediate
  array.

On the whole test-suite (`int` extraction), all 2376 files pass in
`check` mode; with unary numbers the two files `cbn2.v` still reach the
time limit and the other 2374 pass:

| Workload | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|
| whole test-suite (2376 files) | 1.57 s, 1.8 GB | 5.6 s (3.6x), 4.5 GB (2.5x) | 21.5 s (96x), 54 GB (201x), without the 2 files of `cbn2.v` |

On `cbn2.v` the extracted compiler takes 3.9x the time of Rocq's and
2.6x its memory (2.0 GB). The machine was busier during these last runs
(Rocq's compiler took 0.57 s instead of 0.31-0.36 s), so only the ratios
are comparable with the numbers above.

What is left, on the whole test-suite: `Bytegen.compile` takes about as
long as Rocq's whole compiler (1.2 s against 1.6 s); `to_memory_one` takes
3.2 s, about half in the pass and half in `finish`, which reverses the
list of the words. The rest of the difference with Rocq's emitter is the
representation: the words are a list, built in reverse and reversed, where
Rocq writes them once into a buffer, and the relocation table is
persistent. Writing into a primitive array would not help: Rocq's
`Parray.set` allocates two blocks at each write, more than a cons.
`Bytegen` keeps the labels of the branches of a match in a list updated by
position (`set_nth`), which is quadratic in the number of constructors,
where Rocq uses an array; this costs 65 MB on `cbn2.v`.

## Microbenchmarks

`RUNS=5 scripts/vmbench.sh extracted-nat extracted hybrid-regs vmc-nat vmc`,
median of 5 runs in seconds (ratio to stock). `stock` is Rocq's interpreter
and compiler. `extracted` and `extracted-nat` are Rocq's interpreter with
the extracted compiler. `hybrid-regs` is the verified interpreter with
Rocq's compiler. `vmc` and `vmc-nat` are the verified interpreter with the
extracted compiler.

`Time Eval vm_compute`:

| File | stock | extracted-nat | extracted | hybrid-regs | vmc-nat | vmc |
|---|---|---|---|---|---|---|
| binary.v | 0.861 | 0.848 (0.98) | 0.861 (1.00) | 0.907 (1.05) | 0.900 (1.05) | 0.909 (1.06) |
| church.v | 0.665 | 0.667 (1.00) | 0.682 (1.03) | 0.725 (1.09) | 0.707 (1.06) | 0.719 (1.08) |
| int63.v | 0.386 | 0.383 (0.99) | 0.378 (0.98) | 0.464 (1.20) | 0.467 (1.21) | 0.470 (1.22) |
| list_sort.v | 1.460 | 1.435 (0.98) | 1.424 (0.98) | 1.534 (1.05) | 1.524 (1.04) | 1.561 (1.07) |
| nat_fib.v | 0.811 | 0.813 (1.00) | 0.819 (1.01) | 0.876 (1.08) | 0.870 (1.07) | 0.864 (1.07) |
| open_terms.v | 0.739 | 0.767 (1.04) | 0.714 (0.97) | 0.737 (1.00) | 0.739 (1.00) | 0.717 (0.97) |

The whole `rocq c` run (wall clock, which includes the compilation of the
constants of the file):

| File | stock | extracted-nat | extracted | hybrid-regs | vmc-nat | vmc |
|---|---|---|---|---|---|---|
| binary.v | 0.931 | 0.919 (0.99) | 0.929 (1.00) | 0.978 (1.05) | 0.977 (1.05) | 0.980 (1.05) |
| church.v | 0.756 | 0.751 (0.99) | 0.771 (1.02) | 0.812 (1.07) | 0.792 (1.05) | 0.805 (1.07) |
| int63.v | 0.449 | 0.441 (0.98) | 0.438 (0.98) | 0.526 (1.17) | 0.531 (1.18) | 0.531 (1.18) |
| list_sort.v | 1.532 | 1.503 (0.98) | 1.489 (0.97) | 1.603 (1.05) | 1.600 (1.04) | 1.629 (1.06) |
| nat_fib.v | 0.888 | 0.892 (1.00) | 0.893 (1.01) | 0.953 (1.07) | 0.952 (1.07) | 0.938 (1.06) |
| open_terms.v | 0.827 | 0.853 (1.03) | 0.809 (0.98) | 0.826 (1.00) | 0.828 (1.00) | 0.804 (0.97) |

These workloads measure the code that the VM runs, not the compiler: their
terms are small and their time goes to running the code, so the extracted
compiler, with either extraction of the numbers, is within the noise of
Rocq's (the runs of each file vary by 2–10%), and `vmc` is within the noise
of `hybrid-regs`. The section above measures the compiler.

## With primitive integers in the model

The model now covers primitive integers and their 30 operations
(`Luint`, `Lprim`, `Kprim`, `Const_uint`), so the glue translates them
and the extracted compiler compiles 41313 of the terms of the
test-suite, against 30754 before; 1995 terms remain outside the model
(section variables, floats, strings, arrays, universe polymorphism).
On the whole test-suite in `check` mode (`int` extraction):

| Workload | Rocq's compiler | extracted, `int` | extracted, unary `nat` |
|---|---|---|---|
| whole test-suite (2376 files) | 1.57 s, 1.9 GB | 5.5 s (3.5x), 4.6 GB (2.4x) | 19.4 s (77x), 55 GB (174x), without the 2 files of `cbn2.v` |

All 2376 files pass with the `int` extraction (the same four output
differences in paths and times); with unary numbers the two files
`cbn2.v` reach the time limit and the other 2374 pass.

The code that runs is the same, so the time of `vm_compute` does not
change (`RUNS=5 scripts/vmbench.sh extracted`, median of 5 runs, ratio
to stock): binary 1.00, church 0.99, int63 0.98, list_sort 1.00,
nat_fib 1.00, open_terms 1.00.

## With the words in a write-once array (2026-12-23)

The extraction now uses `WriteEmit.to_memory_wo`. It is the same function as
`FastEmit.to_memory_one` (`to_memory_wo_ok`, proved), but it writes the words
in order in an array, where `to_memory_one` builds a list and reverses it.
The array is the monad of `theories/Util/WriteOnceArray.v`, mapped to a
mutable OCaml array ([tools/writeonce](../writeonce/README.md)).

The numbers of this section compare the two emitters in the same Rocq build
(`VMC_EMITTER=list` or `array`), over the whole test-suite in `check` mode with
the `int` extraction. Each cell is the median of 3 runs. In two of them the two
emitters ran side by side; in the other they overlapped only in part. **They are
provisional**: other work ran on the machine, the time of the same compiler
varied by up to a factor of 2 between runs, and all the benchmarks will be
done again. Compare the ratios to Rocq's compiler, measured in the same
processes. The allocated memory does not vary.

| Time, ratio to Rocq's compiler | list | array |
|---|---|---|
| whole test-suite (2376 files) | 3.7x (3.7–3.9) | **2.8x** (2.5–2.9) |
| the two files `cbn2.v` | 4.1x (4.1–4.3) | **3.0x** (2.6–3.1) |
| all the other files | 1.75x (1.7–1.8) | 1.9x (1.85–2.0) |

| Allocated memory | Rocq's compiler | list | array |
|---|---|---|---|
| whole test-suite | 1.88 GB | 4.56 GB (2.4x) | 4.13 GB (2.2x) |
| the two files `cbn2.v` | 1.57 GB | 4.04 GB (2.6x) | 3.64 GB (2.3x) |
| all the other files | 0.31 GB | 0.52 GB (1.7x) | 0.49 GB (1.6x) |

- **The two files `cbn2.v` are about 90% of the time of the extracted compiler
  on the test-suite**, so they decide the total. The gain is there.
- **On the other files the array is not faster, and may be slightly slower.**
  Their terms are small. For each term the array emitter estimates the size,
  allocates the array and copies it.
- `success/cbn2.v` alone, 3 runs of each emitter in alternation on one core:
  3.4 s against 2.5 s in total (3.9x and 2.5x Rocq's compiler). The emitter
  goes from 2.1 s to 1.7 s, the conversion of the words to bytes from 0.10 s to
  0.02 s, and `Bytegen.compile`, whose code is the same, from 0.77 s to 0.38 s.
  A likely reason for the last one is that the garbage collector has fewer
  live lists to copy; we did not check it.

All 2376 files pass in `check` mode with both emitters, with the same results as
stock Rocq (the same four output differences in paths and times). The extracted
compiler compiles 41,284 terms and Rocq's compiler 1995.

With unary numbers (`extracted-nat`), 2374 files pass; the two files `cbn2.v` do
not finish within the time limit, as before. The estimate of the size is
computed in `Z`: with a unary number its conversion overflowed the stack on
these two files.

What is left in the emitter: the relocation table is persistent, and the array
of the labels and the patches of the final array use `PArray.set`, which allocates
at each write.

## Universe-polymorphic inductive types (2026-12-24)

The glue now gives the extracted compiler the terms with non-cumulative
universe-polymorphic inductive types (`Lind` with its instance); a term with
a cumulative one still goes to Rocq's compiler. Builds of
`scripts/vmbuild.sh` at the 9.3.1 pin, macOS arm64 (Apple M3 Max),
`VMBUILD=../vmc-build-univ`.

| Run | Before | Now |
|---|---|---|
| `vmtest.sh vm extracted` (169 files) | 169/169 | 169/169, 1 output difference (below) |
| terms compiled, extracted / Rocq's (test-suite and extra files) | 14682 / 1319 | 14912 / 1226 |
| the same, the 169 test-suite files only | | 14622 / 1220 |
| `vmtest.sh all extracted`, `VMC_COMPILER=check` (2376 files) | | 2376/2376, 3 output differences (paths, profiler timings); 44917 terms with the same code and relocations as Rocq's, 2660 by Rocq's alone |

The 1220 terms of the VM set left to Rocq's compiler are primitive strings,
floats and arrays and the values of primitive types (727), section variables
(202), sort qualities (165), primitive operations with a universe instance
(107), 8 terms with a cumulative inductive type and 11 evars. In check mode
the extracted compiler takes 3.4x the CPU time of Rocq's and allocates 2.3x
its memory, on the terms both compile.

The output difference of the VM set is `success/vm_univ_poly_match.v`, which
sets `Dump Bytecode`: Rocq's compiler prints the code it builds, and the
extracted compiler, which builds the words directly, prints nothing. The terms
of that file use a universe-polymorphic class, so they went to Rocq's
compiler before. The results of the file are the same.

`tools/vmbuild/tests/PolyInd.v` (polymorphic inductive types, cumulative and
not) passes in `check` mode: 80 terms with the same code as Rocq's, 1 with a
cumulative type left to Rocq's compiler.
