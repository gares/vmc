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

On these workloads the compiler does not show: the extracted compiler, with
either extraction of the numbers, is within the noise of Rocq's (the runs of
each file vary by 2–10%), and `vmc` is within the noise of `hybrid-regs`.
The time goes to running the code, not to compiling it. The terms are small,
so these benchmarks do not measure the compiler on large terms.
