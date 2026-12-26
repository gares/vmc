# Performance of the verified C interpreter

What it costs to run Rocq 9.3.1 with the C code proved in this directory, what
the cost comes from, and which parts of the speed are covered by the proofs.
The main results are measured at the 9.3.1 pin, every variant (`stock`
included) built from the same `rocq/` by `scripts/vmbuild.sh`. The
experiments that explain the cost (LTO, inlining, register pinning) were
measured earlier, at 9.3.0 and with 72 verified handlers; they are kept, marked
9.3.0, because only the comparison between variants matters there.

**In short:** compiled into the interpreter as one unit, with the machine
registers kept in CPU registers as upstream does, the verified handlers run at
the speed of upstream's own handlers under the same `switch` dispatch:
0.97–1.01× at 9.3.1 with 81 verified handlers (0.96–1.03× at 9.3.0), and
0.99–1.01× with every verified handler on macOS arm64 (2026-12-24).
What remains against stock Rocq is the dispatch technique. Stock uses threaded
code (computed `goto`), and the verified code cannot. That costs 3–26%,
depending on the workload, on the Intel machines measured with gcc, and
1.2–2.9× on an Apple M3 Max with clang.

## What is verified

- **The handlers.** `vm_slice.c`, `vm_ext.c` and `vm_fix.c` hold one function
  per instruction (`step_<OP>`), 81 in all (72 at 9.3.0, before the fixpoint
  instructions of `vm_fix.c`; 80 before MAKEACCU). Each works on a
  `struct vm_state` holding the registers `pc`, `sp`, `accu`, `env`, `extra`,
  the global data and the atom table.
  RefinedC proves each one implements one step of the L3 model. None is
  trusted (`rc::trust_me`).
- **The dispatch loop.** `rocq_interprete_slice` (`vm_loop.c`) is verified too. It dispatches
  through a tree of range functions, because one 62-case `switch` was too slow
  to prove. RefinedC has no computed `goto`, so the verified loop cannot use
  threaded code.
- **Trusted:** the OCaml runtime calls (`rocq_alloc_small`, `caml_alloc_shr`,
  `caml_initialize`, `caml_modify`), the stack check and reallocation (`rocq_check_stack`,
  `rocq_ensure_stack`, `realloc_rocq_stack`), and the C compiler. The full
  list is in [README.theorems.md](../README.theorems.md#what-is-trusted)
  and in `DISCREPANCIES.md`.
- **Not verified:** the primitive operations on floats, arrays and strings
  (the `CHECK*FLOAT*` and `CHECKCAMLCALL*` instructions), which run
  upstream's code in every build. Since the measurements below were made,
  the cofixpoint instructions (`vm_cofix.c`, `vm_force.c`), the thirty
  `CHECK<OP>INT63` of primitive integers (`vm_int63.c`) and `SUBSTINSTANCE`
  (`vm_ext.c`; it calls OCaml's `UVars.subst_instance_instance` through the
  trusted `rocq_subst_instance_vm`) were verified, and the builds run them;
  the Intel benchmarks below were not re-run since (the cost of the glue per
  instruction is the same); the macOS benchmark of 2026-12-24 runs them all. The fixpoint
  instructions (`CLOSUREREC`, `GRABREC`, `OFFSETCLOSURE*`, `vm_fix.c`) run
  the verified code in the 9.3.1 builds, upstream's in the 9.3.0 ones.

## How it is measured

`scripts/vmbuild.sh <variant>` builds Rocq from a copy of `rocq/` (9.3.1 since
the re-pin; 9.3.0 for the measurements marked so). The
generator `tools/vmbuild/gen_hybrid.py` takes upstream's `rocq_interp.c` and
makes every verified instruction call `step_<OP>` instead of upstream's
handler. All other instructions keep upstream's code. The verified `.c` files
are compiled unchanged in every variant; only the glue around them and the
compilation change.

**Checks** (`scripts/vmtest.sh`):
- At 9.3.1, `stock`, `switch`, `hybrid` and `hybrid-regs` pass the VM part of
  the test-suite (169 files, outputs identical), and `stock`, `hybrid` and
  `hybrid-regs` the full test-suite (2376 files; the only output differences
  are Ltac profiler timings and a warning that wraps differently with the
  test directory's path). Re-run after MAKEACCU was verified (81 handlers):
  `hybrid` and `hybrid-regs` 169/169, `hybrid-regs` 2376/2376, the same 4
  output differences. The verified MAKEACCU runs only in the conversion's
  fixpoint re-entries: 8 times on a small `vm_compute` of two fixpoints, 40
  times in `tools/difftest/conv/FixPairs.v` (gdb breakpoints on
  `step_MAKEACCU` in `hybrid`, on its inlined line in `hybrid-regs`).
- Re-run with `SUBSTINSTANCE` verified (2026-12-24, macOS arm64, `hybrid`
  against the switch's Rocq): VM set 169/169, full test-suite 2376/2376 (4
  output differences: load paths printed by `success/Print.v` and Ltac
  profiler percentages); `audit` passes 149 of the 169 files, the 20 others
  stop on floats, arrays or strings. `tools/vmbuild/tests/SubstInstance.v`
  gives the switch's output on `hybrid` and `audit`; it runs
  `step_SUBSTINSTANCE` 30 times (lldb breakpoint in `hybrid`'s
  `rocqworker`).
- Re-run with universe-polymorphic inductive types (2026-12-24, macOS arm64,
  every variant built in `../vmc-build-univ`, `stock` included): VM set
  169/169 on `hybrid` with stock's outputs, 149/169 on `audit` (the same 20
  stops); full test-suite 2376/2376 on `hybrid` (the 4 output differences
  above). `tools/difftest/upstream/cumulind.v` and `cumulind_eq.v` are
  accepted by `stock`, `hybrid`, `audit` and `extracted`: the disagreement of
  `cumulind.v` is in upstream's conversion, which every build runs.
- All of them reject `tools/difftest/upstream/pushaccmany.v` with the correct
  `vm_compute` results; 9.3.1 has the PUSHACCMANY fix. At 9.3.0 stock and
  `switch` accepted it (proving `False`) and every verified variant rejected it.
- At 9.3.0, every variant passed the VM set (160 files) and `hybrid` the full
  test-suite (2350 files).

**Benchmark:** `scripts/vmbench.sh` times `vm_compute` on six workloads in
`tools/vmbuild/bench/`. Each number is the median of 7 interleaved runs, on 8
cores (load about 2 for the 9.3.0 runs; 6–7 falling to 1.4 during the first
9.3.1 run, 1.5–3 during the MAKEACCU run; runs vary by a few percent at
most). The machine is an i7-1165G7 (Tiger Lake). Build products live outside
the repository: `../vmc-build-931/` (9.3.1, `VMBUILD`'s default) and
`../vmc-build/` (9.3.0).

| Variant | What changes |
|---|---|
| `stock` | Upstream's Rocq: threaded code (computed `goto`), `pc`/`sp`/`accu` pinned to `r15`/`r14`/`r13`. At 9.3.1 built by `scripts/vmbuild.sh stock`; at 9.3.0 the opam switch's |
| `switch` | Upstream's interpreter with `switch` dispatch instead of threaded code; nothing else changed. The baseline for "same dispatch" |
| `hybrid` | Verified handlers in separate files; registers copied into the struct and back around each instruction; every handler a real call |
| `hybrid-lto` | `hybrid` with link-time optimisation (`-flto`): 60 of 72 handlers inlined (9.3.0) |
| `hybrid-inline` | The verified files `#include`d into the interpreter: every handler inlined, but the struct stays in memory (its address is a GC root) |
| `hybrid-nosync` | Inlined, and the interpreter's registers *are* the struct's fields: no copy per instruction |
| `hybrid-regs` | `hybrid-nosync` with `pc`, `sp`, `accu` pinned to `r15`/`r14`/`r13` as upstream does, copied to the struct only around inlined handlers (the copies compile to register moves or vanish). Since MAKEACCU: MAKEACCU runs on a second, rooted struct; the cofix path is inlined; `-falign-jumps=32` |

## Results

Seconds. Ratios are against `switch`, which uses the same dispatch.

### macOS arm64, every handler verified (9.3.1; 2026-12-24)

Apple M3 Max (16 cores), Apple clang. All variants built from the same `rocq/`
by `VMBUILD=../vmc-build-univ scripts/vmbuild.sh VARIANT`, with the verified
handlers of this directory at the time (fixpoints, cofixpoints, primitive
integers, `SUBSTINSTANCE` included). `vmc` is `hybrid-regs` with the
extracted compiler. Command: `RUNS=7 VMBUILD=../vmc-build-univ
scripts/vmbench.sh switch hybrid hybrid-regs vmc`, holding the shared build
lock so that no build ran meanwhile; median of 7 interleaved runs of `Time
Eval vm_compute`; load average about 9 at the start (other sessions), 3 at
the end; the runs of each cell vary by 1–4%.

| Workload | stock | switch | hybrid | hybrid-regs | vmc | hybrid-regs vs stock |
|---|---|---|---|---|---|---|
| binary | 0.577 | 1.026 | 2.756 (2.69×) | 1.023 (1.00×) | 1.023 (1.00×) | 1.77× |
| church | 0.555 | 1.186 | 2.378 (2.01×) | 1.185 (1.00×) | 1.181 (1.00×) | 2.14× |
| int63 | 0.232 | 0.679 | 1.701 (2.51×) | 0.681 (1.00×) | 0.685 (1.01×) | 2.94× |
| list_sort | 0.775 | 1.880 | 4.620 (2.46×) | 1.879 (1.00×) | 1.886 (1.00×) | 2.42× |
| nat_fib | 0.471 | 0.867 | 2.015 (2.32×) | 0.867 (1.00×) | 0.865 (1.00×) | 1.84× |
| open_terms | 0.409 | 0.502 | 0.817 (1.63×) | 0.498 (0.99×) | 0.500 (1.00×) | 1.22× |

As on the Intel machines, the verified handlers inlined (`hybrid-regs`) cost
nothing against upstream's under the same dispatch, and the extracted compiler
(`vmc`) does not change the time of the code. The gap to stock is the
dispatch: `switch` takes 1.2–2.9× stock's time here, against 1.03–1.26× on the
i7-1165G7. With clang every handler returns to the head of the `switch`
(bounds check, register copies, one shared indirect branch), where threaded
code ends each handler with its own indirect branch; register pinning does
not apply under clang (upstream disables it), so `hybrid-regs` is
`hybrid-nosync` here. `hybrid`, whose handlers are calls, takes 1.6–2.7×
`switch`'s time; on `int63` it is 7.3× stock (5.8× on 2026-12-19, before the
handlers of `vm_int63.c` ran in the builds: in `hybrid` each one is now a
call).

At 9.3.1, 81 verified handlers (MAKEACCU included; 2026-12-14):

| Workload | stock | switch | hybrid | hybrid-regs | hybrid-regs vs stock | switch vs stock |
|---|---|---|---|---|---|---|
| binary | 1.03 | 1.18 | 2.88 (2.45×) | 1.17 (1.00×) | 1.14× | 1.14× |
| church | 0.95 | 1.16 | 2.99 (2.58×) | 1.13 (0.97×) | 1.19× | 1.22× |
| int63 | 0.46 | 0.58 | 1.60 (2.75×) | 0.57 (0.97×) | 1.23× | 1.26× |
| list_sort | 1.69 | 2.01 | 4.93 (2.46×) | 2.00 (1.00×) | 1.19× | 1.19× |
| nat_fib | 0.91 | 1.02 | 2.44 (2.38×) | 1.03 (1.00×) | 1.12× | 1.12× |
| open_terms | 0.74 | 0.77 | 1.16 (1.51×) | 0.77 (1.01×) | 1.04× | 1.03× |

The same run also timed the earlier `hybrid-regs` (80 handlers, built
before MAKEACCU): 0.98–1.02× `switch`; the new one is 0.96–1.03× its time.
Against the first 9.3.1 run below, every variant is within about 5%.

At 9.3.1, 80 verified handlers (first run):

| Workload | stock | switch | hybrid | hybrid-regs | hybrid-regs vs stock | switch vs stock |
|---|---|---|---|---|---|---|
| binary | 1.03 | 1.19 | 2.79 (2.35×) | 1.20 (1.01×) | 1.16× | 1.16× |
| church | 0.96 | 1.16 | 2.98 (2.57×) | 1.16 (1.00×) | 1.21× | 1.21× |
| int63 | 0.46 | 0.58 | 1.53 (2.65×) | 0.58 (1.01×) | 1.27× | 1.26× |
| list_sort | 1.68 | 2.00 | 4.79 (2.39×) | 1.98 (0.99×) | 1.18× | 1.19× |
| nat_fib | 0.91 | 1.03 | 2.33 (2.26×) | 1.04 (1.01×) | 1.15× | 1.14× |
| open_terms | 0.72 | 0.74 | 1.11 (1.51×) | 0.76 (1.04×) | 1.06× | 1.02× |

Against 9.3.0, `stock`, `switch` and `hybrid-regs` are unchanged within about
5%. `hybrid` is 8–15% slower than at 9.3.0 on five workloads and unchanged on
`open_terms` (2.26–2.65× `switch`, was 2.01–2.21× in the first run below). The 8 fixpoint instructions now run the verified handlers, and in
`hybrid` each one pays the out-of-line call and the register copies. Every
benchmark is a recursive fixpoint, so `GRABREC` and `OFFSETCLOSURE*` run on
each recursive call. In `hybrid-regs` these handlers are inlined like the
others: no call to any `step_` function or `vm_fix.c` helper is left in
`rocq_interprete`, only `rocq_makeswitchblock_cofix` (inlined too since the
MAKEACCU rebuild, below).

### A second machine, and the Four Color Theorem (9.3.1, 81 handlers; 2026-12-17)

These measurements were made on a different machine: an Intel Core Ultra 7
255HX (Arrow Lake), 20 cores, with the builds `stock`, `switch` and
`hybrid-regs` made again at the 9.3.1 pin. They are the numbers of the
project's web page (`docs/index.html`).

The four workloads of the web page, median of 7 runs, seconds. `int63.v` is
left out because it runs primitive integers, which are outside the verified
fragment, and `nat_fib.v` is left out of the page too:

| Workload | stock | switch | hybrid-regs | hybrid-regs vs stock | switch vs stock |
|---|---|---|---|---|---|
| binary | 0.975 | 1.049 | 1.014 | 1.04× | 1.08× |
| church | 0.721 | 0.788 | 0.769 | 1.07× | 1.09× |
| list_sort | 1.559 | 1.660 | 1.654 | 1.06× | 1.06× |
| open_terms | 0.843 | 0.865 | 0.860 | 1.02× | 1.03× |

On this machine `switch` dispatch costs 3–9%, against 3–26% on the
i7-1165G7, and `hybrid-regs` is as fast as `switch` or slightly faster.

The Four Color Theorem (`coq-fourcolor` 1.4.3, with MathComp 2.6), measured
by `scripts/vmbench-fourcolor.sh stock hybrid-regs` with 3 runs and 8
parallel jobs: every one of its 119 files is compiled again on each build,
against the copy installed in the switch. The time is CPU time (user +
system), summed over the files, median of 3 runs:

| Build | All files | The 49 `job*.v` files |
|---|---|---|
| stock | 1908.6 s | 1626.9 s |
| hybrid-regs | 1980.5 s (1.04×) | 1698.3 s (1.04×) |

All runs: stock 1898.9, 1908.6, 1938.2 (`job*.v`: 1618.8, 1626.9, 1655.8);
hybrid-regs 1956.3, 1980.5, 1993.0 (1676.4, 1698.3, 1710.8). The slowest
stock run is faster than the fastest hybrid-regs run. The `job*.v` files
prove configurations reducible with `exact <: isT` (a `vm_cast`): 22 of the
22.5 seconds of `job499to502.v` are its `Qed`, where the kernel runs the VM,
and 39 of 40 stack samples taken with gdb during that `Qed` (on stock) are
in `rocq_interprete` (the other one in the garbage collector).

A first version of this measurement was wrong: it passed the switch's
`-coqlib` to every build, and `rocq c` runs the `rocqworker` program found
next to the coqlib, which contains the VM. So every build ran the switch's
interpreter, and the three builds took the same time (about 2020 s, with
runs varying by 8%). `tools/vmbuild/fcbench.py` now passes each build's own
coqlib. The small-program numbers above were not affected:
`tools/vmbuild/vmbench.py` passes no `-coqlib`.

The build `audit` of `scripts/vmbuild.sh` (hybrid-regs that stops on any
instruction that still runs upstream's code, and on the trusted cofix
helpers) compiles all 119 files (`RUNS=1 scripts/vmbench-fourcolor.sh
audit`): the Four Color Theorem runs only verified handlers.

### Rooting, the cofix path and the dispatch alignment (9.3.1, 81 handlers)

In `hybrid-nosync`/`hybrid-regs` the struct's `global_data` and `atom_tbl`
are not GC roots. MAKEACCU reads `atom_tbl` after allocating, so it needs a
rooted copy. Three ways were built and timed in the run above (seconds, and
ratio to the unaligned default `rst`):

| Workload | `rootall` | `rst, nocofix` | `rst` (unaligned) | `rst`, `-falign-jumps=32` (default) | `rst`, `-falign-jumps=64` |
|---|---|---|---|---|---|
| binary | 1.33 (1.12×) | 1.17 (0.99×) | 1.19 | 1.17 (0.99×) | 1.16 (0.98×) |
| church | 1.49 (1.16×) | 1.26 (0.98×) | 1.29 | 1.13 (0.87×) | 1.14 (0.88×) |
| int63 | 0.69 (1.00×) | 0.69 (0.99×) | 0.69 | 0.57 (0.82×) | 0.57 (0.82×) |
| list_sort | 2.05 (1.04×) | 1.97 (1.00×) | 1.97 | 2.00 (1.01×) | 1.96 (0.99×) |
| nat_fib | 1.12 (1.08×) | 1.04 (1.00×) | 1.03 | 1.03 (0.99×) | 1.03 (0.99×) |
| open_terms | 0.83 (1.11×) | 0.75 (1.01×) | 0.75 | 0.77 (1.03×) | 0.75 (0.99×) |

- **`rootall`**: the struct's own `atom_tbl` registered as a local root
  (what the generator first did; as written, `CAMLxparam1(vmc_st.atom_tbl)`,
  it did not even compile). The struct's address escapes, so GCC keeps it in
  memory: `rocq_interprete` grows from 5091 to 7291 instructions, from 595
  to 1456 stack accesses (613 stores into the struct). It costs 0–16%.
- **`rst`** (kept): MAKEACCU, the only handler that reads one of the two
  fields after a call that may collect, runs on a second struct whose two
  fields are roots, copied from and back to the first around the step. The
  first struct is scalar-replaced, and the stores of `global_data` and
  `atom_tbl` before each step are dead and removed: none is left (82,
  vector stores of the pair, in the same code with neither struct rooted
  and the cofix path out of line; 80 in the build before MAKEACCU).
  Setting the fields only before the handlers that read them was tried
  too: once the stores are dead, it yields the same code up to scheduling,
  so the generator keeps setting them before every step, which does not
  depend on a hand-kept list.
- **`nocofix`**: `rocq_makeswitchblock_cofix` left out of line. Inlining it
  (the default now) removes the last call out of `rocq_interprete` and 50
  instructions, and changes nothing measurable (0.98–1.01×). (Since the
  cofixpoint cases are verified, `vm_force.c`, they are inlined like every
  verified function and the experiment is gone.)
- **Alignment.** The unaligned `rst` build was 12% (`church`) and 18%
  (`int63`) slower than `switch`, the earlier `hybrid-regs` not. `perf stat`
  on `int63.v`: the same branches and branch misses, 8% *fewer*
  instructions, but 6.8 G cycles of `idq_uops_not_delivered.core` against
  0.9 G: a front-end stall. The dispatch head (opcode load, bound check,
  table jump: 34 bytes, the target of every handler's `Next`) sat at
  0x…630, across a 64-byte line, its `ja` across a 32-byte boundary; in the
  earlier build it sat at 0x…800. With `-falign-jumps=32` (or 64) on
  `rocq_interp.c` the stall is gone (0.5 G) and `hybrid-regs` runs at
  0.97–1.01× `switch`. The layout effect is machine- and build-dependent;
  the flag only adds padding that is never executed (jump-only targets;
  5101 instructions instead of 5091). `switch` itself is not built with it.

At 9.3.0 (72 verified handlers; the fixpoint instructions ran upstream's code),
first run, inlining:

| Workload | stock | switch | hybrid | hybrid-lto | hybrid-inline | hybrid-nosync |
|---|---|---|---|---|---|---|
| binary | 1.07 | 1.20 | 2.55 (2.12×) | 1.81 (1.50×) | 1.49 (1.24×) | 1.22 (1.01×) |
| church | 0.97 | 1.21 | 2.68 (2.21×) | 1.90 (1.57×) | 1.68 (1.39×) | 1.34 (1.11×) |
| int63 | 0.47 | 0.61 | 1.33 (2.18×) | 0.92 (1.51×) | 0.75 (1.22×) | 0.69 (1.13×) |
| list_sort | 1.73 | 2.06 | 4.21 (2.04×) | 2.99 (1.45×) | 2.25 (1.09×) | 1.95 (0.94×) |
| nat_fib | 0.93 | 1.08 | 2.16 (2.01×) | 1.50 (1.40×) | 1.30 (1.21×) | 1.06 (0.99×) |
| open_terms | 0.76 | 0.80 | 1.14 (1.43×) | 1.00 (1.25×) | 0.92 (1.15×) | 0.79 (0.99×) |

At 9.3.0, second run, register pinning:

| Workload | stock | switch | hybrid-nosync | hybrid-regs | hybrid-regs vs stock |
|---|---|---|---|---|---|
| binary | 1.09 | 1.23 | 1.20 (0.97×) | 1.26 (1.03×) | 1.16× |
| church | 0.99 | 1.23 | 1.35 (1.10×) | 1.18 (0.96×) | 1.20× |
| int63 | 0.47 | 0.62 | 0.71 (1.14×) | 0.61 (0.97×) | 1.28× |
| list_sort | 1.73 | 2.02 | 2.01 (1.00×) | 2.03 (1.01×) | 1.18× |
| nat_fib | 0.93 | 1.05 | 1.03 (0.98×) | 1.06 (1.01×) | 1.14× |
| open_terms | 0.75 | 0.77 | 0.76 (0.98×) | 0.78 (1.01×) | 1.03× |

Pinning only `pc` and `sp` loses the gain, so `accu` is the register that
matters. Pinning `env` as well is not a consistent improvement.

## Where the cost of `hybrid` came from

| Cause | Cost | Fix |
|---|---|---|
| Out-of-line calls to the handlers | About 30–47% of `hybrid`'s time | Inlining: LTO, or one translation unit |
| Copying the registers into and out of the struct | Most of the rest | Make the struct the interpreter's state (`nosync`) |
| Registers not pinned | 10–14% on `church` and `int63` | Pin `pc`/`sp`/`accu` (`regs`) |
| Alignment of the dispatch head | 12–18% on `church`/`int63` in one build (front-end stall) | `-falign-jumps=32` |
| `switch` instead of threaded code | 3–26% at 9.3.1, 3–31% at 9.3.0 (stock against switch) | Out of reach, see below |

**The verified code's structure costs nothing measurable once it is
inlined.** That structure is one function per instruction working through a
state struct.

## What is verified, what could be, what is out of reach

| Part | Status | Performance at stake |
|---|---|---|
| Handler code (`step_<OP>`) | **Verified** | None: `hybrid-regs` runs at 0.97–1.01× `switch` (9.3.1, 81 handlers; 0.96–1.03× at 9.3.0) |
| Inlining, LTO, register allocation | Compiler work on the verified C, so it falls under the trusted C compiler; it needs no proof change | 2× (`hybrid` against `hybrid-regs`) |
| The generated glue in the fast builds: register↔struct copies, and the rooting of `global_data`/`atom_tbl` (in `nosync`/`regs` the struct's copies are not GC roots: trusted invariant: a handler on this struct reads them only before its first call that may collect, checked by hand for GETGLOBAL, PUSHGETGLOBAL, MAKESWITCHBLOCK; the generator finds the other readers, today MAKEACCU, and runs them on a rooted struct) | **Could be verified.** Either prove the glue, or make the verified loop itself the production interpreter so there is no glue | None, it compiles away (rooting the main struct instead would cost 0–16%) |
| The verified dispatch loop (range tree) used as the real interpreter | **Could be measured and adopted.** Not measured yet: the builds above run upstream's `switch` loop calling the verified handlers | Unknown; probably close to `switch` once inlined |
| Fixpoints | **Verified** (`vm_fix.c`); run by the 9.3.1 builds | None: included in the 9.3.1 `hybrid-regs` row |
| Cofixpoints | **Verified** (`vm_cofix.c`: CLOSURECOFIX, SETFIELD; `vm_force.c`: the cofixpoint cases of MAKESWITCHBLOCK and PROJ); run by the builds since 2026-12-18 | Not measured separately (none expected: the same per-handler pattern) |
| Primitive integers and floats | **To be verified**; they run upstream's code today | None expected: the same per-handler pattern |
| Threaded code (computed `goto`, labels as values) | **Out of reach.** Caesium and RefinedC have no labels-as-values. The equivalence "threaded dispatch = `switch` dispatch" is a trusted assumption | 3–26% at 9.3.1 (stock against `switch`) |
| Register pinning (`register … asm("%r15")`) | **Out of reach, and harmless:** Caesium has no register variables. It lives only in the glue, and has no semantic content | Included in the `regs` row |
| Floating-point handlers | **Out of reach of the C proof:** Caesium has no floats. Planned as trusted specs against SpecFloat | Not measured |

**Conclusion:** the only measured price of using verified code is the dispatch
technique. Recovering it would need threaded code inside the verified loop,
which RefinedC cannot express; the alternative is trusting that computed
`goto` dispatch equals `switch` dispatch.

## Reproducing

```bash
scripts/vmbuild.sh stock             # upstream at the rocq/ pin, the reference
scripts/vmbuild.sh switch            # and: hybrid, hybrid-lto, hybrid-inline,
scripts/vmbuild.sh hybrid-regs       #      hybrid-nosync, hybrid-regs(-env,-pcsp)
scripts/vmtest.sh vm switch hybrid hybrid-regs
RUNS=7 scripts/vmbench.sh switch hybrid hybrid-regs
WORKLOADS="binary church list_sort open_terms" RUNS=7 scripts/vmbench.sh switch hybrid-regs
opam install --switch=. coq-fourcolor     # once
RUNS=3 JOBS=8 scripts/vmbench-fourcolor.sh stock hybrid-regs
scripts/vmbuild.sh audit && RUNS=1 JOBS=8 scripts/vmbench-fourcolor.sh audit
# experiments: build hybrid-regs with VMC_GLUE=rootall or
# VMC_CFLAGS=..., then rename $VMBUILD/prefix-hybrid-regs to keep it
```

Each build takes 1–5 minutes from another variant's `_build`; run them one at
a time (under the shared `flock`).

See README.setup.md ("Rocq built with the verified interpreter").
