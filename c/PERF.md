# Performance of the verified C interpreter

What it costs to run Rocq 9.3.0 with the C code proved in this directory, what
the cost comes from, and which parts of the speed are covered by the proofs.
The measurements below were made with Rocq 9.3.0 (sources and opam switch),
before the project's target moved to Rocq 9.3.1; they are to be redone once
the switch is rebuilt at 9.3.1 (PLAN.md).

**In short:** compiled into the interpreter as one unit, with the machine
registers kept in CPU registers as upstream does, the verified handlers run at
the speed of upstream's own handlers under the same `switch` dispatch: 0.95–1.03×.
What remains against stock Rocq is the dispatch technique. Stock uses threaded
code (computed `goto`), and the verified code cannot. That costs 3–31%,
depending on the workload.

## What is verified

- **The handlers.** `vm_slice.c` and `vm_ext.c` hold one function per
  instruction (`step_<OP>`), 72 in all. Each works on a `struct vm_state`
  holding the registers `pc`, `sp`, `accu`, `env`, `extra` and the global data.
  RefinedC proves each one implements one step of the L3 model. None is
  trusted (`rc::trust_me`).
- **The dispatch loop.** `rocq_interprete_slice` is verified too. It dispatches
  through a tree of range functions, because one 62-case `switch` was too slow
  to prove. RefinedC has no computed `goto`, so the verified loop cannot use
  threaded code.
- **Trusted:** the OCaml runtime calls (`rocq_alloc_small`, `caml_alloc_shr`,
  `caml_initialize`), the stack check and reallocation (`rocq_check_stack`,
  `rocq_ensure_stack`, `realloc_rocq_stack`), and the C compiler. The full
  list is in PLAN.md's trusted base and in `DISCREPANCIES.md`.
- **Primitive operations** (int63, floats, arrays, strings), `SUBSTINSTANCE`
  and the fixpoint/cofixpoint instructions are not verified yet. In the builds
  below they run upstream's code.

## How it is measured

`scripts/vmbuild.sh <variant>` builds Rocq from a copy of `rocq/` (9.3.0 for
the measurements below, 9.3.1 since the re-pin). The
generator `tools/vmbuild/gen_hybrid.py` takes upstream's `rocq_interp.c` and
makes every verified instruction call `step_<OP>` instead of upstream's
handler. All other instructions keep upstream's code. The verified `.c` files
are compiled unchanged in every variant; only the glue around them and the
compilation change.

**Checks:**
- Every variant passes the VM part of the test-suite (160 files, outputs
  identical to stock) via `scripts/vmtest.sh`.
- The `hybrid` build also passes the full test-suite (2350 files).
- Every variant rejects `tools/difftest/upstream/pushaccmany.v`, which proves
  `False` on stock 9.3.0.

**Benchmark:** `scripts/vmbench.sh` times `vm_compute` on six workloads in
`tools/vmbuild/bench/`. Each number is the median of 7 interleaved runs, on 8
cores at load about 2. Build products live outside the repository, in
`../vmc-build/`.

| Variant | What changes |
|---|---|
| `stock` | Rocq 9.3.0 as installed: threaded code (computed `goto`), `pc`/`sp`/`accu` pinned to `r15`/`r14`/`r13` |
| `switch` | Upstream's interpreter with `switch` dispatch instead of threaded code; nothing else changed. The baseline for "same dispatch" |
| `hybrid` | Verified handlers in separate files; registers copied into the struct and back around each instruction; every handler a real call |
| `hybrid-lto` | `hybrid` with link-time optimisation (`-flto`): 60 of 72 handlers inlined |
| `hybrid-inline` | The verified files `#include`d into the interpreter: every handler inlined, but the struct stays in memory (its address is a GC root) |
| `hybrid-nosync` | Inlined, and the interpreter's registers *are* the struct's fields: no copy per instruction |
| `hybrid-regs` | `hybrid-nosync` with `pc`, `sp`, `accu` pinned to `r15`/`r14`/`r13` as upstream does, copied to the struct only around inlined handlers (the copies compile to register moves or vanish) |

## Results

Seconds. Ratios are against `switch`, which uses the same dispatch.

First run, inlining:

| Workload | stock | switch | hybrid | hybrid-lto | hybrid-inline | hybrid-nosync |
|---|---|---|---|---|---|---|
| binary | 1.07 | 1.20 | 2.55 (2.12×) | 1.81 (1.50×) | 1.49 (1.24×) | 1.22 (1.01×) |
| church | 0.97 | 1.21 | 2.68 (2.21×) | 1.90 (1.57×) | 1.68 (1.39×) | 1.34 (1.11×) |
| int63 | 0.47 | 0.61 | 1.33 (2.18×) | 0.92 (1.51×) | 0.75 (1.22×) | 0.69 (1.13×) |
| list_sort | 1.73 | 2.06 | 4.21 (2.04×) | 2.99 (1.45×) | 2.25 (1.09×) | 1.95 (0.94×) |
| nat_fib | 0.93 | 1.08 | 2.16 (2.01×) | 1.50 (1.40×) | 1.30 (1.21×) | 1.06 (0.99×) |
| open_terms | 0.76 | 0.80 | 1.14 (1.43×) | 1.00 (1.25×) | 0.92 (1.15×) | 0.79 (0.99×) |

Second run, register pinning:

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
| `switch` instead of threaded code | 3–31% (stock against switch) | Out of reach, see below |

**The verified code's structure costs nothing measurable once it is
inlined.** That structure is one function per instruction working through a
state struct.

## What is verified, what could be, what is out of reach

| Part | Status | Performance at stake |
|---|---|---|
| Handler code (`step_<OP>`) | **Verified** | None: `hybrid-regs` runs at 0.96–1.03× `switch` |
| Inlining, LTO, register allocation | Compiler work on the verified C, so it falls under the trusted C compiler; it needs no proof change | 2× (`hybrid` against `hybrid-regs`) |
| The generated glue in the fast builds: register↔struct copies, and the `global_data` handling (in `nosync`/`regs` the struct's copy is not a GC root; safe because handlers read it before allocating, by code inspection) | **Could be verified.** Either prove the glue, or make the verified loop itself the production interpreter so there is no glue | None, it compiles away |
| The verified dispatch loop (range tree) used as the real interpreter | **Could be measured and adopted.** Not measured yet: the builds above run upstream's `switch` loop calling the verified handlers | Unknown; probably close to `switch` once inlined |
| Fixpoints, cofixpoints, primitive integers and floats | **To be verified** (M2, M4, M5); they run upstream's code today | None expected: the same per-handler pattern |
| Threaded code (computed `goto`, labels as values) | **Out of reach.** Caesium and RefinedC have no labels-as-values. The equivalence "threaded dispatch = `switch` dispatch" is a trusted assumption | 3–31% (stock against `switch`) |
| Register pinning (`register … asm("%r15")`) | **Out of reach, and harmless:** Caesium has no register variables. It lives only in the glue, and has no semantic content | Included in the `regs` row |
| Floating-point handlers | **Out of reach of the C proof:** Caesium has no floats. Planned as trusted specs against SpecFloat (M5) | Not measured |

**Conclusion:** the only measured price of using verified code is the dispatch
technique. Recovering it would need threaded code inside the verified loop,
which RefinedC cannot express; the alternative is trusting that computed
`goto` dispatch equals `switch` dispatch.

## Reproducing

```bash
scripts/vmbuild.sh switch            # and: hybrid, hybrid-lto, hybrid-inline,
scripts/vmbuild.sh hybrid-regs       #      hybrid-nosync, hybrid-regs(-env,-pcsp)
scripts/vmtest.sh vm switch hybrid-regs
scripts/vmbench.sh switch hybrid-regs
```

See README.setup.md ("Rocq built with the verified interpreter") and the
PLAN.md findings "Rocq built with the verified interpreter", "LTO and inlining
of the verified interpreter" and "Pinned registers in the verified
interpreter".
