# Write-once arrays: extraction and microbenchmark

[theories/Util/WriteOnceArray.v](../../theories/Util/WriteOnceArray.v) defines
arrays that are filled from the first cell to the last, each cell being
written once. Programs use them through one interface, the monad `Writer`,
which never gives them the array. This directory extracts the monad to a
mutable array and measures the gain. `scripts/writeonce-bench.sh` builds,
tests and measures.

| File | Contents |
|---|---|
| [Extract.v](Extract.v) | The programs of the benchmark, and three extractions: `wo_pure.ml` (the array of the proofs, Rocq's persistent `Parray`), `wo_mut.ml` (the module `Cells` mapped to `Wobuf`, the monad inlined) and `wo_noinline.ml` (the same, not inlined) |
| [wobuf/wobuf.ml](wobuf/wobuf.ml) | The mutable array |
| [test.ml](test.ml) | Compares the two mutable extractions with `wo_pure.ml` on random programs, and checks that the readings are not moved |
| [bench.ml](bench.ml) | The microbenchmark |

## What is trusted

- The mapping of `Cells` to `Wobuf`, as every `Extract Constant`. `Wobuf.push`
  changes its argument. This is correct because `Writer` uses the array
  linearly and its type `M` is abstract: Rocq rejects a program that tries to
  get the array. A program must use `Writer` only, never `Cells`.
- The order of the operations. The extraction may move or drop pure
  computations. Each operation takes the array that the previous one returned,
  so it cannot be moved before it. For this reason `Wobuf.length` and
  `Wobuf.read` return the array too.

`Writer` is sealed, so `vm_compute` cannot run its programs inside Rocq. Their
results are known through `Writer.run_ok`.

## The extracted code

`Extraction Inline` removes the monad. The loop
`bind (push x) (fun _ => fill n (x + 1))` becomes:

```ocaml
let b0 = Cells.push b x in fill n0 (add0 x (Uint63.of_int (1))) b0
```

## Results (2026-12-23)

Intel Core Ultra 7 255HX, OCaml 4.14.2 with flambda, `-O3`. Each program writes
`n` integers one by one; `run` then copies the cells. Time in ns per element,
the medians of two runs of the benchmark; memory in words per element.

| | n = 100 | n = 10,000 | n = 1,000,000 | words |
|---|---|---|---|---|
| list, reversed | 3.7–4.0 | 9.0–9.2 | 89–93 | 6 |
| `PArray.set`, no copy | 8.0–8.5 | 13–14 | 58–60 | 7 |
| monad, persistent array | 24 | 33–34 | 150–160 | 17–20 |
| monad, mutable array, not inlined | 12–13 | 14 | 19 | 19 |
| **monad, mutable array, inlined** | 3.6 | 6.8–9.1 | 8.6–9.2 | 2 |
| loop written by hand in OCaml, copied | 1.5 | 2.4 | 12–13 | 2 |

With elements that are allocated (`Some x`), including their allocation:

| | n = 100 | n = 10,000 | n = 1,000,000 | words |
|---|---|---|---|---|
| list, reversed | 5.3 | 15 | 153–171 | 8 |
| `PArray.set`, no copy | 8.8–8.9 | 35–37 | 91–102 | 9 |
| monad, persistent array | 24–25 | 62–63 | 207–240 | 19–22 |
| monad, mutable array, not inlined | 13–14 | 38–40 | 55–65 | 21 |
| **monad, mutable array, inlined** | 4.3 | 33–35 | 32–40 | 4 |

Other programs, n = 10,000:

| | persistent | mutable, not inlined | **mutable, inlined** |
|---|---|---|---|
| ask for the length before each write | 33–34 ns, 17 words | 18 ns, 29 words | 4.8–6.8 ns, 2 words |
| write, then read all the cells | 38–39 ns, 22 words | 24–26 ns, 39 words | 9.8–10.4 ns, 7 words |

- **Large arrays gain most.** The garbage collector copies a list that
  survives, and `Parray` allocates two blocks per write. The mutable array is
  allocated once.
- **The inlining matters.** Without it each `bind` allocates closures: 19 words
  per element instead of 2.
- **Without the mutable array the monad is slower than what it replaces**, as it
  allocates the pair and `Parray`'s two blocks at each write.
- **A list of allocated elements is faster at n = 10,000**: storing a young block
  in an old array has a cost in OCaml (`caml_modify`).
- The times vary with the state of the machine and of the garbage collector (up
  to 35% between the two runs). The words do not.
