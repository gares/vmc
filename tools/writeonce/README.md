# Write-once arrays: extraction and microbenchmark

[theories/Util/WriteOnceArray.v](../../theories/Util/WriteOnceArray.v) defines
arrays that are filled from the first cell to the last, each cell being
written once. It proves their specification for a pair of a primitive array
and a primitive integer. This directory extracts them to mutable arrays and
measures the gain. `scripts/writeonce-bench.sh` builds, tests and measures.

| File | Contents |
|---|---|
| [Extract.v](Extract.v) | The loops of the benchmark, and two extractions: `wo_pure.ml` (the proved implementation, on Rocq's persistent `Parray`) and `wo_mut.ml` (the operations mapped to an OCaml module `Wobuf`) |
| [versioned/wobuf.ml](versioned/wobuf.ml) | `Wobuf` for every use: the versions share the cells, and a `push` on an old version copies them first |
| [linear/wobuf.ml](linear/wobuf.ml) | `Wobuf` for linear uses only: `push` changes its argument and returns it |
| [test.ml](test.ml) | Compares both with `wo_pure.ml` on random operations |
| [bench.ml](bench.ml) | The microbenchmark |

## What is trusted

The mapping of the module to `Wobuf` is trusted, as every `Extract Constant`.
`versioned` is meant to satisfy the whole specification. `linear` satisfies it
only if no version is used after a `push` on it, which nothing checks: a
program that breaks this rule gives wrong results silently.

## Results (2026-12-23)

Intel Core Ultra 7 255HX, OCaml 4.14.2 with flambda, `-O3`. Each program writes
`n` integers one by one; the write-once arrays then call `to_array`, which
copies. Time in ns per element, median of 7 runs; memory in words per element.

| | n = 100 | n = 10,000 | n = 1,000,000 | words |
|---|---|---|---|---|
| list, reversed | 3.6 | 9.1 | 72 | 6 |
| list, reversed, copied to an array | 8.1 | 18.2 | 89 | 7 |
| `PArray.set`, no copy | 8.1 | 12.9 | 48 | 7 |
| write-once, proved (persistent) | 24.3 | 34.1 | 121 | 17–20 |
| **write-once, versioned** | 5.5 | 7.2 | 8.3 | 5 |
| **write-once, linear** | 3.7 | 4.9 | 5.5 | 2 |
| loop written by hand in OCaml, copied | 1.6 | 2.4 | 9.8 | 2 |

With elements that are allocated (`Some x`), the time includes their
allocation:

| | n = 100 | n = 10,000 | n = 1,000,000 | words |
|---|---|---|---|---|
| list, reversed | 5.0 | 15.3 | 134 | 8 |
| list, reversed, copied to an array | 9.7 | 56.6 | 159 | 9 |
| `PArray.set`, no copy | 9.0 | 35.0 | 87 | 9 |
| write-once, proved (persistent) | 25.7 | 62.5 | 202 | 19–22 |
| **write-once, versioned** | 6.8 | 32.2 | 39 | 7 |
| **write-once, linear** | 4.3 | 31.6 | 32 | 4 |

Reading all the cells (n = 10,000), in ns per cell: `PArray.get` 3.2, proved
5.6, versioned 1.1, linear 1.0.

- **Large arrays gain most.** The garbage collector copies a list that
  survives, and `Parray` allocates two blocks per write. The mutable arrays
  are allocated once.
- **Lists of allocated elements are faster at n = 10,000** (15 ns against 32) if
  no array is needed at the end: storing a young block in an old array has a
  cost in OCaml (`caml_modify`).
- **Without the mapping the module is slower than what it replaces.** The proved
  implementation allocates the pair and `Parray`'s two blocks at each write, and
  `to_array` is a loop of `PArray.set`.
- **Room for twice the elements** costs 0.3 to 1.5 ns per element.
- A second run on another core of the same machine was about 2.3 times faster
  overall, with similar ratios. Compare the ratios, not the times. The times
  for n = 1,000,000 vary most (up to 30%), because of the garbage collector.
