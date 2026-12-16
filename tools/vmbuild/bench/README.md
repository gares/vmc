# tools/vmbuild/bench

Workloads of the VM benchmark. [scripts/vmbench.sh](../../../scripts/vmbench.sh)
(through [../vmbench.py](../vmbench.py)) compiles each file several times
with stock Rocq and with the builds of
[scripts/vmbuild.sh](../../../scripts/vmbuild.sh) (e.g. `switch`, `hybrid`)
and reports the median time of its `Time Eval vm_compute` command; the
printed results must be equal on every build.

| File | Contents |
|---|---|
| `nat_fib.v` | Unary arithmetic: doubly recursive Fibonacci of 32 on `nat` (APPLY/RETURN, SWITCH, MAKEBLOCK1). |
| `list_sort.v` | Lists: insertion sort of 3000 pseudo-random small numbers, then a check of length and order. |
| `binary.v` | Binary arithmetic on `positive` with its own operations: the number of bits of 1500!. |
| `church.v` | Higher order: products and sums of Church numerals (closures, partial applications: GRAB, RESTART, CLOSURE, APPTERM). |
| `int63.v` | Primitive integers in loops run by the verified handlers: 10000 times the sum of i * i for i < 3000, mod 2^63 (the int63 opcodes are upstream's). |
| `open_terms.v` | Strong reduction: functions applied to a free variable, matches and fixpoints stuck on it (ACCUMULATE, MAKESWITCHBLOCK, accumulators). |
