# tools/vmbuild/bench

This directory holds the workloads of the VM benchmark. The script
[scripts/vmbench.sh](../../../scripts/vmbench.sh) runs
[../vmbench.py](../vmbench.py), which compiles each file several times. It
does so with the stock Rocq and with the builds made by
[scripts/vmbuild.sh](../../../scripts/vmbuild.sh), such as `switch` and
`hybrid`. Each file has one `Time Eval vm_compute` command, and the script
reports the median time of that command. The printed results must be the
same on every build.

| File | Contents |
|---|---|
| `nat_fib.v` | Unary arithmetic: the doubly recursive Fibonacci function, on 32, with `nat`. It mostly runs APPLY, RETURN, SWITCH and MAKEBLOCK1. |
| `list_sort.v` | Lists: an insertion sort of 3000 small pseudo-random numbers, followed by a check of the length and of the order. |
| `binary.v` | Binary arithmetic on `positive`, with operations defined in the file: the number of bits of 1500!. |
| `church.v` | Higher-order code: products and sums of Church numerals. It uses closures and partial applications, so it runs GRAB, RESTART, CLOSURE and APPTERM. |
| `int63.v` | Primitive integers in loops that the verified handlers run. It computes, 10000 times, the sum of i * i for i < 3000, modulo 2^63. The int63 opcodes themselves are upstream's code. |
| `open_terms.v` | Strong reduction: functions applied to a free variable, and matches and fixpoints stuck on it. It runs ACCUMULATE and MAKESWITCHBLOCK, and builds accumulators. |
