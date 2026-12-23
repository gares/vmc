# tools/vmconv

This directory replaces the VM conversion test of Rocq (`Vconv.conv_val`)
by the conversion checker that VMC proves sound, extracted to OCaml. The
script [scripts/vmbuild.sh](../../scripts/vmbuild.sh) uses it in the
variant `vmc`, together with the extracted compiler
([../vmcompiler/](../vmcompiler/)) and the verified interpreter.

The checker is `cv` of
[theories/Test/ConvL3Check.v](../../theories/Test/ConvL3Check.v). It
follows `conv3`, the model of `vconv.ml` on memory words of the main
theorem, case by case, and `cv_sound` proves that when it answers
"convertible" there is a `conv3` derivation. It is generic in what
depends on the runtime: how to read a block of the heap, how to read a
code word, how to decode the payload of an atom, and how to run the
interpreter again (the re-entries). The glue gives it the running Rocq,
as the differential test of [../difftest/conv3/](../difftest/conv3/)
does. That test compares the checker's answers and readers with Rocq's
on the 570 pairs of its corpus.

The extraction itself is in [../extraction/](../extraction/README.md),
shared with the compiler: `cv` becomes `vmc_conv.ml`, with the names of
blocks, the words and the blocks of the model extracted as `Obj.t`.

The checker reads code words as opcode numbers, so the build must not
thread its bytecode: `vmc` uses the verified interpreter, which
dispatches with a `switch`.

| File | Contents |
|---|---|
| `vmcheap.ml` | The representation of the model's words and blocks in the build: [../extraction/Extract.v](../extraction/Extract.v) extracts both types to `Obj.t` with its constructors and match functions. An integer word is the immediate, a pointer word the block, an atom the static atom; code pointers, return addresses and inner pointers are small boxes holding a marker that no block of the heap holds. A block is the heap block itself, whose fields are listed as words when the checker takes it apart. So reading the heap copies no block and boxes no integer or pointer. Copied into Rocq's `kernel/vmcconv/`, with `vmc_conv.ml`. |
| `vmcheap_stubs.c` | The tag of a block as `Tag_val` reads it: OCaml 4.14's `Obj.tag` first looks the pointer up in the page table, which takes half of the time of Rocq's own test. `vmcheap.ml` calls it only on blocks of the heap and on Rocq's static atoms. |
| `kernel-vmcconv.dune` | Copied as Rocq's `kernel/vmcconv/dune`: the checker and `vmcheap.ml` are a library of their own, compiled with `-Oclassic`. With Rocq's flags (`-O3 -unbox-closures`), flambda gives the mutually recursive functions of the checker one environment of about 60 values, which each call copies to the stack: the checker then takes twice as long. |
| `vmcconv.ml` | The glue, copied into Rocq's `kernel/`. Its `look` gives the checker the heap block itself (`vmcheap.ml`), so the collector sees the words as any other value, and nothing is kept alive longer than by Rocq's test. The equality of words (`weqb`) is OCaml's physical equality on blocks, as in `vconv.ml`. It decodes the atoms (variables, monomorphic constants and inductive types, sorts, compared as `Vconv` compares them, with the same universe state), and runs the interpreter for the re-entries after vm.ml's set-up of the stack. It also chooses the test (`VMC_CONV`) and writes the statistics (`VMC_CONV_STATS`). |
| `rocq-kernel.patch` | The patch to Rocq's `kernel/`. In `vconv.ml`, `vm_conv_gen` calls `Vmcconv.run`, with Rocq's `conv_val` as the fallback. In `dune`, the kernel library depends on the library of the checker. |
| `bench/` | Workloads for the conversion test: `reflect.v` (one comparison after a long computation), `big_list.v` (two closed lists of 3000 unary numbers), `open_list.v` (two lists of 20000 elements stuck on a variable), `many.v` (2000 small lemmas). |
| `RESULTS.md` | The results of the test-suite in `check` mode, and the measurements of the workloads. |

## Modes

The environment variable `VMC_CONV` chooses the test at run time:

| Value | Behaviour |
|---|---|
| `model` (default) | The extracted checker. When it stops on a value outside the model (a float, a string, an array, an evar, a section variable, a universe-polymorphic constant or inductive type), Rocq's test. |
| `check` | Both. An anomaly if one says convertible and the other does not. |
| `stock` | Rocq's test only. |

With `VMC_CONV_STATS` set to a file name, each Rocq process appends one
line to that file at exit: the number of tests, the answers of the
checker, why it stopped, and the CPU time and the allocated memory of
each test. With `VMC_CONV_MEMPROF` set, the allocations of the checker
are sampled (`Gc.Memprof`), and their shares by allocating function and
caller are printed on stderr at exit. With `VMC_CONV_PROF` set (in
`check` mode), the CPU time of each test is sampled every millisecond, and
the samples are counted by OCaml function, for the checker and for Rocq's
test separately. The signal is handled at the next OCaml allocation or
call, so the time of a C function or of a short loop is counted in the
OCaml function that follows it.

## What is trusted

The extraction and its mappings of numbers, the glue, and the patch.
The glue makes no decision of the conversion: it reads words, decodes
atoms and runs the interpreter where the checker asks it to.
