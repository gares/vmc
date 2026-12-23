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

The checker reads code words as opcode numbers, so the build must not
thread its bytecode: `vmc` uses the verified interpreter, which
dispatches with a `switch`.

| File | Contents |
|---|---|
| `Extract.v` | Extracts `ConvL3Check.cv` to `vmc_conv.ml`, with the Stdlib's `ExtrOcamlNatInt` and `ExtrOcamlZInt` (`nat`, `positive`, `N` and `Z` as OCaml's `int`) and the same mappings for the canonical names that these files miss. The mappings are trusted. The names of blocks (`blk`) are extracted as `Obj.t`, the OCaml blocks themselves. The checker never computes with a name of block: it passes it to `look` and to the primitives, and compares words only with its parameter `weqb`. The OCaml compiler checks this, because an operation on `positive` applied to an `Obj.t` would not type-check. |
| `dune` | The `rocq.extraction` stanza for `Extract.v`. The root `dune build` does not build it; `scripts/vmbuild.sh` does. |
| `vmcheap.ml` | The representation of the model's words and blocks in the build: `Extract.v` extracts both types to `Obj.t` with its constructors and match functions. An integer word is the immediate, a pointer word the block, an atom the static atom; code pointers, return addresses and inner pointers are small boxes holding a marker that no block of the heap holds. A block is the heap block itself, whose fields are listed as words when the checker takes it apart. So reading the heap copies no block and boxes no integer or pointer. Copied into Rocq's `kernel/`. |
| `vmcconv.ml` | The glue, copied into Rocq's `kernel/`. Its `look` gives the checker the heap block itself (`vmcheap.ml`), so the collector sees the words as any other value, and nothing is kept alive longer than by Rocq's test. The equality of words (`weqb`) is OCaml's physical equality on blocks, as in `vconv.ml`. It decodes the atoms (variables, monomorphic constants and inductive types, sorts, compared as `Vconv` compares them, with the same universe state), and runs the interpreter for the re-entries after vm.ml's set-up of the stack. It also chooses the test (`VMC_CONV`) and writes the statistics (`VMC_CONV_STATS`). |
| `rocq-kernel.patch` | The patch to Rocq's `kernel/vconv.ml`: `vm_conv_gen` calls `Vmcconv.run`, with Rocq's `conv_val` as the fallback. |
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
caller are printed on stderr at exit.

## What is trusted

The extraction and its mappings of numbers, the glue, and the patch.
The glue makes no decision of the conversion: it reads words, decodes
atoms and runs the interpreter where the checker asks it to.
