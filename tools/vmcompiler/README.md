# tools/vmcompiler

This directory replaces the bytecode compiler of Rocq by the compiler that
VMC proves correct ([theories/Compile/](../../theories/Compile/)), extracted
to OCaml. The script [scripts/vmbuild.sh](../../scripts/vmbuild.sh) uses it
for two variants:

- `extracted`: Rocq's own interpreter, with the extracted compiler;
- `vmc`: the verified interpreter (as `hybrid-regs`), with the extracted
  compiler.

The proved compiler works on its own data types: the lambda terms of
[theories/Lambda/Syntax.v](../../theories/Lambda/Syntax.v), with MetaRocq's
names, and it returns a list of words and a list
of relocations. Rocq's compiler works on Rocq's lambda terms
(`Genlambda.lambda`) and returns a compressed byte string with its
relocations (`Vmemitcodes.to_patch`). A small glue module translates between
the two. The glue is not proved correct: it is part of the trusted base of
this build, together with the extraction and its mappings of numbers.
It makes no compilation decision. It only renames data, and its
`check` mode compares its result with Rocq's on every term.

Rocq still produces the lambda term (`Vmlambda.lambda_of_constr` and
`Genlambda.optimize`). Only the step from the lambda term to the bytecode is
replaced.

| File | Contents |
|---|---|
| `Extract.v` | Extracts `Bytegen.compile`, `Bytegen.compile_link_at` (the body of a universe-polymorphic constant) and `WriteEmit.to_memory_wo` to `vmc_compiler.ml`. `to_memory_wo` is `Emit.to_memory` computed in one pass over the instructions, as Rocq's `Vmemitcodes.emit` does: it writes the words in order in a write-once array, records the definitions of the labels and the references to them, then writes the offset of each reference at the end (back-patching) from a primitive array of the positions of the labels, and uses a hashed relocation table; it also returns the positions of the relocation slots. [theories/Compile/WriteEmit.v](../../theories/Compile/WriteEmit.v) proves that it gives the same words and relocations (`to_memory_wo_ok'`). The write-once array ([theories/Util/WriteOnceArray.v](../../theories/Util/WriteOnceArray.v)) is mapped to a mutable OCaml array, [tools/writeonce/wobuf/wobuf.ml](../writeonce/wobuf/wobuf.ml): this mapping is trusted (see [tools/writeonce/README.md](../writeonce/README.md)). `FastEmit.to_memory_one`, which builds a list of the words, is extracted too, for comparison. Besides `ExtrOcamlBasic`, it loads the Stdlib's `ExtrOcamlNatInt` and `ExtrOcamlZInt`, which map `nat` and `Z` and their operations to OCaml's `int`, and `ExtrOCamlInt63` and `ExtrOCamlPArray`, which map primitive integers and arrays to the kernel's `Uint63` and `Parray`. It adds the same mappings for the names that these files miss (`Nat.add`, `Nat.max`, … and their copies in `PeanoNat.Nat`, `Pos.of_succ_nat`), and maps `FastEmit.label_index` and `WriteEmit.word_index` to `Uint63.of_int`. These mappings are trusted. It also inlines the state monad of `Bytegen` and the monad of the write-once array (`Extraction Inline`). |
| `dune` | The `rocq.extraction` stanza for `Extract.v`. The root `dune build` does not build it; `scripts/vmbuild.sh` does. |
| `vmcglue.ml` | The glue, copied into Rocq's `kernel/`. `Vmcglue.compile` translates Rocq's lambda term to the model's (as the differential tests do, [../difftest/plugin/vmcdiff.ml](../difftest/plugin/vmcdiff.ml)), runs the extracted compiler, and maps its words, relocations and slot positions back to Rocq's data with `Vmemitcodes.of_words`. Primitive integers and their 30 operations are in the model. So are universe instances: a constant or an inductive type carries the levels of its instance (universe variables as `lvar`, named levels by their name; two Rocq levels with the same quoting send the term to Rocq's compiler), the universe mode of `Vmbytegen.compile` is the field `ge_univ` (`Global`, or `Bound n` for the body of a constant with `n` universe variables, compiled by `compile_link_at` as the closure that takes the instance), and a `Const_univ_instance` relocation maps back to the Rocq instance it was quoted from. So are primitive arrays: a literal is `Lparray` (the blob of a literal whose elements are values, `Const_blob`, maps back to the hash-consed block `Vmlambda.as_value` builds, the one of Rocq's compiler), an operation on arrays is `Lcamlprim` with its universe instance, and a `Reloc_caml_prim` relocation maps to Rocq's `caml_prim`. Terms outside the model (floats and strings, cumulative inductive types, which the theorems exclude, sort qualities, evars, section variables) go to Rocq's compiler. An immediate inside a pre-built value can be a constant constructor or a primitive integer, which the value does not tell apart: the glue reads it as a constructor when it is below 2^16 and as an integer otherwise. Both are the same machine word, and the relocation maps back to the original value. |
| `nat/Extract.v`, `nat/dune` | The same extraction, but `nat` and `Z` stay inductive types: the only mappings are those of the primitive integers and arrays, and that of the write-once array. |
| `RESULTS.md` | The results of the test-suite in `check` mode, of the time and memory of the compilation, and of the microbenchmarks. |
| `stats.py` | Sums the files written by `VMC_COMPILER_STATS`: terms compiled by each compiler, reasons, time and memory. |
| `vmcnum_int.ml`, `vmcnum_nat.ml` | The conversions between OCaml's `int` and the extracted numbers, one file for each extraction. |
| `rocq-kernel.patch` | The patch to Rocq's `kernel/`. In `vmbytegen.ml`, `compile` calls `Vmcglue.compile` in its universe mode, with Rocq's own compiler as the fallback. In `vmemitcodes.ml`, `to_memory` is split so that `of_words` can build the same data from given words, and `equal_patches` compares two results. |

## Modes

The environment variable `VMC_COMPILER` chooses the compiler at run time:

| Value | Behaviour |
|---|---|
| `model` (default) | The extracted compiler. Rocq's compiler for the terms outside the model. |
| `strict` | The extracted compiler only. A term outside the model is an error. |
| `check` | Both compilers. Any difference in the code or in the relocations is an error. |
| `stock` | Rocq's compiler only. |

With `VMC_COMPILER_STATS` set to a file name, each Rocq process appends one
line to that file at exit. The line says how many terms each compiler
compiled, and why the extracted compiler did not compile the others. With
`VMC_COMPILER_PROFILE` also set, the line also gives the time and the
allocated memory of each phase of the extracted code (`Bytegen.compile`,
then the two emitters, `list` and `array`, run again only to be measured).

`VMC_EMITTER` chooses the emitter: `array` (the default,
`WriteEmit.to_memory_wo`) or `list` (`FastEmit.to_memory_one`). They give the
same words.

There are two extractions. `Extract.v` maps `nat` and `Z` to OCaml's `int`
(variants `extracted` and `vmc`). `nat/Extract.v` keeps them as unary and
binary inductive types, with no trusted mapping of numbers (variants `extracted-nat`
and `vmc-nat`). The glue reads its conversions of numbers from
`vmcnum_int.ml` or `vmcnum_nat.ml`, copied into Rocq's `kernel/` as
`vmcnum.ml`.
