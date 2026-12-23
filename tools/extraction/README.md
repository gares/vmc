# tools/extraction

The extraction to OCaml of the verified code that the Rocq builds of
`scripts/vmbuild.sh` run in place of Rocq's own: the bytecode compiler
(variants `extracted` and `vmc`, glue in [../vmcompiler](../vmcompiler/README.md))
and the conversion checker (variant `vmc`, glue in [../vmconv](../vmconv/README.md)).
Both are extracted by one file, with the same mappings of numbers.

| File | Contents |
|---|---|
| `Extract.v` | Extracts `Bytegen.compile` and `WriteEmit.to_memory_wo` to `vmc_compiler.ml`, and `ConvL3Check.cv` to `vmc_conv.ml`. `to_memory_wo` is `Emit.to_memory` computed in one pass over the instructions, as Rocq's `Vmemitcodes.emit` does: it writes the words in order in a write-once array, records the definitions of the labels and the references to them, then writes the offset of each reference at the end (back-patching) from a primitive array of the positions of the labels, and uses a hashed relocation table; it also returns the positions of the relocation slots. [theories/Compile/WriteEmit.v](../../theories/Compile/WriteEmit.v) proves that it gives the same words and relocations (`to_memory_wo_ok'`). The write-once array ([theories/Util/WriteOnceArray.v](../../theories/Util/WriteOnceArray.v)) is mapped to a mutable OCaml array, [tools/writeonce/wobuf/wobuf.ml](../writeonce/wobuf/wobuf.ml): this mapping is trusted (see [tools/writeonce/README.md](../writeonce/README.md)). `FastEmit.to_memory_one`, which builds a list of the words, is extracted too, for comparison. Besides `ExtrOcamlBasic`, the file loads the Stdlib's `ExtrOcamlNatInt` and `ExtrOcamlZInt`, which map `nat`, `positive`, `N` and `Z` and their operations to OCaml's `int`, and `ExtrOCamlInt63` and `ExtrOCamlPArray`, which map primitive integers and arrays to the kernel's `Uint63` and `Parray`. It adds the same mappings for the names that these files miss (`Nat.add`, `Nat.max`, … and their copies in `PeanoNat.Nat`, `Pos.of_succ_nat`) and for the comparisons that they leave structural (`Z.eqb`, `Z.ltb`, `Z.leb`, `Pos.eqb` and the `eq_dec`s, as OCaml's comparisons of `int`). It maps `FastEmit.label_index` and `WriteEmit.word_index` to `Uint63.of_int`. It extracts the names of blocks (`blk`) and the model's words and blocks to `Obj.t`, with the constructors and match functions of [../vmconv/vmcheap.ml](../vmconv/vmcheap.ml): a name of block is the OCaml block itself. The checker never computes with a name of block: it passes it to `look` and to the primitives, and compares words only with its parameter `weqb`. The OCaml compiler checks this, because an operation on `positive` applied to an `Obj.t` would not type-check. All these mappings are trusted. The file also inlines the state monad of `Bytegen` and the monad of the write-once array (`Extraction Inline`). |
| `dune` | The `rocq.extraction` stanza for `Extract.v`. The root `dune build` does not build it; `scripts/vmbuild.sh` does. |

The compiler has a second extraction, [../vmcompiler/nat](../vmcompiler/nat/README.md),
which keeps `nat` and `Z` as unary and binary inductive types, to measure
the cost of these numbers.
