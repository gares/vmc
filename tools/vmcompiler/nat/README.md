# tools/vmcompiler/nat

This directory holds a second extraction of the verified compiler, for the
variants `extracted-nat` and `vmc-nat` of
[scripts/vmbuild.sh](../../../scripts/vmbuild.sh). It differs from
[../../extraction/Extract.v](../../extraction/Extract.v) in one point only: `nat` and `Z` stay unary and
binary inductive types, so no mapping of numbers is trusted. It serves to
measure what the mapping to OCaml's `int` saves.

| File | Contents |
|---|---|
| `Extract.v` | Extracts `Bytegen.compile` and `FastEmit.to_memory_tr` to `vmc_compiler.ml`, with `ExtrOcamlBasic` only. |
| `dune` | The `rocq.extraction` stanza for `Extract.v`. |
