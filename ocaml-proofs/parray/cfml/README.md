# CFML proof of the persistent arrays

Built by `./build.sh` (not by the project's dune build), in `_out/`.

| File | Contents |
|------|----------|
| `Parray.ml` | Adapted copy of `rocq/kernel/parray.ml`: `rerootk`, `reroot`, `get`, `set`, `default`, `length`, `copy`, `make` (adaptations A1–A4 of `../REPORT.md`). |
| `ParrayAcc.v` | Acyclicity of the version graph: `acc_flip` (turning the edge to a new root keeps every handle accessible), `acc_root`, `acc_no_self`. |
| `Parray_proof.v` | Representation invariant `Inv` and family predicate `Fam S D d`; `inv_step` (the step shared by `rerootk` and `set`); specifications `rerootk_spec`, `reroot_spec`, `get_spec`, `set_spec`, `default_spec`, `length_spec`, `copy_spec`, `make_spec` against `lget`, `lset`, `lmake`. Assumes `array_copy_spec`. |
| `ParrayArrOps.v` | `lget_arr_get`, `lset_arr_set`, `lmake_arr_make`, `llength_arr_length`; the specifications restated with `theories/Spec/ArrOps.v`: `get_arrops`, `set_arrops`, `make_arrops`, `length_arrops`. |
| `Assumptions.v` | `Print Assumptions` of the specifications. |
| `build.sh` | Generates `Parray_ml.v` with CFML's `cfmlc` and compiles the files above with `theories/Spec/ArrOps.v` (`rw` renamed `rewrite`). |
