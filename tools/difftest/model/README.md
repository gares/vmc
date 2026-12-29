# tools/difftest/model

This directory extracts to OCaml the models that the differential tests run.
Its `dune` rule produces the file `vmc_model.ml`, and the plugin of
[../plugin](../plugin/) includes that file. The scripts
[scripts/difftest.sh](../../../scripts/difftest.sh) and
[scripts/convdiff.sh](../../../scripts/convdiff.sh) build it when they need
it. The root `dune build` does not build it.

| File | Contents |
|---|---|
| `Extract.v` | Extracts three models. The first is the compiler model of [theories/Compile/](../../../theories/Compile/) (`Bytegen.compile`, `Emit.to_memory`, `Emit.compile_program`). The second is the port of the optimiser (`Optimize.optimize`, in [theories/Lambda/Optimize.v](../../../theories/Lambda/Optimize.v)). The third is the executable conversion test of [theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v). The file also extracts `Bytegen.compile_link_at` and `Syntax.body_mask` (the code and the mask of the body of a constant) and helper functions that the plugin needs: `pcuic_env` (with the number of universe variables of each constant), `vm_ccode` (the model's table of compiled bodies, `Ctable.ccode`), `vm_case` (a match at a universe instance), `vm_prim_table` (the table of primitive operations, `PrimRed.prim_table`, from the lists of the constants of the operations on integers and on arrays, the inductive types registered for booleans, comparisons, carries and pairs, and the types `int` and `array`), `vm_code_of_term` and `vm_conv_closed` (the conversion test for a conversion problem, `Conv` or `Cumul`, with the comparison of sorts as a parameter); the last two take the table. It uses only `ExtrOcamlBasic`, so `nat` and `Z` stay inductive types in OCaml; primitive integers (`PrimInt63.int`) are the kernel's `Uint63.t` and their operations the kernel's `Uint63` functions, what the kernel reduces the primitives with. `ArrOps.max_length_nat`, the unary `nat` 4194303, is mapped to an OCaml loop that builds it: its definition recurses too deep for OCaml's stack when the module is loaded. These mappings are trusted. |
| `dune` | The `rocq.extraction` stanza. It runs `Extract.v` against the `VMC` theory and produces `vmc_model.ml`. |
