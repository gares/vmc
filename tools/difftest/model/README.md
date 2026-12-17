# tools/difftest/model

This directory extracts to OCaml the models that the differential tests run.
Its `dune` rule produces the file `vmc_model.ml`, and the plugin of
[../plugin](../plugin/) includes that file. The scripts
[scripts/difftest.sh](../../../scripts/difftest.sh) and
[scripts/convdiff.sh](../../../scripts/convdiff.sh) build it when they need
it. The root `dune build` does not build it.

| File | Contents |
|---|---|
| `Extract.v` | Extracts three models. The first is the compiler model of [theories/Compile/](../../../theories/Compile/) (`Bytegen.compile`, `Emit.to_memory`, `Emit.compile_program`). The second is the port of the optimiser (`Optimize.optimize`, in [theories/Lambda/Optimize.v](../../../theories/Lambda/Optimize.v)). The third is the executable conversion test of [theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v). The file also extracts helper functions that the plugin needs: `pcuic_env`, `vm_case`, `vm_code_of_term` and `vm_conv_closed` (the conversion test for a conversion problem, `Conv` or `Cumul`, with the comparison of sorts as a parameter). It uses only `ExtrOcamlBasic`, so `nat` and `Z` stay inductive types in OCaml. |
| `dune` | The `rocq.extraction` stanza. It runs `Extract.v` against the `VMC` theory and produces `vmc_model.ml`. |
