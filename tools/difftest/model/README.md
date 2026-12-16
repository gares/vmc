# tools/difftest/model

Extraction to OCaml of the models that the differential tests run. The
`dune` rule here produces `vmc_model.ml`, which the plugin of
[../plugin](../plugin/) includes; [scripts/difftest.sh](../../../scripts/difftest.sh)
and [scripts/convdiff.sh](../../../scripts/convdiff.sh) build it on request
(the root `dune build` does not).

| File | Contents |
|---|---|
| `Extract.v` | Extracts the compiler model ([theories/Compile/](../../../theories/Compile/): `Bytegen.compile`, `Emit.to_memory`, `Emit.compile_program`), the optimiser port (`Optimize.optimize`, [theories/Lambda/Optimize.v](../../../theories/Lambda/Optimize.v)) and the executable conversion test ([theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v)), with builders the plugin needs (`pcuic_env`, `vm_case`, `vm_code_of_term`, `vm_conv_closed`). Only `ExtrOcamlBasic` is used, so `nat` and `Z` stay inductives. |
| `dune` | The `rocq.extraction` stanza: runs `Extract.v` against the `VMC` theory and produces `vmc_model.ml`. |
