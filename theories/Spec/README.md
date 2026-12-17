# theories/Spec: the specification (layer L0)

This directory extends MetaRocq's specification of Rocq. The main theorems
conclude with a conversion defined here. These files add to MetaRocq without
changing it. For an overview of all the layers, see
[README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [ConvEta.v](ConvEta.v) | Defines `convSpecη`, written `Σ ;;; Γ |- t =η u`. It is MetaRocq's conversion `convSpec`, extended with the lambda-eta rule. Congruence is given by one general rule that works inside any context. |
| [CumulEta.v](CumulEta.v) | Defines `cumulSpecη`, written `Σ ;;; Γ |- t ≤η u`: the transitive closure of `convSpecη` and MetaRocq's cumulativity `cumulSpec`. Defines `pbη pb`, which is `=η` for `Conv` and `≤η` for `Cumul`: the conclusion of the main theorems. Proves its rules for sorts (`pbη_Sort`), products (`pbη_Prod`) and reduction (`pbη_red_both`). |
| [ConvEtaWeak.v](ConvEtaWeak.v) | Proves that `convSpecη` is preserved by weakening, that is, by adding declarations to the context (`convSpecη_weakening`). |
| [EtaInv.v](EtaInv.v) | Defines `eta_inv`: three inversion properties of conversion with eta, for well-typed types. They follow from confluence, but they are not proved here. They are a hypothesis of the main theorems (see [What is trusted](../../README.theorems.md#what-is-trusted)). |
| [Fragment.v](Fragment.v) | Defines the fragment of Rocq that the theorems cover: terms without primitive values or primitive constants (`prim_free_t`, `prim_free_ctx`, `prim_free_cst`). |
