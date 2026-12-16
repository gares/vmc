# theories/Spec: L0, extensions of MetaRocq's specification

The specification the main theorems conclude with: MetaRocq's PCUIC
conversion extended with lambda-eta, and the fragment the theorems cover.
These are extensions in their own files; MetaRocq itself is not forked.
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [ConvEta.v](ConvEta.v) | `convSpecη` (notation `Σ ;;; Γ |- t =η u`): MetaRocq's declarative conversion `convSpec` closed under the lambda-eta rule, with one generic one-hole-context congruence rule. |
| [ConvEtaWeak.v](ConvEtaWeak.v) | Weakening (lifting) of `convSpecη`: `convSpecη_weakening`. |
| [EtaInv.v](EtaInv.v) | `eta_inv`: three inversion properties of conversion with eta for well-typed types. A named hypothesis of the "same type" main theorems (see [What is trusted](../../README.theorems.md#what-is-trusted)). |
| [Fragment.v](Fragment.v) | The primitive-free fragment as boolean predicates (`prim_free_t`, `prim_free_ctx`, `prim_free_cst`, …). |
