# theories/Lambda: L1, the λ-IR with accumulators

The Rocq model of the VM's lambda IR (`genlambda.ml`), its weak
call-by-value semantics with accumulators (Grégoire–Leroy 2002), the
denotation of its values as PCUIC terms, and the VM's conversion test
(`vconv.ml`) with its soundness with respect to `convSpecη`.
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Syntax.v](Syntax.v) | The lambda IR: the subset of `Genlambda.node` the fragment needs. |
| [Translate.v](Translate.v) | `lambda_of_term`: port of `Genlambda.lambda_of_constr` on the fragment. |
| [Optimize.v](Optimize.v) | The passes the VM runs between translation and code generation (`Genlambda.optimize`, pre-built values); `vm_lambda_of_term` is the code the VM compiles. |
| [OptimizeCorrect.v](OptimizeCorrect.v) | Every pass of `Optimize.v` preserves `otr`; `vm_lambda_otr`, and `eval_sound` for the optimised code. |
| [Otr.v](Otr.v) | `otr Σ t l`: "`l` is code for `t`", up to substitutive reduction of `t`. |
| [OtrInst.v](OtrInst.v) | `otr` under instantiation by a substitution: inversion lemmas used by the passes. |
| [Eval.v](Eval.v) | `eval`: environment-based big-step weak call-by-value semantics with accumulators. |
| [Denote.v](Denote.v) | `denote Σ v t` (`v ≈ t`): values as PCUIC terms; soundness of evaluation (`eval_sound_otr`). |
| [Ctable.v](Ctable.v) | `ccode`: the compiled bodies of the global constants of an environment, as the kernel stores them. |
| [CtableSound.v](CtableSound.v) | Soundness of `ccode` in a well-formed environment (aliases unfold to the constant they name, bodies are code for the constants). |
| [Conv.v](Conv.v) | Port of `vconv.ml` (`conv_val`, `conv_whd`, `conv_fun`, …), with re-entries into the machine as premises; soundness: `conv_val_sound`, `conv_term_sound`. |
| [ConvFun.v](ConvFun.v) | An executable conversion test, proved sound with respect to `conv_val`; extracted for `scripts/convdiff.sh`. |
| [ConvLift.v](ConvLift.v) | Lifting, renaming and scoping facts used when the test goes under binders with fresh variables. |
| [VmInv.v](VmInv.v) | `vm_inv` (what the test may assume of the terms it compares) and its "same type" instance `R_vm`; `eta_meta`, the eta facts it needs. |
| [VmEta.v](VmEta.v) | `eta_meta` from `EtaInv.eta_inv` and the two facts `clos_prod`, `case_bodies_meta`. |
| [VmEtaCase.v](VmEtaCase.v) | `case_bodies_meta` from `eta_inv` (return types and branches of matches). |
| [VmEtaCtor.v](VmEtaCtor.v) | The field `em_ctor` of `eta_meta` from `eta_inv` (related constructor applications). |
| [VmEtaSpine.v](VmEtaSpine.v) | Types of spine-convertible terms; the field `em_frame_app` of `eta_meta`. |
| [Canonical.v](Canonical.v) | Canonical forms: the shape of the types of well-typed heads. |
| [ClosProd.v](ClosProd.v) | The types of abstractions and of partial constructor applications reduce to products (`clos_prod`). |
