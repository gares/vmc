# theories/Lambda: the lambda language with accumulators (layer L1)

The VM does not compile Rocq terms directly. It first translates them into a
simpler lambda language (`genlambda.ml` in Rocq). This directory models that
language in Rocq. It gives the language a semantics with accumulators, which
stand for free variables and stuck computations, following Grégoire and
Leroy (2002). It also defines which Rocq term a value stands for, and it
ports the VM's conversion test (`vconv.ml`). The main result here is that
this test is sound with respect to `convSpecη`. For an overview of all the
layers, see [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Syntax.v](Syntax.v) | The lambda language: the part of Rocq's `Genlambda.node` that the covered fragment needs. |
| [Translate.v](Translate.v) | `lambda_of_term`, the translation from Rocq terms to the lambda language. It is a port of `Genlambda.lambda_of_constr`. The body of a cofixpoint is translated after `eta_expand_syn`, the syntactic version of `Reduction.eta_expand` (`lambda_of_cofix_body`): it gets the abstractions it lacks to have as many as its type has products. Cofixpoints are translated when their type is a sequence of products ending in an applied inductive type, their body has at most that many abstractions and their `rarg` is the one MetaRocq's quoting gives (`cofix_eta_ok`, `cofix_rarg_ok`). |
| [Optimize.v](Optimize.v) | The passes that the VM runs after the translation and before compiling, such as `Genlambda.optimize`. `vm_lambda_of_term` combines the translation and these passes: it gives the code the VM really compiles. |
| [OptimizeCorrect.v](OptimizeCorrect.v) | Proves that each pass of `Optimize.v` keeps the code correct for the term (`vm_lambda_otr`). |
| [Otr.v](Otr.v) | Defines `otr Σ t l`, which says that the code `l` computes what the term `t` computes, up to reduction of `t` (rule `o_cofix` for cofixpoints, `otr_cofix_defs` for the code of a block: the code of a body is that of its eta-expansion along its type, `cofix_body_code`, and the cofixpoints have the `rarg` MetaRocq's quoting gives them, `Translate.cofix_rarg_ok`). Facts on the expansion `Translate.eta_prod` (`sred_eta_prod`, `lam_like_eta_prod`). |
| [LiftL.v](LiftL.v) | Plain lifting and scoping of lambda code (`liftL`, `closedL`). The translation commutes with lifting (`lot_lift`). The code of the body of a cofixpoint is the translation of its syntactic eta-expansion (`lambda_of_cofix_body_eq`, `lambda_of_cofixdefs_eq`), an abstraction of the code of a smaller term (`cofix_body_view`). |
| [OtrInst.v](OtrInst.v) | Facts about `otr` when the term is instantiated by a substitution. The proofs of the passes use them. Also what the code of the body of a cofixpoint gives: code for its eta-expansion (`cofix_body_code_eta`) and, under its binders, code for the body applied to variables (`cofix_body_code_decompose`). |
| [Eval.v](Eval.v) | `eval`, the semantics of the lambda language. It is a big-step, call-by-value semantics, and free variables are accumulators. A cofixpoint is a value `Vcofix`, unfolded by `force` when a match or a projection needs it. |
| [Denote.v](Denote.v) | Defines `denote Σ v t`, which says that the value `v` stands for the term `t`. Proves that evaluation is sound: the term reduces to a term that the value stands for (`eval_sound_otr`). A cofixpoint value stands for an applied `tCoFix` (`den_cofix`); the soundness of `force` is stated for the cofixpoint under a match or a projection (PCUIC's `red_cofix_case` and `red_cofix_proj`, lemma `cofix_unfold`). |
| [Ctable.v](Ctable.v) | `ccode`: the compiled bodies of the global constants of an environment, as Rocq's kernel stores them. |
| [CtableSound.v](CtableSound.v) | Proves that `ccode` is correct in a well-formed environment. For example, the compiled body of a constant computes what the constant computes. |
| [Conv.v](Conv.v) | A port of the VM's conversion test `vconv.ml` (`conv_val`, `conv_whd`, …), indexed by the conversion problem `pb` (`Conv` or `Cumul`) where `vconv.ml` passes it. When the test needs to run code in the machine, this file takes the result as a premise. The soundness theorems are `conv_val_sound` and `conv_term_sound`: the test for `pb` implies `pbη pb` (`=η` or `≤η`). Defines `vm_inv`, the properties the test may assume about the two terms it compares. Cofixpoints are compared by `conv_cofix` (rule `cw_cofix`, sound by `cofix_sound`). Deviation: `cw_eta_cofix` relates a closure and a cofixpoint that has all its arguments (`cofix_sat`), a pair typing excludes and on which `apply` is stuck; its soundness is vacuous (`eta_cofix_sound`). |
| [ConvFun.v](ConvFun.v) | A version of the conversion test that can be executed (with the same `pb`), proved sound with respect to `conv_val`. It covers cofixpoints (`force_fun`, `conv_cofix_fun`). The script `scripts/convdiff.sh` extracts it and compares it with Rocq's test. |
| [ConvLift.v](ConvLift.v) | Facts about lifting and renaming variables (re-exports LiftL.v). The conversion test needs them when it goes under a binder and introduces a fresh variable. Also proves that evaluation, application and forcing are deterministic (`eval_det`, `apply_det`, `force_det`). |
| [VmInv.v](VmInv.v) | Proves `vm_inv` (Conv.v) for `R_vm` (`R_vm_vm_inv`), from typing (e.g. `R_vm_cod_not_clos`: the codomain of a product is not a function; `eta_prod_typing`: the eta-expansion of the body of a cofixpoint has the type of the body) and the eta facts `eta_meta`. Defines `R_vm`, the case used by the main theorem: the two terms have types that are convertible with eta. |
| [VmEta.v](VmEta.v) | Proves `eta_meta`, the facts about eta that `vm_inv` needs, from the hypothesis `EtaInv.eta_inv` and two other facts, `clos_prod` and `case_bodies_meta`; `em_prod_arity_of_inv`: eta-convertible types of cofixpoints have the same number of products. |
| [VmEtaCase.v](VmEtaCase.v) | Proves `case_bodies_meta` from `eta_inv`. It is about the return types and branches of matches. |
| [VmEtaCtor.v](VmEtaCtor.v) | Proves the part of `eta_meta` about constructor applications (`em_ctor`) from `eta_inv`. |
| [VmEtaSpine.v](VmEtaSpine.v) | Proves the part of `eta_meta` about applications (`em_frame_app`), using facts about the types of terms with the same head. |
| [Canonical.v](Canonical.v) | Facts about the shape of the type of a well-typed term, depending on its head. |
| [ClosProd.v](ClosProd.v) | Proves `clos_prod`: a function, or a constructor that still waits for arguments, has a type that reduces to a product. |
