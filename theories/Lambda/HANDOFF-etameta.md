# Handoff: eta metatheory behind `vm_inv` (M3, box "Discharge `vm_inv` for 'same type'")

Branch `eta-meta` (worktree `.claude/worktrees/eta-meta`). Box left open.

## Findings
1. **`eta_meta` was false for every `Σ`** (`VmInv.eta_meta_false`, `VmInv.R_vm_not_vm_inv`).
   `Conv.clos_term t` = "some closure value denotes `t`", and `Denote.den_clos` / `Otr.o_lam`
   accept any `t` whose eta-expansion has the closure's code: `tRel n` is denoted by the
   closure of `Lapp (Lrel (S n)) [Lrel 0]` (`clos_term_rel`). So `inv_eta` / `em_fun` would
   give `x : SProp` a product type. The typed main theorems were vacuous. Not about eta.
   **Fix (not done):** restrict `den_clos` / `o_lam` to abstractions and partially applied
   constructors (up to reduction), and re-prove the translation/evaluation lemmas that build
   them. The obligation is isolated as `VmEta.clos_prod`.
2. **Three `vm_inv` corrections in Conv.v**, each with a counterexample against `R_vm`:
   - `inv_frame` takes `spine_conv Γ c1 c2` (same rigid head, pairwise convertible frames)
     instead of `rigid c1 -> rigid c2`. Counterexamples: iota under a rigid constructor head
     (`match true with true => fun x : nat => 0 | ..` vs `.. bool ..`), and delta on a
     let-bound head (`f true` vs `f false`, `f := fun (b : bool) (y : if b then nat else bool) => 0`),
     both applied to `0` and `true`. The soundness proof only ever builds spine-convertible
     pairs (`args_sound`, `case_frame_sound` now also return `spine_conv`).
   - `frame_rel`: `ci1 = ci2` only once the return types are convertible (`ci_relevance` is the
     relevance of the return sort, `isSortRel`). Counterexample with `z : sEmpty`, `x : bool`:
     `match (match x return sEmpty with _ => z) return nat with end` vs
     `match (match x return bool with _ => true) return nat with _ => 0`.
   - `frame_rel`: return types and branches related only when `pcontext` and the `bcontext`s
     have no let-ins (`is_assumption_context`, true of the fragment, threaded from
     `stack_den`/`lambda_of_branches_ctx`). Counterexample (from the VmEtaSpine agent):
     `I (F : Type -> Type) : let y := F in Type`, `x : I (fun T => g T)` vs `x : I g`; a
     return type typable only under `y := g`.

## Reduction (VmEta.v: `eta_meta_of_inv : wf Σ -> eta_inv Σ -> clos_prod Σ -> case_bodies_meta Σ -> eta_meta Σ`)
- `Spec/EtaInv.v`, record `eta_inv` (standard, kept as a hypothesis): `ei_relevance`,
  `ei_prod` (one reduces to a product iff the other does), `ei_heads` (injectivity of
  products and applied inductives, and their discrimination), all up to eta, each side typed
  by a sort in its own context (`ctx_eta`, moved there from VmInv.v). All are corollaries of
  Church–Rosser + eta postponement on domain-erased terms (see the file header for references).
- `VmEta.clos_prod` (false today, see finding 1).
- `VmEta.case_bodies_meta`: return types/branches part of `em_frame_case`. **Proved** (branch
  `case-bodies`): `VmEtaCase.case_bodies_meta_of_inv` from `wf Σ`, `mono_inds Σ`, `eta_inv Σ`
  (`conv_subst_k`: substitution of eta-convertible terms below `k` binders, beta trick plus the
  renaming `subst_k_perm`; `ctx_eta_inst_case`; `conv_branch_type`; `ci1 = ci2` from
  `ei_relevance`). `VmEtaCase.eta_meta_of_inv' : clos_prod Σ -> eta_meta Σ`.
- Proved: `em_relevance`, `em_fun` (VmEta.v), `em_ctor` (VmEtaCtor.v), `em_frame_app` and
  `em_frame_case_head` (VmEtaSpine.v, through `spine_types`), `convSpecη_lift0`
  (Spec/ConvEtaWeak.v, weakening via lifted stacks).
- `Main.vm_conv_sound_typed_inv`: `vm_conv_sound_typed` under `mono_inds`, `eta_inv`,
  `clos_prod`, `case_bodies_meta` (old theorem kept); `Main.vm_conv_sound_typed_inv'`: the same
  without `case_bodies_meta`.

## Checks
Full `dune build --root . theories`; `scripts/rocq-timing.sh` on Conv.v, VmInv.v, VmEta.v,
VmEtaCtor.v, VmEtaSpine.v, ConvEtaWeak.v, EtaInv.v, Main.v: no step over 2 s.
`Print Assumptions` of `vm_conv_sound_typed_inv`, `eta_meta_of_inv`, `eta_meta_false`,
`R_vm_not_vm_inv`: MetaRocq's base only (`guard_checking`, `guard_checking_correct`,
`functional_extensionality_dep`, primitive-type axioms). ConvM.v's `vm_conv_sound_m_typed` not
restated.

## Next
1. Fix the denotation of closures (finding 1) so that `clos_prod` is provable.
2. ~~Prove `case_bodies_meta`~~ (done, `VmEtaCase.v`).
3. `eta_inv`: needs confluence of beta-eta for erased PCUIC terms (large).
