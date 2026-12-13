# Handoff: closures denote functions (PLAN.md box "Tighten the closure denotation")

Branch `clos-den` (worktree `.claude/worktrees/clos-den`). Box left open (the
user ticks it).

## The new denotation
- `Otr.lam_like Σ n t` ("`t` is a function of at least `n` arguments, up to
  substitutive reduction"), inductive:
  - `ll_zero`: any term, `n = 0`;
  - `ll_red`: closed under `sred` backwards;
  - `ll_lam`: `tLambda na A b` with `lam_like n b` is `lam_like (S n)`;
  - `ll_ctor`: a constructor applied to `args` with
    `n + #|args| <= ind_npars + cstr_arity`;
  - `ll_app`: `lam_like n t` and `lam_like m (t applied to n fresh vars)` give
    `lam_like (n + m) t` (needed by `mkLlam`, which merges the binders of an
    abstraction with those of a body that only *reduces* to an abstraction;
    without confluence of `sred` this cannot be derived from the others).
- `Otr.o_lam` now requires `lam_like #|ids| t`; `Otr.o_prod` requires
  `lam_like (#|ids| - 1) B` (the codomain closure, once applied to the bound
  variable, is again a closure of arity `#|ids| - 1`).
- `Denote.den_clos` requires `lam_like n t`; `Denote.den_prod` requires
  `lam_like (n - 1) B0`.
- Lemmas (Otr.v): `lam_like_inst_mkApps` (general form: instantiate, then apply
  to `k` arguments: `lam_like (n - k)`), `lam_like_inst/lift/subst/mkApps/app/rels/le`,
  `lam_like_shape` (`lam_like (S n) t` -> `t` sred-reduces to a `tLambda` or to a
  constructor missing arguments), `otr_Llam_like`, `otr_decompose_like`;
  sigma-calculus helpers moved from OptimizeCorrect.v to Otr.v (`lift0_inst`,
  `liftn_inst`, `Upn_lt`, `inst_rels`, `mkApps_lift_inst`, ...), new
  `inst_rels_consn`, `inst_saturate`, `inst_saturate0`.
- No pass of the optimiser produces a closure for a non-function: every
  construction of `o_lam`/`o_prod` in OptimizeCorrect.v (translation,
  `lval_pass`, `simplify`/`reduce_lapp`, `remove_let`, `mkLlam` merging,
  eta-expanded constructors) goes through. No counterexample found.

## Re-proved (statements kept)
Otr.v, Denote.v (`fix_unfold_red` returns `lam_like #|ids| t0` in addition),
OptimizeCorrect.v, SimTyped.v, ConvLift.v, Conv.v (`peel_body` takes
`lam_like (n - j) t`), VmInv.v, VmEta*.v, Main/*.

## `clos_prod`
`VmEta.clos_prod_of_wf : wf Σ -> clos_prod Σ` via `lam_like_type_prod`
(`lam_like_shape`, subject reduction, `ClosProd.lambda_type_prod`,
`ClosProd.ctor_partial_type_prod`). New file `ClosProd.v` (typing spines of
constructor types).

## Typed main theorem, no longer vacuous
- `VmEtaCase.eta_meta_of_inv'' : wf Σ -> mono_inds Σ -> eta_inv Σ -> eta_meta Σ`.
- `VmEtaCase.R_vm_vm_inv_of_inv : wf Σ -> mono_inds Σ -> eta_inv Σ -> vm_inv Σ (R_vm Σ)`
  (before, `vm_inv Σ R_vm` was false for every `Σ`: `R_vm_not_vm_inv`, removed
  together with `eta_meta_false` and `clos_term_rel`, now false).
- `Main.vm_conv_sound_typed_inv''`: `vm_conv_sound_typed_inv'` without
  `clos_prod`; hypotheses `wf Σ`, `mono_inds Σ`, `eta_inv Σ`, typing.

## L1 progress (done)
- `Compile/Progress.v`: `not_wrong_ren`, `not_wrong_typed` (an environment
  denoting `σ`, with `forallb codeok ρ`, `forallb fixok ρ`, `closedL #|ρ| l`),
  `vm_not_wrong` (`vm_lambda_of_term Σ t = Some lam`, `Σ ;;; Γ |- t : T` ->
  `~ wrong (rel_env #|Γ|) lam`), `vm_not_wrong_nil`.
  Value invariant `fixok` (a `Vfix` has at most `rarg` arguments), preserved by
  evaluation (`eval_ok_fixok`); scoping by `ConvLift.codeok` (`eval_ok_ar_all`).
- `Lambda/Canonical.v`: canonical forms (over-applied constructors, products,
  sorts, inductives; full constructor types; fixpoints via MetaRocq's
  `wf_fixpoint_spine`).
- `Main/HaltingTyped.v`: `slice_theorem_full_halting_typed` (with `codeok`/`fixok`
  of `ρ` instead of `Hsafe`), `slice_closed_full_halting_typed`,
  `vm_conv_sound_halting_typed`, `vm_conv_sound_closed_halting_typed`,
  `vm_conv_sound_m_halting_typed`: the `_halting` theorems without `~ wrong`.

## Checks
- Full `dune build --root . theories` clean (only the existing warnings).
- `scripts/rocq-timing.sh` on Otr, Denote, OptimizeCorrect, SimTyped, ConvLift,
  Conv, VmInv, VmEta, VmEtaCase, ClosProd, Canonical, Progress, Main,
  HaltingTyped, SimBack, Halting: no step over 2 s.
- `Print Assumptions` of `clos_prod_of_wf`, `R_vm_vm_inv_of_inv`,
  `vm_conv_sound_typed_inv''`, `vm_not_wrong`, `vm_conv_sound_halting_typed`,
  `slice_closed_full_halting_typed`: `guard_checking`,
  `guard_checking_correct`, `functional_extensionality_dep`, primitive-type
  axioms only.
- Not done: `eta_inv` itself stays a hypothesis (confluence of beta-eta on
  erased terms); non-vacuity is shown by `R_vm_vm_inv_of_inv`, not by a
  closed instance of `eta_inv`.
