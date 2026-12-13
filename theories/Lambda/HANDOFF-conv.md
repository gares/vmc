# Handoff: conversion test (M2 box "`conv_val`/`conv_whd` soundness w.r.t. `convSpecη`")

Branch `conv-val` (worktree `.claude/worktrees/conv-val`), from main cf3e2ed.
Status: DONE at the L1 level, parametric in the VM's typing assumptions (see below).
No `Admitted`; no proof step over 2 s (`scripts/rocq-timing.sh`); `Print Assumptions`
of `conv_val_sound` and `conv_term_sound`: MetaRocq's base only (funext, guard checking,
primitive int/float/string axioms), as `eval_sound`.

## Files
- `theories/Lambda/ConvLift.v` (new): `liftL`/`closedL` on lambda code and `lot_lift`
  (translation commutes with lifting); `ren_val` and `eval_ren`; `codeok` (code of closures
  and match atoms scoped by their environment) with `eval_ar` (eval whose block match checks
  the arity) and `eval_wt_ar` (typed evaluations are `eval_ar`); `levels_lt`; `eval_det`;
  `denote_lift`; `reindex k`/`den Σ k` (denotation of values whose free variables are levels)
  and `den_lift`.
- `theories/Lambda/Conv.v` (new): the port (`whd_accu`, `compare_stack`, `rtbl`,
  `branch_arg`, `run_switch`, mutual inductive `conv_val`/`conv_whd`/`conv_fun`/`conv_atom`/
  `conv_stack`/`conv_branches`/`conv_args`), the term-level stacks (`frame`, `zip`), the
  interface `vm_inv`, and soundness (`conv_sound_all`, `conv_val_sound`, `conv_term_sound`).
- No existing file changed.

## Main statements
- `conv_val_sound`: `conv_val Σ k v1 v2 -> #|Ξ| = k -> ok k v1 -> ok k v2 ->
  den Σ k v1 t1 -> den Σ k v2 t2 -> R Ξ t1 t2 -> ∥ Σ ;;; Ξ |- t1 =η t2 ∥`
  (section hypotheses: `wf Σ`, `vm_inv Σ R`).
- `conv_term_sound`: `lot t1 = Some l1 -> lot t2 = Some l2 -> eval (rel_env #|Γ|) l1 v1 ->
  eval (rel_env #|Γ|) l2 v2 -> R Γ t1 t2 -> conv_val Σ #|Γ| v1 v2 -> ∥ Σ ;;; Γ |- t1 =η t2 ∥`.

## Finding: soundness needs typing *across* the two sides
Without a hypothesis relating the two terms, the statement is false: `Vint 0` denotes both
`true` and `O`; `fun x : list nat => match x with nil => 0 | _ => 1 end` and the same on
`list bool` are accepted by the VM (it compares neither lambda domains nor match
parameters). The VM relies on the kernel calling it on terms of the same type. Hence the
record `vm_inv R` (fields: scope, per-side typing up to assumption types, subject reduction,
eta, products, constructors, frames of neutral terms). Its intended instance ("well typed
with convertible types, or both types") needs PCUIC-with-eta metatheory (uniqueness of
types, injectivity of products/inductives up to eta) that MetaRocq lacks: open for M3.
The main theorem as stated in PLAN.md ("t, u well-typed") must say "of the same type".

## Deviations from vconv.ml (documented in Conv.v)
- Physical-equality shortcuts (`v1 == v2` in `conv_val`, `conv_fun`, `conv_arguments`)
  not modelled; on the fragment only free-variable accumulators and global sorts/inductives
  can be shared, on which the full comparison succeeds too (formal argument needs L2 heap
  identity).
- `decompose_vfun2` numbers the fresh variables `k+m-1 .. k` in application order; the
  model uses `k .. k+m-1` (consistent renaming, both sides get the same variables).
- Only `Conv` (no `pb`/cumulativity); sorts compared with `compare_sort Σ Conv`; no
  universe instances (polymorphic branches of `conv_atom` left out).
- Fix/cofix/proj, constants, primitive values: absent (non-convertible).

## Open
- An instance of `vm_inv` (M3), or a typed variant of the main theorem.
- L1–L2: relate `conv_val` to the OCaml `vconv.ml` run on L2/L3 values (and justify the
  physical-equality shortcut there).
- When `Llet`/`Lval` land in `Eval.v`/`Denote.v`: extend `eval_ar`, `eval_wt_ar_all`,
  `codeok`/`eval_codeok`, `eval_ren`, `eval_det`, `eval_levels`, `liftL`/`closedL`/`lot_lift`
  in ConvLift.v accordingly.
