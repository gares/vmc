# Handoff: M3 box "Discharge `vm_inv` for 'same type'"

Branch `vm-inv` (worktree `.claude/worktrees/vm-inv`), merged with main (re-entries).
Status: `vm_inv` corrected in Conv.v; discharged for the same-type instance `R_vm`
(`R_vm_vm_inv`) from MetaRocq's metatheory plus two named hypotheses: `mono_inds Σ`
(monomorphic inductive types) and `eta_meta Σ` (facts needing PCUIC-with-eta metatheory).
Typed main theorems stated. No `Admitted`; PLAN.md box left open (remaining: `eta_meta`).

## Files
- `theories/Lambda/VmInv.v` (new): `ctx_eta`, `R_vm`, `R_vm_same_type`, `R_vm_types`, the
  field lemmas, `same_type_annot_false` (counterexample to the original `inv_prod`),
  `mono_inds`, `eta_meta`, `R_vm_vm_inv`.
- `theories/Lambda/Conv.v`: `vm_inv` corrected (names unchanged): `inv_prod` gives
  `eq_binder_annot` under `conv_sq Γ A1 A2`; `frame_rel` gives the branches under the
  convertibility of the return types; `inv_frame` takes `rigid c1 -> rigid c2` (new
  `rigid_head`, `rigid`, `rigid_zip`, `rigid_tApp`, `rigid_mkApps`, `rigid_tCase`,
  `rigid_head_rigid`); proofs threaded (`args_sound`, `sound_stack`, `atom_sound_eq`,
  `ctor_sound`, `case_frame_sound`, `stack_*_sound`). Exported names unchanged.
- `theories/Main/Main.v`: `vm_conv_sound_typed`, `vm_conv_sound_typed_closed`.
- `theories/Main/ConvM.v`: `vm_conv_sound_m_typed` (ConvM itself needed no change).

## Why the corrections (all three are false for any "same type" relation otherwise)
- `inv_prod`: `P -> P` (`P : SProp`, irrelevant binder) and `Prop -> P` (relevant) both
  have type `SProp` (`same_type_annot_false`, formal, every `Σ`).
- `frame_rel` branches: `match f y return (fun b => if b then nat else bool) with true => 0
  | false => false` and `match f y return (fun _ => if f y then nat else bool) with _ => z`
  have the same type; the `true` branches do not.
- `inv_frame` on non-rigid terms: `(fun x : nat => 0) 0` and `(fun x : bool => 0) true`.

## The instance
`R_vm Γ t1 t2 := ∃ Γ2 T1 T2, ctx_eta Γ Γ2 ∧ ∥Γ ⊢ t1 : T1∥ ∧ ∥Γ2 ⊢ t2 : T2∥ ∧
(T1 =η T2 in Γ ∨ both sorts)`. Types up to eta (plain conversion is not preserved:
`x (fun T => g T) z1` vs `x g z2`); right side in its own eta-convertible context (no eta
in MetaRocq typing, so no context conversion up to eta).

## Hypotheses (`eta_meta Σ`, one Prop per use)
- `em_relevance`: eta-convertible types have sorts of the same relevance.
- `em_fun`: a closure and a term of related type have product types with eta-convertible
  domains/codomains (includes the eta-free fact that a closure's type reduces to a product).
- `em_ctor`: two full constructor applications of related types: same inductive,
  eta-convertible parameters.
- `em_frame_app`, `em_frame_case`: below rigid eta-convertible terms, frames of the same
  kind; arguments related; matches: same annotation, eta-convertible parameters, binder
  contexts equal up to names, return types related, branches once the return types are
  convertible.
All need confluence of beta-eta (fails for untyped eta on Church-style terms; go through
domain-erased terms). `mono_inds Σ`: every declared inductive is `Monomorphic_ctx`
(instances then `[]`); deviation: universe-polymorphic inductives unsupported.

## Checks
Full `dune build --root .`; `scripts/rocq-timing.sh` on VmInv.v, Conv.v, Main.v, ConvM.v
(no sentence over 2 s); `Print Assumptions` of `R_vm_vm_inv`, `vm_conv_sound_typed`,
`vm_conv_sound_typed_closed`, `vm_conv_sound_m_typed`: MetaRocq's base only.

## Next
Prove `eta_meta` (PCUIC-with-eta metatheory), or replace `em_fun`'s eta-free part by a
proof (typing of partially applied constructors).
