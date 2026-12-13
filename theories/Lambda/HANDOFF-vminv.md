# Handoff: M3 box "Discharge `vm_inv` for 'same type'"

Branch `vm-inv` (worktree `.claude/worktrees/vm-inv`), from main 03960a4.
Status: **not dischargeable as stated**. `vm_inv` holds for *no* relation containing the
same-type pairs (formal counterexample); a corrected record `vm_inv'` is proposed, three of
its fields and `inv'_prod` (from one eta fact) are proved for the concrete instance `R_vm`;
the remaining three fields need the metatheory of conversion with eta (out of scope).
`vm_conv_sound_typed` is therefore **not** stated. No `Admitted`; nothing changed in existing
files.

## File
`theories/Lambda/VmInv.v` (new; in `Lambda/`, not `Spec/`, because it uses `Conv.v`).

## The instance
```
ctx_eta Γ Γ' := ∥ All2_fold (fun Δ _ d d' => decl_body d = decl_body d' ×
                                             Σ ;;; Δ |- decl_type d =η decl_type d') Γ Γ' ∥
R_vm Γ t1 t2 := exists Γ2 T1 T2, ctx_eta Γ Γ2 /\ ∥ Σ ;;; Γ |- t1 : T1 ∥ /\ ∥ Σ ;;; Γ2 |- t2 : T2 ∥ /\
                (conv_sq Σ Γ T1 T2 \/ exists s1 s2, T1 = tSort s1 /\ T2 = tSort s2)
```
`R_vm_same_type` (types related by `convSpec`, same context) and `R_vm_types` (two types)
show the kernel's calls are in `R_vm`. Why this shape:
- *types up to eta, not `convSpec`*: with `Γ = g : Type -> Type, P : (Type -> Type) -> Type,
  x : forall y, P y -> nat, z1 : P (fun T => g T), z2 : P g`, `x (fun T => g T) z1` and
  `x g z2` both have type `nat`; after eta on the fly on the first argument `inv_frame`
  demands `R Γ z1 z2`, whose types are convertible only with eta;
- *the right side in its own context `Γ2`*: under binders (`inv_eta`, `inv_prod`) the
  right body lives under its own domain, only eta-convertible to the left one; MetaRocq's
  typing has no eta, so it cannot be retyped under the left domain;
- *sorts*: domains of two products of the same type may live in different sorts.

## Proved (MetaRocq lemmas used)
- `R_vm_scope` (= `inv_scope`): `wf_local_closed_context`, `typing_wf_local`,
  `subject_is_open_term`.
- `R_vm_wt` (= `inv_wt`): directly (`ctx_eta_lb`).
- `R_vm_red` (= `inv_red`): `subject_reduction`, `context_pres_let_bodies_red`.
- `R_vm_prod_dom`, `R_vm_prod_cod` (the two `R` parts of `inv_prod`): `inversion_Prod`.
  The codomain part uses its premise `conv_sq Γ A1 A2` only to extend `ctx_eta`; no
  context conversion is needed (which would not exist for eta).
- `R_vm_prod_annot`, `R_vm_prod'` (`inv'_prod` for `R_vm`) from the hypothesis
  `eta_relevance` (eta-convertible types have sorts of the same relevance).
- `vm_inv_same_type_false`: for every `Σ` and every `R` containing the pairs of terms with
  the same type, `~ vm_inv Σ R`. Witness: in `Γ0 = [P : SProp]`, `P -> P` (binder
  `Irrelevant`) and `Prop -> P` (binder `Relevant`) both have type `SProp`; `inv_prod`
  asks `eq_binder_annot` before the domains are compared. `R_vm_not_vm_inv`: `~ vm_inv Σ R_vm`.
- `vm_inv_vm_inv'`: `vm_inv Σ R -> vm_inv' Σ R` (the correction only weakens).
`Print Assumptions`: `vm_inv_same_type_false`, `R_vm_not_vm_inv`: only the primitive
types and `guard_checking`; `R_vm_prod'`, `R_vm_scope`, `R_vm_red`, `vm_inv_vm_inv'`:
MetaRocq's base (funext, primitive int/float/string axioms, `guard_checking`).
`scripts/rocq-timing.sh theories/Lambda/VmInv.v`: no sentence over 2 s.

## Proposed change to `vm_inv` (Conv.v), not applied
`vm_inv'` in VmInv.v; the diff is `theories/Lambda/vm_inv-proposal.patch` (`git apply`);
with it Conv.v and ConvFun.v build unchanged otherwise (checked in a scratch copy; Main.v
only passes `vm_inv Σ R` through):
1. `inv_prod`: `R Γ A1 A2 /\ (conv_sq Γ A1 A2 -> eq_binder_annot na1 na2 /\ R (Γ ,, vass na1 A1) B1 B2)`
   (was: `eq_binder_annot` unconditional). In `prod_sound`:
   `have [HRA HRB] := inv_prod ...` and `have [Hna {}HRB] := HRB HcA.`
2. `frame_rel`, case `F_case`: the branch part under
   `conv_sq (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) -> ...`
   (the VM compares return types first). In `case_sound`, before `Hctx1`:
   `have {}HRbrs := HRbrs Hret.` Counterexample to the unconditional version (any
   "same type" R): in `Γ = y : Y, f : Y -> bool, z : if f y then nat else bool`,
   `match f y return (fun b => if b then nat else bool) with true => 0 | false => false`
   and `match f y return (fun _ => if f y then nat else bool) with _ => z` have the same
   type; their `true` branches `0 : nat` and `z` do not.
3. Universe instances (`u1 = u2` in `inv_ctor`, `puinst p1 = puinst p2` in `frame_rel`)
   are false for universe-polymorphic inductives (`@nil@{u} A`, `@nil@{v} A` with `u = v`
   only as a constraint of `Σ`). Either assume `Σ`'s inductives monomorphic
   (`consistent_instance_ext` then forces `[]`; the L1 fragment already only translates
   `tInd ind []`), or compare instances as `cumul_Construct`/`cumul_Case` do. Not done.

## Needs eta metatheory (out of scope)
- `eta_relevance` (used by `inv'_prod`).
- `inv'_eta`: a type eta-convertible to a product reduces to a product with
  eta-convertible domain/codomain (shape + injectivity of products up to eta); plus the
  eta-free but laborious fact that the type of a closure (lambda, or partially applied
  constructor: typing spine of `cstr_type`) reduces to a product, and that it is not a sort.
- `inv'_ctor`: injectivity of inductive types up to eta (same inductive, eta-convertible
  parameters), plus `Construct_Ind_ind_eq`-style inversion and tag injectivity
  (`ctor_tag`, same arity class); universe instances as in 3.
- `inv'_frame`: uniqueness of types up to eta for *neutral* terms (atom applied to
  frames): `c1 =η c2` gives eta-convertible domains (`F_app`) and the same inductive with
  eta-convertible parameters (`F_case`), plus case inversion (`ci`, `pcontext`/`bcontext`
  up to names from `wf_predicate`/`wf_branch`), eta-convertible instantiated contexts
  (substitutivity of `=η`). For arbitrary terms uniqueness up to eta is false under
  cumulativity (`fun x : Type@{i} => f x` vs `f : Type@{j} -> C`).
All of these say that eta-convertible well-typed terms share a head shape: they need
confluence of beta-eta, which fails for untyped eta on Church-style terms
(`fun x : A => (fun y : B => y) x` reduces to `fun y : B => y` and to `fun x : A => x`);
a proof would go through domain-erased terms or typed eta.

## Next steps
- Apply the Conv.v change (1, 2), decide 3 (monomorphic hypothesis is simplest).
- Then `vm_conv_sound_typed` := `vm_conv_sound` with `R_vm`, under `wf Σ` and the eta
  facts as hypotheses (or proved, if eta metatheory is developed).
