# difftest results (2026-12-14)

`scripts/difftest.sh` (all of `tools/difftest/corpus/*.v`): the extracted
compiler model and optimiser against Rocq's `Vmbytegen`/`Vmemitcodes` and
`Genlambda.optimize`. The Rocq is the opam switch's, 9.3.1 (pinned to
commit `4ae830a3` of `rocq/`, PLAN.md "Target: Rocq 9.3.1"). The results
are the same as with 9.3.0, the switch's Rocq before the rebuild: the two
versions have the same `vmbytegen.ml`, `vmemitcodes.ml` and `genlambda.ml`.

**Verdict: 0 DIFF**, for the code and for the optimiser.

| Corpus | Terms | EXACT | SKIP | DIFF | optimize: same (changed) | optimize: SKIP | HAZARD |
|---|---|---|---|---|---|---|---|
| `Tests.v` | 24 | 24 | 0 | **0** | 24 (7) | 0 | 0 |
| `TestSuite.v` | 31 | 31 | 0 | **0** | 31 (4) | 0 | 0 |
| `Types.v` | 37 | 36 | 1 | **0** | 36 (2) | 1 | 0 |
| `Lets.v` | 63 | 63 | 0 | **0** | 63 (26) | 0 | 9 |
| `Fix.v` | 44 | 44 | 0 | **0** | 44 (4) | 0 | 0 |
| `Consts.v` | 28 | 28 | 0 | **0** | 28 (11) | 0 | 0 |
| `Proj.v` | 16 | 16 | 0 | **0** | 16 (0) | 0 | 0 |
| **Total** | **243** | **242** | **1** | **0** | 242 (54) | 1 | 9 |

## SKIP

- **`Lind` with a universe instance, 1 term:** `ind_poly` of `Types.v`.
  `Translate.v` rejects universe-polymorphic inductive types.

## Global constants (`Lconst`)

The model has global constants (PLAN.md, F `Lconst`): `Lconst kn` in the
IR, `Kgetglobal kn` in the compiler, emitted as GETGLOBAL/PUSHGETGLOBAL
with a `Reloc_getglobal kn` relocation shared per constant. `to_model`
maps genlambda's `Lconst (kn, u)` (empty instance) to `Lconst`, numbering
the constants by order of appearance; the relocations are printed back as
the real ones (`global <name>`). The 13 former SKIPs are EXACT: the 11
`Lconst` terms of `Consts.v` (definitions, an axiom, an opaque proof, a
stdlib function, constants applied to none, some or all of their
arguments, `const_mask`: an argument erased by the mask of `BCdefined`,
the dummy `Lint 0` taken from genlambda's IR, and a constant under a let)
and `Case5`/`Case7` of `TestSuite.v` (the constant `not` in the return
type).

## What the new terms cover

- **`Proj.v`, 16 terms, all EXACT (primitive projections):** projections of
  constructors (a block, then PROJ), of variables and of the free variables
  of open terms (accumulators: the `ATOM_PROJ_TAG` atom at run time), nested
  projections, projections as arguments, in tail position, of matches, in
  lets and in a fixpoint body.
- **`Lets.v`, 25 new terms, all EXACT:**
  - lets whose definition is a closure, a match, a fixpoint, a type or a
    sort;
  - lets in fixpoint bodies, in branches and in scrutinees;
  - chains of lets, unused lets, deep de Bruijn indices, over-applied lets;
  - shared relocations. `vmemitcodes.ml`'s `RelocTable` gives structurally
    equal relocations one identifier. EXACT compares these identifiers, so
    the model shares exactly the same ones. The terms share equal blocks
    (also through a let, across closures, and as sub-values), sorts,
    inductive types and switch annotations.
- **`Consts.v`, 28 terms:**
  - 11 `Lconst` terms, EXACT since the model has `Lconst` (above):
    definitions, an axiom, an opaque proof, a stdlib function, constants
    applied to none, some or all of their arguments, an argument erased by
    the mask of `BCdefined` (`const_mask`), and a constant under a let.
  - 17 EXACT: constants marked `Register Inline`, which genlambda unfolds
    (`const_inline_code`). They cover values, partial, full and
    over-applications, bodies with matches, lets, fixpoints and types, and
    an inlined constant whose body calls another one.

The 9 HAZARD terms are the known `Lets.v` terms (`letvar_*`) where
`remove_let` yields a let of a variable. 7 of them give a `PUSHACCMANY n nb`
with `n <= nb - 2`. This is rocq-prover/rocq#22930, fixed in 9.3.1 and in the
verified C (PLAN.md).

## Conversion difftest (`scripts/convdiff.sh`)

Rocq's `Vconv` against the executable conversion model (`ConvFun.v`), on
the switch's Rocq 9.3.1 (2026-12-14). **Verdict: 0 DISAGREE.**

| Corpus | Pairs | AGREE (conv., not conv.; flagged) | KNOWN | SKIP | DISAGREE |
|---|---|---|---|---|---|
| `ConvPairs.v` | 85 | 84 (53, 31; 3) | 0 | 1 | **0** |
| `FixPairs.v` | 24 | 23 (16, 7; 0) | 1 | 0 | **0** |
| `ProjPairs.v` | 11 | 11 (7, 4; 1) | 0 | 0 | **0** |
| `ConstPairs.v` | 16 | 16 (11, 5; 0) | 0 | 0 | **0** |
| **Total** | **136** | **134** | **1** | **1** | **0** |

- Global constants: the plugin quotes the constants a term names (with
  their bodies, in declaration order) into the PCUIC environment, and the
  model translates with the table `Ctable.ccode` of their compiled bodies.
  `ConstPairs.v` (16 pairs: defined constants against their values,
  applications, a higher-order use, an alias, axioms and opaque constants
  compared by name and stack, an erased argument, eta on an axiom; and
  different axioms, different arguments, axioms or opaque constants
  against values) all AGREE; `skip_const` of `ConvPairs.v` (`Nat.add 1 1`
  against `2`), formerly SKIP, AGREEs (convertible). The remaining SKIP is
  `skip_let` (`tLetIn`).

- The 3 `KNOWN` pairs of `ConvPairs.v` at 9.3.0 (`big_ext_bug`,
  `big_ext_bug_245`, `big_small_tag`: 9.3.0's `Vmvalues.branch_arg` on
  extended constructor tags, rocq-prover/rocq#22760) now `AGREE`, not
  convertible: 9.3.1 has the fix (PR #22811), which the model mirrors.
- The `KNOWN` pair of `FixPairs.v`, `fix_let_before`, is the anomaly of
  `Vm.decompose_vfun2` on a fixpoint body without a leading lambda, in 9.3.0
  and 9.3.1 (9.4 eta-expands the bodies, PR #22661).
- Flagged: the 3 ill-typed pairs of `ConvPairs.v` that the VM and the model
  both accept and the standard conversion rejects, and `proj_record_eta`
  of `ProjPairs.v` (no eta for records in `Vconv` nor in the model, where
  the standard conversion has it).
