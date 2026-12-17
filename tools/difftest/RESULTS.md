# difftest results (2026-12-17)

`scripts/difftest.sh` (all of `tools/difftest/corpus/*.v`): the extracted
compiler model and optimiser against Rocq's `Vmbytegen`/`Vmemitcodes` and
`Genlambda.optimize`. The Rocq is the opam switch's, 9.3.1 (pinned to
commit `4ae830a3` of `rocq/`). The results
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
| `BigTags.v` | 38 | 38 | 0 | **0** | 38 (1) | 0 | 0 |
| `CoFix.v` | 43 | 43 | 0 | **0** | 43 (0) | 0 | 0 |
| **Total** | **324** | **323** | **1** | **0** | 323 (55) | 1 | 9 |

## SKIP

- **`Lind` with a universe instance, 1 term:** `ind_poly` of `Types.v`.
  `Translate.v` rejects universe-polymorphic inductive types.

## Global constants (`Lconst`)

The model has global constants: `Lconst kn` in the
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

- **`CoFix.v`, 43 terms, all EXACT (cofixpoints, `Lcofix`):** cofixpoints
  without and with arguments, mutual blocks (each start function, blocks
  mixing cofixpoints with and without arguments), free variables of the
  bodies and of the types (closed and open terms), cofixpoints applied,
  partially applied, in the branches of a match, nested, inside a fixpoint
  and around one, cofixpoints forced by a match (of a cofixpoint, of a
  variable, through constants), a coinductive type with primitive
  projections (PROJ of a cofixpoint), bodies with fewer lambdas than their
  type has products (genlambda eta-expands them with
  `Reduction.eta_expand`, also when the missing lambdas come after a let
  or when the body is a variable), and types that are constants unfolding
  to products (the eta-expansion unfolds the constant; the code of the type
  is the constant). The real code has CLOSURECOFIX, the code of the types
  and, for each body, RESTART/GRAB `arity` and the update of the forced
  accumulator (MAKEBLOCK 2 7, SETFIELD 2, RETURN `arity + 2`); the
  cofixpoints of the block are ENVACC in the bodies. The plugin translates
  the term genlambda produced, so the eta-expansion is Rocq's on both
  sides: this test says nothing about `Translate.lambda_of_term` on
  cofixpoints.
- **`BigTags.v`, 38 terms, all EXACT:** an inductive type with 300
  non-constant constructors (tags 0 to 299) and 6 constant ones placed
  between them. Constant blocks built in advance (`Lval`, nested for the
  tags 245 and more), constructors applied to variables, eta-expanded and
  partially applied constructors, matches with branches for the tags 244,
  245, 246, 299 and for constant constructors, matches on a constructor,
  nested patterns and open terms.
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
verified C.

## Conversion difftest (`scripts/convdiff.sh`)

Rocq's `Vconv` against the executable conversion model (`ConvFun.v`), on
the switch's Rocq 9.3.1 (2026-12-17). Every pair `t1 with t2` is tested for
both conversion problems: CONV (`Vconv.vm_conv_gen CONV` against the model
with `Conv`) and CUMUL (`t1 <= t2`: `Vconv.vm_conv_gen CUMUL` against the
model with `Cumul`). **Verdict: 0 DISAGREE**, for both problems.

CONV:

| Corpus | Pairs | AGREE (conv., not conv.; flagged) | KNOWN | SKIP | DISAGREE |
|---|---|---|---|---|---|
| `ConvPairs.v` | 85 | 84 (53, 31; 3) | 0 | 1 | **0** |
| `FixPairs.v` | 24 | 23 (16, 7; 0) | 1 | 0 | **0** |
| `ProjPairs.v` | 11 | 11 (7, 4; 1) | 0 | 0 | **0** |
| `ConstPairs.v` | 16 | 16 (11, 5; 0) | 0 | 0 | **0** |
| `CumulPairs.v` | 91 | 91 (6, 85; 3) | 0 | 0 | **0** |
| `BigPairs.v` | 84 | 84 (40, 44; 0) | 0 | 0 | **0** |
| **Total** | **311** | **309** (133, 176; 7) | **1** | **1** | **0** |

CUMUL:

| Corpus | Pairs | AGREE (conv., not conv.; flagged) | KNOWN | SKIP | DISAGREE |
|---|---|---|---|---|---|
| `ConvPairs.v` | 85 | 84 (54, 30; 3) | 0 | 1 | **0** |
| `FixPairs.v` | 24 | 23 (16, 7; 0) | 1 | 0 | **0** |
| `ProjPairs.v` | 11 | 11 (7, 4; 1) | 0 | 0 | **0** |
| `ConstPairs.v` | 16 | 16 (11, 5; 0) | 0 | 0 | **0** |
| `CumulPairs.v` | 91 | 91 (31, 60; 3) | 0 | 0 | **0** |
| `BigPairs.v` | 84 | 84 (40, 44; 0) | 0 | 0 | **0** |
| **Total** | **311** | **309** (159, 150; 7) | **1** | **1** | **0** |

- The four older files give the same verdicts for CONV as before the
  conversion problem was added. For CUMUL they give the same answers as
  for CONV, except `ne_sort_set_univ` of `ConvPairs.v` (`Set` against
  `Type@{u}`: not convertible for CONV, accepted for CUMUL).
- `CumulPairs.v` (91 pairs). The model takes the comparison of sorts as a
  parameter, which the plugin instantiates with the kernel's check for the
  problem the model asks for (`Conversion.sort_cmp_universes`, what `Vconv`
  calls). So the pairs test where the model keeps the problem and where it
  switches to CONV:
  - sorts at the top (also reached by β or ι): `Prop`, `Set`, `Type@{lo}`
    against a larger sort are rejected for CONV and accepted for CUMUL;
    the reverse pairs, unrelated universes and `SProp` are rejected for
    both;
  - codomains of products (simple, dependent, nested, reached by
    reduction): as for sorts at the top;
  - domains of products: rejected for both problems, also when the two
    domains are sorts related by cumulativity, in either direction;
  - a sort under a lambda, in an argument of a variable, of an inductive
    type or of a constructor, in a branch or in the return type of a stuck
    match: rejected for both problems.

  25 pairs are rejected for CONV and accepted for CUMUL. As a check of the
  corpus, the plugin was run with a comparison of sorts that ignores the
  problem it is asked for: always `<=` gives 77 DISAGREE on this file,
  always equality gives 25.
- Flagged in `CumulPairs.v`: `cumul_lam`, `cumul_lam_rev` and
  `cumul_return`, whose two terms do not have the same type (the types
  differ by cumulativity only); both sides reject them.
- `BigPairs.v` (84 pairs): an inductive type with 300 non-constant
  constructors and 6 constant ones. A constructor against the same
  constructor (tags 243 to 247 and 299, constant constructors, through β,
  under a binder, eta-expanded), against another constructor or other
  arguments (244/245, 245/246, the block `245 | 0 | 0` against
  `245 | 1 | 0`, a constant against a block), matches stuck on a variable
  that differ in the branch of the tag 244, 245, 246, 299 or of a constant
  constructor, and matches that reduce on such constructors. All AGREE.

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
