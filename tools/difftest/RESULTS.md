# difftest results (2026-12-19)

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
| `Lets.v` | 78 | 78 | 0 | **0** | 78 (30) | 0 | 9 |
| `Fix.v` | 44 | 44 | 0 | **0** | 44 (4) | 0 | 0 |
| `Consts.v` | 28 | 28 | 0 | **0** | 28 (11) | 0 | 0 |
| `Proj.v` | 16 | 16 | 0 | **0** | 16 (0) | 0 | 0 |
| `BigTags.v` | 38 | 38 | 0 | **0** | 38 (1) | 0 | 0 |
| `CoFix.v` | 62 | 62 | 0 | **0** | 62 (1) | 0 | 0 |
| **Total** | **358** | **357** | **1** | **0** | 357 (60) | 1 | 9 |

## The model's own translation of cofixpoints and lets (`[translation]`)

The test above compiles genlambda's lambda term, whose cofixpoint bodies
Rocq has already eta-expanded (`Reduction.eta_expand`), whose lets are
already `Llet` and whose constants already have their masks. For every term
with a cofixpoint or a `let`, itself or in the body of a transparent
constant it names (transitively), the plugin (`trdiff.ml`) also quotes the
unexpanded term to PCUIC (`tLetIn`; `tCoFix`, each `rarg` the number of products of the type,
as MetaRocq's quoter sets it), runs the extracted `vm_code_of_term`
(`Translate.lambda_of_term`, with its syntactic `eta_expand_syn`, and the
optimisation passes) and compares the model's code with Rocq's. A
difference is `KNOWN` when, for a cofixpoint of the term, Rocq's
`Reduction.eta_expand` (in genlambda's environment) differs from the
plugin's port of `eta_expand_syn`: the `whd_all` deviation documented in
the `tCoFix` case of `theories/Lambda/Translate.v`; any other difference
is a `DIFF` (a failure), as is a `None` of the translation on a term whose
cofixpoints satisfy `cofix_eta_ok`. A term that names a constant marked
`Register Inline` is outside the fragment.

| Corpus | Terms with a cofixpoint or a let | EXACT | OUTSIDE | KNOWN | DIFF |
|---|---|---|---|---|---|
| `CoFix.v` | 59 | 46 | 7 | 6 | **0** |
| `Lets.v` | 57 | 57 | 0 | 0 | **0** |
| `Fix.v` | 9 | 9 | 0 | 0 | **0** |
| `Consts.v` | 3 | 1 | 2 (`Register Inline`) | 0 | **0** |
| `Proj.v` | 1 | 1 | 0 | 0 | **0** |
| `TestSuite.v` | 1 | 1 | 0 | 0 | **0** |
| **Total** | **130** | **115** | **9** | **6** | **0** |

Constants are printed by their canonical name on both sides, as MetaRocq
quotes them: a constant included by a module has several user names
(`BinPos.Pos.pred_double` is `PosDef.Pos.pred_double`, met in `Pmul`), and
Rocq's relocation keeps the one the term uses.

**`CoFix.v`: 59 terms with a cofixpoint or a let, 46 EXACT, 7 outside the
fragment, 6 KNOWN, 0 DIFF.** Mutation check: swapping the first two
bodies of every block of the model's term (in `trdiff.ml`) gives 7 DIFF
(the mutual blocks that are not KNOWN) and the run fails; a `KNOWN` term
hides any other difference in that term (here `cofix_mutual_redex`).

| Term | Outcome | Why |
|---|---|---|
| `cofix_ones` | EXACT |  |
| `cofix_alt` | EXACT |  |
| `cofix_from` | EXACT |  |
| `cofix_two_args` | EXACT |  |
| `cofix_map` | EXACT |  |
| `cofix_zip` | EXACT |  |
| `cofix_mutual_0` | EXACT |  |
| `cofix_mutual_1` | EXACT |  |
| `cofix_mutual_noarg` | EXACT |  |
| `cofix_mutual_mixed` | EXACT |  |
| `cofix_fv` | EXACT |  |
| `cofix_fv2` | EXACT |  |
| `cofix_fv_open` | EXACT |  |
| `cofix_fv_open2` | EXACT |  |
| `cofix_fv_type` | EXACT |  |
| `cofix_fv_mutual` | EXACT |  |
| `cofix_applied` | EXACT |  |
| `cofix_partial` | EXACT |  |
| `cofix_in_match` | EXACT |  |
| `cofix_nested` | EXACT |  |
| `cofix_in_fix` | EXACT |  |
| `fix_in_cofix` | EXACT |  |
| `cofix_tree` | EXACT |  |
| `cofix_forced` | EXACT |  |
| `cofix_forced_arg` | EXACT |  |
| `cofix_forced_const` | EXACT |  |
| `cofix_prim_ones` | EXACT |  |
| `cofix_prim_from` | EXACT |  |
| `cofix_prim_forced` | EXACT |  |
| `cofix_prim_map` | EXACT |  |
| `cofix_eta_0` | EXACT |  |
| `cofix_eta_1` | EXACT |  |
| `cofix_eta_rec` | EXACT | missing lambda behind a `match` on a variable: `whd_all` is the identity there |
| `cofix_eta_let` | KNOWN (`whd_all` deviation) | body `fun n => let k := S n in fun m => ...`: `whd_all` substitutes the let and finds the second lambda; the model keeps the let and eta-expands it |
| `cofix_let_field` | EXACT | lets in the arguments of a constructor, which `whd_all` does not reduce |
| `cofix_let_branch` | EXACT | a let in a branch of a match on a variable, which `whd_all` does not reduce |
| `cofix_eta_mutual` | EXACT |  |
| `cofix_const_type` | outside the fragment | type a constant (`sfun`, `sfun2`): not syntactic products (`cofix_eta_ok`) |
| `cofix_const_type_arg` | outside the fragment | type a constant (`sfun`, `sfun2`): not syntactic products (`cofix_eta_ok`) |
| `cofix_const_type2` | outside the fragment | type a constant (`sfun`, `sfun2`): not syntactic products (`cofix_eta_ok`) |
| `cofix_const_type_noeta` | outside the fragment | type a constant (`sfun`, `sfun2`): not syntactic products (`cofix_eta_ok`) |
| `cofix_const_type_part` | outside the fragment | type a constant (`sfun`, `sfun2`): not syntactic products (`cofix_eta_ok`) |
| `cofix_eta_0_2` | EXACT |  |
| `cofix_eta_fv` | EXACT |  |
| `cofix_eta_open` | EXACT |  |
| `cofix_eta_nested` | EXACT |  |
| `cofix_eta_nested2` | EXACT |  |
| `cofix_eta_mutual2` | EXACT |  |
| `cofix_param` | EXACT |  |
| `cofix_param_dep` | EXACT |  |
| `cofix_param_eta` | EXACT |  |
| `cofix_body_redex` | EXACT | `whd_all` beta-reduces the body; the model keeps the redex, which `simplify` reduces: same code |
| `cofix_body_redex_eta` | KNOWN (`whd_all` deviation) | body `(fun f => f) (fun m => ...)`: `whd_all` beta-reduces it to a lambda, the model eta-expands the redex |
| `cofix_body_const` | KNOWN (`whd_all` deviation) | body `mkst n (...)`: `whd_all` unfolds the constant and gives the constructor |
| `cofix_body_const_eta` | KNOWN (`whd_all` deviation) | body `from_fun`: `whd_all` unfolds it to a cofixpoint, which the expansion applies; the model applies the constant |
| `cofix_body_iota` | KNOWN (`whd_all` deviation) | body `match 0 with ...`: `whd_all` takes the branch (a lambda); the model eta-expands the match |
| `cofix_body_cast` | outside the fragment | a cast in the body: not quoted |
| `cofix_mutual_redex` | KNOWN (`whd_all` deviation) | first body a beta-redex whose `whd_all` is a lambda (as `cofix_body_redex_eta`), in a mutual block |
| `cofix_type_redex` | outside the fragment | type `(fun T => T) (nat -> stream)`: not syntactic products (`cofix_eta_ok`) |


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

- **`CoFix.v`, 62 terms, all EXACT (cofixpoints, `Lcofix`):** cofixpoints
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
  sides; the model's own translation is tested by the `[translation]`
  lines (above). The 17 terms added for it: bodies with no abstraction
  and two products, with free variables, open, nested and mutual
  cofixpoints that need the expansion, a coinductive type with a
  parameter (also with a dependent product), bodies that `whd_all`
  changes (beta-redexes, constants, a match on a constructor, a cast)
  and a type that is a beta-redex.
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
- **`Lets.v`, 15 terms for the translation of `tLetIn`, all EXACT (also in
  `[translation]`):** lets in the type of a fixpoint, in the domain and the
  codomain of a product, in nested fixpoints, applied to arguments under a
  let, bound to a function; constants whose body has a let (applied,
  with an argument erased by the mask, an alias behind a let, through
  another constant); the body of `Pmul` of Stdlib's
  `setoid_ring/Ring_polynom.v`.
- **`Lets.v`, 25 older terms, all EXACT:**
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
the switch's Rocq 9.3.1 (2026-12-19). Every pair `t1 with t2` is tested for
both conversion problems: CONV (`Vconv.vm_conv_gen CONV` against the model
with `Conv`) and CUMUL (`t1 <= t2`: `Vconv.vm_conv_gen CUMUL` against the
model with `Cumul`). **Verdict: 0 DISAGREE**, for both problems.

CONV:

| Corpus | Pairs | AGREE (conv., not conv.; flagged) | KNOWN | SKIP | DISAGREE |
|---|---|---|---|---|---|
| `ConvPairs.v` | 109 | 109 (72, 37; 3) | 0 | 0 | **0** |
| `FixPairs.v` | 24 | 23 (16, 7; 0) | 1 | 0 | **0** |
| `ProjPairs.v` | 11 | 11 (7, 4; 1) | 0 | 0 | **0** |
| `ConstPairs.v` | 16 | 16 (11, 5; 0) | 0 | 0 | **0** |
| `CumulPairs.v` | 91 | 91 (6, 85; 3) | 0 | 0 | **0** |
| `BigPairs.v` | 84 | 84 (40, 44; 0) | 0 | 0 | **0** |
| `CoFixPairs.v` | 53 | 52 (30, 22; 3) | 0 | 1 | **0** |
| **Total** | **388** | **386** (182, 204; 10) | **1** | **1** | **0** |

CUMUL:

| Corpus | Pairs | AGREE (conv., not conv.; flagged) | KNOWN | SKIP | DISAGREE |
|---|---|---|---|---|---|
| `ConvPairs.v` | 109 | 109 (74, 35; 3) | 0 | 0 | **0** |
| `FixPairs.v` | 24 | 23 (16, 7; 0) | 1 | 0 | **0** |
| `ProjPairs.v` | 11 | 11 (7, 4; 1) | 0 | 0 | **0** |
| `ConstPairs.v` | 16 | 16 (11, 5; 0) | 0 | 0 | **0** |
| `CumulPairs.v` | 91 | 91 (31, 60; 3) | 0 | 0 | **0** |
| `BigPairs.v` | 84 | 84 (40, 44; 0) | 0 | 0 | **0** |
| `CoFixPairs.v` | 53 | 52 (31, 21; 3) | 0 | 1 | **0** |
| **Total** | **388** | **386** (210, 176; 10) | **1** | **1** | **0** |

- The four older files give the same verdicts for CONV as before the
  conversion problem was added. For CUMUL they give the same answers as
  for CONV, except `let_sort_cumul` and `ne_sort_set_univ` of `ConvPairs.v` (`Set` against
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

- `CoFixPairs.v` (53 pairs): cofixpoints, quoted as `tCoFix` (each `rarg`
  the number of products of the type, as MetaRocq's quoter sets it) and
  translated by the model's own translation (`Translate.v`, with its
  syntactic eta-expansion of the bodies). Equal blocks up to names, β in
  bodies and types, free variables; different bodies (also deep, and a
  cofixpoint against its unrolling: `conv_cofix` compares bodies and does
  not unfold), different types (ill-typed, flagged), different indices in a
  mutual block, blocks of different sizes, different siblings;
  cofixpoints applied (also partially) and not forced; forced by a match
  or a primitive projection on both sides (also each cofixpoint of a
  mutual block, and the memoised tail of
  `ones` against a fresh `ones`), a cofixpoint against its unfolding
  under a match (convertible with `scons 1 ones`, not with `ones`), eta
  against a closure, bodies with fewer abstractions than products, a body
  that Rocq's `eta_expand` reduces (`cofix_eta_redex`: AGREE, convertible,
  although the compiled codes differ: the model compares the bodies applied
  to fresh variables); sorts in bodies and types of cofixpoints (rejected
  for CUMUL too) and at the head of a forced value (`cofix_sort_forced`:
  rejected for CONV, accepted for CUMUL). All AGREE but `cofix_const_type`,
  SKIP: its type is a constant, outside `Translate.cofix_eta_ok`. Flagged:
  `cofix_type_ill`, `cofix_type_ill2`, `cofix_sort_type_ill` (terms of
  different types, rejected by all three). Mutation check: swapping the
  first two bodies of every block of the model's term of the first side
  gives 5 DISAGREE for each problem (`cofix_alpha_mutual`,
  `cofix_index_same`, `cofix_mutual_args`, `cofix_forced_mutual`,
  `cofix_forced_mutual_diff`).

- Global constants: the plugin quotes the constants a term names (with
  their bodies, in declaration order) into the PCUIC environment, and the
  model translates with the table `Ctable.ccode` of their compiled bodies.
  `ConstPairs.v` (16 pairs: defined constants against their values,
  applications, a higher-order use, an alias, axioms and opaque constants
  compared by name and stack, an erased argument, eta on an axiom; and
  different axioms, different arguments, axioms or opaque constants
  against values) all AGREE; `skip_const` of `ConvPairs.v` (`Nat.add 1 1`
  against `2`), formerly SKIP, AGREEs (convertible).

- Local definitions (`tLetIn`, 25 pairs of `ConvPairs.v`, `let_*`): a let
  against its zeta-reduct, a beta-redex or the same lets in another order;
  in a branch, a return type, the body and the type of a fixpoint, a
  product, a scrutinee, the body of a constant (also with an erased
  argument); and pairs that differ in the definition or the body of a let.
  All AGREE: 19 convertible and 6 not for CONV, 20 and 5 for CUMUL
  (`let_sort_cumul`: `let s := Set in s` against `Type@{u}`).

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
