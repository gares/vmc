# difftest results (2026-12-29)

`scripts/difftest.sh` (all of `tools/difftest/corpus/*.v`): the extracted
compiler model and optimiser against Rocq's `Vmbytegen`/`Vmemitcodes` and
`Genlambda.optimize`. The Rocq is the opam switch's, 9.3.1 (pinned to
commit `4ae830a3` of `rocq/`). The results
are the same as with 9.3.0, the switch's Rocq before the rebuild: the two
versions have the same `vmbytegen.ml`, `vmemitcodes.ml` and `genlambda.ml`.

**Verdict: 0 DIFF**, for the code, for the optimiser and for the model's
own translation (`[translation]`, below).

Re-run on 2026-12-24 after polymorphic inductive types were added to the
extracted compiler's glue: the same counts, here and for `scripts/convdiff.sh`
(below).

| Corpus | Terms | EXACT | SKIP | DIFF | optimize: same (changed) | optimize: SKIP | HAZARD |
|---|---|---|---|---|---|---|---|
| `Tests.v` | 24 | 24 | 0 | **0** | 24 (7) | 0 | 0 |
| `TestSuite.v` | 31 | 31 | 0 | **0** | 31 (4) | 0 | 0 |
| `Types.v` | 37 | 37 | 0 | **0** | 37 (2) | 0 | 0 |
| `Lets.v` | 78 | 78 | 0 | **0** | 78 (30) | 0 | 9 |
| `Fix.v` | 44 | 44 | 0 | **0** | 44 (4) | 0 | 0 |
| `Consts.v` | 28 | 28 | 0 | **0** | 28 (11) | 0 | 0 |
| `Proj.v` | 16 | 16 | 0 | **0** | 16 (0) | 0 | 0 |
| `BigTags.v` | 38 | 38 | 0 | **0** | 38 (1) | 0 | 0 |
| `CoFix.v` | 62 | 62 | 0 | **0** | 62 (1) | 0 | 0 |
| `Int63.v` | 79 | 79 | 0 | **0** | 79 (7) | 0 | 0 |
| `Int63Carry.v` | 31 | 31 | 0 | **0** | 31 (2) | 0 | 0 |
| `Univ.v` | 45 | 44 | 1 | **0** | 44 (2) | 1 | 0 |
| `Parray.v` | 92 | 92 | 0 | **0** | 92 (12) | 0 | 0 |
| **Total** | **605** | **604** | **1** | **0** | 604 (83) | 1 | 9 |

`Univ.v` also tests the compiled bodies of 62 constants (`[body]` lines,
below), `Parray.v` those of 16.

Re-run on 2026-12-29 with primitive arrays in the model: the other files
give the same counts as on 2026-12-24.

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
| `Univ.v` | 4 | 4 | 0 | 0 | **0** |
| **Total** | **134** | **119** | **9** | **6** | **0** |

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


## Primitive integers (`Int63.v`, `Int63Carry.v`, 2026-12-21)

Literals (`Luint`: GETGLOBAL/PUSHGETGLOBAL of a `uint` relocation) and
the 20 binary operations of `PrimOps.prim_op` (`Lprim`: the arguments,
then CHECK<OP>INT63 and the slot `global <constant>`), compiled by the
model from genlambda's lambda term: **79 terms, 79 EXACT, 0 SKIP**
(`head0`, `addc`, two of the ten other operations, included), optimiser
79 same (7 changed by the pass). The
terms: literals (0, 1, 2^62, 2^63-1, in pre-built blocks), each operation
on literals, the corner cases (division and remainder by zero, shifts by
0, 62, 63, 64 and 2^63-1, `divs min_int (-1)`), variables, open terms,
an axiom and a constant as arguments, partial applications
(`expand_prim`: `add`, `add 1`, as arguments), operations in branches,
scrutinees, return types, fixpoints, a cofixpoint, projections, lets,
blocks, an alias of `add` and a `Register Inline` constant.

The model's own translation (`[translation]`: literals quoted as `tPrim`,
the primitive constants as axioms, the table of primitive operations
filled from the environment: the constants with a `Primitive op` body and
the inductive types of `retro_bool`/`retro_cmp`): **78 terms, 76 EXACT,
1 OK, 1 OUTSIDE, 0 DIFF**.

| Term | Outcome | Why |
|---|---|---|
| `lit_block_shared` | OK | Rocq gives the blocks `mkpint 0 1` and `mkptwo T0 T1` one relocation: `Vmvalues.eq_structured_values` (vmvalues.ml:67-71) compares immediates, and the integer 0 and the constructor `T0` are the same immediate. The model gives them two: `Bytecodes.eqb_sconst` has no case `SCuint i, SCint t`. Same listing; harmless (two relocations of the same value). |
| `inline` | OUTSIDE | a `Register Inline` constant (genlambda unfolds it; MetaRocq has no such flag) |
| `let_def`, `let_lit` | EXACT | a let-in (`tLetIn`, translated as `Llet`) |
| `head0`, `addc` | EXACT | two of the ten other operations (`Icheckint63g`) |
| `alias`, `alias2`, `alias_partial` | EXACT | an alias of a primitive operation, formerly a model bug (below) |

`Int63Carry.v` (the ten other operations: carries, pairs, one or three
arguments): **31 terms, 31 EXACT**, optimiser 31 same (2 changed; re-run
2026-12-24);
translation 31 EXACT.

**Fixed model bug: an alias of a primitive operation.** With
`Definition myadd := add.`, Rocq does not compile `myadd` as an alias:
`compile_constant_body` (rocq/kernel/vmbytegen.ml:993-1000) makes
`BCalias` of a constant body only when the target (after `get_alias`) is
not `Primitive`; so `myadd` is `BCdefined` (its code is the closure of
`expand_prim add`), and `myadd 1 2` compiles to
`GETGLOBAL [uint 2]; PUSHGETGLOBAL [uint 1]; PUSHGETGLOBAL [global myadd]; APPLY2`.
The model's table (`Ctable.v`, `alias_target`/`ccode`) makes `myadd` an
alias of `add` (its body is `tConst add []`), so `lambda_of_const`
(`Translate.v`) gives `Lconst add` applied to the arguments, and the
code has `[global PrimInt63.add]` instead of `[global myadd]`
(`myadd2 := myadd` and `myadd 1` likewise). The difference is also
semantic: the model evaluates `Lconst add` to the accumulator of the axiom
`add` applied to 1 and 2, which is stuck, where the VM runs `myadd`'s
closure and computes 3: `convdiff` gives DISAGREE on `alias_applied`
(`myadd 1 2` against `3`; Vconv and the standard conversion: convertible,
model: not). Fixed in `Ctable.v`: no alias to a constant of the table
(`pt_op kn' <> None`), as vmbytegen.ml:997-1000; the three terms are
EXACT and `alias_applied` AGREEs.

Mutation check: mapping Rocq's `Int63add` to the model's `Int63sub` and
back (in `vmcdiff.ml`'s `model_prim_op`, not committed) gives 22 DIFF of
the code and 21 of the translation, every term with `add` or `sub`.

## Primitive arrays (`Parray.v`, 2026-12-29)

Literals (`Lparray`) and the six operations on arrays (`Lprim` of a
`caml_prim`, the model's `Lcamlprim`), compiled by the model from
genlambda's lambda term: **92 terms, 92 EXACT, 0 SKIP**, optimiser 92 same
(12 changed by the pass); the model's own translation (`[translation]`:
literals quoted as `tPrim`, the six operations as axioms polymorphic in
one universe, entered in `pt_arr_op`, `pt_array` filled from
`retro_array`): **84 terms, 84 EXACT**; bodies of 16 constants
(`VMCDiffBody`, 10 universe-polymorphic): code 16 EXACT, `ctable` 16
EXACT. The 8 terms without a translation line have no literal or
operation of their own (they name a constant that has one: `fill`,
`myget`, `pget`, ...; `max_length` is a constant whose body is an integer
literal).

The terms: literals whose elements are values (integers, constant
constructors, pre-built blocks; the empty literal; a non-constant
default), compiled to the blob (`val 0{...}`, the `Const_blob` of the
model), MAKEBLOCK2 0, MAKEBLOCK1 0 and CHECKCAMLCALL1 on its own label;
literals with variables, applications, constructors of variables,
functions, types and sorts as elements, nested literals (three levels),
300 non-constant elements (MAKEBLOCK 300 0), literals under binders and
in lets; each operation on literals, variables and axioms, `make` of
2^63-1, `get` out of bounds, chains of operations, arrays of arrays, an
open element type; partial applications (the eta-expansion, from no
argument to all but one) and over-applications (`t.[0] 5`); aliases of
`get` and `length @{int}` (compiled as defined constants, not aliases,
as for the integer operations); operations and literals in scrutinees,
branches and return types of matches, in mutual and inline fixpoints, in
a cofixpoint; universe-polymorphic constants over `array@{u}` (the
fallback gets the operation at the bound instance, SUBSTINSTANCE),
called at a closed instance.

Mutation check: exchanging `get` and `set` in the plugin's translation of
genlambda's operations (`model_arr_op`, not committed) gives 27 DIFF of
the code, 27 of the translation and 7 of the bodies.

## SKIP

- **A cumulative inductive type, 1 term:** `ind_cumul` of `Univ.v`
  (`cbox@{g} nat`). The theorems assume that no inductive type is
  cumulative (`noncumul_inds`), so the plugin does not translate its
  `Lind` (`to_model`); the bytecode would be the same as for a
  non-cumulative one.

## Global constants (`Lconst`)

The model has global constants: `Lconst kn` in the
IR, `Kgetglobal kn` in the compiler, emitted as GETGLOBAL/PUSHGETGLOBAL
with a `Reloc_getglobal kn` relocation shared per constant. `to_model`
maps genlambda's `Lconst (kn, u)` to `Lconst kn u` (the levels of `u`,
quoted as MetaRocq quotes them; below for non-empty instances), numbering
the constants by order of appearance; the relocations are printed back as
the real ones (`global <name>`). The 13 former SKIPs are EXACT: the 11
`Lconst` terms of `Consts.v` (definitions, an axiom, an opaque proof, a
stdlib function, constants applied to none, some or all of their
arguments, `const_mask`: an argument erased by the mask of `BCdefined`,
the dummy `Lint 0` taken from genlambda's IR, and a constant under a let)
and `Case5`/`Case7` of `TestSuite.v` (the constant `not` in the return
type).

## Universe-polymorphic constants (`Univ.v`, 2026-12-23)

Polymorphic constants called with the identity, a permuted, a closed and a
mixed instance (`Kacc` of the instance, `Const_univ_instance`,
SUBSTINSTANCE), partial and over-applications, constants without
arguments, open and closed sorts in polymorphic bodies, aliases,
polymorphic axioms, inner closures that capture the instance (`FVuniv`:
fixpoints, matches, lambdas) and top-level terms (the `Global` mode).
Instance relocations are printed as the model's levels on both sides
(Rocq's through the plugin's quoting: `Set`, `Var(i)`, the name of a
global level), SUBSTINSTANCE with its slot.

Top-level terms: 28, all EXACT, optimiser 28 same (the terms with
universe-polymorphic inductive types are below).

`VMCDiffBody "name" c` (`bodydiff.ml`) compares the compiled body of the
constant `c`, Rocq's `Vmbytegen.compile_constant_body`, with the model:

- `[body]`: genlambda's lambda term of the body, compiled by the
  extracted `compile_link_at` in the mode `Link.v` uses (`Global` for a
  monomorphic constant, `Bound nu` for `nu` universe variables, where
  Rocq uses `Bound (0, nu)`), and its mask (`body_mask`): **62 constants,
  57 EXACT, 5 not compiled by Rocq (3 aliases, 2 axioms), 0 DIFF**,
  optimiser 0 DIFF;
- `ctable`: the model's own decision (`Ctable.ccode` on the quoted
  environment: alias, constant, `BCdefined`, `BCdefined_poly nu`, mask,
  and the code of its own translation): **62 EXACT, 0 OUTSIDE, 0 DIFF**.

18 of these bodies apply a polymorphic constant to an argument its mask
marks unused (`pid@{u} A x`, `A` unused): as genlambda, the model's
translation replaces the argument by the dummy `Lint 0` (`PUSHCONST0`),
since `Translate.get_alias` gives the mask of `BCdefined_poly` too; so
does `let_pid` in the `[translation]` lines, EXACT.

## Non-cumulative universe-polymorphic inductive types (`Univ.v`, `Types.v`, 2026-12-24)

`to_model` maps genlambda's `Lind (ind, u)` to `Lind ind u` (the levels of
`u`), and the quoting of `bodydiff.ml`/`convdiff.ml` keeps the instances
of `tInd`, `tConstruct` and `tCase` (Translate.v reads only that of
`tInd`). 17 top-level terms in `Univ.v`, 16 EXACT and 1 SKIP: the inductive type
at a closed instance (`Set`, a global level), applied, partially applied
and alone (`GETGLOBAL [univ_instance]; PUSHGETGLOBAL [ind]; APPLY1`),
constructors fully and partially applied (no instance), a constructor
whose argument is a type, matches (direct, through a polymorphic
constant, with a sort in the return clause), a fixpoint over a
polymorphic list, a primitive projection of a polymorphic record, an
alias of the inductive type, a polymorphic constant whose body applies
the inductive type to a bound non-identity instance (SUBSTINSTANCE), and
two open terms (`ind_poly_type` and `ind_poly` of `Types.v`, formerly
SKIP, are EXACT). 13 constant bodies (`[body]` and `ctable`), all EXACT
(`body_punbox`'s `ctable`, formerly OUTSIDE, included): the identity instance
(`pboxf`), a bound instance (`pbox_ty`, `pos_instance; SUBSTINSTANCE`), a
closed and a global instance in a polymorphic body, constructors, matches
(`punbox`, `pkind`: the return clause builds `Type@{Var 0}` from the
captured instance), a fixpoint, a projection, a lambda. `ind_cumul`
(`cbox@{g} nat`, a cumulative inductive type) is SKIP.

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
the switch's Rocq 9.3.1 (2026-12-21). Every pair `t1 with t2` is tested for
both conversion problems: CONV (`Vconv.vm_conv_gen CONV` against the model
with `Conv`) and CUMUL (`t1 <= t2`: `Vconv.vm_conv_gen CUMUL` against the
model with `Cumul`). **Verdict: 0 DISAGREE**, for both problems
(`UnivPairs.v`: 2026-12-23; `PolyIndPairs.v`: 2026-12-24; `ParrayPairs.v`:
2026-12-29, when the whole corpus was re-run with the same counts for the
other files).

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
| `Int63Pairs.v` | 66 | 66 (51, 15; 5) | 0 | 0 | **0** |
| `Int63CarryPairs.v` | 28 | 28 (24, 4; 0) | 0 | 0 | **0** |
| `UnivPairs.v` | 67 | 67 (42, 25; 2) | 0 | 0 | **0** |
| `PolyIndPairs.v` | 67 | 64 (40, 24; 5) | 0 | 3 | **0** |
| `ParrayPairs.v` | 64 | 64 (46, 18; 4) | 0 | 0 | **0** |
| **Total** | **680** | **675** (385, 290; 26) | **1** | **4** | **0** |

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
| `Int63Pairs.v` | 66 | 66 (53, 13; 5) | 0 | 0 | **0** |
| `Int63CarryPairs.v` | 28 | 28 (24, 4; 0) | 0 | 0 | **0** |
| `UnivPairs.v` | 67 | 67 (51, 16; 2) | 0 | 0 | **0** |
| `PolyIndPairs.v` | 67 | 64 (41, 23; 5) | 0 | 3 | **0** |
| `ParrayPairs.v` | 64 | 64 (46, 18; 4) | 0 | 0 | **0** |
| **Total** | **680** | **675** (425, 250; 26) | **1** | **4** | **0** |

- `ParrayPairs.v` (2026-12-29): primitive arrays. The plugin quotes a
  literal as `tPrim` and the six operations as axioms entered in
  `pt_arr_op`. Pairs: literals (blobs, built, empty, nested on three
  levels, ten elements, sorts and types as elements), the operations
  computing (in and out of bounds, `make 0`, chains, an operation in an
  element), stuck on axioms and variables, partially applied against
  their eta-expansion, polymorphic constants over `array@{u}`, matches
  and a fixpoint over arrays, and an ill-typed pair of an array and a
  product (the other value of tag 0). The 4 flagged pairs, for each
  problem:
  - `lit_sorts` (`[| Set | Set |]` against itself): `Vconv` and the
    model: convertible; the standard conversion: not, and the two sides
    do not have the same type. Each side is elaborated apart, so each has
    its own universe in `array@{u} Type@{v}`; the VM drops the universe
    and the type of a literal (genlambda.ml:766-768) and `Vconv` compares
    neither, the kernel compares both.
  - `poly_inst` (`pget@{w} nat ax 0` against `pget@{Set} nat ax 0`) and
    `get_unapplied` (`@get` against its eta-expansion, whose binder `A`
    has a fresh universe; ill typed): `Vconv` and the model: not
    convertible; the standard conversion: convertible. The operation is
    stuck on an axiom, an accumulator of the constant at its instance on
    the VM side, and `Vconv` compares the instances (vconv.ml:155-165);
    the kernel compares a stuck primitive by its operation and its
    arguments only, not its instance (`Zlprimitive`,
    conversion.ml:875-879). The VM is the less complete one, and the
    model mirrors it.
  - `array_vs_prod_ill` (`[| O | O |]` against `nat -> nat`, ill typed):
    all three answer not convertible.

  `scripts/convdiff.sh tools/difftest/conv3/ArrayPairs.v` (the pairs of
  the word-level test): 42 pairs, 41 `AGREE` (22 convertible, 19 not) and
  1 `SKIP` (`lit_empty_default`, a literal with a type annotation, a cast)
  for each problem; `lit_sorts` there gives the same flag as above.

- `PolyIndPairs.v` (2026-12-24): non-cumulative universe-polymorphic
  inductive types. The plugin quotes them with their instances (`tInd`,
  `tConstruct`, `tCase`); a cumulative inductive type is SKIP. Pairs: the
  inductive type applied, partially applied and alone, at equal,
  constrained-equal (`h = g`), different (`g < w`, `Set`) and unrelated
  (`x`, `y`) instances; nested, under a product and a lambda; inside
  polymorphic bodies (the identity instance, a bound instance);
  constructors (blocks without instance) fully and partially applied, in
  a field; matches reduced and stuck at different but equal instances, a
  sort in the return clause; a fixpoint over a polymorphic list; a
  polymorphic record with primitive projections; a cumulative inductive
  type (`cbox`, 3 SKIP). CONV: 64 AGREE (40 convertible, 24 not), CUMUL:
  64 AGREE (41, 23). Flagged (5): `ind_head_diff`, `ind_head_unrelated`
  and `ind_under_diff` (not convertible, the terms do not have the same
  type), and `ctor_diff_inst` and `ctor_const_diff_inst`: constructors
  at different instances (`PBox@{Set} nat 0` against `PBox@{g} nat 0`),
  of different types, which `Vconv` and the model accept (blocks carry no
  instance) and the standard conversion rejects (it compares the
  instances of the constructors of a non-cumulative inductive type); the
  VM compares terms of the same type, where the instances are equal.
  `ind_poly` and `ind_poly_ctor` of `UnivPairs.v`, formerly SKIP, AGREE.
  Mutation (not committed): `inst_cmpb` always true in the `Aind` branch
  of `conv_atom_fun` makes the 16 pairs whose instances differ DISAGREE
  for each problem (the model says convertible); see also
  [conv3/RESULTS.md](conv3/RESULTS.md).
- `UnivPairs.v` (2026-12-23): polymorphic axioms at equal, different and
  constrained-equal universes, sorts produced in polymorphic bodies,
  cumulativity on them, polymorphic constants unfolding to equal values.
  CONV: 65 AGREE (40 convertible, 25 not), CUMUL: 65 AGREE (49, 16),
  2 SKIP (a polymorphic inductive type) for each; with polymorphic
  inductive types (2026-12-24), the 2 SKIP AGREE (convertible). Flagged: `sort_under_diff`
  and `unfold_head_inst` (the two terms do not have the same type). The
  pairs exercise the comparison of instances (`inst_cmpb`: `pax@{Set}`
  against `pax@{g}` is not convertible, `pax@{g}` against `pax@{h}` is,
  under `h = g`) and the instantiation of the sort accumulators of
  polymorphic bodies (`ptype@{g}` against `Type@{h}`). Before
  `ConvFun.eval_fun` evaluated constants with a universe instance (the
  rules `eval_const_inst` and `eval_const_accu_inst` of `Eval.v`), the
  model gave no answer on the 65 pairs. Vconv and the standard conversion
  agree on every pair.

- `Int63CarryPairs.v` (2026-12-20): the ten other operations (carries,
  pairs, one or three arguments); 28 pairs, CONV and CUMUL: 28 AGREE (24
  convertible, 4 not), also for the memory-level model (conv3diff).
  `Int63.v`'s two former SKIPs (`head0`, `addc`) are now EXACT.
- `Int63Pairs.v` (2026-12-19, with the conversion model in which L1's
  immediates are one value, `Vint (i : PrimInt63.int)`, for integers and
  constant constructors alike): 66 pairs; CONV: 66 AGREE (51 convertible,
  15 not; 5 flagged); CUMUL: 66 AGREE (53, 13; 5 flagged). Flagged: the
  five ill-typed pairs `mixed_*_ill`. Four of them (`0` against `true`,
  `1` against `false`, `0` against `Eq`, `ltb 1 2` against `0`) are
  convertible for Vconv and for the model, which both compare equal
  immediates (`Vconst`, vconv.ml:91), and not for the standard conversion;
  typing excludes them. The fifth, `mixed_ne_ill` (`1` against `true`), is
  rejected by all three. Before the unification, the model kept integers
  and constant constructors apart and these four pairs were KNOWN;
  `alias_applied` was a DISAGREE (the alias bug above, fixed). The rest agree: literals against computed literals (every
  operation, wrap-around, division by zero, large shifts, signed overflow),
  booleans and comparisons, operations stuck on variables and axioms (`add
  x 0` is not `x`), eta of partial applications, fixpoints, cofixpoints,
  projections, integers in types, and cumulativity.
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
