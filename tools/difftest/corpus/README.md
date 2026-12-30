# tools/difftest/corpus

This directory holds the corpus of the differential test of the compiler
model. The test compiles each term twice, with Rocq's bytecode compiler and
with the model, and compares the code.

The script [scripts/difftest.sh](../../../scripts/difftest.sh) compiles these
files with the plugin of [../plugin](../plugin/). The plugin adds two
commands:

- `VMCDiff "name" t` compiles the closed term `t`.
- `VMCDiffOpen n "name" t` compiles the body of `t` under its first `n`
  binders.
- `VMCDiffBody "name" c` compiles the body of the constant `c`, as the
  kernel does when it declares `c` (a polymorphic constant: as a closure
  that takes the universe instance first). It also compares the model's
  own table of compiled bodies (`Ctable.ccode`) for `c`.

Each command prints a verdict for the code: EXACT, OK, SKIP or DIFF. It also
prints a verdict for the optimiser: the port of the optimiser in the model is
compared with Rocq's `Genlambda.optimize`. For a term with a cofixpoint, an
integer or array literal or a primitive operation, a third line (`[translation]`)
compares Rocq's code with the code of the model's own translation of the
quoted term (`vm_code_of_term`, with the table of primitive operations
filled from Rocq's environment): EXACT, OK, OUTSIDE (outside the fragment
of `Translate.v`), KNOWN (the documented `whd_all` deviation of the
eta-expansion of cofixpoint bodies) or DIFF. The results are in
[../RESULTS.md](../RESULTS.md).

| File | Contents |
|---|---|
| `Tests.v` | Corpus 1. Well-typed versions of the L1 examples of [theories/Compile/Tests.v](../../../theories/Compile/Tests.v): constructors with tags 0 to 6, matches, applications and free variables. |
| `TestSuite.v` | Corpus 2. Terms taken from Rocq's test-suite (`rocq/test-suite/`) that are inside the fragment of the model, that is, without constants, fixpoints, primitives or lets. One example is a type with 257 constructors that have arguments (bug 4157). |
| `Types.v` | Corpus 3. Sorts, inductive types and products. Matches whose return type is not trivial: dependent matches, and matches that return types or sorts. |
| `Lets.v` | Corpus 4. Local definitions (`Llet`), constant blocks built in advance (`Lval`), and the compiler passes `simplify` and `remove_let`. The last group of terms are lets of variables. They trigger the PUSHACCMANY bug; see [../upstream/pushaccmany.v](../upstream/pushaccmany.v). |
| `Fix.v` | Corpus 5. Fixpoints (`Lfix`), which compile to GRABREC or GRAB, CLOSUREREC and (PUSH)OFFSETCLOSURE*. It covers recursion on any argument, mutual and nested fixpoints, free variables, partial application and over-application, fixpoints inside matches, and let-ins between the lambdas of a body. |
| `Consts.v` | Corpus 6. Global constants (`Lconst`). They compile to GETGLOBAL with a `Reloc_getglobal`, and the compiler erases their unused arguments. The file also has constants marked `Register Inline`, which genlambda unfolds. |
| `Proj.v` | Corpus 7. Primitive projections (`Lproj`, compiled to PROJ) of constructors, of variables and of accumulators. |
| `BigTags.v` | Corpus 8. An inductive type with 300 non-constant constructors and 6 constant ones (the output of [scripts/gen-bigind.sh](../../../scripts/gen-bigind.sh)). It covers constant blocks built in advance, constructors applied to variables, eta-expanded constructors and matches, around the tags 244, 245, 246 and 299: tags of 245 and more are nested blocks, and a match switches on their field 0. |
| `CoFix.v` | Corpus 9. Cofixpoints (`Lcofix`), which compile to CLOSURECOFIX, a GRAB of the forced accumulator and the parameters, and the update of the accumulator (MAKEBLOCK 2 7, SETFIELD 2). It covers cofixpoints with and without arguments, mutual and nested ones, free variables, forcing by a match, a coinductive type with primitive projections, bodies that genlambda eta-expands and types that are constants unfolding to products. The last 17 terms are for the test of the model's own translation (the `[translation]` lines): bodies that need the eta-expansion, bodies that Rocq's expansion reduces (`whd_all`: redexes, constants, a match on a constructor, a cast), types with parameters and a type that is a redex. |
| `Int63.v` | Corpus 10. Primitive integers: literals (`Luint`, a GETGLOBAL of a `uint` relocation) and the 20 binary operations of `PrimOps.prim_op` (`Lprim`, compiled to CHECK<OP>INT63 and the slot of the constant), with literal arguments (also 0, 1, 2^62, 2^63-1, division by zero, shifts by 0, 62, 63, 64 and more, `divs min_int (-1)`), variables and axioms as arguments, partial applications (`expand_prim`), operations in branches, scrutinees, return types, fixpoints, cofixpoints and projections, pre-built blocks holding integers, an alias of a primitive operation and a `Register Inline` constant, and two of the ten other operations (`head0`, `addc`). |
| `Int63Carry.v` | Corpus 11. The ten other operations on primitive integers: carries (`addc`, `subc`, `addcarryc`, `subcarryc`), pairs (`mulc`, `diveucl`, `diveucl_21`), one argument (`head0`, `tail0`) and three (`diveucl_21`, `addmuldiv`), with literal arguments (corner cases: division by zero, `diveucl_21` overflow, `head0 0`, shifts by 64), variables and axioms (the fallback with APPLY1, APPLY2, APPLY3), partial applications, matches and projections on the results. |
| `Univ.v` | Corpus 12. Universe-polymorphic constants: calls with the identity, a permuted, a closed and a mixed instance (`Const_univ_instance`, SUBSTINSTANCE), partial and over-applications, constants without arguments, open and closed sorts in polymorphic bodies, aliases, polymorphic axioms, inner closures that capture the instance (fixpoints, matches, lambdas), top-level terms and lets. Most tests are `VMCDiffBody` tests of the bodies. Non-cumulative universe-polymorphic inductive types: the inductive type applied to a closed, the identity or a bound instance, constructors, matches, a fixpoint, a primitive projection of a polymorphic record, in top-level terms and in bodies. A cumulative inductive type is outside the model (SKIP). |
| `Parray.v` | Corpus 13. Primitive arrays: literals whose elements are values (one blob, a `val` relocation of tag 0, then a copy, CHECKCAMLCALL1 on its own label) and literals with other elements (MAKEBLOCK of the elements, then MAKEBLOCK2 0 and MAKEBLOCK1 0), empty, nested, with 300 elements, under binders and in lets; the six operations `make`, `get`, `default`, `set`, `copy`, `length` (CHECKCAMLCALL* with the label of the fallback and a `caml_prim` relocation; the fallback applies the constant at its universe instance), applied to literals, variables and axioms, partially applied (the eta-expansion), over-applied, through aliases, in matches, fixpoints and a cofixpoint, and universe-polymorphic constants over `array@{u}` (`VMCDiffBody`). |
