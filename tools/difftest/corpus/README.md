# tools/difftest/corpus

Corpus of the differential test of the compiler model against Rocq's
bytecode compiler. [scripts/difftest.sh](../../../scripts/difftest.sh)
compiles these files with the plugin of [../plugin](../plugin/):
`VMCDiff "name" t` compiles the closed term `t`, `VMCDiffOpen n "name" t`
compiles the body of `t` under its first `n` binders, and each prints EXACT,
OK, SKIP or DIFF for the code and the comparison of the optimiser port with
`Genlambda.optimize`. Results: [../RESULTS.md](../RESULTS.md).

| File | Contents |
|---|---|
| `Tests.v` | Corpus 1: well-typed analogues of the L1 examples of [theories/Compile/Tests.v](../../../theories/Compile/Tests.v) (constructors with tags 0-6, matches, applications, free variables). |
| `TestSuite.v` | Corpus 2: terms from Rocq's test-suite (`rocq/test-suite/`) in the fragment of the model (no constants, fixpoints, primitives or lets), e.g. a type with 257 constructors with arguments (bug 4157). |
| `Types.v` | Corpus 3: sorts, inductive types, products, and matches with non-trivial return types (dependent matches, matches returning types or sorts). |
| `Lets.v` | Corpus 4: local definitions (`Llet`), pre-built constant blocks (`Lval`) and the passes `simplify` and `remove_let`; the last group are the lets of variables that give the PUSHACCMANY hazard (see [../upstream/pushaccmany.v](../upstream/pushaccmany.v)). |
| `Fix.v` | Corpus 5: fixpoints (`Lfix`, compiled to GRABREC/GRAB, CLOSUREREC and (PUSH)OFFSETCLOSURE*): recursion on any argument, mutual and nested fixpoints, free variables, partial and over-application, fixpoints in matches, let-ins between the lambdas of a body. |
| `Consts.v` | Corpus 6: global constants (`Lconst`, GETGLOBAL with a `Reloc_getglobal`, erasure of unused arguments) and constants marked `Register Inline`, unfolded by genlambda. |
| `Proj.v` | Corpus 6: primitive projections (`Lproj`, PROJ) of constructors, variables and accumulators. |
