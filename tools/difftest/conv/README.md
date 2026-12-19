# tools/difftest/conv

This directory holds the corpus of the differential test of the conversion
test. Each entry is a pair of terms. The test asks two programs whether the
two terms are convertible: Rocq's `Vconv`, and the executable model of
[theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v). It then
compares their answers. It does so twice for each pair `t1 with t2`: once
for the conversion problem CONV (is `t1` convertible with `t2`?) and once
for CUMUL (is `t1` a subtype of `t2`?).

The script [scripts/convdiff.sh](../../../scripts/convdiff.sh) compiles these
files with the plugin of [../plugin](../plugin/). The plugin adds the command
`VMCConv "name" t1 with t2`, which prints one of the verdicts AGREE, KNOWN,
SKIP or DISAGREE for CONV, then one for CUMUL (on a line `name [CUMUL]`). The script
[scripts/conv3diff.sh](../../../scripts/conv3diff.sh) also runs these files
against the memory-level (L3) model; see [../conv3](../conv3/README.md).

| File | Contents |
|---|---|
| `ConvPairs.v` | The main corpus, with 109 pairs. It has convertible pairs (by beta, by iota, matches stuck on variables, eta, products, sorts and inductive types, by unfolding a `let`) and pairs that are not convertible. It also has pairs that the VM accepts only because they are well typed. The last group is matches over types with extended constructor tags. Rocq 9.3.0 has a bug on them (rocq-prover/rocq#22760), fixed in Rocq 9.3.1; on a Rocq with the bug these pairs give KNOWN. |
| `FixPairs.v` | Fixpoints, with 24 pairs. It covers `conv_fix` on blocks that are equal up to alpha or beta, fixpoints applied to arguments, and fixpoints stuck on their recursive argument (`Zfix`). It also covers eta against a closure, and mutual and nested fixpoints. |
| `ConstPairs.v` | Global constants, with 16 pairs, applied to arguments or not. Defined constants are compared through their values. Axioms and opaque constants become accumulators, which are compared by name. |
| `CumulPairs.v` | Cumulativity, with 91 pairs on monomorphic universes. It has sorts (`Prop`, `Set`, `Type@{i}` against `Type@{j}`, both ways, algebraic and unrelated universes, `SProp`), products whose codomains are different sorts (also nested, and reached by reduction), and the positions that `Vconv` compares for CONV whatever the problem is: the domain of a product, a sort under a lambda, in an argument of a variable, of an inductive type or of a constructor, and in a branch or the return type of a stuck match. Most pairs are rejected for CONV; for CUMUL, the pairs in codomain position are accepted one way and rejected the other, and the pairs in CONV positions are rejected. |
| `BigPairs.v` | Constructors of tag 245 and more, with 84 pairs on an inductive type with 300 non-constant constructors and 6 constant ones (the output of [scripts/gen-bigind.sh](../../../scripts/gen-bigind.sh)). It compares a constructor with the same or another constructor around the tags 244, 245, 246 and 299, and with constant constructors. It has matches stuck on a variable that differ in one branch, and matches that reduce on a constructor of a large tag. |
| `CoFixPairs.v` | Cofixpoints, with 53 pairs. It covers `conv_cofix` on blocks that are equal up to alpha or beta or differ in a body, a type, the index or the size of a mutual block; cofixpoints applied to arguments without being forced; cofixpoints forced by a match or a primitive projection on both sides (also each cofixpoint of a mutual block), also against their unfolding; eta against a closure and bodies that the translation eta-expands; sorts in the bodies, the types and the forced values of cofixpoints, for CUMUL. |
| `ProjPairs.v` | Primitive projections, with 11 pairs. It covers projections stuck on an accumulator (`Zproj`), projections of constructors, and projections under other frames. There is no eta rule for records. |
