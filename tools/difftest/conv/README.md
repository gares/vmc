# tools/difftest/conv

This directory holds the corpus of the differential test of the conversion
test. Each entry is a pair of terms. The test asks two programs whether the
two terms are convertible: Rocq's `Vconv`, and the executable model of
[theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v). It then
compares their answers.

The script [scripts/convdiff.sh](../../../scripts/convdiff.sh) compiles these
files with the plugin of [../plugin](../plugin/). The plugin adds the command
`VMCConv "name" t1 with t2`, which prints one of the verdicts AGREE, KNOWN,
SKIP or DISAGREE. The script
[scripts/conv3diff.sh](../../../scripts/conv3diff.sh) also runs these files
against the memory-level (L3) model; see [../conv3](../conv3/README.md).

| File | Contents |
|---|---|
| `ConvPairs.v` | The main corpus, with 85 pairs. It has convertible pairs (by beta, by iota, matches stuck on variables, eta, products, sorts and inductive types) and pairs that are not convertible. It also has pairs that the VM accepts only because they are well typed. The last group is matches over types with extended constructor tags. Rocq 9.3.0 has a bug on them (rocq-prover/rocq#22760), fixed in Rocq 9.3.1; on a Rocq with the bug these pairs give KNOWN. |
| `FixPairs.v` | Fixpoints, with 24 pairs. It covers `conv_fix` on blocks that are equal up to alpha or beta, fixpoints applied to arguments, and fixpoints stuck on their recursive argument (`Zfix`). It also covers eta against a closure, and mutual and nested fixpoints. |
| `ConstPairs.v` | Global constants, with 16 pairs, applied to arguments or not. Defined constants are compared through their values. Axioms and opaque constants become accumulators, which are compared by name. |
| `ProjPairs.v` | Primitive projections, with 11 pairs. It covers projections stuck on an accumulator (`Zproj`), projections of constructors, and projections under other frames. There is no eta rule for records. |
