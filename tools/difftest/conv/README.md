# tools/difftest/conv

Corpus of the differential test of the conversion test: pairs of terms
compared by Rocq's `Vconv` and by the executable model of
[theories/Lambda/ConvFun.v](../../../theories/Lambda/ConvFun.v).
[scripts/convdiff.sh](../../../scripts/convdiff.sh) compiles these files
with the plugin of [../plugin](../plugin/) (`VMCConv "name" t1 with t2`
prints AGREE, KNOWN, SKIP or DISAGREE); [scripts/conv3diff.sh](../../../scripts/conv3diff.sh)
also runs them against the L3 model (see [../conv3](../conv3/README.md)).

| File | Contents |
|---|---|
| `ConvPairs.v` | The main corpus (85 pairs): convertible pairs (beta, iota, matches stuck on variables, eta, products, sorts and inductive types), not convertible pairs, pairs the VM accepts only because of typing, and matches over types with extended constructor tags (rocq-prover/rocq#22760, fixed in Rocq 9.3.1; KNOWN where the Rocq under test has the bug). |
| `FixPairs.v` | Fixpoints (24 pairs): `conv_fix` on alpha-, beta-equal blocks, fixpoints applied to arguments, fixpoints stuck on their recursive argument (`Zfix`), eta against a closure, mutual and nested fixpoints. |
| `ConstPairs.v` | Global constants (16 pairs): defined constants (their values), axioms and opaque constants (accumulators compared by name), applied or not. |
| `ProjPairs.v` | Primitive projections (11 pairs): projections stuck on an accumulator (`Zproj`), projections of constructors, projections under other frames; no eta for records. |
