# Extra VM tests for the builds of `scripts/vmbuild.sh`

Plain Rocq files (no plugin) that `scripts/vmtest.sh` compiles on stock Rocq
and on each build after the test-suite, comparing the outputs with stock's.

| File | Contents |
|---|---|
| `SubstInstance.v` | Universe-polymorphic constants called from polymorphic bodies with the identity, permuted, duplicated, closed and mixed (global level) instances, in fixpoints, matches and inner closures, and sorts instantiated by an instance; `vm_cast` checks and `Eval vm_compute`. The permuted and mixed instances run `SUBSTINSTANCE` (30 times in all) |
| `PolyInd.v` | Universe-polymorphic inductive types: non-cumulative ones (compiled by the extracted compiler in the `extracted` and `vmc` builds) and cumulative ones (always Rocq's compiler), as values, in matches and fixpoints, with identity, permuted and closed instances, and as types; `Eval vm_compute` and `vm_cast_no_check` |
