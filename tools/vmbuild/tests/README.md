# Extra VM tests for the builds of `scripts/vmbuild.sh`

Plain Rocq files (no plugin) that `scripts/vmtest.sh` compiles on stock Rocq
and on each build after the test-suite, comparing the outputs with stock's.

| File | Contents |
|---|---|
| `SubstInstance.v` | Universe-polymorphic constants called from polymorphic bodies with the identity, permuted, duplicated, closed and mixed (global level) instances, in fixpoints, matches and inner closures, and sorts instantiated by an instance; `vm_cast` checks and `Eval vm_compute`. The permuted and mixed instances run `SUBSTINSTANCE` (30 times in all) |
