# tools/difftest/upstream

Reproducers and upstream reports for bugs of Rocq's VM found by this
project. They are plain Rocq files, not part of a differential test;
[scripts/vmtest.sh](../../../scripts/vmtest.sh) runs `pushaccmany.v` on each
Rocq build of [scripts/vmbuild.sh](../../../scripts/vmbuild.sh).

| File | Contents |
|---|---|
| `pushaccmany.v` | Proof of `False` through the Rocq 9.3.0 bug of PUSHACCMANY, which reads stack slots it has not written yet (rocq-prover/rocq#22930, fixed by #22931 in 9.2.1, 9.3.1 and 9.4). Rocq 9.3.0 accepts it and `rocqchk` rejects it; a Rocq with the fix (9.3.1, the verified C) rejects it. Compile with `rocq c`, no plugin. |
| `pr-22760-threshold/PR.md` | Text of an upstream pull request: rocq-prover/rocq#22760 (VM conversion of stuck matches with extended tags) already triggers with 245 non-constant constructors, not 246. |
| `pr-22760-threshold/0001-critical-bugs-22760-threshold.patch` | The patch of that pull request: corrects the entry of `dev/doc/critical-bugs.md` and adds the test `test-suite/bugs/bug_22760_245.v`. |
