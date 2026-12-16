# tools/difftest/upstream

This directory holds reproducers and upstream reports for bugs of Rocq's VM
that this project found. The files are plain Rocq files; they are not part
of a differential test. The script
[scripts/vmtest.sh](../../../scripts/vmtest.sh) runs `pushaccmany.v` on each
Rocq built by [scripts/vmbuild.sh](../../../scripts/vmbuild.sh).

| File | Contents |
|---|---|
| `pushaccmany.v` | A proof of `False` that uses a bug of the PUSHACCMANY instruction in Rocq 9.3.0: the instruction reads stack slots before they are written (rocq-prover/rocq#22930). Pull request #22931 fixes the bug in Rocq 9.2.1, 9.3.1 and 9.4. Rocq 9.3.0 accepts the file, and `rocqchk` rejects it. A Rocq with the fix, such as 9.3.1 or the build with the verified C, rejects it. Compile it with `rocq c`; no plugin is needed. |
| `pr-22760-threshold/PR.md` | The text of an upstream pull request. It reports that the bug rocq-prover/rocq#22760 (VM conversion of stuck matches with extended tags) already appears with 245 non-constant constructors, not 246. |
| `pr-22760-threshold/0001-critical-bugs-22760-threshold.patch` | The patch of that pull request. It corrects the entry in `dev/doc/critical-bugs.md` and adds the test `test-suite/bugs/bug_22760_245.v`. |
