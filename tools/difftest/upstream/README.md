# tools/difftest/upstream

This directory holds reproducers and upstream reports for bugs of Rocq's VM
that this project found. The files are plain Rocq files; they are not part
of a differential test. The script
[scripts/vmtest.sh](../../../scripts/vmtest.sh) runs `pushaccmany.v`,
`cumulind.v` and `cumulind_eq.v` on each Rocq built by
[scripts/vmbuild.sh](../../../scripts/vmbuild.sh).

| File | Contents |
|---|---|
| `pushaccmany.v` | A proof of `False` that uses a bug of the PUSHACCMANY instruction in Rocq 9.3.0: the instruction reads stack slots before they are written (rocq-prover/rocq#22930). Pull request #22931 fixes the bug in Rocq 9.2.1, 9.3.1 and 9.4. Rocq 9.3.0 accepts the file, and `rocqchk` rejects it. A Rocq with the fix, such as 9.3.1 or the build with the verified C, rejects it. Compile it with `rocq c`; no plugin is needed. |
| `cumulind.v` | The VM conversion (`Vconv`) and the kernel's lazy conversion disagree on cumulative universe-polymorphic inductive types, with universes `a < b`. Rocq 9.3.1 accepts `a_vm : ma = mb` by `vm_cast_no_check (eq_refl ma)` and rejects it by `exact_no_check`; `ma` and `mb` are matches on the same axiom `x : inv@{a}`, at the instances `a` and `b` of the covariant `inv@{u}`. It also accepts `b_vm : bb@{a} box@{a} -> bb@{b} box@{b}` by `vm_cast_no_check (fun y => y)` and rejects it by `exact_no_check`; `box@{u}` is partially applied there, and `u` is irrelevant in `bb@{u}` and in `box@{u}`. The file compiles when the two conversions disagree (`Fail Defined` on the lazy side); `native_cast_no_check` falls back to the VM when the native compiler is disabled, and accepts too. Why: `vconv.ml` does not compare the universe instance of a match (`check_switch` compares only the relocation tables), whereas the kernel compares it (equality for a covariant universe) and so does MetaRocq (`cumul_Case`); and `vconv.ml` applies the variance of a cumulative inductive type to a partially applied one (vconv.ml:141-146, "the missing parameters have identical types"), whereas the kernel applies it only to a fully applied one and eta-expands otherwise, which compares the domains `Type@{a}` and `Type@{b}`. Whether this disagreement can be used to prove `False` is not established. The models exclude cumulative inductive types (`noncumul_inds`). Compile it with `rocq c`; no plugin is needed. |
| `cumulind_eq.v` | The control of `cumulind.v`: the same terms with `a = b`. Both conversions accept them, so the rejections of `cumulind.v` come from the universes. |
| `pr-22760-threshold/PR.md` | The text of an upstream pull request. It reports that the bug rocq-prover/rocq#22760 (VM conversion of stuck matches with extended tags) already appears with 245 non-constant constructors, not 246. |
| `pr-22760-threshold/0001-critical-bugs-22760-threshold.patch` | The patch of that pull request. It corrects the entry in `dev/doc/critical-bugs.md` and adds the test `test-suite/bugs/bug_22760_245.v`. |
