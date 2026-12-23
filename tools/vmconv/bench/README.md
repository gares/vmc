# tools/vmconv/bench

Workloads for the VM conversion test. Each file proves its lemmas with
`vm_cast_no_check`, so the kernel runs the VM conversion test at `Qed`.
`tools/vmconv/RESULTS.md` gives how they were run and the results.

| File | Contents |
|---|---|
| `reflect.v` | A proof by reflection: `Nat.eqb (fib 30) 832040 = true`. The comparison is one constructor against one constructor; the time is in the interpreter. |
| `big_list.v` | Two closed lists of 3000 unary numbers, computed in two ways: the comparison reads about 4.5 million blocks. |
| `open_list.v` | Under a binder `x`, two lists of 20000 elements stuck on `x`: the comparison applies closures to fresh variables and runs the branches of stuck matches. |
| `many.v` | 2000 small lemmas, each one call of the conversion test. |
