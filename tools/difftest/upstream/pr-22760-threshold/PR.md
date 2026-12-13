**Title:** critical-bugs: #22760 already triggers with 245 non-constant constructors

The `critical-bugs.md` entry for #22760 ("VM conversion of stuck matches
shifted the arguments of constructors with extended tags") says the bug
needs an inductive type with at least 246 non-constant constructors. It
already triggers with 245: non-constant constructors get VM tags starting
from 1, so the 245th one gets tag 245 = `Obj.last_non_constant_constructor_tag`,
which is the first extended tag.

On Rocq 9.3.0 (no fix), the test below with exactly 245 non-constant
constructors is accepted: `(eq_refl f1 <: f1 = f2)` type-checks, although
`f1` and `f2` differ on `C245`. The same file with 244 constructors is
correctly rejected.

This PR:

- corrects the risk line of the #22760 entry (246 → 245);
- adds `test-suite/bugs/bug_22760_245.v`, the boundary case of
  `bug_22760.v` (245 constructors instead of 250; the tests are otherwise
  identical).

I have not run the new test against master. It follows the existing
`bug_22760.v`, which master passes.
