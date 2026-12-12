# Discrepancies between the verified C and upstream Rocq

The C files in [src/](src/) are copies of Rocq's `kernel/byterun/` (tag
`V9.3.0`, see `scripts/setup.sh`), rewritten only where Cerberus/Caesium
rejects a construct or treats it as undefined behaviour. Every rewrite keeps
the upstream code next to it as `/* ORIG: ... */` and is listed here, in the
same commit. These rewrites are part of the trusted base (PLAN.md): each must
preserve the behaviour of the upstream code.

## Categories

| Category | Meaning |
|---|---|
| `side-effect` | Nested side effects split into separate statements (e.g. `*sp++`, `*--sp = v`, compound assignment inside an expression). |
| `ub-free` | Arithmetic rewritten to avoid undefined behaviour in Caesium (e.g. right shift of a negative signed integer). |
| `extract` | A handler body moved into its own function `step_<OP>`; code unchanged. |
| `dispatch` | Dispatch-level differences: threaded code (computed goto) removed, `asm` register pinning removed, unreachable opcodes outside the verified fragment. |

## Entries

| # | File:line (upstream) | Original | Rewritten | Category | Why behaviour is preserved |
|---|---|---|---|---|---|
| | | | | | |
