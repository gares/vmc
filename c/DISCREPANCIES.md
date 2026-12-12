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
| `frontend` | Rewritten only because RefinedC's front end rejects the construct (e.g. compound assignment on a pointer, two locals with the same name in one function). |
| `runtime-model` | The OCaml runtime as seen by the verified C: definitions copied from OCaml's headers into `src/vm_runtime.h`, and runtime functions or macros replaced by declarations with trusted RefinedC specifications. |

## Entries

| # | File:line (upstream) | Original | Rewritten | Category | Why behaviour is preserved |
|---|---|---|---|---|---|
| 1 | rocq_interp.c:287-2048 (`rocq_interprete`) | handlers inside `switch(curr_instr)`, registers `pc`, `sp`, `accu`, `rocq_env`, `rocq_extra_args` are locals | one function `step_<OP>(struct vm_state *s)` per handler of the slice (vm_slice.c); the registers are fields of `struct vm_state`, and the macros `#define pc (s->pc)` etc. make the copied bodies refer to them; `Next` (`break`) is the end of the function | `extract` | The body of each handler is copied verbatim; reading or writing a register becomes reading or writing the same field. The dispatch loop (`curr_instr = *pc++; switch ...`) is not part of the slice: each `step_<OP>` starts with `pc` past the opcode, as the `case` body does. |
| 2 | rocq_interp.c:91-99 | `print_instr`, `print_int`, `print_lint` (`_ROCQ_DEBUG_` undefined) | same empty macros, copied | `extract` | Identical definitions. |
| 3 | rocq_interp.c:417 (ACC) | `accu = sp[*pc++];` | `accu = sp[*pc]; pc++;` | `side-effect` | `*pc` is read before the increment in both; the increment does not affect `sp`. |
| 4 | rocq_interp.c:379 (PUSH) | `*--sp = accu;` | `sp = sp - 1; *sp = accu;` | `side-effect`, `frontend` | Pre-decrement then store through the new `sp`. `--sp;` alone is rejected by the front end (pointer compound subtraction, see 9). |
| 5 | rocq_interp.c:994, 1005, 1017, 1030 (MAKEBLOCK1-4) | `tag_t tag = *pc++;` | `tag_t tag = *pc; pc++;` | `side-effect` | Same value, same increment. |
| 6 | rocq_interp.c:972-973 (MAKEBLOCK) | `mlsize_t wosize = *pc++;` `tag_t tag = *pc++;` | `mlsize_t wosize = *pc; pc++;` `tag_t tag = *pc; pc++;` | `side-effect` | As 5. |
| 7 | rocq_interp.c:982, 987 (MAKEBLOCK) | `for (...) Field(block, i) = *sp++;` and `for (...) caml_initialize(&Field(block, i), *sp++);` | loop body `{ Field(block, i) = *sp; sp++; }` resp. `{ caml_initialize(&Field(block, i), *sp); sp++; }` | `side-effect` | `*sp` is read (and, for `caml_initialize`, passed) before the increment in both. |
| 8 | rocq_interp.c:1213, 1219 (ACCUMULATE) | `Field(accu, i) = *sp++;`, `caml_initialize(&Field(accu, i), *sp++);` | `Field(accu, i) = *sp; sp++;`, `caml_initialize(&Field(accu, i), *sp); sp++;` | `side-effect` | As 7. |
| 9 | rocq_interp.c:533, 555, 576, 595 (APPLY1-4) | `sp -= 3;` | `sp = sp - 3;` | `frontend` | Same pointer arithmetic; RefinedC's front end fails on `-=`/`--` with a pointer left operand (`GenTypesAux.usual_arithmetic`, ail_to_coq.ml:1161). |
| 10 | rocq_interp.c:710 (RETURN) | `sp += *pc++;` | `sp += *pc; pc++;` | `side-effect` | As 3. |
| 11 | rocq_interp.c:744 (GRAB) | `int required = *pc++;` | `int required = *pc; pc++;` | `side-effect` | As 5. |
| 12 | rocq_interp.c:829 (CLOSURE) | `int nvars = *pc++;` | `int nvars = *pc; pc++;` | `side-effect` | As 5. |
| 13 | rocq_interp.c:833 (CLOSURE) | `if (nvars > 0) *--sp = accu;` | `if (nvars > 0) { sp = sp - 1; *sp = accu; }` | `side-effect`, `frontend` | As 4. |
| 14 | rocq_interp.c:1048 (SWITCH) | `uint32_t sizes = *pc++;` | `uint32_t sizes = *pc; pc++;` | `side-effect` | As 5. |
| 15 | rocq_interp.c:1057-1059 (SWITCH) | `long index = Long_val(accu); ... print_lint(index); pc += pc[index];` (second `index` of the handler) | `long index_int = ...; print_lint(index_int); pc += pc[index_int];` | `frontend` | Renaming of a block-local variable. The front end rejects two locals named `index` in one function ("Variable name collision"). |
| 16 | rocq_interp.c:998, 1009, 1021, 1034 (MAKEBLOCK1-4), 980 (MAKEBLOCK) | `Rocq_alloc_small(block, n, tag);` | `block = rocq_alloc_small(s, n, tag);` | `runtime-model` | `Rocq_alloc_small` (rocq_interp.c:118-129) is `Alloc_small` with `Setup_for_gc`/`Restore_after_gc` around the minor collection; the external `rocq_alloc_small` (declared in vm_slice.c, trusted spec) stands for all three. Its spec: same logical registers, stack and heap, restated under a fresh address map (the GC may move blocks); a fresh block with header (n, tag) and uninitialised fields; two free stack words required (`Setup_for_gc`). OCaml's macro leaves the header at the young pointer and the result in `block`, as the function does. |
| 17 | rocq_interp.c:752 (GRAB), 834 (CLOSURE), 1209 (ACCUMULATE) | `Rocq_alloc_small(accu, n, Closure_tag);` | `accu = rocq_alloc_small(s, n, Closure_tag);` | `runtime-model` | As 16; the macro also ends by assigning the new block to `accu` (after `Restore_after_gc` has restored the old `accu`, which the function's spec restates). |
| 18 | rocq_interp.c:526, 545, 564, 586, 606 (APPLY, APPLY1-4) | `goto check_stack;` | `rocq_check_stack(s);` (then the function returns) | `dispatch`, `runtime-model` | The `check_stack` block (rocq_interp.c:589-627) runs `CHECK_STACK(0)` and, if `caml_something_to_do`, `caml_process_pending_actions_exn` between `Setup_for_gc`/`Restore_after_gc`, then `Next`. `rocq_check_stack` is a declaration with a trusted spec (logical state unchanged, layout may change: stack reallocation, GC). Not modelled: an exception raised by a signal handler (`Handle_potential_exception`). |
| 19 | rocq_interp.c:530, 551, 571 (APPLY1-3) | labels `apply1:`, `apply2:`, `apply3:` | kept, now unreferenced | `dispatch` | Their only uses are `CheckPrimArgs` in the primitive handlers, outside the slice. |
| 20 | rocq_interp.c:2035-2037 (STOP) | `rocq_sp = sp; CAMLreturn(accu);` | `rocq_sp = sp; return accu;` | `extract` | `CAMLreturn` also pops the `CAMLparam2` frame of `rocq_interprete`, which the extracted `step_STOP` does not have; the returned value is the same. |
| 21 | rocq_interp.c:130-135 (`caml_alloc_shr`, `caml_initialize`) | OCaml runtime functions | declarations with trusted specs in vm_slice.c | `runtime-model` | `caml_alloc_shr`: like `rocq_alloc_small` (fresh block, state restated under a fresh address map), no stack words needed. `caml_initialize`: the first write of a field. |
| 22 | mlvalues.h:76 (OCaml 4.14.2) | `#define Long_val(x) ((x) >> 1)` | `#define Long_val(x) ((x) >= 0 ? (x) >> 1 : ~(~(x) >> 1))` | `ub-free`, `runtime-model` | Right shift of a negative signed integer is UB in Caesium. For `x < 0`, `~x = -x-1 ≥ 0` and `~((-x-1) >> 1) = -⌊(-x-1)/2⌋-1 = ⌊x/2⌋`, the arithmetic shift that GCC/Clang implement. The macro evaluates `x` up to three times; all its arguments in the slice (`sp[2]`, `accu`) are side-effect free. |
| 23 | mlvalues.h:382 (OCaml 4.14.2) | `CAMLextern header_t *caml_atom_table;` | `extern header_t *caml_atom_table;` | `runtime-model` | `CAMLextern` is `extern` (plus DLL attributes on Windows). |
| 24 | caml/config.h, caml/mlvalues.h, caml/gc.h (OCaml 4.14.2) | `intnat`, `uintnat`, `value`, `header_t`, `mlsize_t`, `tag_t`, `opcode_t`, `code_t`, `Is_long`, `Is_block`, `Val_long`, `Val_int`, `Int_val`, `Hd_val`, `Wosize_hd`, `Wosize_val`, `Tag_val`, `Field`, `Code_val`, `Closure_tag`, `Val_hp`, `Atom`, `Max_young_wosize` | copied into vm_runtime.h, only the variants for this build (64 bits, `SIZEOF_PTR == SIZEOF_LONG`, little endian, no profinfo) | `runtime-model` | Same text as the selected branches of the headers; the other branches do not apply to this platform. |
| 25 | caml/mlvalues.h:75 (OCaml 4.14.2) | `Val_long(x) ((intnat) (((uintnat)(x) << 1)) + 1)` | unchanged | `runtime-model` | Not a rewrite; noted because the conversion of an out-of-range `uintnat` to `intnat` is implementation-defined in C. It occurs only in trusted handlers (APPLY1-4, GRAB, CLOSURE) for now. |
