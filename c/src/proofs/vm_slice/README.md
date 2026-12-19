# c/src/proofs/vm_slice

This directory holds RefinedC's proofs of [c/src/vm_slice.c](../../vm_slice.c).
That file contains the handlers of the opcodes ACC*, PUSH, MAKEBLOCK*,
APPLY*, GRAB, RETURN, CLOSURE, SWITCH, ACCUMULATE and STOP, with their
helper functions. Their specifications are in
[c/src/vm_slice.h](../../vm_slice.h). The dispatch loop that calls them is
in [c/src/vm_loop.c](../../vm_loop.c), proved in [../vm_loop](../vm_loop/).
`vm_slice.c` includes only `vm_state.h` and `vm_slice.h`, so adding an
instruction family (a new header for `vm_loop.c`) changes nothing here.

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_slice.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_slice.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_slice`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_slice.c`, translated to Caesium. The translation of a function `f` is called `impl_f`. The file also gives the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs, such as `vm_state`. It also gives the specification of each function that the file defines or declares, called `type_of_f`. The specifications come from the `rc::` annotations in `vm_slice.h` and in `vm_state.h`, which it includes. |
| `generated_proof_<function>.v` | There is one such file for each function defined in `vm_slice.c`. It proves the lemma `type_<function>`: the code `impl_<function>` meets the specification `type_of_<function>`. RefinedC's automation does the proof, followed by the tactics listed in the function's `rc::tactics` annotation. For example, `generated_proof_step_ACC0.v` proves `step_ACC0`, the handler of ACC0. |
| `proof_files` | The list of proof files that RefinedC treats as its own. It has one entry for each function that the C file defines or declares. A function that is only declared has an entry but no file. Examples are trusted functions such as `caml_alloc_shr` or `rocq_alloc_small`. When RefinedC runs again, it deletes the listed files whose function no longer exists. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_slice`. It lists the theories that the proofs need, including `VMC`. |

The functions of `vm_slice.c` fall into two groups:

- `step_<OP>` is the handler of the opcode `<OP>`.
- `rocq_accumulate_*`, `rocq_closure_alloc`, `rocq_grab_closure` and
  `rocq_pop_frame` are parts of handler bodies that were moved into helper
  functions. These rewrites have the category `extract` in
  c/DISCREPANCIES.md.

The lemmas that the tactics use are in
[theories/Repr/](../../../../theories/Repr/). The `rc::import` lines of
`vm_slice.h` and `vm_state.h` name them. None of them is about the dispatch
loop or about the cofixpoints. Two are about fixpoints: `ModelFix`
(imported by `vm_slice.h`) defines `grabrec_arg`, which the specification of
`rocq_is_accu` in `vm_state.h` uses, and the lemmas about pointers into a
block of closures that the proofs of APPLY* and RETURN use
(`handler_apply_ptr`, `handler_apply_k_ptr`, `handler_return_extra_ptr`);
`RulesFix` (imported by `vm_state.h`) gives `vm_pointer_bound_lia`, used by
RETURN.
