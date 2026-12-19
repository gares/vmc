# c/src/proofs/vm_slice

This directory holds RefinedC's proofs of [c/src/vm_slice.c](../../vm_slice.c).
That file contains the handlers of the opcodes ACC*, PUSH, MAKEBLOCK*,
APPLY*, GRAB, RETURN, CLOSURE, SWITCH, ACCUMULATE and STOP. It also contains
the dispatch loop `rocq_interprete_slice`.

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
| `generated_spec.v` | The RefinedC types of the structs, such as `vm_state`. It also gives the specification of each function that the file defines or declares, called `type_of_f`. The specifications come from the `rc::` annotations in `vm_slice.c` and in the headers it includes. |
| `generated_proof_<function>.v` | There is one such file for each function defined in `vm_slice.c`. It proves the lemma `type_<function>`: the code `impl_<function>` meets the specification `type_of_<function>`. RefinedC's automation does the proof, followed by the tactics listed in the function's `rc::tactics` annotation. For example, `generated_proof_step_ACC0.v` proves `step_ACC0`, the handler of ACC0. |
| `proof_files` | The list of proof files that RefinedC treats as its own. It has one entry for each function that the C file defines or declares. A function that is only declared has an entry but no file. Examples are the handlers of `vm_ext.c` and `vm_fix.c`, and trusted functions such as `caml_alloc_shr` or `rocq_alloc_small`. When RefinedC runs again, it deletes the listed files whose function no longer exists. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_slice`. It lists the theories that the proofs need, including `VMC`. |

The functions of `vm_slice.c` fall into four groups:

- `step_<OP>` is the handler of the opcode `<OP>`.
- `rocq_interprete_slice` is the dispatch loop.
- `dispatch`, `dispatch_1` to `dispatch_9`, `dispatch_6b` and `dispatch_a` to
  `dispatch_c` form a tree of functions. Together they select the handler of
  an opcode. They replace upstream's single `switch`, as row 29 of
  [c/DISCREPANCIES.md](../../../DISCREPANCIES.md) explains.
- `rocq_accumulate_*`, `rocq_closure_alloc`, `rocq_grab_closure` and
  `rocq_pop_frame` are parts of handler bodies that were moved into helper
  functions. These rewrites have the category `extract` in
  c/DISCREPANCIES.md.

The lemmas that the tactics use are in
[theories/Repr/](../../../../theories/Repr/). The `rc::import` lines of the C
file name them.
