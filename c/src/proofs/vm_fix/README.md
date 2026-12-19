# c/src/proofs/vm_fix

This directory holds RefinedC's proofs of [c/src/vm_fix.c](../../vm_fix.c).
That file contains the handlers of the fixpoint opcodes OFFSETCLOSURE*,
PUSHOFFSETCLOSURE*, GRABREC and CLOSUREREC. Their specifications are in
[c/src/vm_fix.h](../../vm_fix.h).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_fix.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_fix.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_fix`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_fix.c`, translated to Caesium. The translation of a function `f` is called `impl_f`. The file also gives the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs, such as `vm_state`. It also gives the specification of each function that the file defines or declares, called `type_of_f`. The specifications come from the `rc::` annotations in `vm_fix.h` and in the headers it includes. |
| `generated_proof_<function>.v` | There is one such file for each function defined in `vm_fix.c`. It proves the lemma `type_<function>`: the code `impl_<function>` meets the specification `type_of_<function>`. RefinedC's automation does the proof, followed by the tactics listed in the function's `rc::tactics` annotation. For example, `generated_proof_step_GRABREC.v` proves `step_GRABREC`, the handler of GRABREC. |
| `proof_files` | The list of proof files that RefinedC treats as its own. It has one entry for each function that the C file defines or declares. A function that is only declared has an entry but no file. Some of these functions are trusted, such as `caml_alloc_shr`, `rocq_alloc_small` and `rocq_check_stack`. Another one, `rocq_pop_frame`, is proved in [../vm_slice](../vm_slice/). When RefinedC runs again, it deletes the listed files whose function no longer exists. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_fix`. It lists the theories that the proofs need, including `VMC`. |

The functions of `vm_fix.c` fall into three groups:

- `step_<OP>` is the handler of the opcode `<OP>`.
- `rocq_grabrec_*` and `rocq_closurerec_*` are parts of the GRABREC and
  CLOSUREREC handlers that were moved into helper functions. These rewrites
  have the category `extract` in
  [c/DISCREPANCIES.md](../../../DISCREPANCIES.md).
- `rocq_is_accu` tests whether a value is an accumulator. `vm_ext.c` uses it
  too.

The lemmas that the tactics use are in
[theories/Repr/](../../../../theories/Repr/). The `rc::import` lines of the C
file name them.
