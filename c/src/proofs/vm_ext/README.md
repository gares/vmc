# c/src/proofs/vm_ext

This directory holds RefinedC's proofs of [c/src/vm_ext.c](../../vm_ext.c).
That file contains the handlers of the opcodes ENVACC*, PUSHENVACC*, POP,
PUSHFIELDS, GETFIELD*, CONST*, PUSHCONST*, CONSTINT, PUSHCONSTINT,
APPTERM*, PUSH_RETADDR, RESTART, PUSHACC*, ENSURESTACKCAPACITY, GETGLOBAL,
PUSHGETGLOBAL, SUBSTINSTANCE, BRANCH and MAKEACCU, and the parts of MAKESWITCHBLOCK and
PROJ that do not depend on cofixpoints (the handlers `step_MAKESWITCHBLOCK`
and `step_PROJ`, which make the case on cofixpoints, are in
[c/src/vm_force.c](../../vm_force.c)). Their specifications are in
[c/src/vm_ext.h](../../vm_ext.h). Neither the specifications nor the proofs
of this directory import the cofixpoint model
([theories/Repr/ModelCofix.v](../../../../theories/Repr/ModelCofix.v)).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_ext.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_ext.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_ext`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_ext.c`, translated to Caesium. The translation of a function `f` is called `impl_f`. The file also gives the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs, such as `vm_state`. It also gives the specification of each function that the file defines or declares, called `type_of_f`. The specifications come from the `rc::` annotations in `vm_ext.h` and in the headers it includes. |
| `generated_proof_<function>.v` | There is one such file for each function defined in `vm_ext.c`. It proves the lemma `type_<function>`: the code `impl_<function>` meets the specification `type_of_<function>`. RefinedC's automation does the proof, followed by the tactics listed in the function's `rc::tactics` annotation. For example, `generated_proof_step_PUSHACC3.v` proves `step_PUSHACC3`, the handler of PUSHACC3. |
| `proof_files` | The list of proof files that RefinedC treats as its own. It has one entry for each function that the C file defines or declares. A function that is only declared has an entry but no file. There are two kinds of such functions. Some are trusted, such as `caml_alloc_shr`, `rocq_alloc_small` and `rocq_check_stack`. Some are proved in the other directories, such as `rocq_is_accu` and `rocq_pop_frame`. When RefinedC runs again, it deletes the listed files whose function no longer exists. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_ext`. It lists the theories that the proofs need, including `VMC`. |

The functions of `vm_ext.c` fall into two groups:

- `step_<OP>` is the handler of the opcode `<OP>`.
- `rocq_makeaccu_*`, `rocq_makeswitchblock_save*`,
  `rocq_makeswitchblock_wrappers`, `rocq_makeswitchblock_accu` and
  `rocq_proj_default` are parts of the MAKEACCU, MAKESWITCHBLOCK and PROJ
  handlers that were moved into helper functions. These rewrites have the
  category `extract` in [c/DISCREPANCIES.md](../../../DISCREPANCIES.md).

The lemmas that the tactics use are in
[theories/Repr/](../../../../theories/Repr/). The `rc::import` lines of the C
file name them.
