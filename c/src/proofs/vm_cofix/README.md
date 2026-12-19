# c/src/proofs/vm_cofix

This directory holds RefinedC's proofs of [c/src/vm_cofix.c](../../vm_cofix.c).
That file contains the handlers of the cofixpoint opcodes CLOSURECOFIX and
SETFIELD. Their specifications are in [c/src/vm_cofix.h](../../vm_cofix.h).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_cofix.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_cofix.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_cofix`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_cofix.c`, translated to Caesium (`impl_f` for a function `f`), and the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs and the specification `type_of_f` of each function that the file defines or declares (the `rc::` annotations of `vm_cofix.h` and of the headers it includes). |
| `generated_proof_<function>.v` | One file for each function defined in `vm_cofix.c`: the lemma `type_<function>`, that `impl_<function>` meets `type_of_<function>`. A function without a specification has a file without a proof (it is not verified). |
| `proof_files` | The list of proof files that RefinedC treats as its own, one entry for each function that the C file defines or declares (a declared function has an entry but no file: the trusted runtime functions, and the functions proved in the other directories, such as `rocq_closurerec_types` in [../vm_fix](../vm_fix/)). |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_cofix`. |

The functions of `vm_cofix.c` are the handlers `step_CLOSURECOFIX` and
`step_SETFIELD`, and the parts of CLOSURECOFIX moved into helper functions
(`rocq_closurecofix_*`, category `extract` in
[c/DISCREPANCIES.md](../../../DISCREPANCIES.md)).
