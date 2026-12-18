# c/src/proofs/vm_force

This directory holds RefinedC's proofs of [c/src/vm_force.c](../../vm_force.c).
That file contains the cofixpoint cases of MAKESWITCHBLOCK and PROJ, which
force a cofixpoint or read its value. Their specifications are in
[c/src/vm_force.h](../../vm_force.h).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_force.c`. The script
[scripts/check.sh](../../../../scripts/check.sh) runs that command. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_force`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_force.c`, translated to Caesium (`impl_f` for a function `f`), the layout of the structs and the source locations. |
| `generated_spec.v` | The RefinedC types of the structs and the specification `type_of_f` of each function that the file defines or declares (the `rc::` annotations of `vm_force.h` and of the headers it includes). |
| `generated_proof_<function>.v` | One file for each function defined in `vm_force.c`: the lemma `type_<function>`, that `impl_<function>` meets `type_of_<function>`. A function without a specification has a file without a proof (it is not verified). |
| `proof_files` | The list of proof files that RefinedC treats as its own, one entry for each function that the C file defines or declares (a declared function has an entry but no file: the trusted runtime functions). |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_force`. |

The functions of `vm_force.c` are the four cases (`rocq_makeswitchblock_force`,
`rocq_makeswitchblock_cofixeval`, `rocq_proj_force`, `rocq_proj_cofixeval`)
and their parts (`rocq_*_frame`, `rocq_*_enter`, `rocq_cofix_push_args`),
category `extract` in [c/DISCREPANCIES.md](../../../DISCREPANCIES.md).
