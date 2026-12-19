# c/src/proofs/vm_force

This directory holds RefinedC's proofs of [c/src/vm_force.c](../../vm_force.c).
That file contains the handlers of MAKESWITCHBLOCK and PROJ, whose case on
the atom of an accumulator may force a cofixpoint or read its value, and
these cofixpoint cases. Their specifications are in
[c/src/vm_force.h](../../vm_force.h). They are the only handlers, with those
of [c/src/vm_cofix.c](../../vm_cofix.c), whose specifications or proofs
import the cofixpoint model.

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_force.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_force.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_force`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_force.c`, translated to Caesium (`impl_f` for a function `f`), and the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs and the specification `type_of_f` of each function that the file defines or declares (the `rc::` annotations of `vm_force.h` and of the headers it includes). |
| `generated_proof_<function>.v` | One file for each function defined in `vm_force.c`: the lemma `type_<function>`, that `impl_<function>` meets `type_of_<function>`. A function without a specification has a file without a proof (it is not verified). |
| `proof_files` | The list of proof files that RefinedC treats as its own, one entry for each function that the C file defines or declares (a declared function has an entry but no file: the trusted runtime functions). |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_force`. |

The functions of `vm_force.c` are the handlers `step_MAKESWITCHBLOCK` and
`step_PROJ`, the case of PROJ on an accumulator (`rocq_proj_accu`), the
default case of MAKESWITCHBLOCK (`rocq_makeswitchblock_default`, whose parts
are in [c/src/vm_ext.c](../../vm_ext.c); its proof uses the automation of
the case on the atom, theories/Repr/RulesCoStep.v), the four cofixpoint cases
(`rocq_makeswitchblock_force`, `rocq_makeswitchblock_cofixeval`,
`rocq_proj_force`, `rocq_proj_cofixeval`) and their parts (`rocq_*_frame`,
`rocq_*_enter`, `rocq_cofix_push_args`), category `extract` in
[c/DISCREPANCIES.md](../../../DISCREPANCIES.md). The functions of `vm_ext.c`
they call (the default case of PROJ, the parts of the default case of
MAKESWITCHBLOCK) are declared by [c/src/vm_ext.h](../../vm_ext.h) and proved
in [../vm_ext](../vm_ext).
