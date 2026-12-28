# c/src/proofs/vm_parray

This directory holds RefinedC's proofs of [c/src/vm_parray.c](../../vm_parray.c).
That file contains the handlers of the operations on primitive arrays
CHECKCAMLCALL1, CHECKCAMLCALL2, CHECKCAMLCALL2_1 and CHECKCAMLCALL3_1. Their
specifications are in [c/src/vm_parray.h](../../vm_parray.h).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_parray.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_parray.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
Do not edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_parray`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_parray.c`, translated to Caesium (`impl_f` for a function `f`), and the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs and the specification `type_of_f` of each function that the file defines or declares (the `rc::` annotations of `vm_parray.h` and of the headers it includes). |
| `generated_proof_<function>.v` | One file for each function defined in `vm_parray.c`: the lemma `type_<function>`, that `impl_<function>` meets `type_of_<function>`. |
| `proof_files` | The list of proof files that RefinedC treats as its own, one entry for each function that the C file defines or declares (a declared function has an entry but no file: the trusted runtime functions, among them `rocq_caml_call1_vm`, `rocq_caml_call2_vm` and `rocq_caml_call3_vm` of `vm_state.h`). |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_parray`. |

The functions of `vm_parray.c` are the handlers `step_CHECKCAMLCALL<k>`
(postcondition `RulesParraySpec.ccall_step`), the test `Is_accu` of their
arguments (`rocq_arr_is_accu`), the call branch of the handlers with stack
arguments (`rocq_ccall2`, `rocq_ccall3`, postcondition
`RulesParraySpec.ccall_call`) and the jump of the handlers that test `sp[0]`
(`rocq_ccall_jump2`, `rocq_ccall_jump3`), all of category `extract` in
[c/DISCREPANCIES.md](../../../DISCREPANCIES.md). The Lithium rules and
tactics of these proofs are in
[theories/Repr/RulesParray.v](../../../../theories/Repr/RulesParray.v).
