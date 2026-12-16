# c/src/proofs/vm_ext

RefinedC's proofs of [c/src/vm_ext.c](../../vm_ext.c): the handlers of
ENVACC*, PUSHENVACC*, POP, PUSHFIELDS, GETFIELD*, CONST*, PUSHCONST*,
CONSTINT, PUSHCONSTINT, APPTERM*, PUSH_RETADDR, RESTART, PUSHACC*,
ENSURESTACKCAPACITY, GETGLOBAL, PUSHGETGLOBAL, MAKESWITCHBLOCK, BRANCH,
MAKEACCU and PROJ, with specifications in
[c/src/vm_ext.h](../../vm_ext.h). Every file here is written by
`refinedc check c/src/vm_ext.c` (run by
[scripts/check.sh](../../../../scripts/check.sh)) and must not be edited by
hand; change the C file or its annotations and regenerate. The root
`dune build` checks the proofs (theory `vmc.c.src.vm_ext`).

| File | Contents |
|---|---|
| `generated_code.v` | The Caesium code of every function defined in `vm_ext.c` (`impl_<function>`), with the struct layouts and source locations. |
| `generated_spec.v` | The RefinedC types of the structs (`vm_state`) and the specification of every function defined or declared in the file (`type_of_<function>`), from the `rc::` annotations of `vm_ext.h` and the headers it includes. |
| `generated_proof_<function>.v` | One file per function defined in `vm_ext.c`: the lemma `type_<function>`, stating that `impl_<function>` has type `type_of_<function>`, proved by RefinedC's automation followed by the function's `rc::tactics`. For example `generated_proof_step_PUSHACC3.v` is the proof of `step_PUSHACC3`, the handler of PUSHACC3. The functions are: `step_<OP>`, the handler of opcode `<OP>`; `rocq_makeaccu_*`, `rocq_makeswitchblock_*`, `rocq_proj_accu`, `rocq_proj_default`, parts of the MAKEACCU, MAKESWITCHBLOCK and PROJ handlers moved to helper functions (category `extract` of [c/DISCREPANCIES.md](../../../DISCREPANCIES.md)). |
| `proof_files` | The list of proof file names RefinedC treats as its own, one per function defined or declared in the file. A function that is only declared here (trusted functions such as `caml_alloc_shr`, `rocq_alloc_small`, `rocq_check_stack`; `rocq_is_accu` and `rocq_pop_frame`, proved in the other directories; the cofixpoint cases `rocq_makeswitchblock_cofix`, `rocq_proj_cofix`) has an entry but no file. On the next run RefinedC deletes the listed files whose function has disappeared. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_ext`, with the theories the proofs need (`VMC` included). |

The lemmas the tactics use are in [theories/Repr/](../../../../theories/Repr/)
(the `rc::import` lines of the C file name them).
