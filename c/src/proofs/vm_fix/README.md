# c/src/proofs/vm_fix

RefinedC's proofs of [c/src/vm_fix.c](../../vm_fix.c): the fixpoint
handlers OFFSETCLOSURE*, PUSHOFFSETCLOSURE*, GRABREC and CLOSUREREC, with
specifications in [c/src/vm_fix.h](../../vm_fix.h). Every file here is
written by `refinedc check c/src/vm_fix.c` (run by
[scripts/check.sh](../../../../scripts/check.sh)) and must not be edited by
hand; change the C file or its annotations and regenerate. The root
`dune build` checks the proofs (theory `vmc.c.src.vm_fix`).

| File | Contents |
|---|---|
| `generated_code.v` | The Caesium code of every function defined in `vm_fix.c` (`impl_<function>`), with the struct layouts and source locations. |
| `generated_spec.v` | The RefinedC types of the structs (`vm_state`) and the specification of every function defined or declared in the file (`type_of_<function>`), from the `rc::` annotations of `vm_fix.h` and the headers it includes. |
| `generated_proof_<function>.v` | One file per function defined in `vm_fix.c`: the lemma `type_<function>`, stating that `impl_<function>` has type `type_of_<function>`, proved by RefinedC's automation followed by the function's `rc::tactics`. For example `generated_proof_step_GRABREC.v` is the proof of `step_GRABREC`, the handler of GRABREC. The functions are: `step_<OP>`, the handler of opcode `<OP>`; `rocq_grabrec_*` and `rocq_closurerec_*`, parts of the GRABREC and CLOSUREREC handlers moved to helper functions (category `extract` of [c/DISCREPANCIES.md](../../../DISCREPANCIES.md)); `rocq_is_accu`, the test for an accumulator, also used by `vm_ext.c`. |
| `proof_files` | The list of proof file names RefinedC treats as its own, one per function defined or declared in the file. A function that is only declared here (trusted functions such as `caml_alloc_shr`, `rocq_alloc_small`, `rocq_check_stack`; `rocq_pop_frame`, proved in [../vm_slice](../vm_slice/)) has an entry but no file. On the next run RefinedC deletes the listed files whose function has disappeared. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_fix`, with the theories the proofs need (`VMC` included). |

The lemmas the tactics use are in [theories/Repr/](../../../../theories/Repr/)
(the `rc::import` lines of the C file name them).
