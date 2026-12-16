# c/src/proofs/vm_slice

RefinedC's proofs of [c/src/vm_slice.c](../../vm_slice.c): the handlers of
ACC*, PUSH, MAKEBLOCK*, APPLY*, GRAB, RETURN, CLOSURE, SWITCH, ACCUMULATE
and STOP, and the dispatch loop `rocq_interprete_slice`. Every file here is
written by `refinedc check c/src/vm_slice.c` (run by
[scripts/check.sh](../../../../scripts/check.sh)) and must not be edited by
hand; change the C file or its annotations and regenerate. The root
`dune build` checks the proofs (theory `vmc.c.src.vm_slice`).

| File | Contents |
|---|---|
| `generated_code.v` | The Caesium code of every function defined in `vm_slice.c` (`impl_<function>`), with the struct layouts and source locations. |
| `generated_spec.v` | The RefinedC types of the structs (`vm_state`) and the specification of every function defined or declared in the file (`type_of_<function>`), from the `rc::` annotations of `vm_slice.c` and the headers it includes. |
| `generated_proof_<function>.v` | One file per function defined in `vm_slice.c`: the lemma `type_<function>`, stating that `impl_<function>` has type `type_of_<function>`, proved by RefinedC's automation followed by the function's `rc::tactics`. For example `generated_proof_step_ACC0.v` is the proof of `step_ACC0`, the handler of ACC0. The functions are: `step_<OP>`, the handler of opcode `<OP>`; `rocq_interprete_slice`, the dispatch loop; `dispatch` and `dispatch_1`..`dispatch_9`, `dispatch_6b`, `dispatch_a`..`dispatch_c`, the tree of functions that selects the handler of an opcode (row 29 of [c/DISCREPANCIES.md](../../../DISCREPANCIES.md)); `rocq_accumulate_*`, `rocq_closure_alloc`, `rocq_grab_closure`, `rocq_pop_frame`, parts of handler bodies moved to helper functions (category `extract` of c/DISCREPANCIES.md). |
| `proof_files` | The list of proof file names RefinedC treats as its own, one per function defined or declared in the file. A function that is only declared here (a handler of `vm_ext.c` or `vm_fix.c`, or a trusted function such as `caml_alloc_shr` or `rocq_alloc_small`) has an entry but no file. On the next run RefinedC deletes the listed files whose function has disappeared. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_slice`, with the theories the proofs need (`VMC` included). |

The lemmas the tactics use are in [theories/Repr/](../../../../theories/Repr/)
(the `rc::import` lines of the C file name them).
