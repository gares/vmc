# c/src/proofs/vm_loop

This directory holds RefinedC's proofs of [c/src/vm_loop.c](../../vm_loop.c).
That file contains the dispatch loop `rocq_interprete_slice` and the tree of
functions `dispatch_*` that selects the handler of an opcode. It is the only
verified C file that depends on every instruction family: it includes the
headers of the handlers it calls ([vm_slice.h](../../vm_slice.h),
[vm_ext.h](../../vm_ext.h), [vm_fix.h](../../vm_fix.h),
[vm_cofix.h](../../vm_cofix.h), [vm_force.h](../../vm_force.h),
[vm_int63.h](../../vm_int63.h), [vm_parray.h](../../vm_parray.h)) and imports
[theories/Repr/LoopCofix.v](../../../../theories/Repr/LoopCofix.v),
[theories/Repr/LoopInt63.v](../../../../theories/Repr/LoopInt63.v) and
[theories/Repr/LoopParray.v](../../../../theories/Repr/LoopParray.v), the
specification the loop is verified against (the machine with cofixpoints,
primitive integers and primitive arrays, `ModelParrayStep.vm_safe_pa`, with
the ghost table `lit` of the literal arrays as a parameter). Adding
an instruction family changes the proofs of this directory, not those of the
handlers.

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_loop.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_loop.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_loop`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_loop.c`, translated to Caesium. The translation of a function `f` is called `impl_f`. The file also gives the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs, such as `vm_state`. It also gives the specification of each function that the file defines or declares, called `type_of_f`: those of `vm_loop.c`, and those of the handlers declared in the headers it includes. |
| `generated_proof_<function>.v` | There is one such file for each function defined in `vm_loop.c`. It proves the lemma `type_<function>`: the code `impl_<function>` meets the specification `type_of_<function>`. RefinedC's automation does the proof, followed by the tactics listed in the function's `rc::tactics` annotation (`vm_loop_pre_pa`, `vm_loop_post_pa` of `LoopParray.v`). `generated_proof_rocq_interprete_slice.v` proves the loop. |
| `proof_files` | The list of proof files that RefinedC treats as its own. It has one entry for each function that the C file defines or declares. A function that is only declared has an entry but no file: the handlers (proved in [../vm_slice](../vm_slice/), [../vm_ext](../vm_ext/), [../vm_fix](../vm_fix/), [../vm_cofix](../vm_cofix/), [../vm_force](../vm_force/), [../vm_int63](../vm_int63/), [../vm_parray](../vm_parray/)), `rocq_bad_opcode` (the `default` case, whose precondition is `False`), and the trusted functions such as `caml_alloc_shr`. When RefinedC runs again, it deletes the listed files whose function no longer exists. |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_loop`. It lists the theories that the proofs need, including `VMC`. |

The functions of `vm_loop.c`:

- `rocq_interprete_slice` is the dispatch loop.
- `dispatch`, `dispatch_1` to `dispatch_9`, `dispatch_6b` and `dispatch_a` to
  `dispatch_c` form a tree of functions. Together they select the handler of
  an opcode. They replace upstream's single `switch`, as row 29 of
  [c/DISCREPANCIES.md](../../../DISCREPANCIES.md) explains.
- `dispatch_int63`, called by `dispatch_c` for the opcode numbers above
  83, selects by ranges one of `dispatch_int63_a` to `dispatch_int63_c`,
  which select one of `dispatch_int63_1` to `dispatch_int63_6`, each a
  `switch` over at most seven handlers of the operations on primitive
  integers (`step_CHECK<OP>INT63`, [../vm_int63](../vm_int63/)), in the
  order of their opcode numbers. The precondition of a handler comes from
  the step of `ModelInt63.handler_i` and `c_ok_i` (`c_ok_ig` for the ten
  operations with a carry, a pair or one or three arguments) that
  `vm_safe_pa` gives at the current state, through
  `LoopInt63.safe_here_pi` (`LoopInt63.pre_int63`, `pre_int63_g1` to
  `pre_int63_g3`, by arity).
- `dispatch_parray`, called by `dispatch_int63_c` for the opcode numbers
  above 113, is a `switch` over the four handlers of the operations on
  primitive arrays (`step_CHECKCAMLCALL<k>`, [../vm_parray](../vm_parray/)).
  Their preconditions come from the step `ModelParrayStep.hpa_call` that
  `vm_safe_pa` gives (`LoopParray.pre_ccall1` to `pre_ccall3_1`).
- `dispatch_6b` runs MAKEBLOCK1. At a position of the table `lit` with tag
  0, its postcondition states the heap after the adoption of the literal
  (`LoopParray.adopt_heap`), by the ghost step
  `ModelParray.parray_adopt`.
