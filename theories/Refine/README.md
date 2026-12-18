# theories/Refine: from memory to the abstract machine (L3 to L2)

This directory links the memory-level model ([../Repr/](../Repr/README.md))
to the abstract machine ([../Machine/](../Machine/README.md)). It defines
when a memory state represents a state of the abstract machine. It proves
that each step at the memory level matches a step of the abstract machine.
It also proves the converse: when the abstract machine can step, the C loop
can too, so its precondition holds. Finally, it models the VM's conversion
test on memory words. For an overview of all the layers, see
[README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Repr.v](Repr.v) | `repr_val` and `repr_state`: when a memory word represents an abstract value, and when a memory state represents an abstract machine state. The relation is indexed by a location map `locmap`, a partial injective map from the cells of the abstract machine's store to memory blocks: a cofixpoint accumulator (`Vref l`) is a pointer to the block of its cell (`RRef`), and every other heap-reading rule reads a block that is not a cell (`not_cell`, `not_cell_sub`). `store_inv`: the block of each cell has the layout of a VM accumulator (`Closure_tag \| accumulate \| 2 \| atom \| args`) representing the cell (it is where the cycles of cofixpoints are); `store_inv_set_atom` (SETFIELD), `alloc_accu_repr` (ACCUMULATE: a cell or an immutable accumulator, same block). `repr_ext`: every represented value stays represented (allocation, SETFIELD, new cells). Field reads and their inversions (`field_repr_ptr`, `sfield_repr`, `field_inv`, `sfield_inv`, `closure_words_inv`). |
| [Sim.v](Sim.v) | Each step of the first handlers verified (ACC, PUSH, APPLY, GRAB, RETURN, CLOSURE, MAKEBLOCK, SWITCH, ACCUMULATE, STOP) matches a step of the abstract machine (`handler_refine`, `step_refine`), with the location map after the step. `accu_env_ok`, `accu_ok`: the condition on the environment of ACCUMULATE that the runs assume. |
| [SimExt.v](SimExt.v) | The same for the handlers of `handler_x`, and for garbage collections (which shrink the location map). Also extends the result from single steps to whole runs (`vm_run_refine`). |
| [SimSwitch.v](SimSwitch.v) | The same for MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY and ENSURESTACKCAPACITY, and for whole runs of the full machine (`vm_run_full_refine`). `repr_gd`: the global data is loaded. |
| [SimFix.v](SimFix.v) | The same for the handlers of fixpoints (CLOSUREREC, GRABREC, OFFSETCLOSURE and others). Helpers: the words kept by a collection inside a handler (`kept_by`, `repr_val_kept`, `collect_repr`, `collect_ins_repr`), `is_accu_repr`, `offset_closure_repr`. |
| [SimFull.v](SimFull.v) | Whole runs that start from a state where the global data is loaded (`vm_step_gd`, `vm_run_gd_refine`). |
| [SimCofix.v](SimCofix.v) | The same for the cofixpoint handlers `handler_z` of [../Repr/ModelCofix.v](../Repr/ModelCofix.v) (CLOSURECOFIX, SETFIELD, MAKESWITCHBLOCK and PROJ on a cofixpoint accumulator): `handler_z_refine`, and the runs of the machine with cofixpoints (`step_co_refine`, `vm_run_co_refine`). `refine_closurecofix` extends the location map with the new cells and proves `store_inv` for all of them at once; `cofix_atom_repr`: the atom block of an accumulator represents the L2 atom. |
| [Progress.v](Progress.v) | The converse: if a memory state represents an abstract state that can step, then the memory state can make a handler step of the full machine too (`progress`), within the static conditions of the C handlers (`progress_c_ok`), on the states that run no cofixpoint instruction (`l2_nocofix`). |
| [Boundary.v](Boundary.v) | Conditions that the handlers need on the instruction they run. They hold at the start of every instruction of compiled code. |
| [Safe.v](Safe.v) | Proves the precondition of the C loop, `vm_safe_full`, from the fact that the abstract machine never gets stuck (`vm_safe_full_of_l2`), on runs that execute no cofixpoint instruction (`l2_nocofix_ok`: the C loop has no handler for them). |
| [SafeCofix.v](SafeCofix.v) | Progress and stack capacity for the machine with cofixpoints, without that restriction: `progress_co`, `progress_c_ok_co` (the cofixpoint handlers; the other opcodes are `Progress.progress_c_ok`), `cap_run_co_refine`, and `vm_safe_co_of_l2`, the hypothesis `vm_safe_co` of a loop with the cofixpoint handlers. Helpers on the atom of an accumulator: `tag_word_inv`, `cofix_atom_inv`, `atom_c_ok`. |
| [ConvL3.v](ConvL3.v) | `conv3`, a model of the VM's conversion test (`vconv.ml`) on memory words, for a conversion problem `pb` (`Conv` or `Cumul`). When the test runs code in the machine, this file runs the memory-level machine with cofixpoints (`run3` on `vm_step_co`). Cofixpoints are read by `whd_val3` as `W3cofix` (evaluated or not) and compared by `conv_cofix3` (`read_cofix`, `current_cofix3`, `mk_cofix_body3`). |
