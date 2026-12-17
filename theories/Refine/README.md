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
| [Repr.v](Repr.v) | `repr_val` and `repr_state`: when a memory word represents an abstract value, and when a memory state represents an abstract machine state. Cofixpoint accumulators (`Vref`, the store of the abstract machine) are not represented: `repr_sfield` reads a represented value without the store. |
| [Sim.v](Sim.v) | Proves that each step of the first handlers verified (ACC, PUSH, APPLY, GRAB, RETURN, CLOSURE, MAKEBLOCK, SWITCH, ACCUMULATE, STOP) matches a step of the abstract machine (`handler_refine`, `step_refine`), for the steps that leave the store of the abstract machine unchanged; the runs are those of `store_const`. |
| [SimExt.v](SimExt.v) | The same for the handlers of `handler_x`, and for garbage collections. Also extends the result from single steps to whole runs (`vm_run_refine`). |
| [SimSwitch.v](SimSwitch.v) | The same for MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY and ENSURESTACKCAPACITY, and for whole runs of the full machine (`vm_run_full_refine`). |
| [SimFix.v](SimFix.v) | The same for the handlers of fixpoints (CLOSUREREC, GRABREC, OFFSETCLOSURE and others). |
| [SimFull.v](SimFull.v) | Whole runs that start from a state where the global data is loaded (`vm_run_gd_refine`). |
| [Progress.v](Progress.v) | The converse: if a memory state represents an abstract state that can step, then the memory state can make a handler step too, on the states that build, match or project no cofixpoint (`l2_nocofix`). |
| [Boundary.v](Boundary.v) | Conditions that the handlers need on the instruction they run. They hold at the start of every instruction of compiled code. |
| [Safe.v](Safe.v) | Proves the precondition of the C loop, `vm_safe_full`, from the fact that the abstract machine never gets stuck (`vm_safe_full_of_l2`), on runs without cofixpoints (`store_const`, `l2_nocofix_ok`). |
| [ConvL3.v](ConvL3.v) | `conv3`, a model of the VM's conversion test (`vconv.ml`) on memory words, for a conversion problem `pb` (`Conv` or `Cumul`). When the test runs code in the machine, this file runs the memory-level machine. |
