# theories/Refine: L3 → L2 refinement

The relation between memory-level states ([../Repr/](../Repr/README.md)) and
abstract machine states ([../Machine/](../Machine/README.md)), the proof that
every L3 step is matched by the L2 step, the converse (L2 safety gives the C
loop's precondition), and the VM conversion test on memory words.
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Repr.v](Repr.v) | `repr_val`, `repr_state`: an L3 state represents an L2 state. |
| [Sim.v](Sim.v) | Forward simulation for the first handlers verified (ACC, PUSH, APPLY, GRAB, RETURN, CLOSURE, MAKEBLOCK, SWITCH, ACCUMULATE, STOP) (`handler_refine`, `step_refine`). |
| [SimExt.v](SimExt.v) | The handlers of `handler_x`, collections, and whole runs (`vm_run_refine`). |
| [SimSwitch.v](SimSwitch.v) | MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY, ENSURESTACKCAPACITY, and runs of the full machine (`vm_run_full_refine`). |
| [SimFix.v](SimFix.v) | The fixpoint handlers (CLOSUREREC, GRABREC, OFFSETCLOSURE*). |
| [SimFull.v](SimFull.v) | Runs of the full machine from a state that loads the global data (`vm_run_gd_refine`). |
| [Progress.v](Progress.v) | The converse: an L3 state representing an L2 state that steps can make a handler step. |
| [Boundary.v](Boundary.v) | The static conditions of `l2_instr` at instruction boundaries of compiled code. |
| [Safe.v](Safe.v) | The C loop's precondition `vm_safe_full` from L2 safety (`vm_safe_full_of_l2`). |
| [ConvL3.v](ConvL3.v) | `conv3`: the VM conversion test (`vconv.ml`) on memory words, with re-entries as L3 runs. |
