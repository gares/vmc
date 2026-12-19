# theories/Repr: the memory-level model (layer L3)

This directory describes the state of the machine as the C interpreter sees
it: OCaml heap words and blocks. A block is named by a logical identity, not
by its address, so that the proofs do not depend on where the garbage
collector moves it. The directory also defines the RefinedC types that link
this model to the C code, the lemma about the garbage collector, and the
rules and tactics that the RefinedC proofs of `c/src/` use. For an overview
of all the layers, see [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Model.v](Model.v) | The state of the machine at this level, and one relation per handler (`handler`, `handler_x`, `handler_y`). `vm_step_full` is a step of the machine, either a handler step or a garbage collection. `final` says that the machine has stopped with a given result. |
| [GC.v](GC.v) | The lemma about the garbage collector (`gc_glue_vmlay`). The collector moves blocks, but if every live pointer is in a root, the state after a collection is the same logical state at new addresses. A collection drops from the location map of `Refine/Repr.v` the cells whose block is collected (`restrict_locs`, `store_inv_restrict`, `repr_val_restrict`; list helpers `Forall2_mem_impl`, `Forall2_tr`). The model of the collector follows Melocoton (see [What is trusted](../../README.theorems.md#what-is-trusted)). |
| [Types.v](Types.v) | The RefinedC types that link the C memory to this model. `vmlay` says where everything is in memory: the bytecode, the stack, and the address of each live block. `vm_mem` describes the whole memory, and `vmword` one word. Also two notations of the specifications: `vl_operand L i`, the bytecode word at position `i`, and `truncn`, `Z.to_nat` under the name it has in MathComp. |
| [Loop.v](Loop.v) | The hypothesis `vm_safe_full` of a loop on the full machine (`cap_step`: the ghost stack capacity), `loop_ops`, and the preconditions of the slice handlers from `handler` (`pre_*`, the tactics `vm_pre_solve`, `vm_absurd`). |
| [LoopCofix.v](LoopCofix.v) | The dispatch loop `rocq_interprete_slice` (`c/src/vm_loop.c`) on the machine with cofixpoints: its precondition `vm_safe_co` (`loop_ops_co`; more free stack words before CLOSURECOFIX, none required after a step that forces a cofixpoint), its invariant `reach` (`cap_step_co`), the lemmas that extend a run (`reach_step`, `reach_co_run`), the preconditions of the handlers with cofixpoint cases (`pre_MAKESWITCHBLOCK_co`, `pre_PROJ_co`, `pre_SETFIELD_co`, `pre_CLOSURECOFIX_co`) the tactics of the dispatch functions (`vm_loop_pre`, `vm_loop_post`), and the loop under `Loop.vm_safe_full`: `vm_safe_full_co`, and `reach_full` (the run is one of `vm_step_full`). |
| [StackRealloc.v](StackRealloc.v) | Models the C code that makes the stack larger (`CHECK_STACK`, `realloc_rocq_stack`), and proves how much free space it leaves. |
| [StatePtr.v](StatePtr.v) | A marker that names the `struct vm_state` of the current function. Specifications of runtime functions that do not receive the struct use it. |
| [ModelSlice.v](ModelSlice.v) | The preconditions of the first handlers verified (GRAB, CLOSURE, SWITCH, ACCUMULATE and others), in the form the C specifications of `vm_slice.h` use. |
| [ModelClosure.v](ModelClosure.v) | The precondition of the C handler of SWITCH. |
| [ModelExt.v](ModelExt.v) | Lemmas about the handlers of `handler_x`, in the form the C specifications of `vm_ext.c` use. |
| [ModelExt2.v](ModelExt2.v) | The same, for APPTERM, PUSHFIELDS, RESTART and PUSHACCMANY. |
| [ModelY.v](ModelY.v) | The preconditions of the C handlers of `handler_y` in `vm_ext.c`. Also the precondition of the loop's `default` case, which is `False`: that case is never reached. |
| [ModelFix.v](ModelFix.v) | The handlers for fixpoints, and pointers into the middle of a block of mutually recursive closures, in the form the specifications of `vm_fix.h` use. |
| [ModelCofix.v](ModelCofix.v) | The handlers for cofixpoints, `handler_z`: CLOSURECOFIX, SETFIELD (a plain field write: `caml_modify` is trusted), and MAKESWITCHBLOCK and PROJ on the accumulator of a cofixpoint (forcing it, or reading its memoised value). The machine with cofixpoints `vm_step_co`, its conditions `c_ok_co` and its ghost stack capacity `cap_step_co`. `setfield_heap`: the heap after `caml_modify`, as the C specifications state it; `cofix_body`, `cofix_args` and `hz_msb_force`, `hz_proj_force`: the forcing cases as the C of `vm_force.c` states them. |
| [CofixAlloc.v](CofixAlloc.v) | CLOSURECOFIX as its C code runs it: each allocation of an accumulator, a closure or an atom may run a collection, while `hz_closurecofix` (`ModelCofix.v`) allocates them after one collection. `cinv`: the new blocks on top of one collection of the heap after the type vector; `accus_inv` (the accumulators, `accus_step`), `funs_inv` (the cofixpoints built so far, `funs_inv_step`; `funs_imp` relates two points of the loop); `closurecofix_step`: the C sequence is one collection followed by `hz_closurecofix`. |
| [ModelSwitch.v](ModelSwitch.v) | MAKESWITCHBLOCK: the garbage collections that its allocations may cause. |
| [Rules.v](Rules.v) | Rules for Lithium, RefinedC's proof automation, about the types of `Types.v`: heap blocks and the stack. |
| [RulesStack.v](RulesStack.v) | Lithium rules that treat the whole VM stack as one array. They make reads and writes at computed offsets fast to check. |
| [RulesSlice.v](RulesSlice.v) | Lithium rules for handlers that allocate a block and fill it in a loop (GRAB, CLOSURE, ACCUMULATE). They describe a block that is only partly filled. Also the tactics that prove the effects stated by the specifications: a field read (`vm_field_read`), the code a call jumps to (`vm_closure_code`), the registers after a return (`vm_return_registers`). |
| [RulesClosure.v](RulesClosure.v) | Lithium rules for CLOSURE and SWITCH. |
| [RulesExt.v](RulesExt.v) | Lithium rules and tactics for the handlers of `vm_ext.c`. |
| [RulesExt2.v](RulesExt2.v) | Lithium rules for the handlers of `vm_ext.c` that move a variable number of stack words in a loop (APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY). |
| [RulesPenv.v](RulesPenv.v) | Lithium rules and tactics for PUSHENVACCMANY. |
| [RulesMsb.v](RulesMsb.v) | Lithium rules and tactics for MAKESWITCHBLOCK. |
| [RulesSave.v](RulesSave.v) | Lithium rules and tactics for the part of MAKESWITCHBLOCK that saves the stack (`rocq_makeswitchblock_save`). |
| [RulesAccu.v](RulesAccu.v) | Automation for MAKEACCU. |
| [RulesProj.v](RulesProj.v) | Automation for PROJ. |
| [RulesCoStep.v](RulesCoStep.v) | Automation for the case on the atom of MAKESWITCHBLOCK and PROJ (`step_MAKESWITCHBLOCK`, `rocq_proj_accu`, `step_PROJ`): `vm_tag_case` (the precondition of the case taken), `co_run_y`, `co_run_z_gc`, `co_run_z` (their postcondition `co_run`), `force_cofix_tag_case_side`, `proj_cofix_side`. |
| [RulesFix.v](RulesFix.v) | Lithium rules for pointers into the middle of a heap block, as in blocks of fixpoints. |
| [RulesGrabrec.v](RulesGrabrec.v) | Automation for GRABREC, in `vm_fix.c`. |
| [RulesForce.v](RulesForce.v) | Automation for forcing a cofixpoint, in `vm_force.c`: `force_cofix_side` (the `handler_z` side conditions, the closure of the body and its code). |
| [RulesCofix.v](RulesCofix.v) | Lithium rules and tactics for the cofixpoint handlers of `vm_cofix.c`: putting back into the heap a block whose field `caml_modify` wrote (`subsume_heap_own_delete_setfield`, and `subsume_heap_own_delete_setfield_insert` with a new block), the fields of a closure of CLOSURECOFIX during its copy (`cofix_ctys`), the accumulator `sp[i]` of a cofixpoint and its block (`cofix_find`), and the side conditions of the parts of CLOSURECOFIX (`cofix_side`, `cofix_fun_post`, `cofix_funs_side`, `cofix_rest_post`, `cofix_step_side`). |
| [RcFast.v](RcFast.v) | Faster versions of some RefinedC tactics. They give the same results as the originals. |
