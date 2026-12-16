# theories/Repr: L3, the memory-level model

The state the C interpreter manipulates, at the level of OCaml heap words and
blocks (with logical block identities instead of addresses), the RefinedC
types that refine it, the GC glue lemma, and the Lithium rules and
automation the RefinedC proofs of `c/src/` import.
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Model.v](Model.v) | The L3 state, the handler relations (`handler`, `handler_x`, `handler_y`), collections, `vm_step_full` and `final`. |
| [GC.v](GC.v) | The GC glue lemma (`gc_glue_vmlay`): a moving collector behaves like the non-moving model up to renaming addresses. |
| [Types.v](Types.v) | RefinedC types refining L3: the layout `vmlay` (bytecode, stack, address of every live block), `vmword`, `vm_mem`. |
| [Loop.v](Loop.v) | The dispatch loop `rocq_interprete_slice`: its precondition `vm_safe_full`, its invariant, and the handler preconditions derived from `Model.handler`. |
| [StackRealloc.v](StackRealloc.v) | The capacity that `CHECK_STACK` and `realloc_rocq_stack` guarantee, on a model of the C code. |
| [StatePtr.v](StatePtr.v) | A ghost marker naming the current function's `struct vm_state`, for runtime specifications that do not receive it. |
| [ModelSlice.v](ModelSlice.v) | Preconditions of the first handlers verified (GRAB, CLOSURE, SWITCH, ACCUMULATE, …) in the form of the C specifications of `vm_slice.c`. |
| [ModelClosure.v](ModelClosure.v) | The precondition of the C handler of SWITCH. |
| [ModelExt.v](ModelExt.v) | Handler lemmas for `handler_x` in the shape of the C specifications of `vm_ext.c`. |
| [ModelExt2.v](ModelExt2.v) | The same for APPTERM, PUSHFIELDS, RESTART and PUSHACCMANY. |
| [ModelY.v](ModelY.v) | Preconditions of the C handlers of `handler_y` (`vm_ext.c`), and of the loop's `default` case (`False`). |
| [ModelFix.v](ModelFix.v) | The fixpoint handlers and interior pointers into blocks of mutually recursive closures, in the shape of `vm_fix.h`'s specifications. |
| [ModelSwitch.v](ModelSwitch.v) | MAKESWITCHBLOCK: the collections of its allocations. |
| [Rules.v](Rules.v) | Lithium rules for the VM types of `Types.v` (heap blocks, the stack array, `vm_refine`). |
| [RulesStack.v](RulesStack.v) | Lithium rules that handle the whole VM stack array at once (reads and writes at symbolic offsets). |
| [RulesSlice.v](RulesSlice.v) | Rules for the allocating handlers with loops (GRAB, CLOSURE, ACCUMULATE): partially initialised blocks. |
| [RulesClosure.v](RulesClosure.v) | Rules for CLOSURE and SWITCH. |
| [RulesExt.v](RulesExt.v) | Rules and tactics for `vm_ext.c`. |
| [RulesExt2.v](RulesExt2.v) | Rules for the handlers of `vm_ext.c` that move a variable number of stack words in a loop (APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY). |
| [RulesPenv.v](RulesPenv.v) | Rules and tactics for PUSHENVACCMANY. |
| [RulesMsb.v](RulesMsb.v) | Rules and tactics for MAKESWITCHBLOCK. |
| [RulesSave.v](RulesSave.v) | Rules and tactics for MAKESWITCHBLOCK's stack saving (`rocq_makeswitchblock_save`). |
| [RulesAccu.v](RulesAccu.v) | Automation for MAKEACCU. |
| [RulesProj.v](RulesProj.v) | Automation for PROJ. |
| [RulesFix.v](RulesFix.v) | Rules for pointers into heap blocks (interior pointers of fixpoint blocks). |
| [RulesGrabrec.v](RulesGrabrec.v) | Automation for GRABREC (`vm_fix.c`). |
| [RcFast.v](RcFast.v) | Faster versions of RefinedC's normalisation and side-condition tactics (same results). |
