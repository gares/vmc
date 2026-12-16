# theories/Compile: the bytecode compiler and its correctness (L1 → L2)

A port of the VM's compiler (`vmbytegen.ml`, `vmemitcodes.ml`) and the proof
that running the compiled code on the machine of
[../Machine/](../Machine/README.md) simulates L1 evaluation, plus the
converse direction and L1 progress from typing.
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Bytecodes.v](Bytecodes.v) | The symbolic instructions `compile_lam` emits (a copy of part of `Vmbytecodes.instruction`). |
| [Bytegen.v](Bytegen.v) | `compile_lam`: port of `Vmbytegen.compile_lam`. |
| [Emit.v](Emit.v) | Port of `emit_instr`, the peephole optimiser `emit`, `to_memory`, and `compile_program` (code, global data, free-variable table). |
| [Tests.v](Tests.v) | Compiler tests against code assembled by hand from the OCaml sources, most also run on the machine. |
| [StackTests.v](StackTests.v) | `StackCheck.stack_ok` on the compiled test programs. |
| [SimCompile.v](SimCompile.v) | Static facts about `compile_lam`: the side conditions `wf_lam`, monotonicity of the compiler state. |
| [SimEmit.v](SimEmit.v) | The emission layer of the proof: fused peephole instructions behave as their parts. |
| [SimLabels.v](SimLabels.v) | Every label of the compiled code is defined exactly once. |
| [Sim.v](Sim.v) | The L1 → L2 simulation: the relation `vrel` between L1 and L2 values, and `sim`. |
| [SimProgram.v](SimProgram.v) | Whole-program correctness and safety (`compile_program_correct`, `compile_program_safe`), determinism of halting (`star_halt_det`). |
| [SimTyped.v](SimTyped.v) | The block-arity premise of the simulation from typing: `compile_program_correct_typed`. |
| [SimBack.v](SimBack.v) | The converse simulation: if L2 halts, L1 terminates (`compile_program_terminates`). |
| [Progress.v](Progress.v) | L1 progress from typing: the code of a well-typed term does not go wrong (`vm_not_wrong`). |
| [Static.v](Static.v) | Instruction boundaries of compiled programs (`bset`) pass `CodeBound`'s local check. |
| [StaticSyn.v](StaticSyn.v) | Shape facts on the symbolic code that `Static.v` needs (`wf_branches`, …). |
