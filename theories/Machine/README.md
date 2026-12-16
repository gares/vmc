# theories/Machine: L2, the abstract bytecode machine

A small-step semantics of `rocq_interprete` (`rocq/kernel/byterun/rocq_interp.c`)
on abstract values, and static analyses of the bytecode that the C handlers'
preconditions need. The compiler and its correctness are in
[../Compile/](../Compile/README.md).
Overview of all the layers: [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Opcodes.v](Opcodes.v) | The 141 opcodes, in the order of their numbering. Generated from `kernel/genOpcodeFiles.ml` by `scripts/gen-opcodes.sh` ([tools/gen_opcodes.ml](../../tools/gen_opcodes.ml)); do not edit by hand. |
| [Values.v](Values.v) | Abstract values (closures, accumulators, blocks, code pointers), keeping the shape of the OCaml heap words. |
| [Machine.v](Machine.v) | The machine: the state mirrors the C registers; `step` (a function) and `step_rel` (a relation), proved equivalent; `star`. |
| [Tests.v](Tests.v) | Hand-assembled programs, laid out as the compiler would, run on the machine. |
| [CodeBound.v](CodeBound.v) | Instruction boundaries of L2 runs: a reachable `pc` starts an instruction. |
| [Pending.v](Pending.v) | Static analysis: the pending arguments counted by `rocq_extra_args` are on the stack. |
| [StackCheck.v](StackCheck.v) | Static analysis `stack_ok`: enough free stack words at every instruction, sound for L2 runs. |
| [Capacity.v](Capacity.v) | The ghost stack capacity that the VM's stack checks raise. |
| [Dyn.v](Dyn.v) | Dynamic conditions of L2 steps that cannot be read off the code, and the runs that meet them. |
