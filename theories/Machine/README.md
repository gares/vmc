# theories/Machine: the abstract machine (layer L2)

This directory defines an abstract version of the VM's interpreter
`rocq_interprete` (in `rocq/kernel/byterun/rocq_interp.c`). It runs the same
bytecode, but on abstract values instead of memory words. The directory also
contains analyses of the bytecode that the proofs about the C code need. The
compiler and its proof are in [../Compile/](../Compile/README.md). For an
overview of all the layers, see [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Opcodes.v](Opcodes.v) | The 141 opcodes, numbered as in Rocq. This file is generated from Rocq's `kernel/genOpcodeFiles.ml` by `scripts/gen-opcodes.sh` (see [tools/gen_opcodes.ml](../../tools/gen_opcodes.ml)). Do not edit it by hand. |
| [Values.v](Values.v) | The abstract values: closures, accumulators, blocks and code pointers. They keep the shape of the OCaml values that the real VM uses. |
| [Machine.v](Machine.v) | The machine itself. Its state has the same registers as the C interpreter. A step is defined both as a function (`step`) and as a relation (`step_rel`), and the two are proved equivalent. |
| [Tests.v](Tests.v) | Small programs written by hand, laid out as the compiler would lay them out, and run on the machine. |
| [CodeBound.v](CodeBound.v) | Proves that during a run, the program counter always points to the start of an instruction, for the values of the store too. |
| [Pending.v](Pending.v) | An analysis of the bytecode, `depth_ok`. It shows that the extra arguments counted by the register `rocq_extra_args` are always on the stack (`pending_run`). It covers the code reached from position 0 and from the closures in the global data (`dstart`), the cofixpoint instructions and the store. |
| [StackCheck.v](StackCheck.v) | An analysis of the bytecode, `stack_ok`. It shows that enough stack space is free at every instruction; a step that forces a cofixpoint (`is_force`) checks the stack itself. |
| [Capacity.v](Capacity.v) | Models the size of the stack. The VM checks this size at some instructions and makes the stack larger when needed; this file follows those checks. |
| [Dyn.v](Dyn.v) | Conditions on the steps of a run that cannot be read from the code alone (`dyn`; for ACCUMULATE, `accu_env_ok`; for a cofixpoint forced by MAKESWITCHBLOCK or PROJ, `co_args_code`: no argument, or as many as a word of the code), and the runs that satisfy them (`gstar`). |
