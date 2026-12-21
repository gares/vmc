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
| [Values.v](Values.v) | The abstract values: closures, accumulators, blocks and code pointers. They keep the shape of the OCaml values that the real VM uses; an immediate is a 63-bit integer (`Vint (i : PrimInt63.int)`). The stack items: values, return addresses and the extra-argument count of a return frame (`SExtra`, kept as a `nat`: a documented deviation from the C's `Val_long`); copied into a block by MAKESWITCHBLOCK the count becomes the value `Vextra n` (the same deviation), as a return address becomes `Vretaddr`. |
| [Machine.v](Machine.v) | The machine itself. Its state has the same registers as the C interpreter. A step is defined both as a function (`step`) and as a relation (`step_rel`), and the two are proved equivalent. The instructions read immediates as the C does (signed `Long_val`/`Int_val`: `imm_of_int`; `Val_long`/`Val_int`: `int_of_imm`, `int_of_nat`). The instructions that inspect an immediate (SWITCH, CHECK<OP>INT63 through `is_opaque`, `is_tailrec_switch`) are stuck on a saved count `Vextra n`, as CHECK<OP>INT63 is on a foreign value. CHECK<OP>INT63 is `Icheckint63` for the 20 binary operations with an immediate result and `Icheckint63g` for the 10 others (arity 1 or 3, carry or pair result `prim_value`, a block of immediates; fallback APPLY1/2/3; `SR_checkint63g`, `SR_checkint63g_apply`). |
| [PrimInt.v](PrimInt.v) | Primitive integers as immediates (64-bit VM): `imm_of_int` (the signed reading of the 63 bits), `int_of_imm`, `int_of_nat` and their round trips (`int_of_immK`, `imm_of_intK`, `imm_of_int_nat`); `prim_exec` (the effect of `CHECK<OP>INT63` on two immediates, `PrimOps.prim_op_eval2` with `int_of_res`) and its reading on words `prim_exec2` (`prim_exec2_exec`, `prim_exec2_imm`: on the immediates of two integers it is the immediate of the kernel's result); the opcode of each operation (`opcode_of_prim_op`, `Vmemitcodes.check_prim_op`) and its inverses `prim_op_of_opcode` (the 20 of `prim_imm2`) and `prim_op_of_opcode_g` (the 10 others); the number notation `%uint63`. |
| [Tests.v](Tests.v) | Small programs written by hand, laid out as the compiler would lay them out, and run on the machine. |
| [CodeBound.v](CodeBound.v) | Proves that during a run, the program counter always points to the start of an instruction, for the values of the store too. |
| [StackCheck.v](StackCheck.v) | An analysis of the bytecode, `stack_ok`. It shows that enough stack space is free at every instruction; a step that forces a cofixpoint (`is_force`) checks the stack itself. |
| [Capacity.v](Capacity.v) | Models the size of the stack. The VM checks this size at some instructions and makes the stack larger when needed; this file follows those checks. |
| [Dyn.v](Dyn.v) | Conditions on the steps of a run that cannot be read from the code alone (`dyn`; for ACCUMULATE, `accu_env_ok`; for a cofixpoint forced by MAKESWITCHBLOCK or PROJ, `co_args_code`: no argument, or as many as a word of the code; for CHECK<OP>INT63, no return address `Vretaddr` in `accu` or `sp[0]`), and the runs that satisfy them (`gstar`). These runs also keep the extra arguments counted by the register `rocq_extra_args` on the stack (`pending`, `gstar_halt_pending`). |
