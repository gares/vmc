# theories/Compile: the compiler and its correctness (L1 to L2)

This directory contains a port of the VM's compiler (`vmbytegen.ml` and
`vmemitcodes.ml` in Rocq). It proves that running the compiled code on the
abstract machine of [../Machine/](../Machine/README.md) gives the same
result as evaluating the lambda code. It also proves the converse for
termination, and that the code of a well-typed term never gets stuck. For an
overview of all the layers, see [README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Bytecodes.v](Bytecodes.v) | The symbolic instructions that the compiler produces, copied from Rocq's `Vmbytecodes.instruction`. |
| [Bytegen.v](Bytegen.v) | `compile_lam`, a port of Rocq's `Vmbytegen.compile_lam`. |
| [Emit.v](Emit.v) | Turns symbolic instructions into bytecode words, as Rocq's `Vmemitcodes` does, including its peephole optimisations. `compile_program` produces the code, the global data and the table of free variables. |
| [Tests.v](Tests.v) | Tests of the compiler. Each one compares the output with code written by hand from Rocq's sources. Most tests also run the code on the machine. |
| [StackTests.v](StackTests.v) | Runs the stack analysis `StackCheck.stack_ok` on the test programs. |
| [SimCompile.v](SimCompile.v) | Facts about `compile_lam` that the proof needs, such as the conditions `wf_lam` on the terms it compiles. |
| [SimEmit.v](SimEmit.v) | The part of the proof about peephole optimisations: an instruction made by merging two instructions behaves like the two together. |
| [SimLabels.v](SimLabels.v) | Proves that each label in the compiled code is defined exactly once. |
| [Sim.v](Sim.v) | The main simulation (`sim_sl`, `sim`). It defines `vrelW W`, which relates a value of the lambda language to a value of the machine in a world `W` (what each cell of the machine's store denotes: a cofixpoint), the store invariant `store_invW W σ` (every cofixpoint cell of a block holds the closure of its own body, `cofix_block`, kept as the store grows, `sto_le`), their monotonicity in the world (`vrelW_mono`, `store_invW_app`, `store_invW_set`), the contiguous placement of the function segments of a compilation (`Funs`), from which the bodies of a block of cofixpoints start at distinct positions (`segs_nodup`), and the statements of the simulation: `P_evalW`, `P_argsW`, `P_applyW`, `P_forceW`. A function about to be applied is related by `frelW` (`vrelW`, or `snapW`: a cofixpoint applied to the first of the arguments that ACCUMULATE takes at once). The cofixpoint cases are `sim_cofix` (CLOSURECOFIX, with `compile_lam_cofix_spec`), `sim_apply_cofix`, `sim_force_cofix` (the body and its memoising continuation), and the match and the projection of a cofixpoint, forced at the SWITCH and at PROJ (`switch_force_point`, `proj_force_point`), where the arguments of a forced cell fill the arity of its body, the operand of the GRAB of its code (`cofix_args_code`, the condition `Dyn.co_args_code` of the forcing instructions). The body closure that `mk_cofix_body` applies to a fresh self accumulator (a store cell marked `self_mark` in the world, whose atom is `self_atom`) is related by `vr_cofix_body`; entering it is the second case of `clos_entry`, and `call_cofix_body`/`partial_cofix_ret` run it. |
| [SimProgram.v](SimProgram.v) | The simulation for whole programs (`compile_program_correct`), and the proof that the machine never gets stuck on them (`compile_program_safe`). Also proves that a halted run has a unique result (`star_halt_det`). |
| [SimTyped.v](SimTyped.v) | Removes the two premises of the simulation that the VM leaves to typing, the number of fields of a matched block and the tag (below 245) of a projected block, using typing (`compile_program_correct_typed`). |
| [SimBack.v](SimBack.v) | The converse for termination: if the machine stops, or reaches an ACCUMULATE whose environment fails `Dyn.accu_env_ok` (`bad`, a `final` state), then the evaluation of the lambda code terminates (`compile_program_terminates`). Defines `wrong`, a stuck evaluation, with `wrong_force` for a cofixpoint whose forcing is stuck and `wap_cofix_arity` for one applied beyond its arity. An evaluation that does not go wrong at the slots inspects none of them (`eval_sl_of_ok_all`). The converse simulation is `back_sl` (`back_sl_all` with forcing, `B_force`), and `back` without slots. |
| [Progress.v](Progress.v) | Proves that the code of a well-typed term never gets stuck (`vm_not_wrong`), with the invariant `fixok` on the arguments of fixpoint and cofixpoint values. |
| [Static.v](Static.v) | Computes where instructions start in compiled programs, and proves that this set passes the check of `Machine/CodeBound.v`. |
| [StaticSyn.v](StaticSyn.v) | Facts about the shape of the symbolic code, used by `Static.v` (for example `wf_branches`). |
| [EvalFun.v](EvalFun.v) | `eval_ok_fun`, the evaluation `Sim.eval_ok` as a function with fuel (without cofixpoints), and its soundness. |
| [Link.v](Link.v) | The linker: `load_vals` runs the code of the body of each constant and gives the values of the global data. `link_check`, a boolean, checks them for a program; then the hypotheses of the main theorems on the constants hold (`link_check_slots` for `const_slotsW`, `link_check_gd_ok`, `link_check_vb`, `link_check_link_wf`). `ctab_of Σ` is the table `ccode Σ` as a list. |
| [LinkTests.v](LinkTests.v) | Tests of the linker on a small table of constants written by hand (a fixpoint, a function, a partial and a full application, an axiom, an alias). |
