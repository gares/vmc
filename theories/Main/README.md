# theories/Main: putting the layers together

This directory combines the results of the other directories into the main
theorems. It goes from a run of the verified C loop back to Rocq's
reduction, first for one term and then for the conversion test on two
terms. [README.theorems.md](../../README.theorems.md) explains the main
theorems and how they differ.

| File | Contents |
|---|---|
| [World.v](World.v) | Snapshots (`snap`: a world, an L2 store and a location map, `snap0` the empty one): the statements of this directory about a run take the world, store and map of its initial state (store invariant `store_invW`, cells in the heap `Repr.store_inv`) and give those of its final state, with a world that extends the first one (`wle`); a word is read as a value in a snapshot of its heap. |
| [Slice.v](Slice.v) | The result for one term (`slice_theorem_co` for the runs of the C loop, those of the machine with the cofixpoint handlers `ModelCofix.vm_step_co`; `slice_theorem_full` for the runs of the machine without them, `vm_step_full`, which are the loop's runs under `vm_safe_full`, `LoopCofix.reach_full`), from any initial store in a world `W`; `snap_inv`, a snapshot that fits a heap. If the C loop returns a word, that word represents the value of the term, and the term reduces to a term that this value stands for. |
| [SliceSafe.v](SliceSafe.v) | Proves the precondition of the C loop for compiled, well-typed terms (`vm_safe_co_compiled`, `LoopCofix.vm_safe_co`, with no hypothesis on the run: the bound on the arguments of a forced cofixpoint, `co_args_ok`, comes from `Dyn.dyn` on the run, `co_args_of_dyn`; `vm_safe_full_compiled` for the precondition `vm_safe_full` of the machine without cofixpoints, which implies it, `LoopCofix.vm_safe_full_co`). |
| [Main.v](Main.v) | The first version of the main theorem (`vm_conv_sound`), on which the later versions build. Also proves `side_pre_co`, the precondition `vm_safe_co` of the loop for each side (`side_pre`: `vm_safe_full`). |
| [Reentry.v](Reentry.v) | During conversion, the VM sometimes runs the machine again, for example to apply a function to a fresh variable. This file proves that these runs give the expected results. |
| [Popstop.v](Popstop.v) | The code fragments `STOP` and `POP n; STOP` that these runs return to are in the code of a compiled program (`stop_pos_at`, `popstop_pos_at`), one for every match that the program can leave stuck (`popstop_pos_complete`, `switch_accu_popstop`). Also the fragments `MAKEACCU n` of the comparison of two fixpoints: `makeaccu_pos_at`, and `makeaccu_pos_Some` (there is one exactly for `n` below `ge_makeaccu`). |
| [ReentrySwitch.v](ReentrySwitch.v) | The same, for a match that is stuck: the machine runs the code of its return type and of its branches. |
| [ReentryFix.v](ReentryFix.v) | The same, for a block of fixpoints: the machine runs the code of their types. |
| [ReentryBack.v](ReentryBack.v) | The converse: if such a run of the machine stops, the corresponding evaluation of the lambda code terminates. |
| [ConvM.v](ConvM.v) | `conv_val_m`: the conversion test, where each run of the machine is backed by a real run. Also proves `vm_conv_sound_m`, the main theorem with this test. |
| [VrelMono.v](VrelMono.v) | A technical fact: the relation `vrel` between values, and the store invariant (`store_inv_mono`), are preserved when more function slots are added. |
| [Halting.v](Halting.v) | Removes the hypothesis that the evaluation of the lambda code terminates. It follows from the fact that the C run stopped. |
| [HaltingTyped.v](HaltingTyped.v) | Also removes the hypothesis that the lambda code does not get stuck, using typing. |
| [ConvL3Read.v](ConvL3Read.v) | How the memory words compared by the test `conv3` are read as values of the lambda language. |
| [ConvL3Whd.v](ConvL3Whd.v) | How the head of a word is read, as the VM's `whd_val` does. |
| [ConvL3Code.v](ConvL3Code.v) | How the test reads the code at the start of a closure. |
| [ConvL3Fix.v](ConvL3Fix.v) | How the test reads a block of fixpoints. |
| [ConvL3Reentry.v](ConvL3Reentry.v) | The runs of the machine that `conv3` starts, read as evaluations of the lambda code. |
| [ConvL3Back.v](ConvL3Back.v) | Proves that these runs give evaluations of the lambda code. |
| [ConvL3Sound.v](ConvL3Sound.v) | Proves that `conv3` implies `conv_val_m` (`conv3_refines`). |
| [ConvL3Typed.v](ConvL3Typed.v) | The same for values of well-typed terms, without the extra hypothesis that the values are ready (`conv3_refines_typed`); for two blocks of cofixpoints (`ccofix3_typed`), the cofixpoint found by comparing closures is the one of the L1 values (`current_cofix_index`, from `Sim.cofix_block`) and each body run is the machine's run read in the snapshot extended with the self accumulator (`cofix_body_run`). |
| [ReadyDefs.v](ReadyDefs.v) | Defines when a value is ready for the test (`vready`): every run of the machine that the test may start can be done. |
| [ReadyClos.v](ReadyClos.v) | Proves that applying a typed closure to a fresh variable makes progress, and that the values of typed terms are ready. |
| [ReadySwitch.v](ReadySwitch.v) | The same for a typed match that is stuck. |
| [ReadyFix.v](ReadyFix.v) | The same for a typed block of fixpoints. |
| [MainL3.v](MainL3.v) | The main theorem with the test on memory words (`vm_conv_sound_l3`). |
| [MainL3Typed.v](MainL3Typed.v) | The final main theorems, for a conversion problem `pb`: `vm_conv_sound_l3_rvm` (two well-typed terms related by `R_vm`), and its two instances `vm_conv_sound_l3_types` (two types) and `vm_conv_sound_l3_typed'` (two terms with convertible types). They have no hypothesis about readiness or termination. |
| [Top.v](Top.v) | **The theorem to review** (`vm_conv_sound`): `vm_conv_sound_l3_types` restated (two types, a conversion problem `pb`, conclusion `pbη pb`), with the hypotheses of each side grouped in one record and each hypothesis documented, and one compiler environment per side (`ge1`, `ge2`); the runs are runs of the machine with the cofixpoint handlers (`vm_step_co`), from an initial snapshot (`snap0` for a fresh load). `vm_conv_sound_same_type` is the same for two terms with convertible types. |
| [VmRan.v](VmRan.v) | `vm_ran_load`: the memory hypotheses of `Top.vm_ran` (`vr_load`, `vr_run`, `vr_final`), with the empty snapshot, for the state built by `Load.load_mem`, from the two computations `Load.load_check` and `Load.run_check` ([../Refine/Load.v](../Refine/Load.v)) on a concrete program. |
| [VmCheck.v](VmCheck.v) | `vm_ran_check`: all the hypotheses of one side (`Top.vm_ran`) for a closed term, from computations: the translation, `Link.link_check`, `Load.load_check` and `Load.run_check`. `vm_ran_exec`: the same with the run computed on the memory (`Exec.exec_run`). Both start from the state built by `Load.load_mem`. `vm_ran_check_open` and `vm_ran_exec_open`: the same for a term in a context; `fv_env` builds the machine environment that holds the variables, and `fv_loaded_env` proves it right. It fixes the OCaml side: the keys of variables, constants, inductive types and sorts (`genv`), the blocks `RelKey n` of the atom table (`relkey_blk`), and the decoder that reads them back (`dec`, `side_ok_dec`). `mono_check_ok` decides `mono_inds`. |
| [VmSafe.v](VmSafe.v) | The precondition `vm_safe_co` of the C loop holds of the loaded state of a closed, well-typed term, for any stack capacity of at least 256 words. `vm_ran_safe`: from a run (`Top.vm_ran`) and the checks of the code (`ProgCheck.code_check`) and of the linked constants, by `Main.side_pre_co`. `vm_safe_check`: the same from the checks of `VmCheck.v`. `vm_ran_safe_open` and `vm_safe_check_open`: the same for a term in a context. |
