# c/src/proofs/vm_int63

This directory holds RefinedC's proofs of [c/src/vm_int63.c](../../vm_int63.c).
That file contains the handlers of the operations on primitive integers
CHECK<OP>INT63. Their specifications are in
[c/src/vm_int63.h](../../vm_int63.h).

RefinedC writes every file in this directory when it runs
`refinedc check c/src/vm_int63.c`, through the script
[scripts/rc-check.sh](../../../../scripts/rc-check.sh) (`scripts/rc-check.sh c/src/vm_int63.c`), which
passes `--no-locs`: the files carry no source positions, so they do not
change when lines move in the C files and are the same on every machine.
[scripts/check.sh](../../../../scripts/check.sh) runs that script. Do not
edit these files by hand. To change a proof, change the C file or its
annotations, and then run RefinedC again. The root `dune build` checks the
proofs, as the theory `vmc.c.src.vm_int63`.

| File | Contents |
|---|---|
| `generated_code.v` | The code of each function of `vm_int63.c`, translated to Caesium (`impl_f` for a function `f`), and the layout of the structs. |
| `generated_spec.v` | The RefinedC types of the structs and the specification `type_of_f` of each function that the file defines or declares (the `rc::` annotations of `vm_int63.h` and of the headers it includes). |
| `generated_proof_<function>.v` | One file for each function defined in `vm_int63.c`: the lemma `type_<function>`, that `impl_<function>` meets `type_of_<function>`. A function without a specification has a file without a proof (it is not verified). |
| `proof_files` | The list of proof files that RefinedC treats as its own, one entry for each function that the C file defines or declares (a declared function has an entry but no file: the trusted runtime functions, and the functions proved in the other directories, such as `step_APPLY2` in [../vm_slice](../vm_slice/)). |
| `dune` | The `rocq.theory` stanza of `vmc.c.src.vm_int63`. |

The functions of `vm_int63.c` are the handlers `step_CHECK<OP>INT63`, the
rest of each handler after the test of its arguments (`rocq_int63_<op>`,
category `extract` in [c/DISCREPANCIES.md](../../../DISCREPANCIES.md)), the
fallbacks when an argument is not an immediate integer (`rocq_prim_apply1`,
`rocq_prim_apply2`, `rocq_prim_apply3`), the allocation of the carry and pair
results (`rocq_alloc_carry`, `rocq_alloc_pair_mulc`, `rocq_alloc_pair_sp`),
the functions of `rocq_uint63_native.h` (`uint63_mulc`, `uint63_div21`,
`uint63_div21_aux`, `uint63_addmuldiv`, `uint63_head0`, `uint63_tail0`, with
one step of the last two in `rocq_head0_step`, `rocq_tail0_step`, the carry of `uint63_mulc` in `rocq_mulc_carry` and one iteration of the loop of `uint63_div21_aux` in `rocq_div21_step`), the
quotient and remainder of `CHECKDIVEUCLINT63` (`rocq_uint63_div`,
`rocq_uint63_mod`), and the
conversions between `value` and `uint64_t` (`rocq_u64_of_value`,
`rocq_value_of_u64`). A function marked `[[rc::trust_me]]` in `vm_int63.h`
is not verified: its file only says so. The Lithium rules and tactics of these
proofs are in [theories/Repr/RulesInt63.v](../../../../theories/Repr/RulesInt63.v)
and, for the ten operations whose result is a carry, a pair or a count,
[theories/Repr/RulesInt63G.v](../../../../theories/Repr/RulesInt63G.v).
