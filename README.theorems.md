# VMC: a map of the mechanization

This file is a reading guide to the proofs: what the main theorems say, how
they are put together, where each layer lives, and what is trusted. The
environment and the scripts are in [README.setup.md](README.setup.md).

Scope: the theorems cover λ, application, constructors, match, fixpoints,
let, global constants, primitive projections, cofixpoints, and primitive
integers with their 30 operations (`PrimOps.prim_op`: arithmetic, bitwise
operations, shifts, comparisons, carries, pairs, `head0`, `tail0`,
`addmuldiv`; the machine's `CHECK<OP>INT63` instructions, run by the
handlers of `ModelInt63.vm_step_pi`), and primitive arrays
([Spec/ArrOps.v](theories/Spec/ArrOps.v)): literals, the six operations
`make`, `get`, `default`, `set`, `copy` and `length` of `kernel/parray.ml`
(the machine's `CHECKCAMLCALL2_1`, `CHECKCAMLCALL2`, `CHECKCAMLCALL3_1` and
`CHECKCAMLCALL1`, which call the OCaml functions back,
[c/src/vm_parray.c](c/src/vm_parray.c)), and the array case of the
conversion test. An array literal longer than `max_length` is outside the
fragment (the translation rejects it, as the kernel's typing does). The
statements and their proofs cover primitive integers and arrays (no lemma
is `Admitted`; `scripts/assumptions.sh` checks it). A local definition
`let x := d in b` is covered wherever it
occurs in a term; not covered are matches on an inductive type with a let-in
in the arguments of a constructor or in its indices (the contexts of the
branches and of the return type then have local definitions, which the VM
compiles by eta-expansion), and a constant whose body contains one is
treated as a constant without body. Primitive floats and strings, and
`vm_compute`'s readback, are not covered: a term that contains one is
outside the translation. `CHECKCAMLCALL3`, which the compiler emits only
for `String.sub` (`vmemitcodes.ml:442`), is not verified: the verified loop
sends it to its `default` case (`rocq_bad_opcode`, whose precondition is
`False`), unreachable under the loop's precondition. Cofixpoints are covered:
the lambda language, the compiler, the abstract machine, the memory model,
the conversion test and the verified C loop have them. The main theorems
below are about runs of the machine with the cofixpoint handlers
(`ModelCofix.vm_step_co`), the handlers of the operations on primitive
integers (`ModelInt63.vm_step_pi`) and those of primitive arrays,
`ModelParrayStep.vm_step_pa prog (clit prog)` (the adoption of the array
literals `clit` of the code, and the calls of the operations on arrays),
from an initial store of cofixpoint cells. The runs of the C loop are runs
of `ModelParrayStep.vm_step_pa`, under the precondition
`ModelParrayStep.vm_safe_pa`. The exception is a global
constant whose value is a cofixpoint: the hypothesis on the loaded constants
(`side_ok`) does not hold of an environment that declares one.

## The main theorem

In words:

> Let Σ be well formed, t₁ and t₂ two types in Γ, and `pb` a conversion
> problem, conversion or cumulativity. Suppose the VM conversion test for
> `pb` accepts the two values computed by the verified C interpreter running
> the bytecode that the compiler produces for t₁ and t₂. Then
> Σ;Γ ⊢ t₁ =ηp t₂ for conversion (MetaRocq's `convSpec`, extended with
> lambda-eta and with the reduction of the operations on primitive integers
> and arrays, and
> not comparing relevance annotations), and Σ;Γ ⊢ t₁ ≤ηp t₂ for
> cumulativity.

This is how the kernel calls the VM: `vm_conv CUMUL` on the inferred and the
expected type of a cast. `Top.vm_conv_sound_same_type` is the same theorem
for two terms with convertible types.

The theorem to review is
[`Top.vm_conv_sound`](theories/Main/Top.v) in `theories/Main/Top.v`, which
documents each of its hypotheses. It restates
[`vm_conv_sound_l3_types`](theories/Main/MainL3Typed.v). For each side `i`,
it assumes:

- **Typing:** `Σ ;;; Γ |- ti : tSort si` (in `vm_conv_sound_same_type`:
  `Σ ;;; Γ |- ti : Ti`, and `Σ ;;; Γ |- T1 =s T2`).
- **Translation:** `vm_lambda_of_term Σ (ccode Σ) ti = Some li`, which is the
  translation and optimisation the VM performs. It is defined only on the
  fragment, so it also implies that the term has no primitive other than
  integers, the 30 integer operations, array literals of at most
  `max_length` elements and the six operations on arrays.
- **Primitive operations:** `prim_table_wf Σ`: the table `PT : prim_table`
  (which constants are primitive operations, the constant `int`, and the
  inductives `bool`, `comparison`, `carry` and `prod` the operations
  return; `int` only when the table has an operation, `carry` and `prod`
  only when an operation of the table returns them; which constants are
  the six operations on arrays, `pt_arr_op`, and the type `array`,
  `pt_array`, declared when the table has an operation on arrays) agrees
  with `Σ`
  ([Spec/PrimRed.v](theories/Spec/PrimRed.v)). The table `no_prims`,
  without operation, agrees with any `Σ`.
- **Execution:** the bytecode `compile_program gei li` is loaded in a
  memory-level state `σ0i`. Each side has its own compiler environment
  `gei`, because the values of the constants contain code positions that
  depend on the size of the program; `ge1` and `ge2` need not be related.
  The run `rtc (vm_step_pa prog (clit prog) …) σ0i σ1i`, where `clit prog`
  is the compiler model's table of the positions of the array literals of
  the code, ends in a state that is `final` with result word `ri`. These two facts are the postcondition of the verified C
  loop
  [`rocq_interprete_slice`](c/src/vm_loop.c), whose runs are runs of
  `vm_step_pa`.
- **Conversion:** `conv3`, the model of `vconv.ml` on memory words, accepts
  `r1` and `r2` for the problem `pb`. Each of its re-entries into the
  interpreter starts from a heap without dangling pointer
  (`GC.heap_ptrs`; see [What is trusted](#what-is-trusted)).
- **Loader and environment hypotheses** (`side_ok`, `Hrtbl1`, `Hrtbl2`,
  `fv_loaded`, `masks_ok`, `ctors_bounded`, `wf_lam`, …): see
  [What is trusted](#what-is-trusted).

The statement, without its comments (the section parameter is the table
of primitive operations, `PT : prim_table`):

```coq
Theorem vm_conv_sound (Σ : global_env_ext) (ge1 ge2 : glob_env) (D : odec)
    (pb : conv_pb) Γ t1 t2 s1 s2 R1 R2 σ01 σ11 r1 σ02 σ12 r2
    (HΣ : wf Σ)
    (Hmasks : masks_ok Σ)
    (Hctors : ctors_bounded Σ)
    (Hunivs : univs_bounded Σ)
    (Hnc : noncumul_inds Σ)
    (Hpc : prim_consts_wf Σ)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hprims : prim_table_wf Σ)
    (HRG : rew_guard prim_rules)
    (Hty1 : Σ ;;; Γ |- t1 : tSort s1) (Hty2 : Σ ;;; Γ |- t2 : tSort s2)
    (Hran1 : vm_ran Σ ge1 D Γ t1 R1 σ01 σ11 r1)
    (Hran2 : vm_ran Σ ge2 D Γ t2 R2 σ02 σ12 r2)
    (Hconv : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
```

Its hypotheses are: on `Σ`, `wf Σ`, `masks_ok Σ`, `ctors_bounded Σ`,
`univs_bounded Σ`, `noncumul_inds Σ`, `prim_consts_wf Σ` and `prim_table_wf Σ`; the assumed
metatheory of the typing extended with the rules of the primitive
operations,
`rew_guard prim_rules` (subject reduction and the inversions with eta
`eta_inv_x` are proved: `RewMetaSRAll.prim_rew_sr`,
`EtaInvFinal.eta_inv_x_prim`); the loader's reloc tables (`Hrtbl1`, `Hrtbl2`); the typing of
the two terms; for each side, the record `vm_ran` (translation, the
compiler's side conditions `wf_lam`, loading, the OCaml side `side_ok`, and
the run of the verified handlers to a final state); and the acceptance of
the two results by `conv3`. Its axioms are the trusted base that
`scripts/assumptions.sh` checks: MetaRocq's (functional extensionality, the
guard checker and its correctness) and those of Rocq's primitive integers
(`PrimInt63`, `Uint63Axioms`, `Sint63Axioms`), plus
`PrimOps.diveucl_21_ge`: `diveucl_21 xh xl y = (0, 0)` when `y <= xh`, a case
Rocq's axioms leave unspecified but that the kernel (63 and 31 bits) and the
VM all compute so ([Spec/PrimOps.v](theories/Spec/PrimOps.v)).

The conclusion is `∥ pbηp pb Σ Γ t1 t2 ∥`
([Spec/PrimRed.v](theories/Spec/PrimRed.v)): `Σ ;;; Γ |- t1 =ηp t2` for
`Conv`, `Σ ;;; Γ |- t1 ≤ηp t2` for `Cumul`, the relations of
[Spec/ConvEta.v](theories/Spec/ConvEta.v) and
[Spec/CumulEta.v](theories/Spec/CumulEta.v) with the reduction `⇝p*`
(MetaRocq's reduction and one step per primitive operation applied to
integer literals, or per operation on arrays applied to its type, integer
literals and array literals of at most `max_length` elements: `PrimRed.arr_step`). The theorem is about partial
correctness: if the VM does not terminate, it says nothing.

The relations do not compare relevance annotations: the binder
annotations of products, abstractions, let-ins and (co)fixpoints and the
relevance `ci_relevance` of a match may differ between the two sides (the
rule `convη_rel` of `=η`, which changes the annotations at the head of a
term, `ConvEta.relevance_step`, and with the congruence rule anywhere in
it). MetaRocq's `convSpec` compares them (`eq_binder_annot`, the same
`case_info`); Rocq's kernel does not: its conversion ignores the
annotation of the second of two products, abstractions or blocks of
(co)fixpoints and compares only the inductive types of two matches
(`rocq/kernel/conversion.ml:566` for products; 554, 701, 721 and 852 for
abstractions, fixpoints, cofixpoints and matches), and the VM's values
carry no annotation. That eta-convertible well-typed types have sorts of
the same relevance, which the stronger conclusion would need, does not
follow from confluence up to the erasure of domains: it needs a
normalization argument. Strict parameters are what fails: everything else
can be made strict, but the VM never compares the parameters of
constructors and matches, so their relation comes from the types and is
blind to relevance. The literature leaves this point open. Gilbert, Cockx,
Sozeau and Tabareau, *Definitional Proof-Irrelevance without K* (POPL
2019, §4.5 and §6.1.1), introduce the marks as cached typing information
and only add a test for irrelevance to the conversion. Gilbert's thesis,
*A type theory with definitional proof-irrelevance* (IMT Atlantique,
2019), shows that the marks of two derivations agree through its logical
relation (§4.3.3, i.e. a normalization argument, for a theory without
large universes) and says of Coq (end of chapter 4): "by relevance
unicity they are inferrable data. The translation between type theories
with and without relevance marks could be more carefully described". The
typing hypotheses are MetaRocq's, unchanged.

### The main theorems and how they differ

[scripts/assumptions.sh](scripts/assumptions.sh) audits these theorems with
`Print Assumptions`. It is run by `scripts/check.sh`, and the theorems may use
only MetaRocq's axioms (the guard condition, functional extensionality) and
Rocq's primitive-type axioms. Each line below weakens the hypotheses of the
lines above it.

| Theorem | File | What it adds |
|---|---|---|
| `slice_theorem_co` | [Main/Slice.v](theories/Main/Slice.v) | One term, from the C loop's postcondition (a run of `vm_step_pa`) back to PCUIC. The result word represents an L2 value, which is related to the L1 value, which denotes a reduct of `t`. `slice_theorem_full` is the same for the runs of `vm_step_full`, the machine without cofixpoints, that never adopt an array literal (hypothesis `Sim.adopt_free`). |
| `vm_safe_pi_compiled`, `side_pre_pi` | [Main/SliceSafe.v](theories/Main/SliceSafe.v), [Main/Main.v](theories/Main/Main.v) | The C loop's **precondition** `vm_safe_pa` (`vm_safe_co` with the handlers of primitive integers and arrays) holds for compiled well-typed terms, so the loop can be called on them. It takes the computed check `ProgCheck.lit_check` of the array literals (`Hlit`), and a heap without dangling pointer (`Hptrs : GC.wf_ptrs σ0 (ir_list gdp)`), its one hypothesis on the arbitrary initial state. `vm_safe_full_compiled` and `side_pre` give the precondition `vm_safe_full` of the loop without the cofixpoint handlers (`Safe.vm_safe_full`, which the C loop no longer takes), for runs that execute no cofixpoint instruction (`Hnocofix`) and never reach the adoption of a literal (`Hadopt : Sim.adopt_free`); with `Hadopt` it implies `vm_safe_pa` (`SliceSafe.vm_safe_full_pa`), which `vm_safe_full_compiled_pa`, `vm_safe_full_compiled_nolink_pa` and `side_pre_pa` state. |
| `vm_safe_check` | [Main/VmSafe.v](theories/Main/VmSafe.v) | The precondition `vm_safe_pa` for a concrete closed program, on the state that the loader builds, from computed checks of the code (`ProgCheck.code_check`, `ProgCheck.lit_check`); the heap that the loader builds has no dangling pointer (`AdoptInv.load_mem_wf_ptrs`). `vm_safe_check_open` is the same for a term in a context, whose machine environment holds no code pointer (`Henv : CodeBound.vb (fun _ => false) envv = true`). [Test/SafeApplicable.v](theories/Test/SafeApplicable.v) applies it to the programs on which the main theorem is tested. |
| `vm_conv_safe_check` | [Main/VmSafeConv.v](theories/Main/VmSafeConv.v) | The precondition at every **re-entry of the conversion test**: for the two loaded programs, a comparison `conv3` of the two returned words is a `conv3_with run3_safe`, whose every run starts from a state satisfying `vm_safe_pa` (`ConvL3Pre.run3_pre`). Besides the hypotheses of `vm_safe_check` on each side, the computed checks `ProgCheck.reentry_check`, for an atom table of `na ≤ N` entries, `ProgCheck.lit_check` and `ProgCheck.reentry_lit_check` on `reentry_lit_pos` (the positions where the test enters the code without reading them in a value, the labels of the image, its MAKEACCU fragments, `accumulate`, `stop` and the `POP n; STOP` fragments, are instruction starts, not inside the sequence of a literal). `vm_conv_safe_check_open` is the same for terms in a context (with `Henv1`, `Henv2` on the two machine environments), `vm_conv_safe_open` for any OCaml side. [Test/ReentrySafeApplicable.v](theories/Test/ReentrySafeApplicable.v) applies them, [Test/ParraySound.v](theories/Test/ParraySound.v) to programs with array literals (`Arrays.b12_reentries_safe`, `b13_reentries_safe`). |
| `vm_conv_sound` | [Main/Main.v](theories/Main/Main.v) | Conversion, first version. Both sides are run by the C loop, and the comparison is L1's `conv_val`, taken as a hypothesis (`Hconv`). It also assumes L1 termination. |
| `vm_conv_sound_m_halting_typed` | [Main/HaltingTyped.v](theories/Main/HaltingTyped.v) | The conversion's re-entries into the machine (`conv_val_m`, [Main/ConvM.v](theories/Main/ConvM.v)). L1 termination is dropped: the C run halted, so L2 halted, so L1 terminates (converse simulation, plus L1 progress from typing). |
| `vm_conv_sound_l3` | [Main/MainL3.v](theories/Main/MainL3.v) | The comparison itself runs on memory words (`conv3`), not on L1 values. |
| `vm_conv_sound_l3_typed'`, `vm_conv_sound_l3_types` | [Main/MainL3Typed.v](theories/Main/MainL3Typed.v) | For two terms with convertible types, and for two types (`vm_inv` instantiated with "same type", from `RewMeta.eta_inv_x` and `noncumul_inds`). The readiness and termination hypotheses of the re-entries are dropped (derived from typing). **This is the main theorem.** |
| `vm_conv_sound`, `vm_conv_sound_same_type` | [Main/Top.v](theories/Main/Top.v) | The same theorems (two types; two terms with convertible types), restated for review: the hypotheses of each side are grouped in the record `vm_ran`, and each hypothesis is documented. |

## Proof schema

The development has five layers, with one refinement proof between each
adjacent pair. Every model mirrors the VM's own data layout and dispatch:
for instance, a match dispatches on the tag alone, and an accumulator is an
atom with one flat argument array, as `ACCUMULATE` builds it. Each deviation
is documented in its file. What the VM relies on without
checking it, such as well-typedness, becomes an explicit hypothesis rather
than an extra check in the models.

```
L0  PCUIC + convSpecη                                 theories/Spec/
 ▲   eval_sound_otr, conv_term_sound                  theories/Lambda/
L1  λ-IR with accumulators (Grégoire–Leroy 2002)       theories/Lambda/
 ▲   compile_program_correct(_typed), compile_program_terminates
L2  abstract bytecode machine, 141 opcodes             theories/Machine/, theories/Compile/
 ▲   vm_run_refine / vm_run_gd_refine (+ GC glue)     theories/Refine/
L3  OCaml heap words, logical blocks                  theories/Repr/
 ▲   RefinedC: each step_<OP> implements one L3 handler, loop invariant
L4  verification copy of rocq_interp.c                c/src/
```

### One term: from the C loop back to PCUIC

[`slice_theorem_co`](theories/Main/Slice.v) composes four steps. It is
stated at exactly the C loop's postcondition, so the C code is the starting
point, and PCUIC reduction is the end.

1. **L4 → L3: the C code implements the L3 machine.**
   - Each opcode's handler is a C function `step_<OP>`. Its RefinedC
     specification says: if the memory represents an L3 state `σ`, the
     function ends with the memory representing a `σ'` such that
     `handler prog OP σ σ'`, the L3 handler relation of
     [Repr/Model.v](theories/Repr/Model.v). The specification also
     states the effect of the instruction directly (e.g. for `ACC`: the
     accumulator becomes the stack word at the position given by the
     operand), so that it can be read without the rules of `handler`. Six
     instructions with many cases (SWITCH, GRABREC, CLOSUREREC,
     MAKESWITCHBLOCK, PROJ, CLOSURECOFIX) only give the step of the model.
   - The dispatch loop `rocq_interprete_slice`
     ([c/src/vm_loop.c](c/src/vm_loop.c)) keeps the invariant "the memory
     represents a state reached from the initial one". When it returns `r`,
     the run `rtc vm_step_pa σ0 σ1` of the machine with cofixpoints,
     primitive integers and arrays
     ([Repr/ModelParrayStep.v](theories/Repr/ModelParrayStep.v):
     `vm_step_co` of [Repr/ModelCofix.v](theories/Repr/ModelCofix.v) plus
     the handlers of the primitive integer instructions, `handler_i` of
     [Repr/ModelInt63.v](theories/Repr/ModelInt63.v), the adoption of the
     array literals and the calls of the operations on arrays)
     reaches a state `σ1` that is `final` with result `r`. Between handler
     steps, `vm_step_pa` also allows collections. This is the run the main
     theorems take.
   - The loop requires `vm_safe_pa` of the initial state
     ([Repr/ModelParrayStep.v](theories/Repr/ModelParrayStep.v)): every
     reachable state is final or makes a handler step of a verified opcode,
     within the conditions of its C handler (`c_ok_pa`; for a check: its
     arguments are not return addresses, on which the C's `Is_long` test
     would hold; for a call of an operation on arrays: its arguments are on
     the stack, and those it tests are integers or blocks),
     with enough free stack words. This is what makes the `default` case,
     which handles the unverified opcodes, unreachable. The specification
     takes the table of array literals as a ghost parameter `lit` (the
     main theorems take `clit` of the code); its precondition is
     `LoopParray.vm_run_pa`, that is `vm_safe_pa`, and its postcondition
     also gives the run with its ghost capacities (`LoopParray.reach_pa`).
     A run of the machine without cofixpoints `vm_step_full`, the run of
     `slice_theorem_full`, is a run of `vm_step_pa` when it never adopts an
     array literal (`Slice.rtc_vm_step_full_pa`).
   - The memory is described with logical blocks that never move, plus an
     address map. The OCaml runtime (allocation, collections, stack checks)
     is given by trusted specifications in
     [c/src/vm_state.h](c/src/vm_state.h); an allocation that may collect
     changes the address map.

2. **L3 → L2: memory words represent abstract values.**
   - [`repr_val`](theories/Refine/Repr.v) relates heap words to L2 values
     (headers, tags, `Closure_tag`/`Infix_tag`, the accumulator layout,
     tagged integers), and `repr_state` relates whole states.
   - Per handler, [`handler_refine`](theories/Refine/Sim.v) shows that an L3
     step from a state representing an L2 state `s` is matched by the L2
     step from `s`, provided L2 is not stuck there. L2 is deliberately more
     partial than the C code: it gets stuck where the C code does not check
     anything (a SWITCH index out of range, ACC reading a return address),
     and compiled code never reaches those states.
   - Collections are handled once, by the GC glue lemma
     [`gc_glue_vmlay`](theories/Repr/GC.v): under the rooting discipline
     (every pointer used after a collection is in a root), a moving
     collection yields the same logical state under a new address map, with
     dead blocks removed, and still represents the same L2 state.
   - Whole runs: [`vm_run_refine`](theories/Refine/SimExt.v) and
     [`vm_run_gd_refine`](theories/Refine/SimFull.v) match the L3 run with
     an L2 run to a halted state whose accumulator is represented by `r`.

3. **L1 → L2: the compiler is correct.**
   - The compiler model ([Compile/Bytegen.v](theories/Compile/Bytegen.v),
     [Emit.v](theories/Compile/Emit.v)) ports `compile_lam` and the
     peephole optimiser. [`sim`](theories/Compile/Sim.v) is a forward
     simulation in the style of Leroy's ZINC/CompCert proofs: if an L1 term
     evaluates to `v`, its compiled code runs on L2 to a state whose
     accumulator `w` satisfies `vrel v w`.
   - `vrel` relates L1 and L2 values: closures to code pointers with their
     environments, stack and environment slots to variables, and the
     atoms of accumulators to the foreign names the loader puts in the
     global data.
   - [`compile_program_correct_typed`](theories/Compile/SimTyped.v) lifts
     this to whole programs (labels resolved, global data laid out) and
     takes the one premise that typing supplies, that a matched block has
     as many fields as its branch has binders.
   - L2 is deterministic ([`star_halt_det`](theories/Compile/SimProgram.v)),
     so the halted state reached in step 2 is the one reached here, and `r`
     represents `w`.

4. **L1 → L0: evaluation is sound with respect to PCUIC.**
   - [`vm_lambda_otr`](theories/Lambda/OptimizeCorrect.v): the code the VM
     compiles, the translation followed by every optimisation pass, is
     "code for `t`" (`otr`, [Lambda/Otr.v](theories/Lambda/Otr.v)), up to
     reduction of `t`.
   - [`eval_sound_otr`](theories/Lambda/Denote.v): if that code evaluates
     to `v`, then `t` reduces in PCUIC to a term `t'` that `v` denotes.
   - The denotation `v ≈ t'` reads values as terms: a closure denotes an
     abstraction or a partially applied constructor, a block denotes a
     constructor application, and an accumulator denotes a neutral term
     (its atom applied to its arguments; a stuck match or fixpoint for the
     corresponding atoms).
   - `≈` is a relation, not a function, so the proof never has to decompile
     the code inside closures.

### Two terms: the conversion test

The main theorems run the steps above once per side, then compare the two
results the way `vconv.ml` does. The comparison is itself refined from
memory words down to `convSpecη`:

- **Each side** gives an L1 value `vi` read from the result word `ri`:
  `repr_val` takes the word to an L2 value, and `vrel` relates it to `vi`.
- **On words.** [`conv3`](theories/Refine/ConvL3.v) models `vconv.ml` on
  L3 words. It reads values with `whd_val`, and its re-entries into the
  interpreter (applying a closure to fresh variables, running the
  return-type code of a stuck match, running its branches, reducing a
  fixpoint's types) are L3 states run by `vm_step_pa` to `final`, as
  `vm.ml` runs them. It is independent of L1 and L2.
- **From words to L1.** [`conv3_refines_typed`](theories/Main/ConvL3Typed.v)
  shows that `conv3` refines [`conv_val_m`](theories/Main/ConvM.v), the L1
  comparison in which every re-entry is backed by machine runs whose
  results read as the L1 results. It needs the compared values to be
  "ready" (every re-entry has an L1 run), which typing provides
  ([ReadyDefs.v](theories/Main/ReadyDefs.v) and the `Ready*.v` files).
- **At L1.** `conv_val_m` implies [`conv_val`](theories/Lambda/Conv.v), the
  port of `vconv.ml` on L1 values, and
  [`conv_term_sound`](theories/Lambda/Conv.v) shows `conv_val pb` sound with
  respect to `pbηp pb` (`convSpecη` or `cumulSpecη`, with `⇝p*`).
- **What the comparison may assume.** Soundness holds for any relation `R`
  satisfying `vm_inv`: the facts the test relies on about the pairs it
  compares. The instance used by the main theorem is "the two terms have
  eta-convertible types" ([`R_vm`](theories/Lambda/VmInv.v)), the situation
  in which Rocq's kernel runs the VM. Proving `vm_inv` for it needs the
  metatheory of conversion with eta and the rules of the primitive operations, the inversions
  `eta_inv_x` ([Spec/RewMeta.v](theories/Spec/RewMeta.v)), proved in
  [Spec/EtaInvFinal.v](theories/Spec/EtaInvFinal.v) (`eta_inv_x_prim`).
- **Typing extended with the rules of the primitive operations.** A reduct of a well-typed
  term by a primitive operation is in general typed only when the
  cumulativity of typing contains the rule (MetaRocq's does not; the
  counterexample is in [Spec/PrimRed.v](theories/Spec/PrimRed.v)). The
  invariants of the proof (`R_vm`, the typed parts of Denote.v, Conv.v,
  Progress.v and the `Ready*.v` files) therefore use the extended typing
  `typing_x` ([Spec/RewTyping.v](theories/Spec/RewTyping.v)); the main
  theorems keep MetaRocq's typing for the two terms and lift it
  (`typing_typing_x`).
- **Immediates.** As in the VM, a constant constructor and a primitive
  integer are the same kind of L1 value, `Vint (i : int)`
  ([Lambda/Eval.v](theories/Lambda/Eval.v)): the constructor of tag
  `tag` is `Vint (tag_int tag)`, a match reads `int_tag i`, the
  conversion test compares two immediates by equality (`cw_int`). Typing
  tells them apart (`Denote.welltyped_case_not_int`, `Conv.inv_int_ctor`).
  The tags must stay below `2^62` for the round trip through the
  machine's signed immediates (`Sim.imm_of_int_tag_int`). The compiler
  bounds the tags it loads and builds (`is_immed`, `wf_lam`, `wf_sconst`;
  `Sim.vr_block` relates only blocks of such tags) and the number of
  constant branches of a match; the reloc table that the annotation of
  a stuck match holds, which the conversion test reads back, is bounded
  by the checks on the code of that match (its numbers of branches and
  the arities of its branches, `ConvL3Read.rtbl_fits_brs`). Where no
  compiled code gives the bound (the tags of the constructors of `Σ`
  that L1 evaluation uses: `Denote.ctor_info_int_tag`), it comes from the
  hypothesis `Denote.ctors_bounded Σ`: every inductive type has fewer
  than `2^62` constructors. The machine has the same immediates, `Vint (i : int)`
  ([Machine/Values.v](theories/Machine/Values.v)); the memory model reads
  them as the C does, as signed words (`PrimInt.imm_of_int`, `Long_val`).
  The extra-argument count of a return frame is kept exactly on the
  machine's stack (`SExtra`), as control data, and in the block where
  MAKESWITCHBLOCK copies a stuck match's stack (`Vextra`, the word
  `WInt n`; the machine does not compute on it). GRABREC reads the number
  of functions of a block of fixpoints back from an info word that
  `vmemitcodes` writes as a 32-bit operand: the compiler's side
  conditions bound it below `2^31` (`wf_lam`, `Sim.wf_fix_size`), as
  they bound the index of a projection (the operand of PROJ), so that
  both read back from their immediates; the level of a function slot of
  `mk_fix_body`'s copy is the operand of its MAKEACCU, a 32-bit word of
  the code (`Sim.slots_code`, `Sim.ar_relkey`).

### The checks on what is compiled

Rocq's compiler refuses some programs (it raises an error or an
assertion fails) and silently truncates some others (`out_int` keeps the
low 32 bits of an operand, `vmemitcodes.ml:322-323`; `rocq_makeaccu`
casts its operand to a 32-bit code word, `rocq_fix_code.c:75`). The
proofs do not model a complete compiler: every bound they need on what
is compiled is a decidable check, which a run of the VM on a given
program passes, and whose success is a hypothesis of the main theorems.
Where Rocq truncates, the check states that the operand fits. These
are all the checks, in two passes: on the lambda code (before
compilation) and on the emitted code (after).

| Bound | Check | Rocq |
|---|---|---|
| a variable is in scope | `SimCompile.wf_lam` (`Lrel`) | by construction |
| the tag of a constant constructor, a block's tag `tag - 245` (nested block) are immediates | `wf_lam` (`Lint`, `Lmakeblock`), `SimCompile.wf_sconst` | `Vmemitcodes.is_immed`, `vmemitcodes.ml:510-513`; `check_compilable_ind`, `vmerrors.ml:25-26, 35-37`, `genlambda.ml:626` |
| a match has fewer than `2^24` constant constructors, and fewer than `2^24` constructors with arguments of tag 245 or more | `wf_lam` (`Lcase`) | the assertion of SWITCH, `vmemitcodes.ml:523-526`; `check_compilable_ind` |
| the arity of a constructor with arguments, plus one, fits a 32-bit operand | `wf_lam` (`Lcase`) | PUSHFIELDS, `out_int`, `vmemitcodes.ml:533-534` (silent truncation) |
| a block of fixpoints has fewer than `2^31` functions | `wf_lam` (`Lfix`) | CLOSUREREC, `out_int`, `vmemitcodes.ml:493` (silent truncation) |
| a projection index is below `2^31` | `wf_lam` (`Lproj`) | PROJ, `out_int`, `vmemitcodes.ml:541` (silent truncation) |
| a primitive operation has exactly its arity | `wf_lam` (`Lprim`) | by construction, `genlambda.ml:577` (`lambda_of_prim`) |
| in the body of a universe-polymorphic constant with `nu` variables, the universe variables of sorts and of the instances of constants and inductive types are below `nu`; in the program and the bodies of monomorphic constants (`Global` mode) there is no condition: their universe variables, those of the context of the comparison, are compiled as constants, as `Vconv` compiles the two terms (`~uinstance:Global`, `vmbytegen.ml`) | `wf_lamM md` (`Lsort`, `Lind`, `Lconst`): `wf_lam` in `Global` mode, `wf_lamM (Bound nu)` for the body of a polymorphic constant under its leading abstractions (`SimCompile.link_ok`) | none: a restriction of the proofs, not a bound of Rocq |
| the branches of a match are in the shape of the compiler | `StaticSyn.wf_branches`, `kok` (SWITCH sizes) | by construction (`vmbytegen.ml`); the SWITCH assertion, `vmemitcodes.ml:523-526` |
| every word of the emitted code is a 32-bit integer (every `out_int` operand fits: GRAB, GRABREC, MAKEBLOCK, APPLY, ...; the operand of the MAKEACCU of a function slot) | `Slice.prog_int32` (`side_ok`) | `out_int`, `vmemitcodes.ml:322-323`; `rocq_fix_code.c:75` (silent truncation) |
| every word of the emitted code is below `2^29` in absolute value (the C's `int` arithmetic on operands: numbers of free variables, arguments, stack slots, label offsets, SWITCH sizes) | `Boundary.prog_small` | none: the C's `int` sums of operands would overflow (`rocq_interp.c`) |
| enough stack at every instruction; the pending arguments are on the stack; the code is linked | `StackCheck.stack_ok`, `Pending.depth_ok`, `Static.link_wf` | none: properties of the code `vmbytegen.ml` produces (`ensure_stack_capacity`, `vmbytegen.ml:187-192`) |

The bounds of `wf_lam` give those the proofs read back from immediates:
the number of functions of a block in GRABREC's info word
(`Sim.wf_fix_size`), the index of a stuck projection (`Sim.ar_proj`), the
level of a function slot (`Sim.slots_code`, from `prog_int32`), and the
tags and arities of the reloc table of a stuck match
(`ConvL3Reentry.arel_switch_wf`, `ConvL3Read.rtbl_fits_brs`): the
branches of a match are those of its reloc table (`ConvL3Read.rtbl_brs`,
`ConvL3Typed.sw_typed_rtbl_brs`).

#### Stuck matches and fixpoints are compared differently

Both comparisons go under binders by running code again on fresh variables,
but they need different code to do so. `k` is the level of the comparison,
the number of variables already in scope.

| | Stuck match (`Zswitch`) | Fixpoint (`Vfix`, `Zfix`) |
|---|---|---|
| Where it occurs | a match blocked on an accumulator, in the accumulator's stack | a fixpoint that is not fully applied, or blocked on its recursive argument (in the accumulator's stack) |
| First check | the same table of constructors (`check_switch`) | the same function of the block, number of functions and recursive arguments (`check_fix`) |
| Types | the return type, run on the stack that the match saved (`type_of_switch`), compared at `k` | the type of each function of the block (`reduce_fix`), compared at `k` |
| Bodies | each branch, run on its constructor applied to fresh variables (`branch_of_switch`), compared at `k + arity` | each function, in a copy of the block where the functions themselves are the fresh variables `k`, …, `k + n - 1` (`mk_fix_body`), compared at `k + n` by `conv_fun`, which applies both to fresh arguments |
| Code allocated outside the program | the return code of a branch: `stop` in tail position, otherwise `popstop_code n` (`POP n; STOP`), with `n` the size of the saved stack | the code of the functions of the copy: `MAKEACCU (k + j)` for function `j` (`relaccu_code`) |
| What bounds it | the program: `n` is an operand of its `MAKESWITCHBLOCK` | the comparison: `k` grows with the binders it goes under |
| In our model | at the end of the code image, for every `n` the program can need (`Emit.popstop_frags`) | at the end of the code image, for the levels below `ge_makeaccu ge`, a number that the user of the theorem chooses (`Emit.makeaccu_frags`) |

The VM and the model differ in two ways here:

- **One code memory.** The VM allocates both kinds of code on demand, outside
  any program (`rocq_makeaccu` builds a code block for the level asked).
  The model has a single code memory, so `conv3` takes them at positions
  that each side gives in its code image (`sd_popstop`, `sd_makeaccu`;
  `popstop_at`, `makeaccu_at`), and `compile_program` puts them there, at
  `Emit.popstop_pos` and `Emit.makeaccu_pos`
  ([Main/Popstop.v](theories/Main/Popstop.v): `popstop_pos_at`,
  `makeaccu_pos_at`). A comparison is finite, so some `ge_makeaccu` is large
  enough for it; a number too small leaves the hypothesis `Hconv` of the
  theorem without a proof, it does not make the theorem wrong.
- **Physical equality.** `conv_fix` answers yes at once when both sides are
  the same fixpoint in memory (`f1 == f2`), and `conv_val` does the same for
  any two values. `conv3` has no such shortcut, because its two sides are
  separate heaps. It always compares the bodies of two fixpoints, so even a
  fixpoint compared with itself needs the `MAKEACCU` code.

### Discharging the remaining hypotheses

The composition above leaves two hypotheses that the main theorem does not
take as assumptions.

- **The C loop's precondition.** It follows from L2 safety:
  - [`vm_safe_pi_of_l2`](theories/Refine/SimInt63.v) derives `vm_safe_pi`
    (with [Refine/SimInt63Ret.v](theories/Refine/SimInt63Ret.v): the
    arguments of a check are not return addresses, since no L1 value is
    related to one, `Compile/Sim.v`'s `vrel_not_retaddr`, carried to the
    runs by `Dyn.dyn`),
    [`vm_safe_co_of_l2`](theories/Refine/SafeCofix.v) `vm_safe_co`
    (and [`vm_safe_full_of_l2`](theories/Refine/Safe.v) `vm_safe_full`, for
    runs that meet no cofixpoint instruction) from the fact that every
    reachable L2 state can step, which the compiler simulation gives for
    compiled well-typed terms.
  - What L2 safety does not give comes from two static analyses of the
    compiled code, instruction boundaries
    ([Machine/CodeBound.v](theories/Machine/CodeBound.v),
    [Compile/Static.v](theories/Compile/Static.v)) and stack capacity
    ([Machine/StackCheck.v](theories/Machine/StackCheck.v)), and from the
    compiler simulation, which shows that the arguments counted by
    `rocq_extra_args` are on the stack
    ([`compile_program_pending`](theories/Compile/SimProgram.v)). The
    boundaries and the arguments are proved for every compiled program; the
    stack capacity is checked on each program.
  - Stack capacity is a ghost value that the VM's stack checks raise
    ([Machine/Capacity.v](theories/Machine/Capacity.v)), matching the C
    code, which reallocates the stack
    ([Repr/StackRealloc.v](theories/Repr/StackRealloc.v)).
  - [`vm_safe_pa_of_l2`](theories/Refine/SafeParray.v) carries it to
    `vm_safe_pa`, given the adoption invariant
    ([`AdoptInv.adopt_inv_run`](theories/Refine/AdoptInv.v), from the
    computed check `ProgCheck.lit_check`).
  - [`side_pre_pi`](theories/Main/Main.v) and
    [`vm_safe_pi_compiled`](theories/Main/SliceSafe.v) state the result
    for the programs of the main theorem. For a concrete program,
    [`vm_safe_check`](theories/Main/VmSafe.v) computes the checks they ask
    for ([Refine/ProgCheck.v](theories/Refine/ProgCheck.v)).
- **L1 termination.** The forward simulation needs an L1 evaluation to
  start from, but the theorem only knows that the C run returned.
  - The converse simulation
    [`compile_program_terminates`](theories/Compile/SimBack.v) shows that if
    the L2 run of the compiled code halts and the L1 evaluation does not go
    wrong, then the term evaluates. It reuses the forward simulation and L2
    determinism rather than inverting the compiler.
  - L1 progress [`vm_not_wrong`](theories/Compile/Progress.v) shows that
    the code of a well-typed term does not go wrong.
  - The conversion's re-entries are discharged the same way
    ([Main/HaltingTyped.v](theories/Main/HaltingTyped.v),
    [Main/MainL3Typed.v](theories/Main/MainL3Typed.v)).

### How the hypotheses of the main theorem are validated

The hypotheses of [Main/Top.v](theories/Main/Top.v) raise two questions that
its proof does not answer: can they all hold for a real program, and do they
describe what Rocq really does?

**They can all hold.** Hypotheses that no program satisfies would make the
theorem empty. Six tests apply the theorem to programs quoted by MetaRocq.
Three of them, in [Test/TopApplicable.v](theories/Test/TopApplicable.v),
apply `vm_conv_sound_same_type` to closed terms, for conversion:

- `Ring.ring_sound`: code of Rocq's standard library, the normalisation and
  comparison of two polynomials that the `ring` tactic runs, against `true`;
- `Fix.fix_sound`: two constants whose values are different fixpoints on
  `nat`, `S (f p)` against `1 + g p` in their recursive case. They are
  compared without being applied, so the test goes under their binders: it
  runs their bodies and the branches of the stuck matches, with `MAKEACCU`
  as the code of the recursive functions;
- `FourColor.cf001_sound`: the reducibility check of one configuration of
  the Four Color Theorem, against `true`. It links 176 constants. Their
  definitions are copied from that development and from MathComp into one
  file, [Test/Cf001.v](theories/Test/Cf001.v).
  Opaque proofs are quoted without their bodies, as the VM does not look
  into them.

The fourth, in [Test/TypesApplicable.v](theories/Test/TypesApplicable.v),
applies `vm_conv_sound` to two types, for cumulativity, in a context with
two variables `P : nat -> Set` and `n : nat`:

- `types_sound`: `P (2 + n) -> P (n + 2) -> Set` is below
  `P (S (S n)) -> P (n + (1 + 1)) -> Type@{u}`. The VM computes `2 + n`.
  `n + 2` is stuck on `n`, so the test compares two blocked fixpoints. The
  variables are accumulators in both results, and the test compares their
  levels. The types are not convertible (`types_not_conv`), because of the
  sorts: the test for conversion answers no.

The fifth, in [Test/UnivApplicable.v](theories/Test/UnivApplicable.v),
applies both theorems to a program with universe-polymorphic constants over
`nat`, used at the closed instances of two global levels `w`, `w'` and of
`Set`:

- `Univ.val_sound`: `twice@{w} nat S (swap@{Set w} nat S (pid@{Set} nat O))`
  against `4`. The body of `swap` calls `twice` and `pid` at its own second
  universe variable, and runs `SUBSTINSTANCE` for them;
- `Univ.A_sound`, `Univ.T_sound`: the axiom `pA@{w}` against itself, and
  `pT@{w}`, whose value is the sort `Type@{u}` of the body of `pT` at the
  instance `w`, against `Type@{w}`. The test compares the instances of
  polymorphic constants (`ConvL3Run.conv3_run_inst`) and answers no for
  `pA@{w}` against `pA@{Set}` and `pA@{w'}`. The decoder reads the global
  levels listed in `us` (`VmCheck.genv`, `VmCheck.dec`): two levels that it
  does not list have the same word, and the test is then stuck on `pA@{w}`
  against `pA@{w'}` (`Univ.NoLevels`).

  Its environment is quoted from a term that uses the seven constants, not
  from a tuple: a tuple brings the template-polymorphic `prod`, whose levels
  the quoted environment does not declare, and `wf Σ` would be false
  (`WfCheck.UnivTuple`).

  [Test/UnivVarApplicable.v](theories/Test/UnivVarApplicable.v) compares
  terms with universe variables, as for the two sides of a polymorphic
  definition: the same environment, with a universe context `Σv.2` of two
  variables. In the main program the variables are constants (`Global`
  mode). `UnivVar.A_sound`: `pA@{Var 0}` against itself; `UnivVar.T_sound`:
  `pT@{Var 0}` against `Type@{Var 0}`; the test answers no for
  `pA@{Var 0}` against `pA@{Var 1}`. `wf Σv` is `wf` of the environment of
  `Univ`.

The last, in [Test/PolyIndApplicable.v](theories/Test/PolyIndApplicable.v),
applies both theorems to a program with non-cumulative universe-polymorphic
inductive types, the list `plist@{u}` and the record `pbox@{u}` with a
primitive projection, and polymorphic functions over them (a fixpoint
`plen`, a match `phd`, `pfrom`, which builds a `pbox` of a `plist`, and the
type `PL@{u v} A := plist@{v} A`), used at the instances `w`, `w'` and `Set`:

- `PolyInd.val_sound`:
  `(phd@{w} 0 (pfrom@{Set w} nat (plen@{Set} [7; 8]))).(unbox)` against `2`;
- `PolyInd.partial_sound`: the partially applied `plist@{w}` against
  `PL@{Set w}`, both of type `Type@{w} -> Type@{w}`;
- `PolyInd.I_sound`, `PolyInd.PL_sound`: `plist@{w} nat` against itself,
  and `PL@{Set w} nat`, whose body runs `SUBSTINSTANCE`, against
  `plist@{w} nat`. The test compares the instances of polymorphic inductive
  types (the argument `ipoly` of `ConvL3Run.conv3_run_inst`) and answers no
  for `plist@{w} nat` against `plist@{w'} nat` and `plist@{Set} nat`.

  `PolyInd.Cumul` shows that `noncumul_check` rejects an environment with a
  cumulative inductive type.

| Hypothesis | In all tests |
|---|---|
| Translation to lambda code and its side conditions (`vr_trans`, `vr_wf`) | computed |
| The initial memory holds the program (`vr_load`) | a heap is constructed and proved right ([Refine/Load.v](theories/Refine/Load.v)), after computed checks. In `types_sound` the machine environment holds the two variables (`VmCheck.fv_env`) |
| The slot of each constant holds the value of its body (`vr_side`) | computed by a loader, then accepted by a proved checker ([Compile/Link.v](theories/Compile/Link.v)) |
| The code has `ACCUMULATE`, `STOP` and `POP n; STOP`, and names are decoded correctly (`vr_side`) | proved for any program ([Main/Popstop.v](theories/Main/Popstop.v), [Main/VmCheck.v](theories/Main/VmCheck.v)) |
| The code is compiled in `Global` mode (`vr_mode`) | by construction: the linked environment is in this mode (`Link.link_env`) |
| The VM returns (`vr_run`, `vr_final`) | computed, by running the abstract machine (`Ring`, `FourColor`) or the memory model (`Fix`, `types_sound`, `Univ`, `PolyInd`, [Refine/Exec.v](theories/Refine/Exec.v)) |
| The conversion test accepts the two results (`Hconv`) | proved: both results are `true` (`Ring`, `FourColor`); computed by a checker proved sound (`Fix`, `types_sound`, `Univ`, `PolyInd`, [Test/ConvL3Run.v](theories/Test/ConvL3Run.v)) |
| `masks_ok`, `ctors_bounded`, `noncumul_inds`, the tables of constructors (`Hrtbl1`, `Hrtbl2`) | proved or computed |
| `prim_consts_wf Σ`, `prim_table_wf Σ` | computed on the environments as MetaRocq quotes them: they register the primitive types but do not declare them (`VmCheck.prims_undeclared_ok`); the table `no_prims` has no operation (`PrimRed.no_prims_wf`) |
| Both terms, or both types, are well typed | follows from `wf Σ` |
| `wf Σ` | **assumed**: MetaRocq takes the guard condition as an axiom, so it cannot be proved for an environment with fixpoints. The environments of `Fix` and `FourColor` have `Set` in place of their universe levels ([Test/SetUniv.v](theories/Test/SetUniv.v)). All six are tested ([Test/WfCheck.v](theories/Test/WfCheck.v)) |
| `rew_guard prim_rules` | **assumed** (see [What is trusted](#what-is-trusted)) |

**They describe what Rocq does.** The compiler and the conversion test are
compared with Rocq's own on test terms
([How the trusted parts are tested](#how-the-trusted-parts-are-tested)). For
the C code, RefinedC proves that if the interpreter is called in a state that
satisfies its precondition and returns, the run that `vr_run` and `vr_final`
assume exists. The precondition, `vm_safe_pa`, holds of the twenty-one programs
of these tests:
[Test/SafeApplicable.v](theories/Test/SafeApplicable.v) proves it on the
loaded states from which their runs start (`Ring.safe1`, `Ring.safe2`, and the
same for `Fix`, `FourColor` and `Types`; `Univ.safe_v`, `Univ.safe_4`,
`Univ.safe_A`, `Univ.safe_T`, `Univ.safe_W`; `PolyInd.safe_v` and seven
others, one for each program of PolyIndApplicable.v), by `vm_safe_check` and
`vm_safe_check_open`. It assumes `wf Σ` and `rew_guard prim_rules`. The
re-entries of the conversion test of `Fix`, `types_sound` and
`PolyInd.partial_sound` start from states that satisfy it too
([Test/ReentrySafeApplicable.v](theories/Test/ReentrySafeApplicable.v),
`vm_conv_safe_check` and `vm_conv_safe_check_open`).

**What this does not show:**

- `wf Σ` is tested, not proved. As MetaRocq quotes them, the environments of
  `Fix` and `FourColor` are not well formed: template-polymorphic types such
  as `list` are quoted as monomorphic ones, and some universe levels are not
  declared. The tests use `Set` in place of the levels
  ([Test/SetUniv.v](theories/Test/SetUniv.v)).
  [Test/WfCheck.v](theories/Test/WfCheck.v) sends the declarations of the
  six environments (`Ring`, `Fix`, `FourColor`, `Types`, `Univ`, `PolyInd`; those of
  SafeApplicable.v are the same) back to Rocq's kernel, which accepts them
  all. The polymorphic constants of `Univ` are declared in a section whose
  universes stand for their levels, and quoted back: the kernel gives them
  the same type, body and universe context, up to the names of the levels.
  The polymorphic inductive types of `PolyInd` are declared as they are:
  quoted back, they have the same universe context, up to the names of the
  levels, and no variance.
  This trusts the quoting of MetaRocq, and that its typing rules agree with
  those of the kernel. The main theorem does not apply directly to the quoted
  environment of a program that has this problem.
- No test has a cofixpoint, a local definition in the context, or a pair of
  sorts other than equal sorts and `Set` below a `Type`.
- Arrays: [Test/ParraySound.v](theories/Test/ParraySound.v) applies
  `vm_conv_sound_same_type` (`Arrays.b12_sound`, `b13_sound`) and
  `vm_safe_check` (`safe_b1`, `safe_b2`, `safe_b3`) to programs with array
  literals, with the table of the six operations on arrays. On the
  environment exactly as MetaRocq quotes it, no array literal is typable:
  `type_Prim` requires `primitive_invariants`, which compares the universe
  context of `array` with `array_uctx = ([nAnon], ∅)`, and the quoted
  `array` (and its operations) have a named universe binder, `u`. The test
  anonymises that binder (`SetUniv.anon_univs`); WfCheck.v checks that the
  kernel accepts the result. Its `prim_consts_wf` and `prim_table_wf` are
  proved from the declarations of `int`, `array` and the operations
  (`VmCheck.prims_undeclared` applies only to an environment that declares
  no primitive type). Those literals are built by MAKEBLOCK and adopted
  by the machine. [Test/ParrayOpsSound.v](theories/Test/ParrayOpsSound.v)
  applies the same theorems to programs that call the OCaml functions of
  the operations: a literal of values (a blob, then a call of `copy`),
  `get`, `set`, `make`, `length` and `default` (`Ops.blob_sound`,
  `get_sound`, `set_sound`, `make_sound`, `length_sound`,
  `default_sound`; `safe_blob` and the others), and `get a 0` stuck on a
  variable (`ran_stuck`, `safe_stuck`, by `vm_ran_check_open` and
  `vm_safe_check_open`). Their runs are computed by `Load.run_check`,
  which checks at each call the arguments that the handler tests
  (`Load.ccall_okb`). `Exec.exec_run` runs the calls and the adoption of
  the literals as well (`Ops.exec_runs`; `exec_blob`, `exec_mk` by
  `vm_ran_exec`); the tests compare only results that are data
  (`conv_plain`), not by the conversion test computed on the final memory
  states (Test/ConvL3Run.v).
  `VmSafeConv.vm_conv_safe_check` applies to the programs with literals
  (`Arrays.b12_reentries_safe`, `b13_reentries_safe`).
  [Test/ParrayApplicable.v](theories/Test/ParrayApplicable.v) runs the
  computed checks of the theorems on programs with literals and the six
  operations, and the machine on them; the differential tests compare the
  compiler and the conversion test on arrays with Rocq's.
- The loader is not compared with the real one. The values it loads are
  proved right in the model, but no test compares them with the global data
  of a running VM.
- The re-entries of the conversion test are covered by a separate theorem,
  not by the main one: `Hconv` takes the runs of the re-entries (applying a
  closure to fresh variables, running the type and the branches of a stuck
  match, the types and the bodies of fixpoints through the fragments
  `MAKEACCU n`, cofixpoints) as given. `VmSafeConv.vm_conv_safe_check_open`
  ([Main/VmSafeConv.v](theories/Main/VmSafeConv.v); `vm_conv_safe_check` for
  closed terms) proves that each of them starts from a state that satisfies
  the precondition of the C loop: under the hypotheses of
  `VmSafe.vm_safe_check_open` on both sides (typing, the checks of the
  linker, of the loader and of the code, the run), `Hconv` gives a derivation
  `conv3_with run3_safe` of the same comparison, whose every run is a run of
  the machine from a state satisfying `vm_safe_pa`, for every stack capacity
  that leaves 256 free words (`ConvL3Pre.run3_pre`). It needs, on each side,
  one more computed check, `ProgCheck.reentry_check` on the instruction
  boundaries of the image (`Static.image_bounds`) and the positions of its
  `MAKEACCU n` fragments (`Emit.makeaccu_bounds`) for an atom table of `na`
  entries, with `na ≤ N`, the number of entries that the loader lays out
  (`Load.load_mem`), and two checks on the array literals of the code:
  `ProgCheck.lit_check` and `ProgCheck.reentry_lit_check`, which says that the
  positions where the test enters the code without reading them in a value
  (`VmSafeConv.reentry_lit_pos`: the labels of the image, the fragments,
  `accumulate`, `stop`, `POP n; STOP`) are instruction starts of the
  sequential decoding, not inside the sequence of a literal; the code
  pointers read in the values compared stay such positions along the runs
  (`LitBound.lit_vals_star`). [Test/ReentrySafeApplicable.v](theories/Test/ReentrySafeApplicable.v)
  applies it to `Fix`, `Types` and `PolyInd.partial_sound`, with the
  hypotheses `wf Σ` and `rew_guard prim_rules` only. Known limits:
  - The fragments `MAKEACCU n` read the entry `n` of the atom table, so
    `na` must be at least `ge_makeaccu` (40 on `Fix`, 0 on `Ring` and
    `FourColor`, whose images have no fragment). Rocq grows the table when it
    builds the code of a larger level (vmvalues.ml:545-556); the model lays
    out a table of fixed length `N`, so a `ge_makeaccu` above Rocq's
    initial size (40) needs a larger `N` than Rocq's initial table.
  - The model of a cofixpoint unfolding (`Sim.cofix_unfold`) lets a cell
    applied to more arguments than its body abstracts keep the memo of its
    saturated prefix, as the VM's `ACCUMULATE` does when the test
    η-expands an evaluated cofixpoint (vm.ml:176-179).

## Files by layer

Every directory of the development has a `README.md` with one line per file.

| Layer | Directory |
|---|---|
| Generic lemmas on lists and integers, shared by all layers | [theories/Util/](theories/Util/README.md) |
| L0: specification extensions | [theories/Spec/](theories/Spec/README.md) |
| L1: λ-IR, accumulator semantics, conversion | [theories/Lambda/](theories/Lambda/README.md) |
| L2: abstract machine | [theories/Machine/](theories/Machine/README.md) |
| L1 → L2: compiler and its correctness | [theories/Compile/](theories/Compile/README.md) |
| L3: memory-level model, RefinedC types and rules | [theories/Repr/](theories/Repr/README.md) |
| L3 → L2: refinement | [theories/Refine/](theories/Refine/README.md) |
| Composition and main theorems | [theories/Main/](theories/Main/README.md) |
| Executable checkers for testing | [theories/Test/](theories/Test/README.md) |
| L4: RefinedC's generated proofs | [c/src/proofs/vm_loop/](c/src/proofs/vm_loop/README.md), [vm_slice/](c/src/proofs/vm_slice/README.md), [vm_ext/](c/src/proofs/vm_ext/README.md), [vm_fix/](c/src/proofs/vm_fix/README.md), [vm_cofix/](c/src/proofs/vm_cofix/README.md), [vm_force/](c/src/proofs/vm_force/README.md), [vm_int63/](c/src/proofs/vm_int63/README.md), [vm_parray/](c/src/proofs/vm_parray/README.md) |
| Differential tests and benchmarks | [tools/difftest/conv/](tools/difftest/conv/README.md), [conv3/](tools/difftest/conv3/README.md), [corpus/](tools/difftest/corpus/README.md), [model/](tools/difftest/model/README.md), [upstream/](tools/difftest/upstream/README.md), [tools/vmbuild/bench/](tools/vmbuild/bench/README.md), [tools/vmcompiler/](tools/vmcompiler/README.md) (the Rocq build with the extracted compiler), [nat/](tools/vmcompiler/nat/README.md) |

Primitive arrays go through every layer; the main files:

| Layer | Files |
|---|---|
| L0 | [Spec/ArrOps.v](theories/Spec/ArrOps.v) (the logical arrays and the six operations, `arr_eval`), [Spec/PrimRed.v](theories/Spec/PrimRed.v) (their rules, `arr_step`) |
| L1 | [Lambda/Syntax.v](theories/Lambda/Syntax.v) (`Lparray`, `Lcamlprim`), [Lambda/Translate.v](theories/Lambda/Translate.v), [Lambda/Eval.v](theories/Lambda/Eval.v), [Lambda/Conv.v](theories/Lambda/Conv.v) (`cw_array`, `inv_array`) |
| L2 and the compiler | [Machine/PrimArray.v](theories/Machine/PrimArray.v) (`Icamlcall`, `arr_exec`), [Machine/Machine.v](theories/Machine/Machine.v) (`Imkparray`, the table `clit`), [Compile/Bytegen.v](theories/Compile/Bytegen.v) |
| L3 | [Repr/ModelParray.v](theories/Repr/ModelParray.v) (the trusted resources), [Repr/ModelParrayStep.v](theories/Repr/ModelParrayStep.v) (`vm_step_pa`, `vm_safe_pa`), [Repr/LoopParray.v](theories/Repr/LoopParray.v) (the loop against `vm_safe_pa`) |
| L3 → L2 | [Refine/SimParray.v](theories/Refine/SimParray.v), [Refine/SafeParray.v](theories/Refine/SafeParray.v), [Refine/AdoptInv.v](theories/Refine/AdoptInv.v) (the adoption invariant, `adopt_inv_run`, `load_mem_wf_ptrs`), [Refine/LitBound.v](theories/Refine/LitBound.v) (instruction starts of a code with literals), [Refine/ProgCheck.v](theories/Refine/ProgCheck.v) (`lit_check`, `reentry_lit_check`) |
| L4 | [c/src/vm_parray.c](c/src/vm_parray.c), [c/src/proofs/vm_parray/](c/src/proofs/vm_parray/README.md) |
| Tests | [Test/ArrOpsTest.v](theories/Test/ArrOpsTest.v) (`ArrOps` against Rocq's `PArray`), [Test/ParrayApplicable.v](theories/Test/ParrayApplicable.v) (the computed checks of the main theorems on programs with arrays) |

### L4: the C code (`c/`)

| File | Contents |
|---|---|
| [c/src/vm_loop.c](c/src/vm_loop.c) | The dispatch loop `rocq_interprete_slice` and its specification, and the functions `dispatch_*` that select the handler of an opcode |
| [c/src/vm_slice.c](c/src/vm_slice.c), [vm_slice.h](c/src/vm_slice.h) | The first handlers verified (`step_<OP>` for ACC*, PUSH, APPLY*, GRAB, RETURN, CLOSURE, MAKEBLOCK*, SWITCH, ACCUMULATE, STOP) |
| [c/src/vm_ext.c](c/src/vm_ext.c), [vm_ext.h](c/src/vm_ext.h) | The other handlers (stack, environment, applications, blocks, MAKEACCU, …) and the parts of MAKESWITCHBLOCK and PROJ without cofixpoints |
| [c/src/vm_fix.c](c/src/vm_fix.c), [vm_fix.h](c/src/vm_fix.h) | Fixpoints: CLOSUREREC, GRABREC, OFFSETCLOSURE* |
| [c/src/vm_cofix.c](c/src/vm_cofix.c), [vm_cofix.h](c/src/vm_cofix.h) | Cofixpoints: CLOSURECOFIX, SETFIELD |
| [c/src/vm_force.c](c/src/vm_force.c), [vm_force.h](c/src/vm_force.h) | MAKESWITCHBLOCK and PROJ, which may force a cofixpoint: their handlers and their cofixpoint cases |
| [c/src/vm_int63.c](c/src/vm_int63.c), [vm_int63.h](c/src/vm_int63.h) | Operations on primitive integers: CHECK<OP>INT63, verified against `ModelInt63.handler_i` |
| [c/src/vm_parray.c](c/src/vm_parray.c), [vm_parray.h](c/src/vm_parray.h) | Operations on primitive arrays: CHECKCAMLCALL1, CHECKCAMLCALL2, CHECKCAMLCALL2_1 and CHECKCAMLCALL3_1, verified against `RulesParraySpec.ccall_step` (the test of the arguments, the jump to the fallback code, the call of the OCaml function); CHECKCAMLCALL3 (strings) is not verified |
| [c/src/vm_state.h](c/src/vm_state.h), [vm_runtime.h](c/src/vm_runtime.h) | Trusted specifications of the OCaml runtime: allocation, GC, stack checks, the callbacks of SUBSTINSTANCE and of the operations on arrays (`rocq_caml_call{1,2,3}_vm`) |
| `c/src/proofs/{vm_loop,vm_slice,vm_ext,vm_fix,vm_cofix,vm_force,vm_int63,vm_parray}/` | RefinedC's generated proofs, one `generated_proof_<function>.v` per C function (`generated_proof_rocq_interprete_slice.v` is the loop) |
| [c/DISCREPANCIES.md](c/DISCREPANCIES.md) | Every difference from upstream `kernel/byterun`, with a justification (part of the trusted base) |

## What is trusted

The theorems are proved in Rocq, but they connect to the running VM through
models and specifications that are not themselves proved. This section lists
them; the next one says how each is tested.

- **The OCaml side of the VM is modelled, not verified.** The bytecode
  compiler (`vmbytegen.ml`, `vmemitcodes.ml`, `genlambda.ml`) and the
  conversion test with its re-entries into the interpreter (`vconv.ml`,
  `vm.ml`) are ported to Rocq by hand, and the theorems are about the ports.
  They assume that the OCaml code computes what the ports compute. The ports
  follow the OCaml code closely, function by function, to make this easy to
  check by reading, and they are tested against the real code.
  - The heap from which the conversion test re-enters the interpreter
    (applying a closure to fresh variables, building the argument of a
    branch, the copies of a block of fixpoints or cofixpoints,
    [Refine/ConvL3.v](theories/Refine/ConvL3.v)) extends the heap of the
    compared values with blocks that the model does not all name; it is
    assumed to have no dangling pointer (`GC.heap_ptrs`: the fields of its
    blocks point to its blocks), as every heap of OCaml, the same
    assumption as the model of the collector (`GC.wf_ptrs`). It is a
    premise of the five rules of ConvL3.v that build a heap for a
    re-entry (the application of a closure to fresh variables, the
    argument of a branch, for a tag below 245 and above, the copies of a
    block of fixpoints and of a block of cofixpoints). The safety of the re-entries needs
    it: the machine adopts the array literals of the code, whose blocks
    must then be referenced by the accumulator only. The executable checker
    of `conv3` ([Test/ConvL3Check.v](theories/Test/ConvL3Check.v)) checks
    it on each concrete heap (`GC.heap_ptrsb`); the word-level
    differential test assumes it of OCaml's heap and does not test it
    ([tools/difftest/conv3/README.md](tools/difftest/conv3/README.md),
    `so_ptrs`).
  - For the same reason, the precondition of the C loop is proved for
    compiled programs from an initial state whose heap has no dangling
    pointer (`Hptrs : GC.wf_ptrs σ0 (ir_list gdp)`, a hypothesis of
    `vm_safe_pi_compiled` and `side_pre_pi` on their arbitrary initial
    state, the same assumption as the model of the collector); the
    theorems that start from the state built by the loader prove it
    (`AdoptInv.load_mem_wf_ptrs`).
- **The OCaml runtime is specified, not verified.**
  - The functions the interpreter calls (`rocq_alloc_small`, `caml_alloc_shr`,
    `caml_initialize`, `caml_modify`, `rocq_check_stack`, `rocq_ensure_stack`,
    `rocq_subst_instance_vm`, and `rocq_caml_call{1,2,3}_vm` for the
    operations on arrays, below) have trusted RefinedC specifications in
    [c/src/vm_state.h](c/src/vm_state.h). `caml_modify`, the write of a field
    of a block (CLOSURECOFIX and SETFIELD), is specified as a plain
    assignment: the generational collector (its remembered set) is not
    modelled. `rocq_subst_instance_vm`, the OCaml callback of SUBSTINSTANCE
    (`UVars.subst_instance_instance`), is specified on the OCaml layout of
    universe instances ([Repr/ModelInst.v](theories/Repr/ModelInst.v),
    `subst_result`); an out-of-range universe variable, on which OCaml raises
    an exception, is excluded by its precondition. That precondition is met
    on the programs the theorems cover: the loop's precondition
    `ModelParrayStep.vm_safe_pa` (`VmSafe.vm_ran_safe_open`, `Main.side_pre_pi`)
    gives a step of SUBSTINSTANCE at every reachable state
    (`LoopInt63.safe_step_u`), and the machine takes it on compiled code
    (`Sim.compile_instance_run`, `Sim.subst_inst_levels_val`), whose
    universe variables are below the length `nu` of the current instance
    (`wf_lamM (Bound nu)`, `Sim.mode_ok`).
  - **Primitive arrays.** `kernel/parray.ml` is not modelled: its arrays
    and its six operations are trusted through a logical specification,
    stated in one place, [Repr/ModelParray.v](theories/Repr/ModelParray.v),
    and in the specifications of the callbacks in
    [c/src/vm_state.h](c/src/vm_state.h).
    - Two opaque predicates of the memory model. `parray_at L a l d`: `a`
      is the address of an array handle (OCaml's `'a Parray.t`, a
      `kind ref`) whose logical value is the elements `l` and the default
      `d` (the view of [Spec/ArrOps.v](theories/Spec/ArrOps.v));
      `ocaml_prim_closure a op`: `a` is the address of the OCaml closure of
      the operation `op`, which `Vmsymtable.eval_caml_prim` puts in the
      global data. In the L3 heap each is a block of a pseudo-tag above
      every real tag (`Model.parray_tag`, with the fields `d :: l`, and
      `Model.camlprim_tag`, with the index of the operation), which the
      collector keeps alive and moves as an ordinary block: the words
      `d :: l` are what the internals of a handle keep alive.
    - Three axioms. `parray_at_hdr`: a handle shows a header of tag 0 and
      size 1, which OCaml never rewrites (a `ref`), and which is all the C
      reads of it (`Is_accu`). `ocaml_prim_closure_hdr`: the closure of an
      operation shows a header of `Closure_tag`. `parray_adopt`: the three
      blocks that the VM builds for a literal (`MAKEBLOCK2 0` of the block
      of the elements `ar`, or `Atom(0)`, and of `d`, then `MAKEBLOCK1 0`
      of that block), which is `Parray`'s layout of `ref (Array (ar, d))`,
      are a handle of `(l, d)` once the C gives them up
      (`Parray.unsafe_of_obj`, parray.ml:85). The adoption turns the
      blocks of a literal into a handle: the loop's proof applies it as a
      ghost step at the `MAKEBLOCK1 0` that ends a literal, and the L3
      machine removes the two inner blocks from its heap there
      (`ModelParrayStep.hpa_adopt`).
    - The three C wrappers `rocq_caml_call1_vm`, `rocq_caml_call2_vm` and
      `rocq_caml_call3_vm` of [c/src/vm_state.h](c/src/vm_state.h): the
      bodies of the four verified CHECKCAMLCALL handlers around their OCaml
      call (`Setup_for_caml_call`, `caml_callback{,2,3}_exn` of the
      closure on `accu` and the stack words, `Restore_after_caml_call`,
      `Handle_potential_exception`). Their trusted specifications say that
      the closure is that of one of the six operations of
      `kernel/parray.ml`, with that many arguments; that the function reads
      its arguments as `ModelParray.arr_words_ok` describes them (an
      integer is an immediate, read as an unsigned 63-bit integer; an
      array is a handle or, for `get`, `default`, `length` and `copy`,
      which only read it, the three blocks of a literal, which `reroot`
      leaves unchanged); that it may allocate and collect, with the roots
      and the layout change of the other allocations; and that it returns
      `ModelParray.arr_call_result`, `ArrOps.arr_eval` on these views (a
      fresh handle for `make`, `copy` and `set` in bounds, an element or
      the default, the length, the handle itself for `set` out of bounds),
      changes no existing block and does not re-enter the VM. An OCaml
      exception (`Out_of_memory`, a signal handler's) means that the VM
      does not return, which these partial specifications do not
      describe.
    - Handles and closures are opaque blocks of the memory model:
      `heap_own` ([Repr/Types.v](theories/Repr/Types.v)) gives the header
      and the fields of an `ordinary_block` (a tag below 256, `block_own`),
      and of a pseudo-tag block only the trusted `pseudo_own`, that is
      `parray_at` or `ocaml_prim_closure`; every L3 rule and C
      precondition that reads a block asks for an `ordinary_block`. So the
      trusted specification of allocation (`rocq_alloc_small`,
      `caml_alloc_shr`, and the callbacks), which returns the whole
      resource `heap_own` of the heap that the collector keeps, under the
      new layout, now also asserts that the collector keeps every array
      handle and operation closure valid at its new address.
    - The table of literals is ghost. The specification of
      `rocq_interprete_slice` ([c/src/vm_loop.c](c/src/vm_loop.c)) takes a
      parameter `lit`, the positions in the bytecode of the array literals,
      where the adoption happens; the C does not read it. The main theorems
      take `Machine.clit` of the compiled code (`vr_run`). Trusted
      reading: the caller runs the loop on the bytecode of the compiler,
      with the compiler model's table of the positions of its literals.
      The computed check `ProgCheck.lit_check` validates the table on the
      code: each position is a `MAKEBLOCK2 0; MAKEBLOCK1 0` sequence, and
      no entry or jump target falls inside a literal's sequence.
    - The initial state: an array in the global data (a constant of the
      program) is a valid handle handed over by OCaml. The loader of the
      model lays it out as a block of `parray_tag`
      ([Refine/Load.v](theories/Refine/Load.v), `alloc_val`), which the C
      side reads as `parray_at`: an assumption on the global data that
      Rocq gives to the VM.
    - These are RefinedC-side assumptions: the axioms of ModelParray.v are
      used by the rules of the memory model (`Types.pseudo_own_open`) and
      by the proof of the loop ([Repr/LoopParray.v](theories/Repr/LoopParray.v),
      the adoption), and the specifications of the wrappers by the proofs
      of `c/src/proofs/vm_parray/`. The main theorems take the run of the
      loop as a hypothesis (`vr_run`, the loop's postcondition), so these
      axioms do not show in their `Print Assumptions`, which
      `scripts/assumptions.sh` audits; they are trusted like the other
      specifications of [c/src/vm_state.h](c/src/vm_state.h).
    - The logical specification of the six operations is justified
      separately, outside the project's build:
      [ocaml-proofs/parray](ocaml-proofs/parray/README.md) proves with
      [CFML](https://github.com/charguer/cfml) that an adapted copy of
      `parray.ml` (`make`, `get`, `default`, `set`, `copy`, `length`, with
      `reroot`) computes the operations of
      [Spec/ArrOps.v](theories/Spec/ArrOps.v) and that no operation changes
      the value of an existing array. The copy differs from the kernel's file
      (a plain `'a array` instead of the `Obj.t` array of `UArray`; `Uint63`
      read as an OCaml `int` in `[0, 2^63)`; one pattern rewritten; the
      functions the VM does not call removed), and the proof rests on CFML's
      axioms (the characteristic formulae its generator emits, its array
      primitives, an assumed specification of `Array.copy`) and on TLC's
      classical axioms. It covers the values the operations return, not the
      layout of arrays in memory; no theorem of `theories/` depends on it.
  - An allocation may run a garbage collection, which can move blocks in
    memory. The trusted model of this moving collector is in
    [Repr/GC.v](theories/Repr/GC.v). It follows the approach of
    [Melocoton](https://doi.org/10.1145/3622823) (Guéneau et al., OOPSLA
    2023), a program logic for verifying programs that mix OCaml and C.
    Melocoton names OCaml blocks by logical identities rather than by
    addresses, so that a collection only changes the map from blocks to
    addresses. The model assumes that the collector forwards
    every pointer held in a root (the VM stack, `rocq_global_data`, the
    `CAMLparam` roots) and that values held by the OCaml side stay alive.
  - A stack check leaves at least `n + 256` free words, as the C code of
    `realloc_rocq_stack` does ([Repr/StackRealloc.v](theories/Repr/StackRealloc.v)
    checks this on a model of that code).
  - Blocks and bytecode are aligned, and the global `accumulate` points to an
    `ACCUMULATE` instruction. In the VM this is a static array of its own; the memory
    model has a single code array, so the modelled code image ends with that
    instruction (`Emit.static_code`).
  - Not modelled: an OCaml exception raised by a signal handler during the
    VM's signal check, and OCaml 5's allocation path (the runtime is OCaml
    4.14).
- **The C code is a rewritten copy of upstream.** The verified files in
  `c/src/` equal Rocq 9.3.1's `kernel/byterun` except for the rewrites listed
  in [c/DISCREPANCIES.md](c/DISCREPANCIES.md), each with the reason it
  preserves behaviour. That reasoning is trusted. Upstream dispatches with
  computed `goto` (threaded code), which RefinedC cannot read; the verified
  code uses `switch` dispatch, and the two are assumed equivalent.
- **The C semantics and the C compiler.** RefinedC proves the code correct
  with respect to Cerberus's and Caesium's model of C. Cerberus reads the C
  source and translates it into a simpler language, and Caesium gives that
  language its meaning. The C compiler is assumed to agree with that model,
  and implementation-defined behaviour is assumed to be GCC's and Clang's
  (two's-complement integer conversions, as in `Val_long`). This is where
  the setup differs from CompCert: CompCert's model of C is the source
  language of a compiler that is itself proved correct, so it needs no such
  assumption. Compiling the verified code with CompCert would not remove the
  assumption either, because Caesium and CompCert are two different models
  of C, and no proof relates them (see [Related work](#related-work)).
- **The pinned Rocq.** The development targets Rocq 9.3.1 (commit `4ae830a3`
  of the 9.3.1 backports), which contains upstream fixes the proofs rely on:
  rocq-prover/rocq#22931 (PUSHACCMANY), #22793 (large blocks allocated by
  GRAB, GRABREC and the closure instructions) and #22811 (extended
  constructor tags in `Vmvalues.branch_arg`).
- **MetaRocq's axioms.** The main theorems use only MetaRocq's own axioms
  (the guard condition and its correctness, functional extensionality) and
  Rocq's axioms for its primitive types.
- **Explicit hypotheses of the main theorems.** These are not axioms: they
  are premises of the theorems, which a user of the theorems must establish.
  - **The loader:** the compilation environment of each side agrees with
    what Rocq's `Vmsymtable` loads, i.e. the reloc tables of matches are
    those of `Σ`'s inductive types (`Hrtbl1`, `Hrtbl2`); the foreign keys of
    sorts, inductive types and constants, and the decoding of atom payloads
    and of the levels of universe instances (`side_ok`; `so_level`: a level
    decoded from a word that represents `Emit.level_val ge l` is `l`); the free variables of `Γ` (`fv_loaded`); the global data
    slot of each constant (`const_slots`, which
    [Compile/Link.v](theories/Compile/Link.v) checks by computation for a
    given table of constants and program, polymorphic constants included,
    for a table whose polymorphic constants have at most `2^62` universe
    variables, `Syntax.ctable_univs_bounded`, which `Ctable.univs_bounded Σ`
    gives for `ccode Σ`); and the
    code fragments `stop` and `popstop_code n` (`POP n; STOP`) of `vm.ml`
    (`so_stop`, `so_popstop`). The real VM allocates them outside the
    program; `compile_program` puts them at the end of the code image, for
    every `n` the program can need, and
    [Main/Popstop.v](theories/Main/Popstop.v) proves the two hypotheses for
    the positions `stop_pos` and `popstop_pos`, and that `popstop_pos` is
    defined for every match the program can leave stuck
    (`popstop_pos_complete`, `switch_accu_popstop`).
  - **The comparison of two fixpoints** runs `MAKEACCU n` fragments that
    `vm.ml` allocates during the comparison, outside the program, for levels
    `n` that the program does not bound. `compile_program` puts those of the
    levels below `ge_makeaccu ge` at the end of the code image. The user of
    the theorem chooses this number: the theorem covers a comparison if the
    number is larger than the levels it reaches. The atoms of these
    variables come from the atom table of the VM, whose payloads are OCaml
    blocks `RelKey n`; the decoder of `side_ok` reads them
    ([Main/VmCheck.v](theories/Main/VmCheck.v), `dec` and `side_ok_dec`,
    has one that does).
  - **Not covered: variables of `Γ` with a body.** `fv_loaded` asks for the
    accumulator of every variable of `Γ` that the code uses; for a variable
    with a body (`x := t`) the real VM loads the value of the body
    (`Vmsymtable.slot_for_fv`).
  - **The environment:** `masks_ok Σ` (no compiled constant body has a
    mask of unused parameters, or `Σ` has a constant constructor of tag 0),
    `ctors_bounded Σ` (every inductive type has fewer than `2^62`
    constructors, [Lambda/Denote.v](theories/Lambda/Denote.v): it holds of
    every environment Rocq builds, since the constructors are stored in an
    OCaml array, of length below `2^54` on 64-bit machines, and the
    compiler is stricter still, refusing an inductive type with more than
    `2^24` constant constructors, `Vmerrors.check_compilable_ind`; it is an
    explicit assumption, not a restriction), `univs_bounded Σ` (every
    constant has at most `2^62` universe variables,
    [Lambda/Ctable.v](theories/Lambda/Ctable.v): the VM passes the instance
    of a universe-polymorphic constant as an OCaml array, indexed by
    OCaml `int`s; it holds of every environment Rocq builds, whose
    instances are OCaml arrays, of length below `2^54` on 64-bit
    machines; an explicit assumption, not a restriction), `noncumul_inds Σ` (no
    cumulative inductive type: on them Rocq's VM is not faithful to the kernel,
    [tools/difftest/upstream/cumulind.v](tools/difftest/upstream/README.md)), `prim_consts_wf Σ` (every primitive type registered
    in `Σ`'s retroknowledge that `Σ` declares is an axiom with the
    primitive invariants: no body, and the universes and type of `int`,
    `float`, `string` or `array`; Rocq's kernel ensures it for every
    `Primitive t := #…` declaration, but MetaRocq's `wf` does not
    constrain the retroknowledge, so a primitive tag could otherwise name
    a defined constant, and the inversions below would fail; a registered
    but undeclared type, as in the environments MetaRocq quotes, is
    neither typable nor unfoldable), and the
    compiler's side conditions on the compiled bodies (`wf_lam`,
    `link_wf`).
  - **Eta (proved):** `eta_inv_x Σ` for the rules of the primitive operations
    ([Spec/RewMeta.v](theories/Spec/RewMeta.v), generalising `eta_inv` of
    [Spec/EtaInv.v](theories/Spec/EtaInv.v)), two standard inversion
    properties of conversion with eta and the rules of the primitive operations (product
    shape; injectivity and discrimination of type heads), for the
    extended typing, which follow from confluence with eta postponement.
    Their type heads are products, applied inductive types and applied
    primitive types (`int`, and `array` applied to its type), the latter
    related like inductive types (a primitive type constant has no body
    and no rule rewrites it).
    MetaRocq does not prove them; they are proved in
    [Spec/EtaInvFinal.v](theories/Spec/EtaInvFinal.v) (`eta_inv_x_proof`
    for every rule set satisfying a condition on left-hand sides,
    `rew_rules_eta`; `eta_inv_x_prim` for the rules of the primitive operations)
    from `wf Σ`, `prim_table_wf Σ`, the guard axioms and
    `prim_consts_wf Σ`, and are no longer a hypothesis.
  - **The metatheory of the extended typing**
    ([Spec/RewMeta.v](theories/Spec/RewMeta.v)): MetaRocq's lemmas
    restated for `typing_x` with the rules of the primitive operations. All are proved
    (subject reduction in
    [Spec/RewMetaSRAll.v](theories/Spec/RewMetaSRAll.v), the others in
    [Spec/RewMetaProved.v](theories/Spec/RewMetaProved.v): scoping,
    weakening, substitution, validity, the inversions of reduction and
    typing, the passage from the declarative extended cumulativity
    `cumulSpecx` to the reduction-based one `ws_cumul_pb_x`
    (`rmb_cumul_ws`, MetaRocq's `cumulSpec_cumulAlgo`), transitivity of
    the extended cumulativity, injectivity and discrimination of type
    heads, typing spines, the inductive type and parameters of a
    constructor's type), generically in the rule set, from confluence of
    the extended reduction and the conditions on the rules
    (`RewRules.rew_rules_ok`), which the rules of the primitive operations satisfy
    (`RewPrim.prim_rules_ok`, a theorem). These conditions are syntactic:
    left-hand sides are applied symbols without body with a fixed arity
    (`rr_head`, `rr_arity`), determinism (`rr_det`), stability under
    substitution, universe instantiation and environment extension
    (`rr_inst`, `rr_subst_instance`, `rr_extends`), free variables
    (`rr_on_free_vars`), the critical pairs with MetaRocq's reduction and
    between rules (`rr_red1`, `rr_prew`), no existential variable created
    (`rr_noevar`), compatibility with equality up to universes
    (`rr_eq_term`), and stability under the erasure of existential
    variables (`rr_erase`). The last one is needed by `rmb_cumul_ws`: the
    proof maps a derivation of `cumulSpecx` through the replacement of
    every existential variable by a closed term, since the middle terms
    of its transitivity steps may have some while confluence only holds
    without them; and without the condition the statement is false
    (a rule set with `h ⇝ k`, `g ?e[h] ⇝ k1`, `g ?e[k] ⇝ k2` relates the
    irreducible `k1` and `k2`; `RewRules.rew_rules_erase`).
    What is still assumed:
    - `rew_guard prim_rules`: three of MetaRocq's guard axioms
      (`PCUICGuardCondition.GuardCheckerCorrect`) restated for the
      extended system: `guard_inst` for substitutions typed in the
      extended system (`rg_guard_inst`), `guard_context_cumulativity`
      for contexts related by the extended cumulativity `cumulSpecx`
      (`rg_guard_context_cumulativity`), and `guard_red1` for a step of
      the extended reduction `red1x` (`rg_guard_red1x`). MetaRocq's guard
      condition is abstract, so these cannot be proved from MetaRocq's
      axioms, which only speak of MetaRocq's typing, cumulativity and
      reduction.
    Subject reduction (`rew_sr prim_rules`, the replay of PCUICSR and its
    dependencies) is proved from these and the type preservation of the
    rules of the primitive operations (`RewMetaSRAll.prim_rew_sr`).

    Three former assumptions were false as stated, and are now proved in a
    corrected form: the transitivity of `ws_cumul_pb_x` fails with
    existential variables (confluence of the extended reduction only
    holds without them: `?e[add 1 2]` and `?e[3]` are both related to
    `(fun x => ?e[x]) (add 1 2)` but not to each other) and for rules not
    compatible with equality up to universes; it now takes `noevar`
    premises on the context and the middle term, which typing provides
    (`RewMetaInv.typing_x_noevar`), and the rule condition `rr_eq_term`.
    "A primitive type is not convertible to an inductive type" assumed
    only that no rule rewrites the primitive type itself, which is too
    weak for arrays (a rule may rewrite the symbol alone); it now assumes
    that no rule rewrites the symbol at any instance and arguments, which
    holds for the rules of the primitive operations (`RewPrim.prim_type_no_rule`).
    The former assumption `rmb_cumul_ws` was false for the same reason
    as transitivity (`?e[add 1 2]` and `?e[3]` are related by the
    declarative cumulativity but have no common reduct); it is now
    proved with `noevar` premises on the context and both sides,
    provided by typing.

The builds that run the verified handlers inside upstream's interpreter
(`scripts/vmbuild.sh`, `tools/vmbuild/gen_hybrid.py`) are deployment, not
part of the theorems, which are about the verified loop
`rocq_interprete_slice`. The loop these builds execute is upstream's
`switch` loop of `rocq_interprete`, whose cases call the verified handlers
(those of the primitive integers included); the verified
`rocq_interprete_slice` and its tree of `dispatch_*` functions are not the
loop that runs.

## How the trusted parts are tested

What is trusted rather than proved is checked mechanically where possible:

- **The compiler model.** [scripts/difftest.sh](scripts/difftest.sh)
  extracts the Rocq compiler model and compares its bytecode, and its
  optimiser, with Rocq's `Vmbytegen`, `Vmemitcodes` and `Genlambda.optimize`
  on a corpus of 605 terms and 78 constant bodies
  ([tools/difftest/corpus/](tools/difftest/corpus/README.md)), universe-polymorphic
  constants, non-cumulative universe-polymorphic inductive types and
  primitive arrays included (`Parray.v`: 92 terms, literals and the six
  operations, and 16 constant bodies; the model's own translation of
  literals and operations on 84 of them). The extracted compiler, put in
  place of Rocq's, compiles the 553 terms of the test-suite's
  `primitive/arrays/` with the same code and relocations as Rocq's
  ([tools/vmcompiler/RESULTS.md](tools/vmcompiler/RESULTS.md)).
  Every term the model handles gives the same code (it skips one, whose
  inductive type is cumulative)
  ([results](tools/difftest/RESULTS.md)).
- **The conversion models.** [scripts/convdiff.sh](scripts/convdiff.sh)
  compares an executable version of the L1 test
  ([Lambda/ConvFun.v](theories/Lambda/ConvFun.v), proved sound with respect
  to `conv_val`) with Rocq's `Vconv` on 680 pairs of terms, for conversion
  and for cumulativity, 64 of them on primitive arrays
  ([tools/difftest/conv/ParrayPairs.v](tools/difftest/conv/ParrayPairs.v)).
  [scripts/conv3diff.sh](scripts/conv3diff.sh) does the same for the
  word-level test `conv3`, through its executable version
  [Test/ConvL3Check.v](theories/Test/ConvL3Check.v), against the real
  interpreter, on 864 pairs, 42 of them on primitive arrays
  ([tools/difftest/conv3/ArrayPairs.v](tools/difftest/conv3/ArrayPairs.v);
  [results](tools/difftest/conv3/RESULTS.md)). It reads an array handle
  through `Parray.to_array`, as `Vconv` does, and it assumes, without
  testing it, that the heaps of the re-entries have no dangling pointer
  (`so_ptrs`, [tools/difftest/conv3/README.md](tools/difftest/conv3/README.md)).
  Both cover universe-polymorphic constants and non-cumulative
  universe-polymorphic inductive types; pairs on a cumulative inductive
  type are outside the models. Neither finds a disagreement on Rocq 9.3.1.
  On cumulative inductive types, Rocq's VM conversion and its kernel
  conversion disagree
  ([tools/difftest/upstream/cumulind.v](tools/difftest/upstream/README.md)).
  On primitive arrays, the tests found two differences between the VM and
  the kernel ([tools/difftest/RESULTS.md](tools/difftest/RESULTS.md),
  `ParrayPairs.v`;
  [tools/difftest/upstream/parray_univ.v](tools/difftest/upstream/README.md)):
  - The VM ignores the universe and the element type of a literal
    (genlambda.ml:766-768; `Vconv` compares neither, vconv.ml:111-115),
    where the kernel's lazy conversion compares the element types (and the
    universes, with the variance `Irrelevant`, conversion.ml:779-788, so
    that two literals that differ only by their universe are accepted by
    both; `parray_univ.v`). The pair
    `lit_sorts`, `[| Set | Set |]` elaborated twice, with two universes in
    `array@{u} Type@{v}`: the VM accepts, the kernel rejects; the two sides
    do not have the same type. The theorems cover it by typing: the
    comparison relies on `inv_array` of `vm_inv`
    ([Lambda/Conv.v](theories/Lambda/Conv.v)), which the instance `R_vm`
    ("the two terms have eta-convertible types",
    [Lambda/VmInv.v](theories/Lambda/VmInv.v), `R_vm_array`) gives from the
    typing hypotheses `Hty1`, `Hty2` (and `HT` in
    `vm_conv_sound_same_type`): two literals compared at convertible types
    have equal universes and convertible element types, which is what
    `=ηp` asks of them.
  - The VM compares the universe instance of a stuck operation on arrays
    (an accumulator on the constant at its instance; vconv.ml:155-165) and
    of the type `array` itself, where the kernel does not (a stuck
    primitive is compared by its operation and arguments, `Zlprimitive`,
    conversion.ml:875-879; the instance of an applied `array` is ignored,
    conversion.ml:243): `pget@{w} nat ax 0` against `pget@{Set} nat ax 0`,
    and `array@{a} nat` against `array@{b} nat`, are rejected by the VM and
    accepted by the kernel. The VM is the less complete one, which the
    soundness theorems allow; the models mirror it.
- **The C rewrites.** [scripts/check-rewrites.sh](scripts/check-rewrites.sh)
  checks that every `/* ORIG: … */` comment matches the upstream source at
  the location given in `c/DISCREPANCIES.md`, and that every rewrite has an
  entry there, so the copy cannot drift silently from upstream.
- **The verified C in a real Rocq.** [scripts/vmbuild.sh](scripts/vmbuild.sh)
  builds Rocq with the verified handlers in place of upstream's, and
  [scripts/vmtest.sh](scripts/vmtest.sh) runs Rocq's test-suite on it: all
  2376 files pass, and their outputs equal upstream's except for profiler
  timings and one warning that wraps at a different path length (last
  recorded on 2026-12-24, before the handlers of the operations on arrays,
  `vm_parray.c`, were verified; [README.setup.md](README.setup.md) has the
  runs).
  [scripts/vmbench.sh](scripts/vmbench.sh) measures the cost
  ([c/PERF.md](c/PERF.md)).
- **The axioms.** [scripts/assumptions.sh](scripts/assumptions.sh) runs
  `Print Assumptions` on the main theorems and fails if any axiom outside
  the list above appears. `scripts/check.sh` runs it with the rewrite check.
- **The proofs do not need the VM.** They use `vm_compute`, directly (finite
  checks, the RefinedC tactics) and through libraries (`lia` and `ring` end
  with a VM cast), so in a normal build part of the proof that the VM is
  correct is checked by the VM itself. This is not necessary: with
  `rocq c -bytecode-compiler no`, the tactic falls back to `cbv` and the
  kernel to its standard conversion. On 2026-12-20 all the files except the
  tests were compiled in this way, without failures and with no measurable
  slowdown:

  | Files | VM off | VM on | Slowdown |
  |---|---|---|---|
  | `theories/` without the tests (128) | 571 s | 603 s | −5 % |
  | `c/src/proofs/` (158) | 1711 s | 1675 s | +2 % |
  | All (286) | 2282 s | 2277 s | +0.2 % |

  The times are sums over the files, from one run of each kind with 3 files
  at a time on an i7-1165G7, so differences of a few percent mean nothing.
  The largest slowdown of one file is 17 s
  (`vm_ext/generated_proof_step_APPTERM.v`, 97 s to 114 s). Two limits: the
  tests (`theories/Test/`, `Tests.v`, `LinkTests.v`, `StackTests.v`) were
  not tried, and the theorems do not depend on them; and the installed
  libraries (the standard library, MetaRocq, Iris, RefinedC, ...) had been
  compiled with the VM on. `rocqchk`, which does not use the VM by default,
  would check the libraries too; it was not run on the whole development.

## Related work

**Why the C code is not verified against CompCert's semantics.** CompCert
would give a stronger result: its model of C is the source language of a
compiler that is proved correct, so the C compiler would not need to be
trusted. This development uses RefinedC instead, for two reasons. The first
is proof effort. The C code has about 80 handlers and many helper
functions, and RefinedC checks most of each one automatically. The tool
based on CompCert's semantics, VST, needs much more manual guidance (the
RefinedC paper, Sammler et al., PLDI 2021, compares the two). The second
reason is the memory model. Caesium's memory model started from CompCert's,
but they now differ on the point this code depends on. In CompCert's memory
model, a pointer is an abstract block and an offset, with no numeric
address, so a program cannot look at the bits of a pointer. The VM does
this all the time, because it uses OCaml's representation of values: a word
whose lowest bit is 1 is an integer, and a word whose lowest bit is 0 is a
pointer to a block (`Is_long` and `Is_block` test `x & 1`). Caesium gives
pointers concrete addresses, lets integers carry the provenance of a
pointer, and defines casts between integers and pointers, so this code has
a meaning there. CompCert's released memory model does not have these
features. Research versions of it support casts between integers and
pointers (for example Kang et al., "A formal C memory model supporting
integer-pointer casts", PLDI 2015), but VST is built on the released
model. No proof relates Caesium to CompCert C either.
