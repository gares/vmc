# VMC: a map of the mechanization

This file is a reading guide to the proofs: what the main theorems say, how
they are put together, and where each layer lives. The plan, the design
decisions and the progress of every milestone are in [PLAN.md](PLAN.md); the
environment and the scripts are in [README.setup.md](README.setup.md).

Status: milestones M0–M3 are done. The theorems cover the primitive-free
fragment: λ, application, constructors, match, fixpoints, let, global
constants and primitive projections. Cofixpoints (M4), int63 (M4), floats (M5)
and `vm_compute`'s readback (M6) are not covered yet.

## The main theorem

The target, stated in [PLAN.md](PLAN.md#main-theorem-target-statement):

> Let Σ be well formed, and t₁, t₂ well typed in Γ, with convertible types.
> Suppose the VM conversion test accepts the two values computed by the
> verified C interpreter running the bytecode that the compiler produces for
> t₁ and t₂. Then Σ;Γ ⊢ t₁ =η t₂ (MetaRocq's `convSpec`, extended with
> lambda-eta).

The strongest form is
[`vm_conv_sound_l3_typed'`](theories/Main/MainL3Typed.v) in
`theories/Main/MainL3Typed.v`. For each side `i`, it assumes:

- **Typing:** `Σ ;;; Γ |- ti : Ti`, and `Σ ;;; Γ |- T1 =s T2`.
- **Translation:** `vm_lambda_of_term Σ (ccode Σ) ti = Some li`, which is the
  translation and optimisation the VM performs. It is defined only on the
  fragment, so it also implies that the term is primitive-free.
- **Execution:** the bytecode `compile_program ge li` is loaded in a
  memory-level state `σ0i`. The run `rtc (vm_step_full …) σ0i σ1i` ends in a
  state that is `final` with result word `ri`. These two facts are exactly the
  postcondition of the verified C loop
  [`rocq_interprete_slice`](c/src/vm_slice.c).
- **Conversion:** `conv3`, the model of `vconv.ml` on memory words, accepts
  `r1` and `r2`.
- **Loader and environment hypotheses** (`side_ok`, `Hrtbl`, `fv_loaded`,
  `masks_ok`, `wf_lam`, …): these are listed under the trusted base in
  [PLAN.md](PLAN.md#trusted-base-to-be-documented-as-assumptions).

The conclusion is `∥ Σ ;;; Γ |- t1 =η t2 ∥`. The theorem is about partial
correctness: if the VM does not terminate, it says nothing.

### The main theorems and how they differ

[scripts/assumptions.sh](scripts/assumptions.sh) audits these theorems with
`Print Assumptions`. It is run by `scripts/check.sh`, and the theorems may use
only MetaRocq's axioms (the guard condition, functional extensionality) and
Rocq's primitive-type axioms. Each line below weakens the hypotheses of the
lines above it.

| Theorem | File | What it adds |
|---|---|---|
| `slice_theorem_full` | [Main/Slice.v](theories/Main/Slice.v) | One term, from the C loop's postcondition back to PCUIC. The result word represents an L2 value, which is related to the L1 value, which denotes a reduct of `t`. |
| `vm_safe_full_compiled`, `side_pre` | [Main/SliceSafe.v](theories/Main/SliceSafe.v), [Main/Main.v](theories/Main/Main.v) | The C loop's **precondition** `vm_safe_full` holds for compiled well-typed terms, so the loop can be called on them. |
| `vm_conv_sound` | [Main/Main.v](theories/Main/Main.v) | Conversion, first version. Both sides are run by the C loop, and the comparison is L1's `conv_val`, taken as a hypothesis (`Hconv`). It also assumes L1 termination. |
| `vm_conv_sound_typed_inv''` | [Main/Main.v](theories/Main/Main.v) | `vm_inv` is instantiated with "same type", which is discharged from `EtaInv.eta_inv` and `mono_inds`. |
| `vm_conv_sound_m_halting_typed` | [Main/HaltingTyped.v](theories/Main/HaltingTyped.v) | The conversion's re-entries into the machine (`conv_val_m`, [Main/ConvM.v](theories/Main/ConvM.v)). L1 termination is dropped: the C run halted, so L2 halted, so L1 terminates (converse simulation, plus L1 progress from typing). |
| `vm_conv_sound_l3`, `vm_conv_sound_l3_typed` | [Main/MainL3.v](theories/Main/MainL3.v) | The comparison itself runs on memory words (`conv3`), not on L1 values. |
| `vm_conv_sound_l3_typed'` | [Main/MainL3Typed.v](theories/Main/MainL3Typed.v) | The readiness and termination hypotheses of the re-entries are dropped (derived from typing). **This is the main theorem.** |

## Proof schema

The development has five layers, with one refinement proof between each
adjacent pair. Every model mirrors the VM's own data layout and dispatch, and
each deviation is documented in its file and in PLAN.md.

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

For one term, [`slice_theorem_full`](theories/Main/Slice.v) composes four
steps:

1. **L4 → L3.** RefinedC proves the specification of
   `rocq_interprete_slice`. If the loop returns `r`, then the L3 run
   `rtc vm_step_full σ0 σ1` reaches a state that is `final` with result `r`.
   The loop requires `vm_safe_full` of the initial state.
2. **L3 → L2.** [`vm_run_refine`](theories/Refine/SimExt.v) and
   [`vm_run_gd_refine`](theories/Refine/SimFull.v) match the L3 run with an L2
   run to a halted state whose accumulator is represented by `r`. This rests on
   the per-handler refinements and on the GC glue lemma.
3. **L1 → L2.**
   [`compile_program_correct_typed`](theories/Compile/SimTyped.v) shows that
   the compiled program reaches STOP with an accumulator `w` such that
   `vrel v w`, where `v` is the L1 value. L2 is deterministic
   ([`star_halt_det`](theories/Compile/SimProgram.v)), so the two L2 runs end
   in the same state.
4. **L1 → L0.** [`eval_sound_otr`](theories/Lambda/Denote.v) and
   [`vm_lambda_otr`](theories/Lambda/OptimizeCorrect.v) show that `t` reduces
   to a `t'` that `v` denotes.

For conversion, two runs are composed:

- **Each side** gives an L1 value read from the result word.
- **The comparison** is refined layer by layer:
  - [`conv3`](theories/Refine/ConvL3.v) on words refines
    [`conv_val_m`](theories/Main/ConvM.v)
    ([`conv3_refines_typed`](theories/Main/ConvL3Typed.v)).
  - `conv_val_m` refines L1's [`conv_val`](theories/Lambda/Conv.v); its
    re-entries into the machine are backed by L2/L3 runs.
  - `conv_val` is sound with respect to `convSpecη`
    ([`conv_term_sound`](theories/Lambda/Conv.v)).

**Discharging the remaining hypotheses:**

- **The C loop's precondition** comes from L2 safety:
  [`vm_safe_full_of_l2`](theories/Refine/Safe.v), together with the static
  analyses of compiled code (instruction boundaries, stack capacity, pending
  arguments).
- **L1 termination** comes from the converse simulation
  [`compile_program_terminates`](theories/Compile/SimBack.v) and L1 progress
  [`vm_not_wrong`](theories/Compile/Progress.v).

## Files by layer

Every directory of the development has a `README.md` with one line per file.

| Layer | Directory |
|---|---|
| L0: specification extensions | [theories/Spec/](theories/Spec/README.md) |
| L1: λ-IR, accumulator semantics, conversion | [theories/Lambda/](theories/Lambda/README.md) |
| L2: abstract machine | [theories/Machine/](theories/Machine/README.md) |
| L1 → L2: compiler and its correctness | [theories/Compile/](theories/Compile/README.md) |
| L3: memory-level model, RefinedC types and rules | [theories/Repr/](theories/Repr/README.md) |
| L3 → L2: refinement | [theories/Refine/](theories/Refine/README.md) |
| Composition and main theorems | [theories/Main/](theories/Main/README.md) |
| Executable checkers for testing | [theories/Test/](theories/Test/README.md) |
| L4: RefinedC's generated proofs | [c/src/proofs/vm_slice/](c/src/proofs/vm_slice/README.md), [vm_ext/](c/src/proofs/vm_ext/README.md), [vm_fix/](c/src/proofs/vm_fix/README.md) |
| Differential tests and benchmarks | [tools/difftest/conv/](tools/difftest/conv/README.md), [conv3/](tools/difftest/conv3/README.md), [corpus/](tools/difftest/corpus/README.md), [model/](tools/difftest/model/README.md), [upstream/](tools/difftest/upstream/README.md), [tools/vmbuild/bench/](tools/vmbuild/bench/README.md) |

### L4: the C code (`c/`)

| File | Contents |
|---|---|
| [c/src/vm_slice.c](c/src/vm_slice.c) | The dispatch loop `rocq_interprete_slice` and its specification; the M1 handlers (`step_<OP>`) |
| [c/src/vm_ext.c](c/src/vm_ext.c), [vm_ext.h](c/src/vm_ext.h) | The other handlers (stack, environment, applications, blocks, MAKESWITCHBLOCK, MAKEACCU, PROJ, …) |
| [c/src/vm_fix.c](c/src/vm_fix.c), [vm_fix.h](c/src/vm_fix.h) | Fixpoints: CLOSUREREC, GRABREC, OFFSETCLOSURE* |
| [c/src/vm_state.h](c/src/vm_state.h), [vm_runtime.h](c/src/vm_runtime.h) | Trusted specifications of the OCaml runtime: allocation, GC, stack checks |
| `c/src/proofs/{vm_slice,vm_ext,vm_fix}/` | RefinedC's generated proofs, one `generated_proof_<function>.v` per C function (`generated_proof_rocq_interprete_slice.v` is the loop) |
| [c/DISCREPANCIES.md](c/DISCREPANCIES.md) | Every difference from upstream `kernel/byterun`, with a justification (part of the trusted base) |

## What is trusted, and how it is checked

The full list is in
[PLAN.md, "Trusted base"](PLAN.md#trusted-base-to-be-documented-as-assumptions).
In short, the trusted base is:

- the OCaml compiler and conversion code agreeing with their Rocq models;
- the specifications of the OCaml runtime (`c/src/vm_state.h`, `Repr/GC.v`);
- the C rewrites in `c/DISCREPANCIES.md`;
- the C compiler and Cerberus/Caesium;
- MetaRocq's axioms;
- the explicit hypotheses `eta_inv`, the loader conditions and `masks_ok`.

The parts that are trusted rather than proved are checked by testing:

| Script | What it checks |
|---|---|
| [scripts/difftest.sh](scripts/difftest.sh) | The compiler model against Rocq's `Vmbytegen` |
| [scripts/convdiff.sh](scripts/convdiff.sh), [conv3diff.sh](scripts/conv3diff.sh) | The conversion models against `Vconv`; [Test/ConvL3Check.v](theories/Test/ConvL3Check.v) is an executable `conv3` |
| [scripts/check-rewrites.sh](scripts/check-rewrites.sh) | Every `ORIG:` comment against upstream |
| [scripts/vmbuild.sh](scripts/vmbuild.sh), [vmtest.sh](scripts/vmtest.sh) | Rocq built with the verified interpreter, run on the VM test suite |
| [scripts/assumptions.sh](scripts/assumptions.sh) | The `Print Assumptions` audit of the main theorems |
