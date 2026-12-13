# VMC: high-level mechanization plan (RefinedC ↔ MetaRocq)

## Context

**Goal.** Prove that the reduction machine behind `vm_compute` and VM conversion agrees with MetaRocq's conversion.

**Scope decisions (made with the user):**
- **Verify the C interpreter first.** The C interpreter (`rocq/kernel/byterun`) is verified with RefinedC. The OCaml bytecode compiler (`vmbytegen.ml` …) and the OCaml conversion and readback code (`vconv.ml`, `vm.ml`) are modelled in Rocq, not verified as OCaml code.
- **Target soundness of VM conversion** with respect to MetaRocq conversion.
- **First fragment:** the core λ-calculus with inductive types (constructors, match, fix/cofix, accumulators). Primitive int63 and floats come in later milestones.

**Facts from exploration that shape the plan:**
- **The interpreter.** `rocq_interprete` (`rocq_interp.c:287-2048`) is one function of about 1,760 lines with 141 opcode handlers.
  - The list of 141 opcodes has a single source: `kernel/genOpcodeFiles.ml`.
  - **Dispatch:** the interpreter uses computed `goto` when `THREADED_CODE` is set and a `switch` otherwise. RefinedC preprocesses with `-DDEBUG`, so it sees only the `switch` version (`refinedc/frontend/cerb_wrapper.ml:59-75`).
- **C that RefinedC can't take as written.** Nested side effects such as `*sp++` are rejected (`refinedc/frontend/ail_to_coq.ml:485,533`). Caesium has no floats. A right shift of a negative signed integer, as in `Long_val`, is undefined behaviour in Caesium. Inline `asm` is silently erased.
- **The OCaml runtime.** The interpreter allocates in the OCaml heap (`Alloc_small` and others). The GC can move objects; `Setup_for_gc` saves `accu` and `env` on the VM stack beforehand. The VM stack is a GC root through `caml_scan_roots_hook` (`rocq_memory.c`). Primitive operations and pending signals call back into OCaml.
- **Gaps in MetaRocq.**
  - PCUIC has no eta conversion and no SProp proof irrelevance. It also has no reduction rules for primitive operations: `tPrim` holds only literals, and operations such as `add` never reduce.
  - The cast kinds `VmCast` and `NativeCast` disappear in TemplateToPCUIC.
  - There is no strong-reduction, accumulator or readback semantics anywhere.
- **Specification targets in MetaRocq.**
  - Declarative conversion: `convSpec`/`cumulSpec` (`pcuic/theories/PCUICCumulativitySpec.v:204`).
  - Algorithmic conversion: `conv_cum` / `cumulAlgo_gen`, with `convSpec_convAlgo` (`PCUICConversion.v:4055`).
  - The safe checker: `isconv_term_sound` (`safechecker/theories/PCUICSafeConversion.v:6187`).
  - Reduction: `red1`/`red` (`PCUICReduction.v`) and weak call-by-value evaluation `eval` (`PCUICWcbvEval.v:231`).
  - Normal forms: `whne`/`whnf`/`nf` (`PCUICNormal.v`).

## Main theorem (target statement)

> Let Σ be a well-formed environment and t, u well-typed in Γ. If the modelled VM conversion test, run on the bytecode that the modelled compiler produces and executed by the verified C interpreter, says t ≡ u, then Σ;Γ ⊢ t =ₛ u.

Here `=ₛ` is MetaRocq's `convSpec`, extended with eta (and, in the later primitive milestones, with primitive-operation reduction). In the first milestones, t and u contain no primitive values or operations. The proof is partial correctness: if the VM does not terminate, the theorem says nothing. Completeness (convertible terms make the VM answer "yes", given normalization) is a stretch goal.

## Architecture: five layers with a refinement proof between each pair

```
L0  MetaRocq PCUIC + VMC extensions (eta; prim-op reduction later)   [spec]
 ▲  denotation (v ≈ t): λ-acc evaluation ⊆ PCUIC reduction; conv_val ⊆ convSpec+η
L1  λ-acc: Rocq model of Genlambda + accumulator semantics        [Grégoire–Leroy 2002]
 ▲  compiler correctness: machine run of compile(l) simulates L1 evaluation
L2  Abstract VM: 141-instruction small-step machine on abstract values
 ▲  representation: abstract values ↔ OCaml heap words (headers, tags, fields)
L3  Memory-level VM state in Caesium/Iris (stack array, registers, logical OCaml blocks)
 ▲  RefinedC: each C handler implements one L2 step; dispatch-loop invariant
L4  C code: verification-friendly variant of rocq_interp.c (switch dispatch)
```

## Workstreams

**A. Spec extensions to MetaRocq** (`theories/Spec/`)
- Define the extended conversion `convSpecη` (convSpec plus lambda eta) and prove the basic metatheory needed for it. Decisions: eta is untyped, with any domain, as in the VM (harmless because the main theorem assumes well-typed terms); congruences come from one generic one-hole-context rule (`PCUICPosition` stacks), added at the start of M2.
- Define the fragment predicate (no `tPrim`, no primitive constants) that the first milestones' theorem assumes.
- Later (M4, M5): a primitive-operation reduction rule. When a registered primitive constant is applied to `tPrim` literals, it reduces to the result computed by a Rocq model: Rocq's `Uint63` specification for int63, and later `SpecFloat` for floats.
- Keep these extensions in separate files on top of the pinned MetaRocq, so MetaRocq itself is not forked. Reuse `PCUICReduction`, `PCUICCumulativitySpec`, `PCUICNormal` and `PCUICPrimitive`.

**B. λ-acc layer** (`theories/Lambda/`)
- Port `genlambda.ml` to Rocq as a function from PCUIC terms to the lambda IR. Port its `optimize`/`simplify` passes too, or prove them correct separately.
- Define a weak call-by-value semantics with **accumulators** for open and stuck terms, following Grégoire–Leroy 2002. The atoms and zippers are `Zapp`, `Zfix`, `Zswitch` and `Zproj` (`vmvalues.ml:279`).
- Define a **denotation relation** `v ≈ t` ("value v denotes PCUIC term t", up to reduction). Closures denote λ-terms with their environment substituted, and accumulators denote neutral terms (`whne`). This is a proof device for stating soundness; it is not the OCaml `vm_compute` readback (`vnorm.ml`), which comes in M6. A relation, not a function, so that L2 closures holding compiled code never have to be decompiled.
- **Key lemma:** if l is the lambda translation of t and l evaluates to v, then t reduces to some t' with v ≈ t'.
- Port the conversion test `conv_val`/`conv_whd` (`vconv.ml:72-234`) and prove it sound: if v1 ≈ t1, v2 ≈ t2 and `conv_val v1 v2 = true`, then t1 and t2 are related by `convSpecη`.

**C. Abstract machine and compiler** (`theories/Machine/`)
- **Instruction set.** Generate the Rocq instruction type from `kernel/genOpcodeFiles.ml`, so there is no hand-copied opcode list.
- **Machine.** Define a small-step semantics over abstract values: closures, recursive closures, accumulators and blocks. Leave room in the value type for primitive values, added in M4 and M5.
- **Compiler.** Port `compile_lam` (`vmbytegen.ml:564-845`) and the peephole rules in `vmemitcodes.ml:emit`.
- **Compiler correctness.** Prove that running the compiled code simulates L1, in the ZINC/CompCert style. The machine re-entries that the conversion test performs (`vm.ml`: `apply_arguments`, `reduce_fix` …, e.g. to eta-expand) are modelled as machine runs.

**D. Memory representation** (`theories/Repr/`, Iris)
- **Value layout.** Model the OCaml value layout: header word, tag, `Closure_tag`/`Infix_tag`, the accumulator layout `[accumulate | 2 | atom | args…]`, and tagged integers.
- **GC: split into two proofs.** OCaml's GC moves blocks (minor collections, compaction) at any allocation or signal check, while Caesium's memory never moves. So:
  1. **Functional correctness in a non-moving model.** The RefinedC proofs treat allocation as returning a fresh, immovable block.
  2. **Rooting discipline.** At every point where a collection can happen, every live heap pointer is in a root: the VM stack between `rocq_sp` and `rocq_stack_high`, the `CAMLparam` roots, or global data. No block is partially initialised there. In RefinedC this is an "unrooted value" type that each allocation call removes, so using a stale pointer afterwards is a type error.
  3. **Glue lemma, proved once.** Under the discipline, a moving collector behaves like the non-moving model up to renaming addresses, following Melocoton's (POPL 2023) logical-block model. This keeps the moving-GC reasoning out of the per-handler proofs.
- **Runtime functions.** Give trusted RefinedC/Iris specifications to `caml_alloc_small`, `caml_alloc_shr`, `caml_initialize`, `caml_modify`, `caml_process_pending_actions_exn` and the callbacks. Follow the pattern of the abstract `malloc_block` predicate (`refinedc/theories/typing/malloc.v`, `include/refinedc_malloc.h`).
- **Refinement types.** Define RefinedC types `vmval<v>`, `vmstack<vs>` and `vmstate<σ>` that refine L2 states.

**E. C verification** (`c/`, a RefinedC project)
- **Rewriting before Caesium.** Constructs that Cerberus/Caesium rejects or treats as undefined are rewritten in the verification copy before it goes through RefinedC. Examples: `*sp++`/`*--sp` become a separate access and a separate pointer update; nested or compound assignments are split; `Long_val`'s signed right shift is replaced. Each rewrite keeps the original code in a comment directly next to it, in a fixed format (e.g. `/* ORIG: *--sp = accu; */`), so a reviewer can compare them line by line.
- **Discrepancy report.** `c/DISCREPANCIES.md` lists every difference between the verified copy and the upstream `rocq/kernel/byterun` sources: location, original code, rewritten code, the category (side-effect splitting, UB-free arithmetic, handler extraction, removed `asm`/threaded dispatch, …), and why the rewrite preserves behaviour. It is updated in the same change as each rewrite and is part of the trusted base.
- **Verification-friendly variant of `rocq_interp.c`.** Keep the `switch` dispatch, and put each handler in its own `static inline` function `step_<OP>(state*)` so proofs stay per function. Implement `Long_val` and the other shifts without undefined behaviour. Leave the primitive handlers (`CHECK*INT63`, `CHECK*FLOAT`, `CHECKCAMLCALL*`) out of the verified variant for now: on the fragment their opcodes never occur, and the verified dispatch treats them as unreachable (recorded in `c/DISCREPANCIES.md`).
- **Specifications.**
  - Each `step_<OP>` gets the spec "state represents σ ⇒ the new state represents σ' with σ →L2 σ'".
  - The loop invariant: "∃σ. the state represents σ ∧ σ₀ →* σ".
  - `rocq_interprete`: if it returns normally, `accu` represents v with σ₀ →* final(v).
- **Supporting files.** Also verify `rocq_memory.c` (stack reallocation) and the parts of `rocq_fix_code.c` needed for switch-mode code.
- **Threaded code.** Treat computed-goto dispatch as equal to switch dispatch; this is a trusted assumption.
- **Reuse from RefinedC.** `examples/ocaml_runtime.c` (`Val_long`/`Is_block`), `examples/tagged_ptr.c` (tagged pointers), `RC_MACRO` rules (`examples/wrapping_add.c`), `theories/typing/array.v` (the stack as an array) and `RC_FOCUS` (verify one handler at a time).

**F. Validating the trusted links** (`tools/`)
- **Compiler model vs real compiler.** Extract the Rocq compiler model. Compare its bytecode with the real `Vmbytegen` and `Vmemitcodes` output, dumped by a small Rocq plugin, on a corpus that includes Rocq's VM test-suite.
- **Rewrite check.** A script checks that every `ORIG:` comment in the verified copy matches the upstream source at the location recorded in `c/DISCREPANCIES.md`, and that every rewrite has an entry there. This catches drift when Rocq's sources change.
- **Verified C variant vs original.** Build Rocq with the verified C variant and run the VM part of the test-suite. Benchmark it against the original. Later, propose the refactors upstream.

## Milestones

Progress is tracked by ticking the boxes below in `PLAN.md`; each ticked box is committed together with the work it describes.

**M0, infrastructure**
- [x] Commit this plan as `PLAN.md` at the repository root, linked from `README.setup.md` (first step)
- [x] `CLAUDE.md` with the project conventions: the working conventions below and the C rewrite rule (rewrite rejected constructs, keep the original in an `ORIG:` comment, record the change in `c/DISCREPANCIES.md`)
- [x] dune project: `dune-project` with `(using rocq 0.11)`, `theories/` depending on MetaRocq
- [x] `c/` RefinedC project (`rc-project.toml` at the repository root, C sources in `c/src/`), `c/DISCREPANCIES.md` skeleton
- [x] Opcode generator from `kernel/genOpcodeFiles.ml`
- [x] Build/check script, documented in `README.setup.md`

**M1, vertical slice** (`ACC`, `PUSH`, `APPLY`, `GRAB`, `RETURN`, `CLOSURE`, `MAKEBLOCK`, `SWITCH`, `ACCUMULATE`, `STOP` through every layer; removes the main risks early)
- [x] L0: `convSpecη` and the primitive-free fragment predicate (A)
- [x] L1: lambda IR, accumulator semantics, denotation `v ≈ t`, evaluation-soundness lemma `eval_sound` (B)
- [x] L1: mirror the VM (user decision): no ghost inductive, `eval_sound` under a typing hypothesis, accumulators as an atom plus one flat argument array as built by `ACCUMULATE`
- [x] L2: abstract values and machine for the slice opcodes, step function ⇔ step relation, executable tests (C)
- [x] L2: extend the slice with the opcodes compiled terms need (ENVACC*, PUSHENVACC*, POP, APPTERM*, CONST*/PUSHCONST*, PUSHFIELDS, GETFIELD*, ENSURESTACKCAPACITY, BRANCH, MAKESWITCHBLOCK default case)
- [x] L2: compiler port (`theories/Compile/`: `compile_lam`, `emit` with all peephole rules, `to_memory`, `compile_program`), 20 tests (C)
- [x] L1 → L2 simulation proof (non-tail, tail and apply lemmas; corollary for `compile_program`); also yields L2 safety for compiled well-typed terms
- [x] L3 handlers and L3 → L2 refinement for MAKESWITCHBLOCK (non-cofix), BRANCH, PUSHENVACCMANY, ENSURESTACKCAPACITY (`handler_y`, `vm_step_full`; `theories/Refine/SimSwitch.v`); the L2↔L3 relation covers `Vcode`/`Vretaddr`
- [ ] L4: C handlers for MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY, ENSURESTACKCAPACITY, GETGLOBAL, PUSHGETGLOBAL (needs the allocation specs to root `rocq_global_data`); APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY done on the C lead's branch
- [x] M1 closure in Rocq: slice theorem for `vm_step_full` (`slice_theorem_full`); `gd_tailcall` for `compile_program`
- [x] L3: memory-level model (`theories/Repr/`), value layout, RefinedC types, allocation spec under a changing address map, rooting discipline (D)
- [x] L3: GC glue lemma (`theories/Repr/GC.v`); L2 ↔ L3 representation relation and refinement of the slice handlers defined in L3 (`theories/Refine/`)
- [x] L3 → L2 refinement for the handlers added to L3 later (RESTART, PUSHACC*, PUSH_RETADDR, compiler opcodes), adapting `Refine/Sim.v` to Model.v changes
- [x] L4: `c/src/vm_slice.c` with `ORIG:` rewrites; ACC, ACC0–7, PUSH, MAKEBLOCK1–4 verified (E)
- [ ] L4: verify the remaining slice handlers (MAKEBLOCK, APPLY, APPLY1–4, GRAB, RETURN, CLOSURE, SWITCH, ACCUMULATE, STOP); all verified except APPLY4, trusted at the checkpoint because its proof step took 54–60 s against the then 1-minute limit (the limit is now 3 minutes, user decision)
- [ ] L4: dispatch loop and its invariant
- [x] Slice theorem connecting L4 to L0 (`theories/Main/Slice.v`, stated at the C loop's postcondition; see findings)
- [x] L2 → L3 progress: derive the C loop's precondition from L2 safety (`vm_safe_full_of_l2`, `theories/Refine/{Progress,Safe}.v`, `theories/Main/SliceSafe.v`), up to the named `l2_ok` hypotheses (see findings)
- [ ] Discharge `l2_ok`: static properties of `compile_program`'s code (instruction-boundary analysis) and the dynamic bounds (L1–L2 invariant); stack capacity goes with M2's reallocation model
- [ ] Loop.v: move the loop's precondition/invariant to `vm_safe_full` (`vm_step_full`, rooting `rocq_global_data`)

**M2, core fragment** (all handlers except the primitive ones)
- [ ] fix/cofix: `CLOSUREREC`, `CLOSURECOFIX`, `OFFSETCLOSURE*`, `GRABREC`
- [ ] Strong reduction: `MAKESWITCHBLOCK`, `MAKEACCU`, `BRANCH`, `PROJ` (cofix forcing)
- [ ] Remaining stack, environment, application and block handlers
- [ ] Stack capacity: `ENSURESTACKCAPACITY`, `check_stack`, `realloc_rocq_stack`
- [x] `convSpecη`: generic one-hole-context congruence rule (replaces per-constructor congruences)
- [x] L1: compile the return type of matches (`Lcase` type code, with `Lsort`, `Lind`, `Lprod`), needed by `conv_val`; new L2 opcodes GETGLOBAL/PUSHGETGLOBAL with L3 handlers and refinement
- [ ] L1: `Llet` and `Lval` (genlambda's `optimize` turns some β-redexes into `Llet` and closed constructor applications into pre-built `Lval` constants, compiled with GETGLOBAL); without them the model is neither tested nor proved on the code the VM actually compiles for such terms
- [ ] `conv_val`/`conv_whd` soundness with respect to `convSpecη`

**M3, integration**
- [ ] Main theorem for the primitive-free fragment
- [ ] `Print Assumptions` shows only the trusted base
- [x] Rewrite check (F): `scripts/check-rewrites.sh`, every `ORIG:` against upstream and `c/DISCREPANCIES.md` (in `scripts/check.sh`)
- [x] Differential testing (F), first version: `scripts/difftest.sh`, extracted compiler model vs Rocq's `Vmbytegen` on a 45-term corpus (0 unexplained differences)
- [ ] Differential testing (F): extend `to_model` to the new `Lcase` (return types), `Lsort`, `Lind`, `Lprod` and remove the return-type normalisation (the plugin does not compile against the current model); grow the corpus
- [ ] VM test-suite and benchmark on a Rocq built with the verified interpreter (hybrid `rocq_interp.c`, local Rocq build scripted in setup.sh)

**Later milestones**
- [ ] M4, primitive int63: primitive-operation reduction in L0, `CHECK*INT63` handlers with the `CheckPrimArgs` fallback (64-bit native uint63 only)
- [ ] M5, primitive floats: `CHECK*FLOAT` and `rocq_float64.c`, with trusted external specifications against SpecFloat (Caesium has no floats)
- [ ] M6, `vm_compute` (last): readback (`vnorm.ml`) and the theorem that `vm_compute` returns a term convertible to its input

**Out of scope for now:** primitive arrays and strings (`CHECKCAMLCALL*`); universe instances (`SUBSTINSTANCE`); SProp proof irrelevance; native compute; 32-bit uint63 emulation; completeness.

## Findings and open items

- **`PUSHACCMANY`** (`rocq_interp.c:421-431`) reads `sp[first+i]` after `sp -= size`; this is well defined when `1 <= size <= first+1`, which covers what the compiler emits (`Kpushfields 1` becomes GETFIELD0; PUSHACCMANY 2 3). The earlier suspicion of an upstream bug was wrong; other operand combinations are undefined in the model.
- **`SWITCH`** (`rocq_interp.c:1047-1063`) has no bounds checks and sends every `Closure_tag` block to block entry 0; the compiler must guarantee in-range tags.
- **Atom payloads** are `Vforeign k` in L2; the L1–L2 connection must interpret them (open item for the slice theorem).
- **RefinedC spike results (`c/src/vm_slice.c`, `theories/Repr/`).** Values are typed relative to an address map that allocation may replace, so a pointer kept in a C local across an allocation is a type error (checked on a deliberately wrong MAKEBLOCK1). Ownership of code, stack and heap lives in a separate `vm_mem` resource because RefinedC struct constraints must be persistent. MAKEBLOCK1–4 take 2.1–6.1 s in their single automation step (to improve).
- **Decisions on the spike's open questions:** (1) `StoreRA`/`LoadRA` lose pointer provenance in Caesium: rewrite `LoadRA` with `copy_alloc_id` from the code pointer (behaviour-preserving, recorded in `c/DISCREPANCIES.md`). (2) Code pointers stored as pointer bytes but read as integers: the word type must accept both. (3) Specs may require two free stack words for `Setup_for_gc`; this invariant is discharged in M2 by the stack-capacity work. (4) `Val_long`'s out-of-range `uintnat`→`intnat` cast is implementation-defined: trusted (two's complement, GCC/Clang). (5) Allocation is modelled on the OCaml 4.14.2 runtime of this switch; OCaml 5's `Enter_gc` path is not modelled.
- **L3 → L2 refinement (`theories/Refine/`).** Assumes L2 safety (the L2 machine is not stuck): L3, like the C, does not check SWITCH bounds, MAKEBLOCK tags, ACC on a return address or negative counts. Safety must come from the L1–L2 simulation (compiled code of well-typed terms never gets stuck). Also assumes every code word is int32 (SWITCH reads `mod 2^32`) and a position holding ACCUMULATE for the static `accumulate` code (to be replaced by an explicit representation in Model.v).
- **GC model (`theories/Repr/GC.v`).** The collector is a trusted model: a pointer-closed live set containing the roots is moved by an injective map, pointers in roots and moved blocks are forwarded, everything else is freed. `gc_glue_vmlay` proves the representation is preserved. Foreign values (OCaml data the VM only moves around) are assumed kept alive by the OCaml side.
- **L1 design (`theories/Lambda/`).** First version: ints and blocks carried the inductive as ghost data and a match fired only when it equalled `ci_ind`, so `eval_sound` needed no typing hypothesis. **User decision: mirror the VM as closely as possible**: the ghost data is removed, a match dispatches on the tag alone, and `eval_sound` takes a typing hypothesis (using MetaRocq's subject reduction, inversion and inductive-type injectivity of conversion; no change to MetaRocq). `eval` and `denote` are in `Prop`, with `red` squashed. Partial constructor applications are closures with their own denotation rule.
- **L2 machine and compiler (`theories/Machine/`, `theories/Compile/`).** The machine takes Rocq's global data `gd` as a parameter (`step c gd s`), mirroring C's `rocq_global_data` (MAKESWITCHBLOCK reads its annotation there). New values `Vcode cp` (Abstract_tag code wrapper) and `Vretaddr cp` (return address saved by MAKESWITCHBLOCK). MAKESWITCHBLOCK's cofix cases are left to M2. Compiler deviations: 0-based de Bruijn indices; placeholder `[Kpop sz; Kstop]` for the match return-type code (M2); branch counts from branch lists; `rtbl` from a `glob_env` parameter; labels of the nested (≥245 constructors) switch allocated up front (label numbers only); programs as segment lists; relocation id i linked to global slot i; universe-free case only, no mask.
- **L1 now mirrors the VM** (`theories/Lambda/Eval.v`): `Vint tag`, `Vblock tag args` (match on the tag alone); accumulators `Vaccu atom args` with one flat argument list extended as ACCUMULATE does; atoms `Arel n` and `Aswitch acc ci ρ brs` (the ATOM_SWITCH block built by MAKESWITCHBLOCK; `acc` kept as a full value, as field 0 in the VM). `eval_sound` holds for `Σ ;;; Γ |- subst σ 0 t : T` (typing of the substituted term only), via MetaRocq's subject reduction, `inversion_App`/`inversion_Case` and `Construct_Ind_ind_eq'`.
- **Remaining L1 deviations (documented in Eval.v):** closures hold lambda code, not bytecode; a match on a closure or on a tag with no branch is stuck (the VM jumps somewhere; impossible on well-typed terms); the single environment ρ stands for the VM's `sw_env` plus `sw_stk` (the L1–L2 relation must split it); no return-type code yet (M2); other atoms (Aind, Asort, fix, proj, cofix) are not in the M1 slice; `optimize`/`simplify` and `Lval` are not ported (since ported: see the `Llet`/`Lval` entry below); branches with let-ins are rejected.
- **L1–L2 simulation** will also need the converse direction ("if the machine terminates, `eval` holds"), so `eval`'s side checks (e.g. the ghost inductive) must be shown to hold on well-typed terms.
- **L1–L2 simulation (`theories/Compile/Sim*.v`), done.** `sim` (Sim.v) proves the eval/args/apply simulation for code in context by mutual induction; `compile_program_correct` and `compile_program_safe` (SimProgram.v) give whole-program correctness (STOP reached with `accu` related to the L1 result) and L2 safety (every reachable state steps until STOP); both are closed under the global context. `compile_program_correct_typed` (SimTyped.v) assumes only `eval` plus the typing hypothesis of `eval_sound`: the block-arity premise of the internal `eval_ok` is derived from typing (`eval_ok_of_typed`), so the earlier deviation is gone; its assumptions are MetaRocq's trusted base. Design changes: `entry` takes a free (dead) accumulator, since GRAB/ACCUMULATE leave a different `accu`; `env_rel` requires `1 <= j` for `FVrel j`. Open: `wf_lam` (compiler side conditions: immediate tags, < 245 block constructors, …) is a hypothesis of every theorem; the switch-atom relation records only the SWITCH position and table sizes, not the compiled branches (readback/conversion in M2 will likely need more); `vrel` is parameterised by the atom-key map `ak`.

- **L4 checkpoint (C, merged).** Verified with RefinedC: every slice handler except APPLY4 (`vm_slice.c`), and 36 extra handlers in `c/src/vm_ext.c` (CONST*, PUSHCONST*, CONSTINT, PUSHCONSTINT, ENVACC*, PUSHENVACC*, GETFIELD*, POP, PUSHACC*, PUSH_RETADDR, APPTERM1–3); not yet: APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY. Still `rc::trust_me`: APPLY4 (its automation step takes 54–60 s; it was always that slow), the dispatch loop `rocq_interprete_slice` and its 8 range dispatchers (a single 62-case switch exceeded 60 s in `split_blocks` alone). Model.v gained `handler_x`, `step_all`, `collect`/`gc_step`/`vm_step` and the C-only conditions `c_ok`, all additive.
- **Trusted runtime specifications (`c/src/vm_state.h`).** `rocq_alloc_small` (Alloc_small with Setup/Restore_after_gc: new address map, collected heap, fresh block), `caml_alloc_shr` (stated as permissively as `rocq_alloc_small`, i.e. it may also collect, which OCaml 4.14's does not), `caml_initialize` (first write of a field), `rocq_check_stack` (CHECK_STACK and the pending-signal check: state unchanged up to a collection and a new layout, capacity does not shrink). **Not modelled:** an OCaml exception raised by a signal handler during the signal check (`Handle_potential_exception`). `rocq_bad_opcode` (default case of the dispatch) requires an uninhabited proposition, so verified code never reaches it.
- **Deviation from decision (2) on code pointers.** Caesium encodes pointer bytes in the opposite byte order to integers, so a code pointer stored in a block field and read back as a word changes value. The verified copy therefore stores code pointers into value fields as integers (`Field(v, 0) = (value)p`, reads `(code_t) Field(v, 0)`), recorded as `caesium` rows in `c/DISCREPANCIES.md`; upstream does the same store through `Code_val` without the explicit cast. Relies on GCC/Clang round-tripping pointers through `intnat` unchanged (part of the trusted C-compiler assumptions).
- **RefinedC proof times (thresholds 10 s per step, 30 s per file).** Over the thresholds at the checkpoint: ACCUMULATE (steps 29–45 s, file 162 s), GRAB (32 s, file 67 s), APPLY3 (40 s, file 59 s), APPTERM3 (25 s, file 42 s), MAKEBLOCK (file 42 s), RETURN (22 s, file 37 s), APPLY2 (23 s, file 36 s), CLOSURE (11 s, file 33 s), APPLY1 (15 s), SWITCH (14 s), APPTERM2 (12 s). Cause: Lithium handles every stack slot read or written with index rewriting; a dedicated stack-array subsumption rule (one pure side condition per stack update) is being written to bring them under the thresholds and to verify APPLY4.
- **L3 → L2 refinement, extended (`theories/Refine/SimExt.v`).** `handler_x_refine` covers every extra L3 handler; `gc_step_refine` shows a collection preserves the relation (stuttering step); `vm_run_refine` refines whole L3 runs, collections included. `Print Assumptions vm_run_refine`: closed under the global context; no new hypotheses (where L3 accepts more than L2 the proof uses L2 safety). `repr_val` relates `Vcode` (Abstract_tag block holding the code pointer) and `Vretaddr` (the stack word itself), as MAKESWITCHBLOCK builds them. Open: L3 has no handler for MAKESWITCHBLOCK, BRANCH, ENSURESTACKCAPACITY, PUSHENVACCMANY yet; the `acc_pc` hypothesis remains until Model.v represents the static `accumulate` code.

- **Hard time limit raised to 3 minutes (user decision).** Any command is stopped after 180 s (`theories/dune`, `.mcp.json`, `scripts/rocq-timing.sh`); the warning thresholds are unchanged (2 s for hand-written Rocq; 10 s per step and 30 s per file for RefinedC's generated proofs).

- **M1 slice theorem (`theories/Main/Slice.v`).** `slice_gen` is parameterised by the L3 step relation (`runs_refine vstep prog gd`, the shape of `vm_run_refine`), so it can be re-instantiated with `vm_step_full` once the four missing L3 handlers land; `slice_theorem` instantiates it with `Model.vm_step`, `slice_closed` is the closed-term case. Statement: for a typed term `t` translated to `l`, compiled to `P`, if an L3 run of `P` from a state representing the initial L2 state reaches `final` with result word `r` (exactly the pure postcondition of `rocq_interprete_slice`), then `r` represents the accumulator of a halted L2 run, related to the L1 value `v` of `l`, and `t ⇝* t'` with `v` denoting `t'`. Assumptions: MetaRocq's trusted base only. Explicit hypotheses: typing, `wf_lam` (compiler side conditions), **L1 termination `eval ρ l v`** (the simulation goes forward only; to be discharged by the converse simulation or by MetaRocq's normalization plus L1 progress), the free-variable calling convention (vacuous for closed terms), the L3 loading of the program, `prog_acc`, `prog_int32`. The C link is at the level of the loop's postcondition: the loop is still trusted, and RefinedC's generated theory depends on `VMC`, so `theories/` cannot import it. Caveat: `vm_step` lacks MAKESWITCHBLOCK, BRANCH, ENSURESTACKCAPACITY, PUSHENVACCMANY, so until `vm_step_full` is used the theorem is vacuous for programs containing them.

- **Last L3 handlers (`Model.v` `handler_y`, `theories/Refine/SimSwitch.v`).** MAKESWITCHBLOCK (non-cofix cases), BRANCH, PUSHENVACCMANY and ENSURESTACKCAPACITY, with `handler_full`/`step_full`/`gc_step_full`/`vm_step_full` (existing definitions unchanged). `vm_run_full_refine`: closed under the global context. `rocq_global_data` (`gdp`) is a parameter, as the C reads it, and a GC root (CAMLparam2), so `gc_step_full` keeps it; the trusted C allocation specs (`c/src/vm_state.h`) must be extended to root it before the C proof of these handlers. **Deviations:** MAKESWITCHBLOCK allocates its 4–5 blocks in one L3 step (the C may collect between them; argued equivalent to one collection before the handler, to be justified by the C proof or by interleaving collections in L3); PUSHENVACCMANY excludes `size = 0` and requires `0 ≤ first` and enough fields (the C does not check); MAKESWITCHBLOCK requires non-negative `annot`/`sz`; ENSURESTACKCAPACITY only advances pc (reallocation changes only the layout). **New hypothesis `gd_tailcall`:** field 1 of a global annotation is never a foreign value (L2 decides `Is_tailrec_switch` on values, L3 and C compare words); holds for the compiler's global data (`annot_switch` records), lemma for `compile_program` still to be written.

- **One-hole congruence for `convSpecη` (`theories/Spec/ConvEta.v`).** Rule `convη_ctx π t u : Σ ;;; Γ ,,, stack_context π |- t =η u → Σ ;;; Γ |- zipc t π =η zipc u π`, with MetaRocq's `PCUICPosition` stacks as they are; it reaches every position (tApp, tLambda/tProd/tLetIn, tCase parameters/return type/scrutinee/branches, tProj, tFix/tCoFix types and bodies, arrays) except tEvar (no stack entry; no typing rule) and the binder contexts of a match (not positions, as in PCUICPosition). Single-position congruences have no side condition; congruences changing several positions (`convSpecη_App`, `_Lambda`, `_Prod`, `_Case`, `_Fix`, `_CoFix`) chain steps by the well-scoped transitivity rule and so take `is_closed_context Γ` and both sides well-scoped (available in `conv_val`, where both sides are well-scoped). The old `convη_App`/`convη_Lambda` rules are gone (no users).

- **M1 closure (Rocq side).** `slice_theorem_full` (Main/Slice.v) instantiates the slice theorem with `vm_step_full`, restricted to runs from a heap holding the global data (`repr_gd`, preserved by `vm_step_full`, Refine/SimFull.v); `gd_tailcall` holds for every compiled program (`compile_program_tailcall`), with no hypothesis. `vm_safe_full_of_l2` (Refine/Safe.v): from L2 safety, the C loop's precondition `vm_safe_full` (Loop.v's `vm_safe` with `vm_step_full`, `handler_full`, `loop_ops_full`) holds; `vm_safe_full_compiled` (Main/SliceSafe.v) for compiled programs. Assumptions: closed, resp. MetaRocq's trusted base. **Derived from L2 safety:** existence of every L3 step (fresh blocks included), MAKEBLOCK tags < 256, APPLY `n > 0`, SWITCH tags and targets, `0 ≤ extra`. **Named hypotheses (`l2_ok`) not derivable from L2 safety:** for the step itself, SWITCH `sizes ≥ 0` (L3 reads a signed word, L2 `mod 2^32`; fewer than 2^23 constant constructors) and PUSHFIELDS `n ≥ 1`; for `c_ok`, static facts of compiled code (CLOSURE `2 + nvars ≤ Max_young_wosize` and labels in the code, PUSH_RETADDR labels, GRAB at position ≥ 1, CONSTINT `n ≥ 0`, ENVACC `2 + n < 2^31`, PUSHACC `n ≥ 1`) and dynamic bounds (`extra ≤ tagged_max`, GRAB `extra + 4 ≤ Max_young_wosize`, SWITCH never on an atom `Vblock t []`); stack capacity `length sp + 3 ≤ cap` (the C maintains it by reallocation, which the fixed `cap` of L3 does not model; M2). Loop.v's `vm_safe` (on `vm_step`) cannot hold for compiled programs reaching the four `handler_y` opcodes: the loop must move to `vm_safe_full`.
- **Validating the trusted links (F), first version.** `scripts/check-rewrites.sh` (`tools/check_rewrites.py`, part of `scripts/check.sh`) checks every `ORIG:` comment of `c/src/` against upstream (inside the upstream handler of its `step_<OP>`) and against the location recorded in `c/DISCREPANCIES.md`, and every quoted original of the table against upstream; it passes on the current tree after bookkeeping fixes to rows 15, 16, 17, 29, 30, 31, 102 (line numbers, schematic `n` replaced by `...`, quotes completed). `scripts/difftest.sh` (`tools/difftest/`) compares the extracted compiler model with Rocq's `Vmbytegen`/`Vmemitcodes` on genlambda's own lambda terms: 45 terms (analogues of `Compile/Tests.v`, terms from `rocq/test-suite/`, including a type with 257 constructors with arguments), no unexplained difference. Deviations it exposes: genlambda's output is not always in the model's IR, since `Genlambda.optimize` substitutes the arguments of β-redexes that are variables or values and turns the others into `Llet`, and genlambda builds closed constructor applications as pre-built constants `Lval` (compiled with `GETGLOBAL`), neither of which `Translate.v` produces, so the model is not yet tested (nor proved) on the code the VM actually compiles for such terms; and the return-type code of a match may add free variables to the closure environment (`vmbytegen.ml:717` shares `in_env`), which the placeholder does not.

- **Return types of matches, sorts, inductive types, products (branch `case-type`).** L1 (`theories/Lambda/`): `Lcase ci pt scrut brs` with `pt` the translation of the predicate `fun pcontext => preturn` (genlambda's `lt` after `Inductive.expand_case`, `lambda_of_pred`), `Lsort s`, `Lind ind` (empty universe instance only), `Lprod dom (Llam [na] B)` (codomain abstracted without merging, as genlambda). Values: a product is `Vblock 0 [vd; vc]` (the VM's `0_[dom | codom]`), a sort or inductive type is an accumulator with atom `Asort`/`Aind`; the switch atom `Aswitch acc ci ρ pt brs` stores `pt` unevaluated, as the VM stores `sw_type_code`. `da_switch` now ties the denoted predicate to `pt` (the M1 gap "return predicate existentially quantified" is closed); `eval_sound` re-proved (`cs_prod`, `den_prod`, `da_sort`, `da_ind`). Deviations: a match on a product is stuck (`eval_case_block` requires `0 < tag`; the VM would send the block to MAKESWITCHBLOCK, ill-typed anyway); predicates with let-ins in `pcontext` are rejected (genlambda would emit `Llet`); `tInd` with a universe instance is rejected (only the `Global` case of vmbytegen is ported). Compiler: the return type is compiled as vmbytegen does (`ret_env`: own `max_stack_size`, shared `in_env`, so its free variables are captured by the enclosing closure), replacing the `[Kpop sz; Kstop]` placeholder; `Lsort`/`Lind` compile to `Kconst (Const_sort/Const_ind)`, emitted as GETGLOBAL/PUSHGETGLOBAL with a relocation; their global datum is the accumulator of the atom, whose OCaml payload is the foreign value named by the new `glob_env` fields `ge_sort_key`/`ge_ind_key` (`Emit.value_of_const`); `Lprod` compiles exactly as `Lmakeblock 0 [dom; codom]` (`compile_lam_prod`). L2: new opcodes GETGLOBAL, PUSHGETGLOBAL (`Igetglobal`, `Ipushgetglobal`, tests in `Machine/Tests.v`). Proofs: `vr_block` now allows tag 0 (products), new `ar_sort`/`ar_ind`; `ar_switch` does not relate `pt` to the code at `typlbl` (readback will need it); `wf_lam` also requires the return-type code to be well formed. Theorem statements unchanged; `Print Assumptions` unchanged. L3: GETGLOBAL/PUSHGETGLOBAL handlers added to `handler_y` (`hy_getglobal`, `hy_pushgetglobal`; a negative slot is excluded, as for MAKESWITCHBLOCK's annotation), refined in `SimSwitch.handler_y_refine`, with progress (`Progress.v`) and in `loop_ops_full` (`Safe.v`); `globals_tailcall` (Slice.v) covers the new global data (field 1 of an accumulator is its info word `Val_int(2)`). Open for L4: the C proofs of GETGLOBAL/PUSHGETGLOBAL (they read `rocq_global_data`, so they need the allocation specs to root it, as MAKESWITCHBLOCK).

- **`Llet` and `Lval`, the VM's optimisation passes (branch `llet-lval`).** L1 (`theories/Lambda/`): `Llet na d b` (evaluate `d`, then `b` with its value as `Lrel 0`) and `Lval c`, `c : sconst` a tree of constant constructors and blocks with logical tags (`value_of_sconst`). `Optimize.v` ports the passes `Vmlambda.lambda_of_constr` runs after translation, as separate passes after `lambda_of_term` (unchanged): `lval_pass` (the `as_value` case of `Genlambda.makeblock`, bottom-up), `Genlambda.simplify` (whole, including its `Llet` cases; substitutions as functions `nat -> lambda`; structurally recursive on a fuel argument because OCaml's `simplify_app` simplifies substituted arguments; with fuel `vm_fuel l` the result is OCaml's, on fuel exhaustion the pass falls back to plain substitution, which is also proved correct) and `Genlambda.remove_let` (with `occurrence`/`occur_once`/`is_value`); `vm_lambda_of_term` composes them. Nothing of `optimize` is left unported on the fragment. Correctness is stated against PCUIC, not against the unoptimised code: `Otr.v` defines `otr Σ t l` ("`l` is code for `t` up to substitutive reduction `sred`"; an abstraction is code for any term whose application to fresh variables has the body as code, which covers merged binders, eta-expanded constructors and beta-reduced redexes; `Llet` is code for an application whose argument it binds; `Lval` for a constructor tree); `lot_otr` (translation), `vm_lambda_otr` (OptimizeCorrect.v: `lval_pass`, `csubst`, `simplify` for any fuel, `remove_let` preserve `otr`), and `eval_sound_otr`/`eval_ok_of_typed` are proved for any `otr`-related code, so `eval_sound` holds for the code the VM runs. `denote`'s closures and switch atoms are now stated with `otr` (`clos_src` removed). Compiler: `Llet` as vmbytegen (`push_local`, body compiled first, `add_pop 1`), `Lval` as `Kconst (Const_val c)` (GETGLOBAL/PUSHGETGLOBAL; global datum `Emit.value_of_sconst c`, blocks with tags >= 245 nested as `code_makeblock` nests them). Simulation: `sim_let`, `sim_val`; `Post`/`P_eval` now execute the leading `Kpop`s of a continuation symbolically and bound the pending pushes of the emission window (`matchkp`, `pend`), needed because nested lets merge their pops (`add_pop`). Deviation/new hypothesis: `wf_lam` requires that an `Llet`'s definition is not a variable; without it the theorem is false: `Llet x (Lint 0) (Llet x (Lrel 0) (Llet x (Lrel 0) (Lrel 0)))` is emitted as `CONST0; PUSHACCMANY 0 3`, and PUSHACCMANY (rocq_interp.c:421-431) reads stack slots it has not written yet, as the peephole rule of `vmemitcodes.ml` assumes the pushed values are not read back. `simplify` substitutes variable definitions, but `remove_let` can produce one (`let y := (let z := e in x) in ...` becomes `let y := x in ...`), so the real VM may emit such code: possible upstream miscompilation, not confirmed on Rocq (to test with the differential test). Statements changed: `compile_program_correct_typed`, `slice_theorem*`, `vm_safe_full_compiled` take `vm_lambda_of_term Σ t = Some lam` instead of `lambda_of_term`; `eval_ok_of_typed` takes `otr t l`. `Print Assumptions` unchanged.

## Working conventions

- **Progress reports every 10 minutes** while work is running: what was done, what is in progress, and any blockers.
- **Delegate to subagents**, especially proofs: independent lemmas, handlers or files go to parallel subagents, each briefed with the relevant definitions and the statement to prove. Their results are checked by building before a box is ticked.
- **Commit messages are short and say what changed, not how** (e.g. "Prove ACC handler", "Add accumulator semantics").
- **Tick the plan.** When a task is done, tick its box in `PLAN.md` in the same commit.

## Trusted base (to be documented as assumptions)

- The OCaml-side compiler, conversion and readback agree with their Rocq models. This is checked by testing in F, not proved.
- The specifications of the OCaml runtime: allocation, GC (the collector model in `theories/Repr/GC.v`) and callbacks; foreign values are kept alive by the OCaml side. The trusted C-level specs are in `c/src/vm_state.h`; an OCaml exception raised by a signal handler during the VM's signal check is not modelled.
- Computed-goto dispatch equals switch dispatch.
- Implementation-defined C behaviour as in GCC/Clang: two's-complement integer conversions (e.g. `Val_long`).
- The OCaml runtime is OCaml 4.14 (this switch); OCaml 5's allocation path is not covered.
- The rewrites listed in `c/DISCREPANCIES.md` preserve the behaviour of the upstream C code.
- The C compiler, and Cerberus/Caesium's model of C.
- MetaRocq's own axioms: the guard condition, and normalization where it is used.

## Main risks

| Risk | Mitigation |
|---|---|
| A moving GC inside Caesium: any allocation may move blocks, so a heap pointer held in a C local across it dangles; Caesium cannot express moving memory, and ignoring it would be unsound | The split in workstream D: non-moving functional proofs, a rooting-discipline type, and one glue lemma. Try all three in M1 on the allocating opcodes (`CLOSURE`, `MAKEBLOCK`, `GRAB`) before scaling up. |
| Proof size and time for 141 handlers | One function per handler; `RC_FOCUS`; custom Lithium rules for VM types. |
| Mismatch between PCUIC and Rocq's kernel (eta, primitives, casts) | Keep the extensions in workstream A small and explicit, as named definitions. |
| The C variant drifts from the original | Build Rocq with it and diff against the original (F). |

## Verification

- `dune build` of `theories/`, with no `Admitted` in the final development.
- `refinedc check` on every C file in `c/src/`.
- The rewrite check passes: every `ORIG:` comment matches upstream and every rewrite is listed in `c/DISCREPANCIES.md`.
- `Print Assumptions vmc_conv_sound` shows only the trusted base above.
- The differential tests in `tools/` pass: matching bytecode, and the VM test-suite passing on a Rocq built with the verified interpreter.
- Use the `rocq` MCP server (`build`, `step`, `check`) for interactive proof work.
