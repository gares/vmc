# VMC, round 1: Rocq 9.3.1's VM conversion, proved against MetaRocq

*2026-12-14. Infrastructure, the core fragment and the main theorems complete; cofixpoints, int63, floats and `vm_compute` not started.*

## Result

`vm_conv_sound_l3_typed'` (`theories/Main/MainL3Typed.v`) states: if two well-typed terms with convertible types are compiled by the modelled compiler and run by the **verified C interpreter**, and the word-level model of `vconv.ml` accepts the resulting heap values, then the terms are related by MetaRocq's conversion extended with eta.

- **Fragment covered:** λ, inductive types and matches, fixpoints, primitive projections and global constants.
- **Axioms:** only MetaRocq's base (the guard checker and its correctness, functional extensionality) and Rocq's primitive-type axioms. `scripts/assumptions.sh` audits this on 9 main theorems: 36 axioms, all in the trusted base.

## Main choices

1. **Target: Rocq 9.3.1.** The release is pinned at commit `4ae830a3`, the backport PR #23012. It includes the upstream VM fixes found or confirmed along the way (#22931, #22793, #22811, #22652, #22869).
2. **Five layers, one refinement per step.**

   | Layer | Content |
   |---|---|
   | L0 | MetaRocq + `convSpecη` |
   | L1 | λ-IR with accumulators |
   | L2 | abstract machine |
   | L3 | memory model on words |
   | L4 | C verified in RefinedC |

3. **Mirror the VM.** Every model keeps the VM's data layout and dispatch decisions. The VM's own assumptions, typing above all, become explicit hypotheses, never extra checks in the model.
4. **Verify the C, model the OCaml.**
   - The C interpreter is verified: 82 of 141 opcodes. The rest are primitive operations, cofixpoints (both not yet covered) and `SUBSTINSTANCE` (out of scope).
   - The OCaml compiler (`vmbytegen`) and conversion test (`vconv`) are modelled in Rocq and validated by differential testing, not proved.
5. **Minimal, audited C rewrites.** The C is a copy of `kernel/byterun`, changed only where Cerberus/Caesium rejects a construct or treats it as undefined behaviour.
   - Each change carries an `ORIG:` comment and a row in `c/DISCREPANCIES.md` (139 rows).
   - `scripts/check-rewrites.sh` checks every row against the 9.3.1 sources.
6. **GC, split in two.** Handlers are proved against a non-moving heap with explicit `gc_step_full` steps. The rooting discipline is part of the trusted runtime specification.
7. **Switch dispatch is verified, threaded code is trusted.** The build with the verified handlers inlined runs at 0.97–1.01× upstream's switch build and 1.04–1.23× stock (threaded) Rocq. It passes the test-suite: 2376/2376 tests on the full suite, 169/169 on the VM suite.
8. **Typing instead of normalization.** The conversion test's re-entries into the machine (applying closures to fresh variables, match branches, fixpoint bodies) are backed by machine runs, and typing guarantees they don't go wrong. No normalization or termination hypothesis is needed.
9. **Kept as hypotheses** (named, listed in [README.theorems.md](../README.theorems.md#what-is-trusted)):
   - `eta_inv`: eta metatheory of PCUIC. A user decision; it is research-level and not VM-specific.
   - The loader facts:
     - the global-data slots of constants;
     - the switch annotation table, `Hrtbl`;
     - the decoding of atoms.
   - `masks_ok`: an environment condition.

## Findings

- **9.3.0 VM soundness bug** (PUSHACCMANY, rocq-prover/rocq#22930). It is reproduced by `tools/difftest/upstream/pushaccmany.v`, which proves `False` on 9.3.0. It is fixed in 9.3.1.
- **Off-by-one in the 245/246 constructor threshold** (#22760, `branch_arg`). A draft upstream PR is in `tools/difftest/upstream/`; the bug is fixed in 9.3.1.
- **Open in 9.3.1:** an assertion failure at `vm.ml:79` (`decompose_vfun2`) on a fixpoint body of arity 0. All difftests flag it as KNOWN.
- **Specification bugs caught by the proofs:**
  - a too-strong `pam_ok`;
  - GRABREC's precondition on `sp[rec_pos]`;
  - an unsatisfiable `vm_inv`, which made one theorem vacuous for a while.

  All were fixed.
- **Differential tests,** all at 9.3.1, 0 unexplained differences:

  | Test | Model vs Rocq's real component | Result |
  |---|---|---|
  | difftest | compiler vs `Vmbytegen` | 242/243 EXACT |
  | convdiff | L1 conversion vs `Vconv` | 136 pairs |
  | conv3diff | word-level conversion vs `Vconv`, on real VM heaps | 197 pairs |

## Timing

- **Limits** (`CLAUDE.md`):
  - hand-written steps: 2 s;
  - RefinedC: 10 s per step, 2 min per file;
  - hard stop: 3 min per command;
  - memory: a 20 GB cap on every Rocq run, added after a runaway `rw` took one worker to 42 GB and the kernel's OOM killer took the session down.
  - Heavy runs take turns through one `flock` lock.
- **Checking all proofs, one file at a time:** 22.6 CPU-min (`logs/proof-timing/2026-12-14.tsv`, 243 files, all ok).
  - RefinedC (L4) accounts for 17 min of it; the hand-written theories for about 5.5 min.
  - A full parallel `dune build` takes about 10 min wall-clock on 8 cores.
  - Size: 111 Rocq files, 59k lines.
- **RefinedC speed-up:** down from 1289 s to 947 s of CPU (−23% against a corrected baseline). The main gains came from cheaper rewriting and from extracting shared C helpers (return-frame pop, CLOSUREREC).
  - Every file is under 2 min.
  - Steps over 10 s: MAKESWITCHBLOCK, 16 s. Further optimisation is on hold, to be done together with the user.
- **Timing noise:** APPTERM showed one-off outliers twice: a 53 s step in the full run, against 4.4 s when rerun alone, and 90 s in the speed-up's baseline. PUSHENVACCMANY behaved similarly (13.7 s against 9.3 s). Single runs of the RefinedC proofs are noisy, so judge thresholds on reruns.
- **Interactive proving:** subagents use the rocq MCP server with the same 180 s step limit.

## Cost (development, 2026-12-12 07:40 → 2026-12-14 11:30, about 52 h wall-clock)

| | Value |
|---|---|
| Estimated API cost | **2,048 USD** (OpenTelemetry, list prices) |
| API calls | 17,289 (cumulative API time 43 h across parallel agents) |
| Tokens | 17.0 M output · 6.0 G cache read · 0.10 G cache write · 0.33 M uncached input |
| Share by role | proof/implementation subagents 82 % · forks 8 % · coordinator 8 % · other 2 % |
| Output | 644 commits, 111 Rocq files (59k lines), 4.7k lines of verified C |

- Cost is dominated by cache reads of long subagent contexts. Of the output tokens, 89% are written by subagents doing proofs.
- **Per layer** (`reports/cost-2026-12-14.md`, from `scripts/cost-report.sh`). The split of tokens over layers is a heuristic based on the files each agent edited.

  | Layer | USD (est.) | Share | Proof CPU |
  |---|---|---|---|
  | L0 spec | 12 | 0.6% | 9 s |
  | L1 λ-IR and conversion | 357 | 17.5% | 1.1 min |
  | L2 machine and compiler | 388 | 19.0% | 1.3 min |
  | L3 memory model | 383 | 18.8% | 57 s |
  | L2–L3 refinement | 112 | 5.5% | 33 s |
  | L4 verified C | 206 | 10.1% | 17.0 min |
  | Integration (main theorems) | 270 | 13.2% | 1.5 min |
  | Tooling and difftests | 98 | 4.8% | – |
  | Coordination | 185 | 9.1% | – |
  | Unattributed | 30 | 1.5% | – |

- **Per instruction:** the L4 cost per opcode is in `reports/cost-2026-12-14-opcodes.tsv`. APPTERM is the most expensive opcode, at about 25 USD and 68 M tokens.

## Next

- **Cofixpoints** (mutable cells in L2, as decided) and primitive int63.
- **Floats.**
- **`vm_compute`**, with readback.
- **Open items of the integration work:**
  - a linking model for constants' global data;
  - fixpoint-valued constants;
  - the MAKESWITCHBLOCK proof step.
