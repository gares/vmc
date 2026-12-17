# VMC, round 2: constructor tags above 245 and cumulativity

*2026-12-17. Two restrictions of [round 1](round1.md) lifted: the bound on the number of non-constant constructors, and the conversion problem (`CONV` only). Primitive integers, arrays and floats, cofixpoints and universe polymorphism are not started.*

## Result

`vm_conv_sound` (`theories/Main/Top.v`) now states the call the kernel makes, `Vconv.vm_conv CUMUL env ct expected_type` (`kernel/typeops.ml`): for two **types** `t1 : tSort s1` and `t2 : tSort s2`, of any sorts, if the verified interpreter ran on both and the word-level test `conv3` accepts with the conversion problem `pb`, then `t1 ≤η t2` for `Cumul` and `t1 =η t2` for `Conv`.

- **No hypothesis added.** `wf Σ`, `masks_ok`, `mono_inds`, `eta_inv`, `Hrtbl` and the two `vm_ran` records are those of round 1.
- **The round 1 statement is kept** as `vm_conv_sound_same_type`: two terms of convertible types, now also with a `pb`.
- **Inductive types with any number of constructors.** The hypothesis-free bound of round 1 (non-constant constructor tags below 245) is gone from the compiler's well-formedness condition and from the main theorems.
- **Axioms:** unchanged. `scripts/assumptions.sh` audits 10 main theorems: 36 axioms, all in the trusted base.
- **No `Admitted`**, and no change to the C or to its RefinedC proofs.

## What was done

### Constructor tags of 245 and more

Rocq's VM has 245 block tags for constructors (`Obj.last_non_constant_constructor_tag`). A non-constant constructor of tag `t ≥ 245` is the block `[245 | t − 245 | args]`, and a match reads the real tag in field 0 before a second `SWITCH`.

- **Decision: L1 stays logical.** The λ-IR keeps the constructor's tag; the nested block appears in the compiler, as in `vmbytegen.ml`, and in the L1–L2 value relation (`block_val`, `vr_block` in `theories/Compile/`).
- **Compiler model:** `code_makeblock` and the two-level switch were already modelled; the well-formedness condition `wf_lam` no longer rejects large tags. It keeps the bounds the bytecode format imposes (the tag offset is an immediate, sizes fit the operands of `SWITCH`).
- **Conversion test on words** (`theories/Main/ConvL3Read.v`): reading the head of a block follows the nesting (`nest_fields`).
- **One premise added,** on the rule for primitive projections: the record's tag is below 245. It is discharged by typing (`proj_tag_small`): a record has one constructor.
- **No C change:** the interpreter does not know about the nesting, which is entirely in the compiled code.

### Cumulativity

- **Specification** (`theories/Spec/CumulEta.v`): `≤η` is the transitive closure of `=η` (round 1's conversion with eta) and MetaRocq's declarative cumulativity `cumulSpec`. `pbη pb` is `=η` for `Conv` and `≤η` for `Cumul`.
  - MetaRocq still has no eta rule in its specification. The eta added to its checker on branch `9.1` (PRs #1357, #1383) is behind a flag documented as unverified. `=η` and the hypothesis `eta_inv` therefore stay.
- **The test takes `pb` exactly where `vconv.ml` does:** the comparison of two sorts, the codomain of a product, and the head of a neutral term. Arguments, stacks, λ-bodies, fixpoints and branches stay in `Conv`. This is done in the five models of the test: `Lambda/Conv.v`, `Lambda/ConvFun.v`, `Main/ConvM.v`, `Refine/ConvL3.v`, `Test/ConvL3Check.v`.
- **These are also the positions where MetaRocq's `cumulSpec0` propagates `pb`,** so each acceptance of the test in `Cumul` is an instance of a MetaRocq rule.
- **One new fact was needed.** `vconv.ml` passes `pb` under *all* the common binders of the two codomain closures (`decompose_vfun2`), whereas cumulativity does not cross a λ. This is sound because the codomain of a product is a type and never evaluates to a closure.
  - It is a new field of the invariant on compared pairs, `inv_prod_cod` in `vm_inv`.
  - It is discharged for well-typed pairs by typing alone (`VmInv.R_vm_cod_not_clos`), so it is not a hypothesis of the main theorems.
- **Not modelled:**
  - cumulative inductive types (`convert_inductives pb`); they are polymorphic, and `mono_inds` excludes them;
  - `vm_conv`'s syntactic pre-check before the VM runs, which only accepts terms already related by `pbη pb`.
- **Comparison of sorts:** MetaRocq's `compare_sort Σ pb` stands for the kernel's `sort_cmp_universes pb`, as it did for `Conv` in round 1. Their agreement is assumed, not proved.

### Tooling

- **macOS support.** macOS refuses `ulimit -v`, so `scripts/memcap.sh` enforces the 20 GB cap with a watchdog on resident memory. Setup, the collector (through colima) and `otel/claude.sh`, a launcher that enables telemetry, are documented in `README.setup.md`.

## Not done, not checked

- **The differential tests of the conversion models are not adapted to `pb`.** `scripts/convdiff.sh` and `scripts/conv3diff.sh` still call the models without `pb` and were not rebuilt; they are expected not to build at this commit. They need the `pb` argument and pairs in `CUMUL`. The round 1 results (136 and 197 pairs) hold for the commit of round 1 only.
- **Not rerun in this round:** `scripts/check.sh` (RefinedC check, rewrite audit) and `scripts/difftest.sh`. The C and the compiler model's code generation did not change.
- **No differential test has a constructor of tag 245 or more** against Rocq's compiler in this round's corpus; this was not checked.

## Timing

Measured on a different machine from round 1 (16 cores, arm64, macOS, against 8 cores), so the two columns are not comparable file by file.

| | Round 1 | Round 2 |
|---|---|---|
| Proof files | 243 | 245 |
| All ok | yes | yes |
| CPU, one file at a time | 22.6 min | 17.4 min |
| of which RefinedC (L4) | 17.0 min | 12.9 min |
| of which hand-written theories | 5.5 min | 4.5 min |
| Largest resident memory | – | 1.6 GB |

Source: `logs/proof-timing/2026-12-17.tsv`.

- **Hand-written theories:** no step over 2 s. The new file `Spec/CumulEta.v` takes 1.8 s.
- **RefinedC:** every file is under 2 min; the slowest is APPTERM, 49 s.
- **Steps over 10 s** (warnings, both known from round 1 and untouched by this round):
  - APPTERM, `all: try (by vg_solve)`: 37 s in the full run, 11.6 s when rerun alone. Round 1 reported the same instability.
  - MAKESWITCHBLOCK, `repeat liRStep; liShow`: 13.5 s.
- **Size:** 113 Rocq files in `theories/`, 59.7k lines.

## Cost

This round is one session, 2026-12-17 13:30 → 18:19 in the telemetry. The collector was not running before 13:30, so the morning (reading the project and installing the environment, no proof) is not counted.

| | Round 2 | Cumulative |
|---|---|---|
| Estimated API cost | **55 USD** | 2,100 USD |
| API calls | 528 | 17,694 |
| Output tokens | 0.43 M | 17.4 M |
| Cumulative API time | 1.2 h | 44.0 h |

Source: `reports/cost-2026-12-17.md`, from `scripts/cost-report.sh` (list prices, heuristic split over layers).

| Work | USD (est.) | API calls | API time | Output tokens |
|---|---|---|---|---|
| Constructor tags (one subagent) | 20.5 | 252 | 32 min | 0.20 M |
| Cumulativity (one subagent, two resumptions) | 13.7 | 134 | 20 min | 0.13 M |
| Coordinator (discussion, setup, review, merges) | 20.6 | 142 | 19 min | 0.10 M |

- **The cumulative figure misses some work.** The commits of 2026-12-16 and of the morning of 2026-12-17 (READMEs, `Top.v`, website, benchmarks) come from sessions whose telemetry is not in the repository.
- **Working method.** The constructor work ran as one sequential subagent and felt slow. For cumulativity the design was agreed first, then one subagent set up all the statements with the hard proofs left open, to be closed by parallel agents. Only one lemma stayed open, so no parallel phase was needed.

## Next

- Adapt `convdiff` and `conv3diff` to `pb`, with pairs in `CUMUL` (sorts, products) and constructors of tag 245 and more.
- Primitive integers, arrays and floats.
- Cofixpoints.
- Exceptions raised by the GC and by signals.
- Universe polymorphism (`SUBSTINSTANCE`, instances as first arguments), which cumulative inductive types depend on.
