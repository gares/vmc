# conv3diff results (2026-12-13; MAKEACCU rebuild 2026-12-14)

Three Rocq builds were tested, all made by `scripts/vmbuild.sh` with
unthreaded bytecode:

- **switch, 9.3.1.** Upstream's interpreter, with switch dispatch, at the pin
  `4ae830a` (9.3.1), in `../vmc-build-931` (now `VMBUILD`'s default):
  `scripts/vmbuild.sh switch`, then `scripts/conv3diff.sh -r switch`.
- **hybrid, 9.3.1.** The verified C handlers (all 80 opcodes of the verified
  dispatch, the fixpoint opcodes of `c/src/vm_fix.c` included; 81 with
  MAKEACCU since the rebuild of 2026-12-14, below, which also ran
  `hybrid-regs`) in upstream's
  interpreter at the same pin, OCaml side 9.3.1's: `scripts/vmbuild.sh hybrid`,
  then `scripts/conv3diff.sh -r hybrid`.
- **hybrid, 9.3.0 (superseded).** The older `../vmc-build/prefix-hybrid`,
  built before the re-pin: its OCaml side (`vmvalues.ml`, `vm.ml`) is
  9.3.0's, and it ran upstream's fixpoint handlers. Kept below for the
  comparison: it is where the 3 KNOWN pairs show.

**Verdict: 0 DIFF and 0 KNOWN on both 9.3.1 builds**, with the same counts
and the same values cross-checked: the verified C plus 9.3.1's OCaml side
agrees with `conv3` wherever `conv3` has a rule.

## switch, 9.3.1

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 2 (2 / 0) | 0 | 22 | 0 | **0** | 96 |
| `conv3/Conv3Pairs.v` | 60 | 59 (40 / 19; 1 flagged) | 0 | 0 | 1 | **0** | 918 |

- **Flagged** pairs are ill-typed pairs that `Vconv` and `conv3` both accept
  and the standard conversion rejects:
  - in convdiff's corpus, `illtyped_tag`, `illtyped_param` and
    `illtyped_domain`;
  - in this corpus, `switch_same_rtbl_ill_typed`: two matches over different
    inductive types with equal relocation tables.

  The VM relies on typing here (`vm_inv`).
- **The rocq-prover/rocq#22760 pairs AGREE** (`big_ext_bug`,
  `big_ext_bug_245`, `big245_last`): 9.3.1's `branch_arg` and `conv3`'s
  `branch_arg3` are the same, and both say not convertible.
- **GAP.** The 22 fixpoint pairs: `conv3` has no rule for fixpoints yet.
  - One of them, `fix_let_before`, is also the vm.ml:79 anomaly of `Vconv`
    (a fixpoint body without a leading lambda; convdiff's KNOWN).
  - The 2 AGREE pairs of `FixPairs.v` are fixpoints applied to constructors,
    which compute to plain values.
- **OUTSIDE.** The axiom `ax` (a `ConstKey` atom).

Readers exercised on 9.3.1, summed over the three files. The counts are values
cross-checked against Rocq's readers, with no difference:

| Reader | Count |
|---|---|
| closures | 2753 |
| partial applications (`RESTART`) | 23 |
| closures with an environment | 31 |
| accumulators of variables | 8812 |
| accumulators of inductive types | 183 |
| accumulators of sorts | 48 |
| accumulators with arguments | 71 |
| tail switches | 79 |
| non-tail switches | 18 |
| switch records with a stack | 97 |
| switches with extended-tag constructors carrying arguments | 12 |
| blocks | 274 |
| blocks of extended tag | 6 |
| products | 47 |
| integers | 714 |
| fixpoints met and not read | 41 |

## hybrid, 9.3.1 (verified C handlers)

Identical to switch, 9.3.1: the same verdicts on every pair and the same
reader counts.

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 2 (2 / 0) | 0 | 22 | 0 | **0** | 96 |
| `conv3/Conv3Pairs.v` | 60 | 59 (40 / 19; 1 flagged) | 0 | 0 | 1 | **0** | 918 |

The fixpoint values of `FixPairs.v` are now built and applied by the
verified `step_CLOSUREREC`, `step_GRABREC` and `step_OFFSETCLOSURE*`; their
22 pairs remain GAP because `conv3` has no fixpoint rule.

## hybrid and hybrid-regs, 9.3.1, with the verified MAKEACCU (2026-12-14)

Rebuilt after MAKEACCU was verified: 81 opcodes run the verified handlers,
`step_MAKEACCU` included (`scripts/vmbuild.sh hybrid`, `hybrid-regs`, then
`scripts/conv3diff.sh -r hybrid -r hybrid-regs`). Both builds give exactly
the table above: the same verdicts on every pair, **0 DIFF, 0 KNOWN**, and the
same reader counts.

MAKEACCU runs only in the conversion's fixpoint re-entries (`relaccu_code`,
`vmvalues.ml`). Counted with a gdb breakpoint on `step_MAKEACCU` in the
`hybrid` build (where it is a real function): 40 runs while compiling
`FixPairs.v`, none for `ConvPairs.v` and `Conv3Pairs.v`. So the 24 pairs of
`FixPairs.v` now exercise the verified MAKEACCU; their 22 GAP are still the
missing fixpoint rule of `conv3`.

## hybrid, 9.3.0 (superseded: verified C handlers but upstream's fixpoint handlers; 9.3.0 OCaml side)

| Corpus | Pairs | AGREE | KNOWN | GAP | OUTSIDE | DIFF |
|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 82 (54 / 28; 3 flagged) | 3 | 0 | 0 | **0** |
| `conv/FixPairs.v` | 24 | 2 | 0 | 22 | 0 | **0** |
| `conv3/Conv3Pairs.v` | 60 | 59 | 0 | 0 | 1 | **0** |

The 3 KNOWN pairs are rocq-prover/rocq#22760:
- `Vconv`, with 9.3.0's `branch_arg`, says convertible;
- `conv3`, whose `branch_arg3` builds the branch argument of an extended tag
  with the variables `k ..`, says not convertible, as does the standard
  conversion.

This is the discrepancy convdiff reported on 9.3.0. Here it shows at the word
level, while the real interpreter runs the branch code that the model chose.

## Mutation check

Each mutation below was applied to the extracted checker, which was then
rebuilt and run on the hybrid (the 9.3.0 one). Each one is caught:

| Mutation | DIFF in ConvPairs / Conv3Pairs |
|---|---|
| `closure_arity` of `GRAB n` read as `2 + n` | 14 / 19 (before the oracle guard: Rocq segfaulted) |
| `closure_arity` of `RESTART; GRAB n` read as `5 + n - wosize` | 5 / 12 |
| annotation `tailcall = false` decoded as `true` | 2 / 8 |
| `branch_arg3`'s fresh variables starting at `k + 1` (the 9.3.0 bug, on every tag) | 2 / 0, and the 3 KNOWN become AGREE |

## DIFFs

None on any build. There is no finding against `conv3`, and none against
upstream beyond the known ones: #22760 (9.3.0 only) and the vm.ml:79 anomaly
(9.3.0 and 9.3.1).
