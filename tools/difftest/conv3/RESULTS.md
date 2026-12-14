# conv3diff results (2026-12-13; MAKEACCU rebuild, fixpoint rules and constant atoms 2026-12-14)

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

**Verdict: 0 DIFF and 0 GAP on both 9.3.1 builds**, with the same counts and
the same values cross-checked: the verified C plus 9.3.1's OCaml side agrees
with `conv3` wherever `conv3` has a rule. Since `conv3` has the fixpoint rules
(`cw3_fix`, `cw3_fix_app`, `cs3_fix`, `conv_fix3`, the readings `wv_fix`,
`wv_fix_partial`, `wv_relaccu`, `wa_fix`), the 22 fixpoint pairs of
`FixPairs.v` that were GAP are 21 AGREE and 1 KNOWN (`fix_let_before`, the
vm.ml:79 anomaly of `Vconv`).

## Constant atoms in `conv3`, switch and hybrid 9.3.1 (2026-12-14)

`conv3` now has the `ConstKey` case of `conv_atom` (`ca3_const`: two `Aid`
atoms whose payloads decode as the same constant, then the stacks; the
decoder `dec_const` of `odec`), and the checker compares two `Aid` atoms by
their decoded keys (`id_key_c`, `cid_c`: two `RelKey`s by level, two
`ConstKey`s with `const_eqb`, a `RelKey` against a `ConstKey` not
convertible; proved sound). The plugin decodes the `id_key` of an `Aid`
payload by its tag (`dec_key`: `RelKey`, or `ConstKey` of a monomorphic
constant, compared with `Environ.QConstant.equal` as `Vconv` does).
`scripts/conv3diff.sh -r switch -r hybrid` (default `VMBUILD=../vmc-build-931`),
the same results on both variants:

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConstPairs.v` | 16 | 16 (11 / 5) | 0 | 0 | 0 | **0** | 96 |
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 1 | 0 | 0 | **0** | 805 |
| `conv/ProjPairs.v` | 11 | 11 (7 / 4; 1 flagged) | 0 | 0 | 0 | **0** | 90 |
| `conv3/Conv3Pairs.v` | 61 | 61 (41 / 20; 1 flagged) | 0 | 0 | 0 | **0** | 924 |

- **The 7 OUTSIDE pairs of `ConstPairs.v` AGREE**: `const_axiom`,
  `const_axiom_app`, `const_axiom_under`, `const_opaque` and `const_eta`
  (convertible: the same constant, then the stacks; eta applies an axiom of
  function type to a fresh variable), `const_axioms_diff` (two axioms:
  `const_eqb` says no) and `const_axiom_args` (the same axiom, different
  arguments). The axiom pair `axiom` of `Conv3Pairs.v` AGREE too.
- **New pair** `axiom_variable` (`Conv3Pairs.v`): `fun n => ax` against
  `fun n => n`, a `ConstKey` against a `RelKey`: not convertible on both
  sides.
- Readers: "accumulator: constant" (an `Aid (ConstKey _)` atom) 19 times in
  `ConstPairs.v`, 3 in `Conv3Pairs.v`.
- **Mutation**: `const_eqb` always true in the plugin makes
  `const_axioms_diff` a DIFF (`Vconv`: not convertible; `conv3`:
  convertible).
- **Not covered**: universe-polymorphic constants. A pair `pax@{Set}`
  against itself (`Polymorphic Axiom pax@{u} : Type@{u}`) is a reader DIFF
  before any comparison: the accumulator's first argument is the universe
  instance, which `whd_val` reads as a product and `whd_val_c` reads as
  nothing. The decoder leaves such constants undecoded (the checker would
  stop, OUTSIDE), but the cross-check of the arguments reports the reader
  difference first; the pair is not in the corpus.

## Global constants, hybrid 9.3.1 (2026-12-14; superseded by the section above)

`scripts/conv3diff.sh` (default variant `hybrid`, `../vmc-build-931`) with
the constant pairs of `conv/ConstPairs.v` (PLAN.md, finding "Global
constants"):

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConstPairs.v` | 16 | 9 (6 / 3) | 0 | 0 | 7 | **0** | 96 |
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 1 | 0 | 0 | **0** | 805 |
| `conv/ProjPairs.v` | 11 | 11 (7 / 4; 1 flagged) | 0 | 0 | 0 | **0** | 90 |
| `conv3/Conv3Pairs.v` | 60 | 59 (40 / 19; 1 flagged) | 0 | 0 | 1 | **0** | 918 |

The defined constants are values in the global data (closures, integers,
blocks) and AGREE; the 7 OUTSIDE pairs compare axioms or opaque constants,
whose accumulators carry the atom `Aid (ConstKey kn)`: `conv3` has no
`ConstKey` case (the word-level test never accepts two constant atoms;
sound, incomplete, `Refine/ConvL3.v`), so the checker stops on the payload.
The other corpora are unchanged.

## hybrid with PROJ, 9.3.1 (2026-12-14)

The hybrid rebuilt by `scripts/vmbuild.sh hybrid` with the verified PROJ
handler (82 opcodes of the verified dispatch), in a separate
`VMBUILD=../vmc-build-proj`, then `scripts/conv3diff.sh -r hybrid`: `conv3`
has the projection rules (`wa_proj`, `Z3proj`, `cs3_proj`).

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 1 | 0 | 0 | **0** | 805 |
| `conv/ProjPairs.v` | 11 | 11 (7 / 4; 1 flagged) | 0 | 0 | 0 | **0** | 90 |
| `conv3/Conv3Pairs.v` | 60 | 59 (40 / 19; 1 flagged) | 0 | 0 | 1 | **0** | 918 |

`ProjPairs.v` exercises the reader "accumulator: stuck projection" 31 times;
its flagged pair is `proj_record_eta` (a record against the constructor of
its projections: no eta for records in `Vconv`, so not convertible, where the
standard conversion has eta). `scripts/convdiff.sh` agrees on the same 11
pairs (primitive records are no longer SKIP there).

## switch, 9.3.1

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 1 | 0 | 0 | **0** | 805 |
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
- **Fixpoints** (`FixPairs.v`): every pair AGREE but one KNOWN.
  - Convertible (16): the same fixpoint up to names, bodies and types equal
    up to beta, recursive argument 1, partial applications (`VCfix_partial`,
    compared with `cw3_fix_app`), fixpoints stuck on a variable (`Zfix`
    zippers, `cs3_fix`), under a match, eta against a closure (`aw_fix`), a
    free variable of the block, mutual and nested fixpoints, a let-in between
    the lambdas, and the 2 fixpoints applied to constructors, which compute.
  - Not convertible (7): different bodies, different recursive arguments and
    different functions of the same block (`check_fix`: `VNot` before any
    run), different arguments of a partial application, a fixpoint against
    a closure (eta, then the fixpoint is stuck on the fresh variable), a
    stuck fixpoint against another.
  - **KNOWN**: `fix_let_before`, a fixpoint body without a leading lambda:
    its body closure has arity 0, `Vconv` raises vm.ml:79's anomaly
    (`decompose_vfun2`'s assertion; convdiff's KNOWN) and the checker stops
    at the same point on the arity (`SArity`: `conv_fun3` requires
    `0 < arity`).
- **OUTSIDE.** The axiom `ax` (a `ConstKey` atom).

Readers exercised on 9.3.1, summed over the three files. The counts are values
cross-checked against Rocq's readers, with no difference:

| Reader | Count |
|---|---|
| closures | 2795 |
| partial applications (`RESTART`) | 23 |
| closures with an environment | 33 |
| accumulators of variables | 9214 |
| accumulators of inductive types | 319 |
| accumulators of sorts | 48 |
| accumulators with arguments | 109 |
| accumulators stuck on a fixpoint (`fix_app`, `Zfix`) | 16 |
| functions of a fixpoint copy (`MAKEACCU`, read as `Aid (RelKey n)`) | 2 |
| fixpoints (`Vfix (f, None)`), through a `Closure_tag` pointer | 40 |
| fixpoints through an `Infix_tag` pointer | 3 |
| partial applications of fixpoints (`VCfix_partial`) | 4 |
| free variables of a block of fixpoints | 6 |
| tail switches | 119 |
| non-tail switches | 18 |
| switch records with a stack | 137 |
| switches with extended-tag constructors carrying arguments | 12 |
| blocks | 307 |
| blocks of extended tag | 6 |
| products | 101 |
| integers | 748 |

Each fixpoint read is also checked against Rocq's own readings of its block:
`current_fix`, `fix_types` (number and code pointers), `rec_args` (the
operand of each GRABREC) and `fix_env`.

## hybrid, 9.3.1 (verified C handlers)

Identical to switch, 9.3.1: the same verdicts on every pair and the same
reader counts.

| Corpus | Pairs | AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked |
|---|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 0 | 0 | 0 | **0** | 11881 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 1 | 0 | 0 | **0** | 805 |
| `conv3/Conv3Pairs.v` | 60 | 59 (40 / 19; 1 flagged) | 0 | 0 | 1 | **0** | 918 |

The fixpoint values of `FixPairs.v` are built and applied by the verified
`step_CLOSUREREC`, `step_GRABREC` and `step_OFFSETCLOSURE*`. The types of
the blocks, the bodies of `mk_fix_body` and the `MAKEACCU` closures of the
copies are run by the verified handlers too.

## hybrid and hybrid-regs, 9.3.1, with the verified MAKEACCU (2026-12-14, before the fixpoint rules)

Rebuilt after MAKEACCU was verified: 81 opcodes run the verified handlers,
`step_MAKEACCU` included (`scripts/vmbuild.sh hybrid`, `hybrid-regs`, then
`scripts/conv3diff.sh -r hybrid -r hybrid-regs`). Both builds gave exactly
the table of that time (22 GAP for the fixpoints, before `conv3` had its
fixpoint rules): the same verdicts on every pair, **0 DIFF, 0 KNOWN**, and the
same reader counts.

MAKEACCU runs only in the conversion's fixpoint re-entries (`relaccu_code`,
`vmvalues.ml`). Counted with a gdb breakpoint on `step_MAKEACCU` in the
`hybrid` build (where it is a real function): 40 runs while compiling
`FixPairs.v`, none for `ConvPairs.v` and `Conv3Pairs.v`. So the 24 pairs of
`FixPairs.v` exercise the verified MAKEACCU; their 22 GAP were the missing
fixpoint rule of `conv3`, since added (tables above).

## hybrid, 9.3.0 (superseded: verified C handlers but upstream's fixpoint handlers; 9.3.0 OCaml side)

| Corpus | Pairs | AGREE | KNOWN | GAP | OUTSIDE | DIFF |
|---|---|---|---|---|---|---|
| `conv/ConvPairs.v` | 85 | 82 (54 / 28; 3 flagged) | 3 | 0 | 0 | **0** |
| `conv/FixPairs.v` | 24 | 2 | 0 | 22 | 0 | **0** |

(This run predates the fixpoint rules of `conv3`: the 22 fixpoint pairs were
GAP.)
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

The fixpoint rules, on switch 9.3.1 (`FixPairs.v`):

| Mutation | DIFF in FixPairs |
|---|---|
| `check_fix_c` ignores the index of the function | 1 (`fix_diff_index`: `conv3` says convertible) |
| `check_fix_c` ignores the recursive arguments | 1 (`fix_diff_rarg`: `conv3` says convertible) |

## DIFFs

None on any build. There is no finding against `conv3`, its fixpoint rules
included, and none against upstream beyond the known ones: #22760 (9.3.0
only) and the vm.ml:79 anomaly (9.3.0 and 9.3.1; `fix_let_before`, KNOWN).
