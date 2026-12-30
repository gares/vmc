# conv3diff results (2026-12-13; MAKEACCU rebuild, fixpoint rules and constant atoms 2026-12-14; conversion problem and large tags 2026-12-17; cofixpoint pairs and rules 2026-12-18; universe instances 2026-12-24; primitive arrays 2026-12-29)

## Primitive arrays, switch and hybrid 9.3.1, macOS (2026-12-29)

The checker reads a `Parray` handle as `W3array` (`wv_array`) and
compares two arrays by length, elements and default (`cw3_array`). The
plugin presents a handle as the block `Block parray_tag (default ::
elements)` of its logical value (`Parray.to_array`, which reroots) and
cross-checks `Varray` against `W3array`. Command: `scripts/conv3diff.sh
-r switch -r hybrid` (default corpus).

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv3/ArrayPairs.v` | 42 | 42 (22 / 20) | 42 (22 / 20) | 0 | 0 | 0 | **0** | 1124 |

The two variants give the same counts. Readers: 164 arrays. The whole
corpus (each variant): 864 pairs, 1720 AGREE, 2 KNOWN, 6 OUTSIDE, 0 DIFF,
138852 values cross-checked; the other files give the counts of the
sections below. A first version of the reader took the levels of a
universe instance (an OCaml array of size 1 of a record) for a handle
and crashed in `Parray.to_array`; the reader now checks the shape of the
handle's node.

## Non-cumulative universe-polymorphic inductive types, hybrid 9.3.1, macOS (2026-12-24)

The checker compares two applications of a universe-polymorphic
inductive type by their instances, then the rest of the stacks, then the
other arguments (`ca3_ind_inst`, the `A3ind` branch of `catom` with its
parameter `ind_poly`). The plugin passes `ind_poly` = the universe context
of the inductive type is not empty (as `Vconv.conv_atom`), and leaves a
cumulative inductive type undecoded (OUTSIDE). Command:
`scripts/conv3diff.sh` (default corpus, variant `hybrid`).

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv/PolyIndPairs.v` | 67 | 64 (40 / 24) | 64 (41 / 23) | 0 | 0 | 3 + 3 | **0** | 990 |
| `conv/UnivPairs.v` | 67 | 67 (42 / 25) | 67 (51 / 16) | 0 | 0 | 0 | **0** | 560 |

The OUTSIDE pairs are the three on the cumulative `cbox`. On one of them,
`cumul_head` (`@cbox@{g}` against `@cbox@{w}`, `u` irrelevant), `Vconv`
says convertible and the standard conversion says not convertible: the
partially applied case of `tools/difftest/upstream/cumulind.v`. Flagged
(2): `ctor_diff_inst` and `ctor_const_diff_inst`, constructors at
different instances (different types), which `Vconv` and the checker
accept. Readers: 164 instances of inductive types (`universe instance of
an inductive type`), 366 inductive accumulators. `ind_poly` of
`UnivPairs.v`, formerly OUTSIDE, AGREEs. The other files give the counts
of the sections below, unchanged. The whole corpus: 822 pairs, 1636 AGREE,
2 KNOWN, 6 OUTSIDE, 0 DIFF.
Re-run on a fresh `hybrid` build (`VMBUILD=../vmc-build-univ`, same day):
the same counts, 137728 values cross-checked.

Mutations (in a scratch worktree, not committed):
- the instance comparison of the `A3ind` branch always true (and, at L1,
  `inst_cmpb` always true in the `Aind` branch of `ConvFun.conv_atom_fun`,
  run by `scripts/convdiff.sh`): 16 pairs of `PolyIndPairs.v` DIFF (16
  DISAGREE for convdiff) for each problem, every pair whose instances
  differ (`ind_diff_set`, `ind_diff_w`, `ind_diff_w_rev`,
  `ind_unrelated`, `ind_head_diff`, `ind_head_unrelated`,
  `ind_noarg_unrelated`, `ind_noarg_set`, `ind_noarg_set_rev`,
  `ind_nested_diff`, `ind_prod_codom`, `ind_under_diff`,
  `body_alias_diff`, `body_bound_diff`, `ctor_nested_type_diff`,
  `rec_type_diff`: the model says convertible);
- `ind_poly` always false in the plugin: 35 pairs of `PolyIndPairs.v`
  and `ind_poly` of `UnivPairs.v` DIFF for each problem (the checker
  compares the instance as a value and stops: "no reading of atom 0").

## Universe instances in the checker, hybrid 9.3.1, macOS (2026-12-24)

The checker `cv` of `theories/Test/ConvL3Check.v` now has the rules of
`conv3` for universe instances: `whd_accu_c` reads a sort atom applied to
one instance (`wa_sort_inst`), two sorts each possibly applied to an
instance are compared after instantiation (`sort_c`, `ca3_sort_inst`), and
two universe-polymorphic constants by their instances, then the rest of
the stacks, then the other arguments (`cid_c`, `ca3_const_inst`), in
`Vconv`'s order. `conv3_check_sound` is proved again; it has one more
hypothesis, `inst_convb_sound`. The plugin decodes levels and instances
(README.md). Command: `scripts/conv3diff.sh` (default corpus, variant
`hybrid`, built at 1ffff2b with the verified `SUBSTINSTANCE`).

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv/UnivPairs.v` | 67 | 66 (41 / 25) | 66 (50 / 16) | 0 | 0 | 1 + 1 | **0** | 560 |

The OUTSIDE pair is `ind_poly` (`pbox@{Set} nat`, a polymorphic inductive
type). Readers: 102 sort atoms applied to an instance, 100 instances of
constants, 8 instances in switch stacks or environments. The other files
give the counts of the sections below, unchanged (`conv/ConvPairs.v` has
109 pairs now: 109 AGREE for each problem, 3 flagged). The whole corpus: 755
pairs, 1506 AGREE, 2 KNOWN, 2 OUTSIDE, 0 DIFF.

Mutations: `inst_convb` always true makes 9 pairs DIFF for each problem
(`ax_diff`, `ax_diff_rev`, `ax_diff_w`, `ax2_perm`, `ax_fun_diff`,
`ax_fun_partial_diff`, `ax_under_diff`, `ax_alias_diff`,
`ax_in_body_diff`: `conv3` says convertible); `subst_sort` the identity
stops the run with the anomaly "Universe Var(0) undefined" (a sort of the
body compared unsubstituted).

## Primitive integers, hybrid and switch 9.3.1, macOS (2026-12-19)

`conv/Int63Pairs.v` runs unchanged: the checker reads an integer as an
immediate (`WInt`) and compares it as `Vconv` compares `Vconst`; the
operations (CHECK<OP>INT63) run in the real interpreter during the
re-entries (upstream's handlers in both variants: the hybrid build has no
verified handler for them; the `audit` variant would abort on them).
Command: `scripts/conv3diff.sh -r hybrid` (all files) and
`scripts/conv3diff.sh -r switch tools/difftest/conv/Int63Pairs.v`: the
same counts on both variants; the other files give the counts of the
sections below.

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv/Int63Pairs.v` | 66 | 66 (51 / 15) | 66 (53 / 13) | 0 | 0 | 0 | **0** | 476 |

4 pairs flagged for each problem: `mixed_true_ill`, `mixed_false_ill`,
`mixed_eq_ill`, `mixed_computed_ill` (an integer against a constant
constructor of the same immediate, ill typed): `Vconv` and `conv3` say
convertible, the standard conversion not; `conv3` has the machine's
confusion, which the typed refinement of the word-level conversion
excludes. `alias_applied` (`myadd 1 2` against `3`) agrees here
(convertible): the words are the real VM's (the model bug it showed was
in the translation, `Ctable.v`, since fixed: tools/difftest/RESULTS.md). Readers: 228
integers, 64 accumulators of constants, no reader difference.

## Cofixpoint rules in the checker, hybrid and switch 9.3.1, macOS (2026-12-18)

The checker `cv` of `theories/Test/ConvL3Check.v` now has the cofixpoint
rules of `conv3`: `whd_val_c` reads an accumulator whose atom has tag
`cofix_tag` or `cofix_evaluated_tag` as `W3cofix` (`wv_cofix`); two
cofixpoints, unapplied or applied to as many arguments, are compared by
`ccofix` (`conv_cofix3`: `read_cofix_c`, `current_cofix_c`, the types run
by `so_fixtype`, each body built as `mk_cofix_body3` builds it and run by
`so_apply`, then the types at `k` and the bodies at `k + n`); eta applies
a cofixpoint (`aw_cofix`). `conv3_check_sound` is proved again (no
`Admitted` in `theories/Test`), with one more hypothesis, `dec_rel_mono`,
and one more oracle field, `so_accumulate` (`ok_accumulate`). The plugin
gives a closure the same identity each time it meets it (`current_cofix`
is a physical equality) and cross-checks cofixpoints against
`Vmvalues.whd_val`, `current_cofix`, `cofix_types` and `cofix_env`.

Command: `scripts/conv3diff.sh -r hybrid -r switch` (both problems,
default corpus). The two variants give the same verdict on every
comparison and the same reader counts. The other nine files give exactly
the counts of the section below.

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv/CoFixPairs.v` | 53 | 53 (31 / 22) | 53 (32 / 21) | 0 | 0 | 0 | **0** | 2104 |

With the other files: 570 pairs, 1140 comparisons on each variant: 1138
AGREE, 2 KNOWN (`fix_let_before`), 0 GAP, 0 DIFF.

- **The 42 former GAP pairs** (for each problem) are all AGREE, and
  `Vconv`, the checker and the standard conversion give the same answer on
  each (no flagged pair): equal cofixpoints up to names, beta in the
  bodies and in the types, free variables, mutual blocks, applied and
  partially applied cofixpoints, eta against a closure, sorts in the
  bodies, and `cofix_const_type`. `check_cofix` rejects
  `cofix_index` and `cofix_block_size` before any run.
- **Readers**: 160 cofixpoints read (12 of them evaluated, atom of tag
  `cofix_evaluated_tag`), 40 applied, 24 free variables of a cofixpoint
  closure; no reader difference. Sort comparisons of the checker on this
  file: CONV accepted 2, CONV rejected 6, CUMUL accepted 1, CUMUL
  rejected 1.
- **No GAP remains**: no pair of the corpus has a cofixpoint under a
  zipper or a block of cofixpoints that `read_cofix_c` does not read.
- **No model bug** was found: `conv3`'s cofixpoint rules agree with
  `Vconv` on every pair.
- **Mutation checks** (hybrid, `CoFixPairs.v`; the checker mutated in
  `ConvL3Check.v`, its soundness proof disabled for the run, not
  committed): (1) the bodies of two cofixpoints not compared (`ccofix`
  stops after the types): 9 DIFF for each problem (`cofix_body_head`,
  `_deep`, `_arg`, `cofix_fv_diff`, `cofix_unrolled`,
  `cofix_mutual_sibling`, `cofix_proj_tail_diff`, `cofix_eta_body_diff`,
  `cofix_sort_body`), and the run fails; (2) `check_cofix` without the
  test of the position: 1 DIFF for each problem (`cofix_index`), and the
  run fails.

Before these rules (same day, same command): `CoFixPairs.v` gave 11
AGREE (8 / 3) for CONV, 11 (9 / 2) for CUMUL and 42 + 42 GAP, with 380
values cross-checked; the pairs that agreed were those whose cofixpoints
are forced by the real interpreter before the comparison. The model-side
mutation of that run (the first two bodies of each cofixpoint block
swapped in the first term) gave 2 DIFF for each problem
(`cofix_forced_mutual`, `cofix_forced_mutual_diff`).

## Conversion problem (CONV and CUMUL) and constructors of large tag, hybrid and switch 9.3.1, macOS (2026-12-17)

The checker `cv` takes the conversion problem `pb`, as `conv3` and
`vconv.ml` do. The plugin compares every pair for CONV
(`Vconv.vm_conv_gen CONV`, `cv` with `Conv`, `Conversion.conv`) and for
CUMUL (`Vconv.vm_conv_gen CUMUL`, `cv` with `Cumul`, `Conversion.conv_leq`);
two sorts are compared with `Conversion.sort_cmp_universes` for the problem
the checker gives. First run on macOS (arm64, Apple clang 21): both builds
made by `scripts/vmbuild.sh hybrid` and `scripts/vmbuild.sh switch` in a new
`../vmc-build-931`, then `scripts/conv3diff.sh -r hybrid -r switch`. The
two variants give the same verdict on every comparison and the same reader
counts:

| Corpus | Pairs | CONV: AGREE (conv. / not) | CUMUL: AGREE (conv. / not) | KNOWN | GAP | OUTSIDE | DIFF | Values cross-checked (both problems) |
|---|---|---|---|---|---|---|---|---|
| `conv/BigPairs.v` | 84 | 84 (40 / 44) | 84 (40 / 44) | 0 | 0 | 0 | **0** | 40196 |
| `conv/ConstPairs.v` | 16 | 16 (11 / 5) | 16 (11 / 5) | 0 | 0 | 0 | **0** | 192 |
| `conv/ConvPairs.v` | 85 | 85 (54 / 31; 3 flagged) | 85 (55 / 30; 3 flagged) | 0 | 0 | 0 | **0** | 23762 |
| `conv/CumulPairs.v` | 91 | 91 (6 / 85) | 91 (31 / 60) | 0 | 0 | 0 | **0** | 1412 |
| `conv/FixPairs.v` | 24 | 23 (16 / 7) | 23 (16 / 7) | 1 + 1 | 0 | 0 | **0** | 1610 |
| `conv/ProjPairs.v` | 11 | 11 (7 / 4; 1 flagged) | 11 (7 / 4; 1 flagged) | 0 | 0 | 0 | **0** | 180 |
| `conv3/BigTagPairs.v` | 79 | 79 (34 / 45) | 79 (34 / 45) | 0 | 0 | 0 | **0** | 62470 |
| `conv3/Conv3Pairs.v` | 61 | 61 (41 / 20; 1 flagged) | 61 (42 / 19; 1 flagged) | 0 | 0 | 0 | **0** | 1848 |
| `conv3/CumulPairs.v` | 66 | 66 (13 / 53) | 66 (30 / 36) | 0 | 0 | 0 | **0** | 838 |

517 pairs, 1034 comparisons: 1032 AGREE, 2 KNOWN, 0 DIFF. The two files that
convdiff's corpus gained with this change, `conv/BigPairs.v` and
`conv/CumulPairs.v`, were run on hybrid only; the other seven (342 pairs)
on each variant.

- **CONV is unchanged.** The five older files have the counts of the
  section below, and the values cross-checked are twice its numbers (each
  pair is read once for each problem). `scripts/conv3diff.sh -p own` (each
  pair for the problem of its command only; run on hybrid) gives the older
  table exactly for these files (96, 11881, 805, 90 and 924 values).
- **The older pairs in CUMUL** have the verdict they have in CONV, except
  two pairs of sorts, which CUMUL accepts: `ne_sort_set_univ` (`Set`
  against `Type@{u}`, `ConvPairs.v`) and `sort_prop_set` (`Prop` against
  `Set`, `Conv3Pairs.v`). The flagged pairs are the same in both problems.
- **KNOWN**: `fix_let_before` (`FixPairs.v`), the vm.ml:79 anomaly of
  `Vconv`, for CONV and for CUMUL.
- **`CumulPairs.v`**: 17 pairs are rejected in CONV and accepted in CUMUL
  (6 pairs of sorts `Prop`/`Set`/`Type@{i}`/`Type@{j}` at the head, 2
  computed sorts, 8 products with related codomains, 1 match that reduces
  to a sort); 13 are accepted in both and 36 rejected in both. Every pair
  with unequal sorts in a CONV position is rejected in CUMUL by `Vconv`
  and by the checker: the domain of a product (6 pairs, in either
  direction of the cumulativity), under a lambda (2), in an argument (3),
  in a field of a block (1), in a branch of a stuck match (3). The
  standard conversion gives the same answer on all 66 pairs, for both
  problems (no flagged pair).
- **Sort comparisons of the checker** in `CumulPairs.v`, both problems
  together: 103 for `Conv` (38 accepted, 65 rejected) and 37 for `Cumul`
  (21 accepted, 16 rejected).
- **`BigTagPairs.v`**: the 79 pairs have the same verdict for both
  problems. Readers: 146 blocks of extended tag and 86 switches with
  extended-tag constructors carrying arguments (both problems together).

### Mutations of the conversion problem

Each mutation was applied to the extracted checker
(`vmc_conv3_model.ml`), which was rebuilt and run on the hybrid, on
`CumulPairs.v`, `Conv3Pairs.v` and `ConvPairs.v`. Each one is caught:

| Mutation of the checker | DIFF |
|---|---|
| domains of products compared with `pb` instead of `Conv` | 6, CUMUL: `cumul_prod_dom`, `_dom_cod`, `_dom_type`, `_dom_prod`, `_inner_dom`, `_inner_dom_cod` (`conv3`: convertible) |
| two functions compared with `pb` instead of `Conv` | 2, CUMUL: `cumul_lambda`, `cumul_lambda_prod` |
| codomains of products compared with `Conv` instead of `pb` | 8, CUMUL: the 8 products with related codomains (`conv3`: not convertible) |
| two sorts compared with `sort_convb Conv` whatever `pb` | 17 in `CumulPairs.v` (the 17 pairs CUMUL accepts and CONV rejects), `sort_prop_set`, `ne_sort_set_univ`; all CUMUL |
| branches of a match compared with `Cumul` | 3 pairs, CONV and CUMUL: `cumul_branch`, `cumul_branch_one`, `cumul_branch_prod` |
| arguments compared with `Cumul` | 4 pairs, CONV and CUMUL: `cumul_arg_axiom`, `cumul_arg_ind`, `cumul_arg_var`, `cumul_block_field` |

### Not covered

- Universe-polymorphic constants and inductive types (cumulative ones
  included): only monomorphic universes.
- The universe constraints a comparison would add: the test uses
  `Conversion.checked_universes`, which only checks.
- The comparison of two sorts itself is Rocq's on both sides
  (`Conversion.sort_cmp_universes`): the test checks where the problem is
  passed, not how two sorts are compared.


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
the constant pairs of `conv/ConstPairs.v`:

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
