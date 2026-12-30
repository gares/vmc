# conv3diff: the L3 conversion model on real VM words

The script `scripts/conv3diff.sh` compares two conversion tests. The first is
Rocq's VM conversion test, `Vconv`. The second is `conv3`, defined in
theories/Refine/ConvL3.v. `conv3` is a model of `vconv.ml` that works on
memory words, and the word-level main theorem (`vm_conv_sound_l3`) is stated
with it. In this test the model reads the heap words of real VM values, which
a real Rocq produces.

## Design

The design runs the model inside the Rocq under test, on that Rocq's live
heap. This is the cheapest way to run `conv3`'s word-level readers against
the real runtime. The design has four parts.

**The checker.** `conv3` is a relation, so it cannot be run directly. The
file `theories/Test/ConvL3Check.v` defines an executable checker, `cv`, that
follows `conv3` rule by rule, in the same order as `vconv.ml`. The checker
takes fuel. Its result is one of three values:

- `VConv`: the two values are convertible;
- `VNot`: the checker reached a point where `vconv.ml` raises
  `NotConvertible`;
- `VStuck why`: no rule of `conv3` applies.

Like `conv3`, the checker takes the conversion problem `pb` (MetaRocq's
`conv_pb`: `Conv` or `Cumul`), where `vconv.ml` has it: it keeps `pb` at
the head of the two values and through the codomains of products, and
compares everything else with `Conv`. It gives the problem it has to the
comparison of two sorts (`sort_convb pb`).

The checker is proved sound (`conv3_check_sound`, `cv_sound`): when it
returns `VConv`, there is a `conv3` derivation. `Print Assumptions cv_sound`
shows that the proof uses no axioms.

The checker takes as parameters everything that depends on the runtime:

- the heap (`look`);
- the code (`so_code`);
- the decoders of the atom payloads;
- the primitives used when the conversion test runs the interpreter again
  (`sideops`). These are: making fresh variables; allocating blocks; one run
  of the interpreter from a given state (`so_apply`, `so_type`, `so_branch`,
  and `so_fixtype`, which computes the types of a block of fixpoints or of
  cofixpoints from the state `fixtype_st`); the position of a code fragment
  `MAKEACCU n` (`so_makeaccu`); and the position of the static
  `accumulate` code (`so_accumulate`), for the accumulator that
  `mk_cofix_body` makes.

The soundness theorem instantiates these parameters with a `gmap` heap and
with the code `operand (sd_prog S)`. It assumes that the primitives produce
what `fresh_ok` and `run3` relate (`oracles_ok`, and `ok_fixtype` for the
types), and that `so_accumulate` is `sd_acc` (`ok_accumulate`). It also
assumes that the decoder of variables gives the same level in a heap that
extends the one it read (`dec_rel_mono`): the fresh variables of
`mk_cofix_body3` are made before the blocks that hold them. `so_ptrs`, the
condition that the heap of a re-entry has no dangling pointer
(`GC.heap_ptrs`), is assumed of OCaml's heap: the plugin answers `true`
without walking it. `so_makeaccu`
needs no assumption: the checker reads the code at the position it
returns, and checks that it is `MAKEACCU` followed by the level, which is
`makeaccu_at`. The checker builds the copy of a block of fixpoints itself,
as `mk_fix_body3` does (`set_codes`), and also the closures of the bodies,
using `so_alloc`. For a block of cofixpoints it reads the closures of the
bodies (`read_cofix_c`), finds the position of the compared one
(`current_cofix_c`, an equality of words), and builds for each body what
`mk_cofix_body3` builds: the copy of the closure with the fresh variables
and the code of that body, a new atom of tag `cofix_tag` holding
`Val_unit`, and its accumulator, then runs the copy on the accumulator
(`so_apply`). The soundness section is about 650 lines long, and no step
takes more than 2 s.

**The extraction.** The files `Extract.v` and `dune` in this directory
extract the checker to `vmc_conv3_model.ml`. They use only `ExtrOcamlBasic`.

**The plugin.** The plugin is in `plugin/conv3diff.ml` and
`plugin/g_conv3diff.mlg`. The script builds it against a Rocq installed by
`scripts/vmbuild.sh`. This matters: such a build has `THREADED_CODE` turned
off, so a code word holds the opcode number, as in the model. The stock
switch threads its bytecode, so its code words hold addresses instead. The
plugin instantiates the checker's parameters on the running Rocq:

- **`look`.** It reads a block of the OCaml heap with `Obj`, and returns its
  tag and its fields as model words:
  - a raw word that is odd is a `WInt`;
  - a block of size zero is a `WAtom`;
  - a pointer with `Infix_tag` is a `WInfix`;
  - the code pointers of a closure are `WCode`. They are the fields `3j`
    that come before the environment, whose start is read from the
    closure's info word;
  - the pointer of an `Abstract_tag` wrapper of type `tcode` is a `WCode`;
  - a `Parray` handle (a block of tag 0 and size 1, which `whd_val` reads
    as an array, whose field has the shape of a `Parray` node) is the
    model's abstract block `Block parray_tag (default :: elements)` of its
    logical value, read with `Parray.to_array`, which reroots the handle
    as `Vconv` does;
  - anything else is a `WPtr`.

  The index of a code word is its address divided by 4. Blocks get
  identities in a table, and that table is a GC root. A closure always
  gets the same identity (the plugin looks it up among the closures it has
  met, by physical equality): `current_cofix_c` compares closures as
  words, where `current_cofix` uses OCaml's physical equality. Readings
  are cached: the only write to a block that exists is the memoisation of
  a forced cofixpoint (its accumulator gets a new atom), and the atom of
  either tag has the closure of the body as field 0, which is all that
  `whd_val_c` reads of it.
- **`so_code c`.** It returns the 32-bit word at address `4c`, read with
  Rocq's own `rocq_int_tcode`.
- **The decoders.** They decode `RelKey n`, inductive types and sorts.
  Inductive types are compared with `Environ.QInd.equal`. Two sorts are
  compared with `Conversion.sort_cmp_universes`, as `Vconv` does, for the
  problem that the checker gives (`Conv` is `CONV`: `check_eq`; `Cumul` is
  `CUMUL`: `check_leq`), in the universe graph of the environment. The
  plugin counts these comparisons by problem and result, and the summary
  prints the counts. Universe instances: a level is read as a
  `Univ.Level.t` block, a sort applied to an instance is instantiated with
  `UVars.subst_instance_sort` (as `whd_accu`), a constant or an inductive
  type is polymorphic when its universe context is not empty (the
  checker's `const_poly` and `ind_poly`, as `Vconv`'s
  `table_key_instance` and `conv_atom`), and two instances are compared
  with `Conversion.convert_instances ~flex:false` (as `Vconv`, which
  calls it for an inductive type without variance). The first argument
  of a polymorphic constant or inductive type is cross-checked as an
  instance (`UVars.Instance.equal` on the decoded levels), and an
  instance met where the cross-check reads values (a switch stack, an
  environment) is not read as a value. A cumulative inductive type is
  left undecoded (`OUTSIDE`): `conv3` compares instances for equality,
  `Vconv` with the variances.
- **The primitives.** They are `Vmvalues.val_of_rel`, `Obj.new_block`, and
  one run of `Vmsymtable.vm_interp`, which is `interprete` of vm.ml. Before
  the run, the plugin sets up the stack as vm.ml does: `rocq_push_ra`,
  `rocq_push_vstack`, and `rocq_pushpop` for `stop` and `popstop_code`. For
  the types of a block of fixpoints it sets up nothing, as `reduce_fix` does.
  When the checker allocates a closure (the copy of a block of fixpoints, or
  the closure of a body), the plugin writes its code pointers (`WCode`) as
  raw words, as `rocq_set_bytecode_field` does in `mk_fix_body`. It writes
  the info words and the `Infix` headers (`WInt`) as they were read. It
  writes the info word first, so that the garbage collector never scans a
  code pointer. `so_makeaccu n` returns a fragment `Vmvalues.mkAccuCode n`.
  There is one fragment for each level that the atom table covers, as in
  `relaccu_code` of vmvalues.ml. `so_accumulate` is the code pointer of a
  fresh variable (`obj_of_atom` writes `accumulate` there).

Every input of an interpreter run comes from the checker. This includes the
code index (read from the closure or from the switch record), the arguments,
the stack and environment of a switch, the frame chosen by the decoded
`tailcall`, and the argument of a branch. The checker builds that argument
with `branch_arg3`, from the decoded `rtbl`. So the real interpreter is
driven by what the model reads, not by what upstream's code reads. The only
value read outside the model is `max_stack_size`, which is the amount of
stack space to reserve, not a value of the program.

**The reader cross-check.** The plugin also reads every value that the
checker reads with Rocq's own readers, and compares the results. This covers
the two input values and every result of an interpreter run, and goes
recursively into the domains of products, the fields of blocks, the
arguments of accumulators and the stacks of switches. The comparisons are:

- `whd_val_c` and `whd_accu_c` against `Vmvalues.whd_val`: the kind, tag,
  size, fields, atom and zippers;
- `closure_arity3_c` against `Vmvalues.closure_arity`;
- `read_switch_c` and `read_annot_c` against the `vswitch` record: the code
  pointers, stack, environment, `rtbl` and `tailcall`;
- for fixpoints: `Vfix (f, None)` and `Vfix (f, Some args)` against `W3fix`
  (the fixpoint and its arguments); `Vaccu (Aid (RelKey n), [])` of a
  `VCaccu` closure against `A3rel n`; and `Zfix (f, args)` against `Z3fix`.
  Then `read_fix_c` is compared with `current_fix`, `fix_types` (their
  number and their code pointers), `rec_args` (the operand of each GRABREC)
  and `fix_env`, and finally with the free variables of the block;
- `Varray` against `W3array`: the length, the elements and the default
  (from `Parray.to_array`), and recursively into them;
- for cofixpoints: `Vcofix (cf, a, args)` against `W3cofix` (the closure
  of the body, the accumulator and its arguments), on an atom of tag
  `cofix_tag` or `cofix_evaluated_tag`. Then `read_cofix_c` and
  `current_cofix_c` are compared with `cofix_types` (their number and
  their code pointers), `current_cofix` and `cofix_env`, and finally with
  the free variables of the closure.

Any difference is a reader `DIFF`. After a reader `DIFF`, the plugin runs no
more interpreter runs for that pair.

For each pair of terms and each conversion problem `pb`, the plugin
computes three answers:

- the answer of `Vconv.vm_conv_gen pb` (`Conversion.CONV` or
  `Conversion.CUMUL`);
- the answer of the checker, called with `pb`, on
  `Vmsymtable.val_of_constr` of both terms. This is the same compilation
  and evaluation that `vm_conv_gen` does. The checker runs at depth 0 with
  fuel 100000;
- the answer of the standard conversion for `pb` (`Conversion.conv` or
  `Conversion.conv_leq`), as a reference.

**The commands.** `VMCConv "name" t1 with t2` is a pair for conversion
(CONV), with the syntax of convdiff's command. `VMCCumul "name" t1 with t2`
is a pair for cumulativity (CUMUL: `t1` a subtype of `t2`); only this
plugin has it. By default the script compares every pair for CONV and then
for CUMUL, whatever its command (`-p both`, the environment variable
`VMC_CONV3_PB` read by the plugin); with `-p own`, a pair is compared only
for the problem of its command. `VMCConvSummary` prints one line of counts
for each problem. The universes of the pairs are monomorphic: the test
passes `Conversion.checked_universes`, which only checks constraints.

Unlike convdiff, this test does not translate terms to PCUIC. So it also
runs constants, let-ins and the pairs that convdiff skips.

Two other designs were considered and rejected:

- **Rebuilding heaps from the compiled bytecode and running the extracted
  L2 or L3 machine.** The words would then come from the model's machine,
  not from the real runtime.
- **Calling vm.ml's `decompose_vfun2`, `apply_whd` and `branch_of_switch`
  as oracles.** A first version did this. It hid `branch_arg3`, the frame
  chosen by `tailcall` and the order of the arguments. On the OCaml side of
  9.3.0, it agreed with the buggy `branch_arg`.

## Running

```bash
scripts/vmbuild.sh switch            # or hybrid; only once (see README.setup.md)
scripts/conv3diff.sh -r switch       # -r hybrid is the default; several -r are allowed; -v prints full logs
scripts/conv3diff.sh -r switch tools/difftest/conv3/Conv3Pairs.v   # run only some files
scripts/conv3diff.sh -p own          # each pair for the problem of its command only (default: both)
```

The script needs a Rocq installed in `$VMBUILD/prefix-VARIANT`. As for
`vmbuild.sh`, `VMBUILD` defaults to `../vmc-build-931`, which holds the
builds at the 9.3.1 pin. The script works in three steps:

1. It builds the extraction with the Rocq of the opam switch.
2. It builds the plugin with `ocamlfind`, outside dune, against the
   `rocq-runtime` of the prefix, in `$VMBUILD/conv3diff-VARIANT/`. A plugin
   built against another Rocq would not load.
3. It compiles copies of the corpus files with the `rocq` of the prefix.

A run takes a few seconds.

## Verdicts

| Verdict | Meaning |
|---|---|
| `AGREE` | `Vconv` and the checker give the same answer. The verdict is flagged if the standard conversion gives a different answer. |
| `KNOWN` | One of two known cases. (1) `Vconv` says convertible, while `conv3` and the standard conversion say not convertible. This happens on a stuck match over extended tags, when the Rocq under test has the `branch_arg` of 9.3.0 (rocq-prover/rocq#22760). The plugin tests for this bug when it loads. (2) `Vconv` raises the anomaly of vm.ml line 79, and the checker stops on the arity. |
| `GAP` | The checker stops on a cofixpoint it does not read: a word that Rocq reads as `Vcofix` and `whd_val_c` does not (a cofixpoint under a zipper, where `whd_accu` asserts false), or a block of cofixpoints that `read_cofix_c` does not read or where `current_cofix_c` does not find the compared closure (`SCofix`). No pair of the corpus gives GAP. |
| `OUTSIDE` | An atom payload is outside the fragment: a section variable (`VarKey`), an evar (`EvarKey`), a cumulative inductive type, or an instance with qualities. Constants are compared by name (`ca3_const`; `ca3_const_inst` with their instances for polymorphic ones). |
| `SKIP` | The bytecode compiler rejects the term. |
| `DIFF` | Anything else, or a reader difference. The run fails. |

## Corpus

The corpus has six parts:

- From convdiff: `tools/difftest/conv/ConvPairs.v` (85 pairs) and
  `FixPairs.v` (24 pairs). `FixPairs.v` covers `check_fix`, the types and
  bodies of fixpoints, partial applications, `Zfix` zippers, eta against a
  closure, and mutual and nested fixpoints. These files run unchanged: the
  script only replaces the `Declare ML Module` line.
- Also from convdiff: `ConstPairs.v` (16 pairs: defined constants, axioms
  and opaque constants, applied or not), `ProjPairs.v` (11 pairs),
  `CumulPairs.v` (91 pairs), `BigPairs.v` (84 pairs) `CoFixPairs.v`
  (53 pairs: cofixpoints compared, applied, forced by a match or a
  primitive projection, eta, sorts) and `Int63Pairs.v` (66 pairs:
  primitive integers, whose operations run in the real interpreter). They
  also run unchanged.
- `Conv3Pairs.v` (61 pairs), written for the word-level readers:
  - closures: partial applications built by GRAB (with the code
    `RESTART; GRAB`), closures with an environment, closures of different
    arities, a global closure shared by both sides, blocks that hold
    closures, and eta against applied accumulators and partial
    applications;
  - accumulators: argument stacks of different lengths, inductive types and
    sorts as atoms, indexed families, and products;
  - stuck matches: tail and non-tail annotations, switch records that hold a
    stack, nested switch atoms, matches on applied variables, branches with
    arguments, matches that return functions, and an ill-typed pair with
    equal relocation tables;
  - an axiom, an axiom against a variable (a `ConstKey` against a
    `RelKey`), and a transparent constant.
- `CumulPairs.v` (66 pairs, `VMCCumul`), written for the conversion
  problem, with monomorphic universes `i < j < m`, `i <= l` and an
  unrelated `k`:
  - two sorts at the head: `Prop`, `Set`, `Type@{i}`, `Type@{j}` in both
    directions (CUMUL accepts one and rejects the other; CONV rejects
    both), unrelated universes, equal sorts, `SProp`, and sorts that are
    computed (a beta-redex, a constant);
  - products whose codomains are sorts: accepted or rejected as the
    sorts, also through nested and dependent products;
  - products whose domains differ: rejected in CUMUL even when the domains
    are sorts related by cumulativity, in either direction, because
    `Vconv` compares domains in CONV;
  - the other CONV positions, where unequal sorts are rejected in CUMUL
    too: under a lambda, in an argument (of an axiom, of an inductive
    type, of a variable), in a field of a block, in the branches of a
    stuck match;
  - a match that reduces to a sort, and pairs without sorts, for which
    CUMUL is CONV.

  17 pairs are rejected in CONV and accepted in CUMUL.
- `ArrayPairs.v` (42 pairs), on primitive arrays: literals that differ in
  an element, the default or the length, empty arrays, `make`, `set`
  (in and out of bounds), `get` and `copy`; global arrays whose handles
  `set` leaves as `Updated` nodes, compared with literals and with each
  other (the reader reroots them); nested arrays, arrays of closures,
  arrays built under a lambda from a variable, primitive operations on an
  array variable (stuck: an accumulator on the constant), an axiom, and
  arrays inside a block or as an argument of a variable.
- `BigTagPairs.v` (79 pairs), generated by `gen_bigtag.py`, on an inductive
  type `huge` with 250 non-constant constructors `N0` .. `N249` (one or two
  arguments) and three constant ones (`K0` first, `K1` between `N244` and
  `N245`, `K2` last). `N245` .. `N249` have a tag that does not fit in the
  tag of a block: they are blocks of tag 245 whose first field holds the
  tag minus 245. The pairs are:
  - a constructor against itself, against itself with other arguments, and
    against another constructor, around the tags 243 to 247 and the last
    one, 249: a small tag against an extended one, two extended tags with
    the same number of arguments (only the first field differs) and with
    different numbers;
  - the constant constructors, against each other and against blocks;
  - constructors under a binder, in a pair, and partially applied (eta);
  - matches that reduce on a constructor of tag 243, 244, 245, 246, 249 and
    on the constant constructors;
  - matches stuck on a variable (253 branches), equal or different in the
    branch of `N244`, `N245`, `N246`, `N249`, `K1`, `K2` or in the default
    branches; branches that return functions (the shape of
    rocq-prover/rocq#22760); a stuck match in an argument and under another
    match.

For each file, the summary lists the readers that the file exercised. The
counts are taken over the values that were cross-checked.

## Results

See `RESULTS.md`.

## Files

| File | Contents |
|---|---|
| [Conv3Pairs.v](Conv3Pairs.v) | The corpus of term pairs that are compared word by word, with `VMCConv` commands. |
| [CumulPairs.v](CumulPairs.v) | The pairs for the conversion problem (sorts, products, the positions compared in CONV), with `VMCCumul` commands. |
| [BigTagPairs.v](BigTagPairs.v) | The pairs on an inductive type with 253 constructors (tags 245 and more). Generated: `python3 gen_bigtag.py > BigTagPairs.v`. |
| [gen_bigtag.py](gen_bigtag.py) | The generator of `BigTagPairs.v`. |
| [Extract.v](Extract.v) | Extracts the executable checker of [theories/Test/ConvL3Check.v](../../../theories/Test/ConvL3Check.v) to OCaml, as `vmc_conv3_model.ml`. |
| [dune](dune) | The extraction stanza for `Extract.v`. |
| [RESULTS.md](RESULTS.md) | The results of the last runs. |
| [plugin/](plugin/) | The Rocq plugin (`conv3diff.ml`, `g_conv3diff.mlg`) that runs the model against `Vconv`. [scripts/conv3diff.sh](../../../scripts/conv3diff.sh) builds it outside dune, against a Rocq built by `scripts/vmbuild.sh`. |
