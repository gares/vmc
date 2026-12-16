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
  and `so_fixtype`, which computes the types of a block of fixpoints from the
  state `fixtype_st`); and the position of a code fragment `MAKEACCU n`
  (`so_makeaccu`).

The soundness theorem instantiates these parameters with a `gmap` heap and
with the code `operand (sd_prog S)`. It assumes that the primitives produce
what `fresh_ok` and `run3` relate (`oracles_ok`, and `ok_fixtype` for the
types). `so_makeaccu` needs no assumption: the checker reads the code at the
position it returns, and checks that it is `MAKEACCU` followed by the level,
which is `makeaccu_at`. The checker builds the copy of a block of fixpoints
itself, as `mk_fix_body3` does (`set_codes`), and also the closures of the
bodies, using `so_alloc`. The soundness section is about 500 lines long, and
every step takes less than 0.3 s.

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
  - anything else is a `WPtr`.

  The index of a code word is its address divided by 4. Blocks get
  identities in a table, and that table is a GC root.
- **`so_code c`.** It returns the 32-bit word at address `4c`, read with
  Rocq's own `rocq_int_tcode`.
- **The decoders.** They decode `RelKey n`, inductive types and sorts.
  Inductive types are compared with `Environ.QInd.equal`, and sorts with
  `Conversion.sort_cmp_universes CONV`, as `Vconv` does.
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
  `relaccu_code` of vmvalues.ml.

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
  and `fix_env`, and finally with the free variables of the block.

Any difference is a reader `DIFF`. After a reader `DIFF`, the plugin runs no
more interpreter runs for that pair.

For each pair of terms, the plugin computes three answers:

- the answer of `Vconv.vm_conv_gen CONV`;
- the answer of the checker on `Vmsymtable.val_of_constr` of both terms.
  This is the same compilation and evaluation that `vm_conv_gen` does. The
  checker runs at depth 0 with fuel 100000;
- the answer of the standard conversion, as a reference.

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
| `GAP` | The checker stops on a cofixpoint, which `conv3` does not read. Fixpoints are read and compared (`conv_fix3`), so they no longer give GAP. |
| `OUTSIDE` | An atom payload is outside the fragment: a section variable (`VarKey`), an evar (`EvarKey`) or a universe-polymorphic constant. Axioms and opaque constants (a `ConstKey` of a monomorphic constant) are compared by name (`ca3_const`), so they no longer give OUTSIDE. |
| `SKIP` | The bytecode compiler rejects the term. |
| `DIFF` | Anything else, or a reader difference. The run fails. |

## Corpus

The corpus has three parts:

- From convdiff: `tools/difftest/conv/ConvPairs.v` (85 pairs) and
  `FixPairs.v` (24 pairs). `FixPairs.v` covers `check_fix`, the types and
  bodies of fixpoints, partial applications, `Zfix` zippers, eta against a
  closure, and mutual and nested fixpoints. These files run unchanged: the
  script only replaces the `Declare ML Module` line.
- Also from convdiff: `ConstPairs.v` (16 pairs: defined constants, axioms
  and opaque constants, applied or not) and `ProjPairs.v` (11 pairs). They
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

For each file, the summary lists the readers that the file exercised. The
counts are taken over the values that were cross-checked.

## Results

See `RESULTS.md`.

## Files

| File | Contents |
|---|---|
| [Conv3Pairs.v](Conv3Pairs.v) | The corpus of term pairs that are compared word by word, with `VMCConv` commands. |
| [Extract.v](Extract.v) | Extracts the executable checker of [theories/Test/ConvL3Check.v](../../../theories/Test/ConvL3Check.v) to OCaml, as `vmc_conv3_model.ml`. |
| [dune](dune) | The extraction stanza for `Extract.v`. |
| [RESULTS.md](RESULTS.md) | The results of the last runs. |
| [plugin/](plugin/) | The Rocq plugin (`conv3diff.ml`, `g_conv3diff.mlg`) that runs the model against `Vconv`. [scripts/conv3diff.sh](../../../scripts/conv3diff.sh) builds it outside dune, against a Rocq built by `scripts/vmbuild.sh`. |
