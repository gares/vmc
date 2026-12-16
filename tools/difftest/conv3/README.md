# conv3diff: the L3 conversion model on real VM words

`scripts/conv3diff.sh` compares Rocq's VM conversion test (`Vconv`) with
`conv3` (theories/Refine/ConvL3.v), the model of `vconv.ml` on memory words
that the word-level main theorem (`vm_conv_sound_l3`) uses. The model's input
is the heap words of real VM values, produced by a real Rocq.

## Design

The cheapest design that runs `conv3`'s word-level readers against the real
runtime is to **run the model inside the Rocq under test, on its live heap**:

- **The checker.** `conv3` is a relation. `theories/Test/ConvL3Check.v` gives
  an executable checker `cv`, with fuel, that mirrors it rule by rule and in
  `vconv.ml`'s order. Its result is `VConv`, `VNot` (a point where
  `vconv.ml` raises `NotConvertible`) or `VStuck why` (no `conv3` rule
  applies). It is proved sound (`conv3_check_sound`, `cv_sound`): `VConv`
  implies a `conv3` derivation. `Print Assumptions cv_sound` says it is
  closed. The checker is generic in:
  - the heap (`look`);
  - the code (`so_code`);
  - the decoders of the atom payloads;
  - the primitives of the re-entries (`sideops`): fresh variables, block
    allocation, one interpreter run from a given state (`so_apply`,
    `so_type`, `so_branch`, and `so_fixtype` for the types of a block of
    fixpoints, run from `fixtype_st`), and the position of a `MAKEACCU n`
    code fragment (`so_makeaccu`).

  The theorem instantiates them with a `gmap` heap, `operand (sd_prog S)`,
  and primitives assumed to produce what `fresh_ok` and `run3` relate
  (`oracles_ok`; `ok_fixtype` for the types). `so_makeaccu` has no
  condition: the checker reads the code at the position it returns
  (`MAKEACCU`, then the level), which is `makeaccu_at`. The checker builds
  `mk_fix_body3`'s copy of the block (`set_codes`) and the body closures
  itself, with `so_alloc`. The soundness section is about 500 lines, all
  steps under 0.3 s.
- **Extraction.** `Extract.v` and `dune` in this directory produce
  `vmc_conv3_model.ml`, with `ExtrOcamlBasic` only.
- **The plugin** (`plugin/conv3diff.ml`, `plugin/g_conv3diff.mlg`) is built
  by the script against a Rocq installed by `scripts/vmbuild.sh`. That is
  required: such a build has `THREADED_CODE` off, so a code word holds the
  opcode number, as in the model. The stock switch threads its bytecode.
  The plugin instantiates the checker on the running Rocq:
  - **`look`.** A block of the OCaml heap, read with `Obj`, gives its tag and
    its fields as model words:
    - an odd raw word is `WInt`;
    - a zero-size block is `WAtom`;
    - an `Infix_tag` pointer is `WInfix`;
    - the code pointers of a closure, the fields `3j` before its environment
      (whose start is read from the closure's info word), are `WCode`;
    - the pointer of an `Abstract_tag` `tcode` wrapper is `WCode`;
    - anything else is `WPtr`.

    Code word index = address / 4. Blocks get identities in a table that is a
    GC root.
  - **`so_code c`.** The 32-bit word at address `4c`, read by Rocq's own
    `rocq_int_tcode`.
  - **Decoders.** `RelKey n`, `inductive` (compared with
    `Environ.QInd.equal`) and `Sorts.t` (compared with
    `Conversion.sort_cmp_universes CONV`), as `Vconv` does.
  - **Primitives.** `Vmvalues.val_of_rel`, `Obj.new_block`, and one run of
    `Vmsymtable.vm_interp` (vm.ml's `interprete`) after vm.ml's stack set-up
    (`rocq_push_ra`, `rocq_push_vstack`, `rocq_pushpop` for `stop` and
    `popstop_code`; nothing for the types of a block of fixpoints, as in
    `reduce_fix`). A closure the checker allocates (the copy of a block of
    fixpoints and its body closures) gets its code pointers (`WCode`) as raw
    words, as `rocq_set_bytecode_field` writes them in `mk_fix_body`, and
    its info words and `Infix` headers (`WInt`) as they were read; the info
    word is written first, so that the collector never scans a code
    pointer. `so_makeaccu n` is a `Vmvalues.mkAccuCode n` fragment, one per
    level (vmvalues.ml's `relaccu_code`), for the levels the atom table
    covers.

  Every input of a run comes from the checker: the code index it read from
  the closure or from the switch record, the arguments, the switch's stack
  and environment, the frame chosen by the decoded `tailcall`, and the
  branch argument built by the checker's `branch_arg3` from the decoded
  `rtbl`. So the model's readings drive the real interpreter, not upstream's
  readings. The only value read outside the model is `max_stack_size` (stack
  space to reserve, not a value).
- **Reader cross-check.** Every value the checker reads (the two values, every
  re-entry result, recursively through product domains, block fields,
  accumulator arguments and switch stacks) is also read by Rocq's own
  readers, and the results are compared:
  - `whd_val_c`/`whd_accu_c` against `Vmvalues.whd_val`: kind, tag, size,
    fields, atom, zippers;
  - `closure_arity3_c` against `Vmvalues.closure_arity`;
  - `read_switch_c`/`read_annot_c` against the `vswitch` record: code
    pointers, stack, environment, `rtbl`, `tailcall`;
  - fixpoints: `Vfix (f, None)` and `Vfix (f, Some args)` against `W3fix`
    (the fixpoint, the arguments), `Vaccu (Aid (RelKey n), [])` of a
    `VCaccu` closure against `A3rel n`, `Zfix (f, args)` against `Z3fix`;
    and `read_fix_c` against `current_fix`, `fix_types` (number and code
    pointers), `rec_args` (the operand of each GRABREC) and `fix_env`, then
    the free variables of the block.

  Any difference is a reader `DIFF`, and no more re-entry is run for that
  pair.

Per pair, the plugin runs three sides:
- `Vconv.vm_conv_gen CONV`;
- the checker on `Vmsymtable.val_of_constr` of both terms, which is the same
  compilation and evaluation as `vm_conv_gen`, at depth 0 with fuel 100000;
- the standard conversion, as a reference.

Unlike convdiff, nothing is quoted to PCUIC, so constants, let-ins and the
pairs convdiff skips run too.

The rejected designs:
- **Reconstructing heaps from the compiled bytecode and running the
  extracted L2/L3 machine.** The words would then come from the model's
  machine, not from the runtime.
- **Calling vm.ml's `decompose_vfun2`, `apply_whd` and `branch_of_switch`
  as oracles.** This was a first version. It hid `branch_arg3`, the
  `tailcall` frame and the argument order: on the 9.3.0 OCaml side it
  agreed with the buggy `branch_arg`.

## Running

```bash
scripts/vmbuild.sh switch            # or hybrid; once (README.setup.md)
scripts/conv3diff.sh -r switch       # -r hybrid (default), several -r allowed; -v: full logs
scripts/conv3diff.sh -r switch tools/difftest/conv3/Conv3Pairs.v   # some files only
```

The script needs a `$VMBUILD/prefix-VARIANT`. `VMBUILD` defaults to
`../vmc-build-931` (the builds at the 9.3.1 pin), as for `vmbuild.sh`. It builds the extraction with the
switch's Rocq. It builds the plugin with `ocamlfind` against the prefix's
`rocq-runtime`, outside dune, in `$VMBUILD/conv3diff-VARIANT/`; a plugin built
against another Rocq would not load. It then compiles copies of the corpus
files with the prefix's `rocq`. A run takes a few seconds.

## Verdicts

| Verdict | Meaning |
|---|---|
| `AGREE` | Same answer. Flagged if the standard conversion differs. |
| `KNOWN` | Two cases. (1) `Vconv` says convertible, while `conv3` and the standard conversion say not convertible, on a stuck match over extended tags, and the Rocq under test has 9.3.0's `branch_arg` (rocq-prover/rocq#22760; probed at load time). (2) `Vconv` raises vm.ml:79's anomaly and the checker stops on the arity. |
| `GAP` | The checker stops on a cofixpoint, which `conv3` does not read. Fixpoints are read and compared (`conv_fix3`), so they are no longer GAP. |
| `OUTSIDE` | An atom payload outside the fragment: a section variable (`VarKey`), an evar (`EvarKey`), a universe-polymorphic constant. Axioms and opaque constants (`ConstKey` of a monomorphic constant) are compared by name (`ca3_const`), so they are no longer OUTSIDE. |
| `SKIP` | The bytecode compiler rejects the term. |
| `DIFF` | Anything else, or a reader difference. The run fails. |

## Corpus

- convdiff's `tools/difftest/conv/ConvPairs.v` (85 pairs) and `FixPairs.v`
  (24: `check_fix`, types and bodies, partial applications, `Zfix`
  zippers, eta against a closure, mutual and nested fixpoints), run
  unchanged: the script swaps the `Declare ML Module` line.
- convdiff's `ConstPairs.v` (16: defined constants, axioms, opaque
  constants, applied or not) and `ProjPairs.v` (11), run unchanged.
- `Conv3Pairs.v` (61), aimed at the word-level readers:
  - closures: partial applications built by GRAB (code `RESTART; GRAB`),
    closures with an environment, different arities, a global closure
    shared by both sides, blocks holding closures, eta against applied
    accumulators and partial applications;
  - accumulators: argument stacks of different lengths, inductive types and
    sorts as atoms, indexed families, products;
  - stuck matches: tail and non-tail annotations, switch records holding a
    stack, nested switch atoms, matches on applied variables, branches with
    arguments, matches returning functions, an ill-typed pair with equal
    relocation tables;
  - an axiom, an axiom against a variable (a `ConstKey` against a
    `RelKey`), and a transparent constant.

The summary of each file lists the readers it exercised, counted over the
values cross-checked.

## Results

See `RESULTS.md`.

## Files

| File | Contents |
|---|---|
| [Conv3Pairs.v](Conv3Pairs.v) | The corpus of term pairs compared word by word (`VMCConv` commands). |
| [Extract.v](Extract.v) | Extracts the executable checker of [theories/Test/ConvL3Check.v](../../../theories/Test/ConvL3Check.v) to OCaml (`vmc_conv3_model.ml`). |
| [dune](dune) | The extraction stanza for `Extract.v`. |
| [RESULTS.md](RESULTS.md) | The results of the last runs. |
| [plugin/](plugin/) | The Rocq plugin (`conv3diff.ml`, `g_conv3diff.mlg`) that runs the model against `Vconv`; built by [scripts/conv3diff.sh](../../../scripts/conv3diff.sh) against a Rocq from `scripts/vmbuild.sh`, outside dune. |
