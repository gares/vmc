# vmc

VMC: the Rocq VM proved Correct. The goal is to prove that the reduction
machine implemented by `vm_compute` (the C bytecode interpreter in Rocq's
`kernel/byterun/`) is equivalent to the reduction described by MetaRocq.
A guide to the main theorems and the files of each layer is in
[README.theorems.md](README.theorems.md).

## Development environment

Everything lives inside the repository directory: a local opam switch
(`_opam/`), the source trees we study or build from, and the reference papers.
None of these are committed (see [.gitignore](.gitignore)); the script
[scripts/setup.sh](scripts/setup.sh) recreates all of them, with every external
dependency pinned to an exact commit.

### Setup on a new machine

Prerequisites: `opam` ≥ 2.1, `git`, `curl`, a C compiler (`gcc` or `clang`,
also used by RefinedC's front end), `ps2pdf` (Ghostscript) for the thesis, GNU `gawk` for `scripts/rocq-timing.sh`, and `python3` (≥ 3.8, standard library only) for `scripts/check-rewrites.sh`.
About 10 GB of disk; the full build takes on the order of an hour or more
(MetaRocq dominates).

On macOS, with Homebrew (`flock` and GNU `time`, installed as `gtime`, are
not part of the system; `coreutils` gives `nproc` and `timeout`):
```bash
brew install opam gawk flock gnu-time coreutils ghostscript pkg-config gmp
opam init --bare --no-setup    # first use of opam on the machine
```

```bash
scripts/setup.sh            # everything: sources, papers, switch
scripts/setup.sh sources    # only the source trees
scripts/setup.sh papers     # only the papers
scripts/setup.sh switch     # only the opam switch
```
The switch is built with one job per 2 GB of available memory (at most
`nproc`): a build job of MetaRocq, Iris or RefinedC can take about 2 GB, and
`nproc` jobs at once ran out of memory. Override with `JOBS=n scripts/setup.sh`.
Limit `dune build` of the project the same way (`dune build -j n`).
If `opam update` fails (e.g. a repository server is down), the script warns
and goes on with the repositories opam fetched last; on a first setup with
no cached copy, the install that follows then fails instead.

Then use the switch from the repository directory:
```bash
eval $(opam env --switch=. --set-switch)
rocq --version              # The Rocq Prover, version 9.3.0 (sic, see below)
opam pin list | grep rocq-core   # ... git+file://.../rocq#4ae830a3...
```
The switch's Rocq is 9.3.1, the target: `rocq-runtime`, `rocq-core`,
`coq-core` and `coqide-server` are pinned to `rocq/` at `ROCQ_COMMIT` (see
below). The sources at that commit still call themselves 9.3.0 (`rocq
--version`; the version is bumped when the `V9.3.1` tag is made), and the
pins keep the opam version 9.3.0 (`ROCQ_CORE`), because RefinedC's
`coq-lithium` requires `coq = 9.3.0` and the `coq` metapackage requires
`coq-core` at its own version. To tell the builds apart, use
`opam pin list` or `tools/difftest/upstream/pushaccmany.v`, which 9.3.0
accepts and 9.3.1 rejects (line 76).

To move an existing switch built with the opam repository's `rocq-core`
9.3.0 to the pin: rerun `scripts/setup.sh switch` (it adds the pins), then
`opam reinstall --switch=. -j<n> rocq-runtime rocq-core coq-core coqide-server`,
which rebuilds the 30 packages that depend on Rocq (stdlib, stdpp, Iris,
RefinedC, MetaRocq, rocq-mcp-evolve, vsrocq, ...) at their installed
versions (`<n>`: one job per 2 GB of available memory, as above); about 40
minutes on 8 cores here. Back up the switch first
(`cp -a _opam _opam.bak`; a switch is not relocatable, so restore it by
moving it back to `_opam`).

The script is idempotent: rerun it after a failure and it resumes.

### What the switch contains

| Component | Version | Source |
|---|---|---|
| OCaml | 4.14.2 + flambda | the compiler RefinedC's CI uses |
| dune | 3.23.1 (pinned) | Cerberus needs < 3.24, rocq-mcp-evolve ≥ 3.23 |
| Rocq (`rocq-runtime`, `rocq-core`, `coq-core`, `coqide-server`) | 9.3.1: `ROCQ_COMMIT` (`4ae830a3`), opam version 9.3.0 | pinned from `rocq/` |
| `rocq-stdlib` | 9.2.0 | opam |
| Iris, stdpp | development versions required by RefinedC | `iris-dev` opam repository |
| RefinedC (`refinedc`, `coq-lithium`) | `master` @ `e52b77f6` | pinned from `refinedc/` |
| Cerberus (`cerberus-lib`, RefinedC's C front end) | `f11e6b33` | pinned, as RefinedC's README requires |
| MetaRocq (`rocq-metarocq` and its parts) | branch `9.3` @ `1e7e0c8d` | pinned from `metarocq/` (no opam release for Rocq 9.3 yet) |
| rocq-mcp-evolve (Rocq MCP server) | branch `rocq-9.3` @ `a7249733` | pinned from GitHub |
| vsrocq-language-server (`vsrocqtop`) | 2.5.1 | opam |

For the VsRocq editor extension (VS Code), set its language-server path in
`.vscode/settings.json` (per machine, not committed; use this machine's
absolute path to the repository), then reload the window:
```json
"vsrocq.path": "/ABSOLUTE/PATH/TO/vmc/_opam/bin/vsrocqtop"
```
Without it the extension uses whatever `vsrocqtop` is on VS Code's `PATH`,
typically from another switch, and reports missing libraries.

The switch uses three opam repositories: `default` (opam.ocaml.org),
`rocq-released` (rocq-prover.org/opam/released) and `iris-dev`
(gitlab.mpi-sws.org/iris/opam). To move to newer versions, change the pins at
the top of [scripts/setup.sh](scripts/setup.sh) and rerun `scripts/setup.sh switch`.
The Rocq sources in `rocq/` are pinned separately (`ROCQ_REPO`, `ROCQ_REF`,
`ROCQ_COMMIT`: Rocq 9.3.1, i.e. backport PR rocq-prover/rocq#23012 until the
`V9.3.1` tag exists); the switch's Rocq is built from that checkout
(`ROCQ_CORE` is only the opam version its pins carry);
`scripts/setup.sh sources` points an existing `rocq/` clone's `origin` at
`ROCQ_REPO` and checks out `ROCQ_COMMIT`. After changing `ROCQ_COMMIT`, rerun
`scripts/setup.sh` and reinstall the pinned Rocq packages as above.

### Rocq MCP server

[.mcp.json](.mcp.json) registers rocq-mcp-evolve as the project MCP server
`rocq`, started through [scripts/rocq-mcp.sh](scripts/rocq-mcp.sh) so that it
runs inside `./_opam`. It is pre-approved by `"enabledMcpjsonServers": ["rocq"]`
in [.claude/settings.json](.claude/settings.json) (the VS Code extension does
not always show the approval prompt for project servers); servers are loaded at
session start, so reload the window after a change, and check with `/mcp`. Its tools are `open`, `build`, `verify`, `check`, `step`,
`try`, `rollback`, `state` and `auto_close`. It finds load paths from the
project's `_RocqProject`, `_CoqProject` or `dune-project`, so build the project
before opening files with it. Steps and `Qed`s are stopped after 180 s
(`ROCQ_STEP_TIMEOUT`, `ROCQ_QED_TIMEOUT` in `.mcp.json`).

Claude Code starts one process per server name, shared by every agent of the
session, and a server holds a single proof session whose load path is fixed by
the first file it opens. Proof agents working in parallel, each in its own git
worktree, therefore each need a server of their own: the agent types
`rocq-prover-1` to `rocq-prover-4` ([.claude/agents/](.claude/agents/)) each
declare one (`rocq-own-1` to `rocq-own-4`), and run at most one at a time per
type. Their way of working is [.claude/rocq-prover-recipe.md](.claude/rocq-prover-recipe.md).
From a worktree, which has no `_opam`, `scripts/rocq-mcp.sh` uses the switch of
the main checkout.

A fresh worktree has no `_build`: seed it from a built checkout of nearby
sources with `flock <lockfile> scripts/seed-build.sh SOURCE_CHECKOUT` (a
copy-on-write clone, a second and no disk space on APFS), after which
`dune build` recompiles only the files that differ instead of the whole
project.

### Building and checking

The repository root is both the dune project (Rocq development in `theories/`,
library `VMC`) and the RefinedC project (`rc-project.toml`; C sources in
`c/src/`, generated proofs in `c/src/proofs/`). The root [dune](dune) file
restricts dune to `theories/` and `c/`, so the upstream trees are not built.
[_CoqProject](_CoqProject) gives editors and the MCP server the load paths
(RefinedC appends a line per checked C file).

| Command | What it does |
|---|---|
| `scripts/check.sh` | (Under a 20 GB memory cap, `MEM_LIMIT_KB` overrides.) Everything: opcode files up to date, rewrite check, `dune build`, `scripts/rc-check.sh` of every `c/src/*.c`, list of `Admitted`/`admit` |
| `scripts/memcap.sh COMMAND...` | Runs a command under the memory cap (`MEM_LIMIT_KB`, default about 20 GB per process): `ulimit -v` where the system has it (Linux), else (macOS) a watchdog that kills each process of the run whose resident memory goes over the cap and says so on stderr (`memcap: killing ...`). The scripts of this table source it; on macOS `scripts/rocq-mcp.sh` starts the MCP server through it |
| `scripts/assumptions.sh [-v]` | `Print Assumptions` audit of the main theorems (`slice_theorem_full`, `vm_safe_full_compiled`, `side_pre`, `vm_safe_check`, `vm_conv_sound*`, `vm_conv_sound_l3*`) on the current dune build: every axiom must be MetaRocq's base (`guard_checking`, `guard_checking_correct`, `functional_extensionality_dep`) or an axiom of Rocq's primitive types (`Prim*`, `Uint63Axioms`, `FloatAxioms`); exits 1 and lists any other. `-v` prints every axiom. On macOS it runs under `caffeinate -i`: Rocq's per-command timeout counts wall-clock time, and a query suspended by an idle system exceeds it. Run by `scripts/check.sh` |
| `scripts/check-rewrites.sh` | Rewrite check ([tools/check_rewrites.py](tools/check_rewrites.py)): every `/* ORIG: … */` comment in `c/src/` matches upstream (`rocq/kernel/byterun`, OCaml's headers in `_opam/lib/ocaml/caml`) up to whitespace and comments, inside the upstream handler of its `step_<OP>`, and is covered by a `c/DISCREPANCIES.md` row whose quoted original contains it and whose `file:line(s)` holds it (±5 lines, `--window N`; drift is printed as `WARNING`); every quoted original of a row occurs upstream at its recorded lines. Exits 1 on any `ERROR`. In a git worktree it reads `rocq/` and `_opam/` from the main checkout |
| `dune build` | Build `theories/` (inside the switch); every command is stopped after 180 s (3 minutes) |
| `scripts/rc-check.sh [--locs] c/src/FILE.c...` | Verify C files: `refinedc check --no-locs FILE.c`, under the memory cap; take the shared lock around it (`flock LOCK scripts/rc-check.sh ...`). It regenerates `c/src/proofs/FILE/` and checks the proofs (`--no-build`, passed on to RefinedC, only regenerates). Always generate through this script: `--no-locs` leaves the source positions (`loc_N`, `file_N`, `LocInfoE`) out of the generated Rocq files, which otherwise change in thousands of lines when a line is added to a C file or to a header it includes, and name the machine's absolute path of `refinedc.h`; the positions are lines of the file preprocessed by the machine's `cc -E` (GCC on Linux, Apple clang on macOS), which differ: the same sources gave line 137 of `refinedc.h` on Linux and 140 on macOS. Without positions, the files generated on both are the same. The script first checks that the RefinedC of the switch is the pinned one: `refinedc --version` must start with the first 7 digits of `REFINEDC_COMMIT` and `lib/refinedc/include/refinedc.h` must have the hash `REFINEDC_H_SHA256` (both in `scripts/setup.sh`); otherwise it stops with exit status 3 and a message. `--locs` keeps the positions, for debugging: a failing side condition then also gets a `Location:` line (the C file and a line:column of the preprocessed file, headers included, e.g. of the `rc::ensures` clause); without it the message still names the function, the proof file and the unsolved goal; do not commit what it generates, run the script again without `--locs` afterwards |
| `scripts/rocq-timing.sh FILE.v...` | Per-sentence timing: `WARNING` for every sentence over 2 s (RefinedC's `c/src/proofs/**`: over 10 s, or over 2 minutes for the whole file; `WARN_SECS`, `RC_WARN_SECS`, `RC_FILE_SECS` override), stop after 180 s |
| `scripts/proof-timing.sh [--frontend] [--files FILE.v...]` | CPU time of checking every proof file, for the cost report (see "Cost report" below) |
| `scripts/cost-report.sh` | Cost report: tokens, USD and proof-checking CPU per layer, and per instruction for L4 (see "Cost report" below) |
| `scripts/difftest.sh` | Differential test of the compiler model against Rocq's bytecode compiler (below) |
| `scripts/convdiff.sh` | Differential test of the conversion test model against Rocq's `Vconv` (below) |
| `scripts/conv3diff.sh` | Differential test of the L3 conversion model (`conv3`) on the words of real VM values against `Vconv`, inside a `scripts/vmbuild.sh` Rocq (below) |
| `scripts/writeonce-bench.sh [--test]` | Extract the write-once arrays of `theories/Util/WriteOnceArray.v` to a mutable array, test it against the array of the proofs and run the microbenchmark ([tools/writeonce/](tools/writeonce/README.md), about 30 s; `--test`: only the test) |
| `scripts/gen-bigind.sh [NAME]` | Print the inductive type with 300 non-constant and 6 constant constructors that `tools/difftest/conv/BigPairs.v` and `tools/difftest/corpus/BigTags.v` hold a copy of |
| `scripts/gen-opcodes.sh` | Regenerate `theories/Machine/Opcodes.v` and `c/src/rocq_instruct.h`, `c/src/rocq_arity.h` from `rocq/kernel/genOpcodeFiles.ml` |

### Differential test of the compiler model (`tools/difftest/`)

`scripts/difftest.sh [-v] [corpus.v ...]` compares the Rocq compiler model
(`theories/Compile/`) with Rocq's own bytecode compiler on the corpus files
(default `tools/difftest/corpus/*.v`); it needs nothing beyond the switch.
It is not part of `dune build` (the root [dune](dune) file restricts the
default alias to `theories/` and `c/`) nor of `scripts/check.sh`.

| Path | What it is |
|---|---|
| `tools/difftest/model/` | `Extract.v`: extraction of `Bytegen.compile`, `Emit.to_memory`, `Emit.compile_program`, `Optimize.optimize` and, for `scripts/convdiff.sh`, `vm_lambda_of_term` (with the table of primitive operations, `vm_prim_table`, for integers and arrays; primitive integers extracted as the kernel's `Uint63.t`), `ConvFun.conv_closed_fun`, `Ctable.ccode` and builders of PCUIC environments (with the number of universe variables of each constant) and matches, to one OCaml file, `vmc_model.ml` (dune `rocq.extraction`; only `ExtrOcamlBasic`, so `nat` and `Z` are extracted as inductives and the code computes exactly what the Rocq definitions compute) |
| `tools/difftest/plugin/` | Rocq plugin `vmc.difftest-plugin` (the dune package `vmc`, declared in [dune-project](dune-project)): the extracted model plus the drivers `vmcdiff.ml`, `convdiff.ml`, `trdiff.ml` (the model's own translation of cofixpoints, lets, primitive integers and arrays, below) and `bodydiff.ml` (the compiled body of a constant, below) and the commands `VMCDiff "name" term.`, `VMCDiffOpen n "name" term.` (the first `n` binders of `term` become free variables), `VMCDiffBody "name" constant.`, `VMCDiffSummary.` (fails if any test is `DIFF`, for the code or for the optimiser), `VMCConv "name" t1 with t2.` (the pair is tested for both conversion problems, CONV and CUMUL) and `VMCConvSummary.` (fails if any pair is `DISAGREE` for either problem) |
| `tools/difftest/corpus/` | `Tests.v` (well-typed analogues of `theories/Compile/Tests.v`), `TestSuite.v` (terms from `rocq/test-suite/` in the model's fragment), `Types.v` (sorts, inductive types, products, dependent matches and matches returning types), `Lets.v` (`Llet`, `Lval`, β-redexes, the cases of `simplify`/`remove_let`, shared relocations, and the terms where `remove_let` yields a let of a variable; `let` in types, nested fixpoints and the bodies of constants, `Pmul` of Stdlib's `setoid_ring`), `Fix.v` (fixpoints), `Consts.v` (global constants, and constants unfolded by genlambda because of `Register Inline`), `Proj.v` (primitive projections), `CoFix.v` (cofixpoints), `BigTags.v` (an inductive type with 300 non-constant and 6 constant constructors: blocks, constructors and matches around the tags 244, 245, 246 and 299), `Int63.v` (primitive integers: literals and the 20 binary operations, compiled to CHECK<OP>INT63, with literal, variable and axiom arguments, corner cases, partial applications, in matches, fixpoints and blocks), `Int63Carry.v` (the ten other integer operations: carries, pairs, one or three arguments), `Univ.v` (universe-polymorphic constants: identity, permuted, closed and mixed instances, partial and over-applications, no arguments, open and closed sorts, aliases, polymorphic axioms, inner closures capturing the instance; the bodies of the constants with `VMCDiffBody`), `Parray.v` (primitive arrays: constant, non-constant, empty, nested and 300-element literals, the six operations applied, partially applied and over-applied, aliases, in matches, fixpoints and a cofixpoint, and polymorphic constants over `array@{u}`) |
| `tools/difftest/conv/` | Pairs for `scripts/convdiff.sh`: `ConvPairs.v` (β, ι, stuck matches on variables, η on the fly, products, sorts and universes, inductive types, local definitions; not convertible: constructors, variables, sorts, inductive types, products, branches; ill-typed pairs the VM accepts; out-of-fragment pairs; extended constructor tags, rocq-prover/rocq#22760), `FixPairs.v`, `ConstPairs.v`, `ProjPairs.v`, `CumulPairs.v` (cumulativity: sorts, codomains, and the positions compared for CONV) and `BigPairs.v` (constructors of tag 245 and more, with constant constructors) and `CoFixPairs.v` (cofixpoints: equal, different bodies, types, indices or blocks, applied, forced by a match or a projection, against their unfolding, eta, sorts) and `Int63Pairs.v` (primitive integers: literals against computed literals, corner cases, booleans and comparisons, stuck operations, eta, an alias of an operation, ill-typed pairs of an integer and a constant constructor) and `Int63CarryPairs.v` (the ten other integer operations) and `UnivPairs.v` (polymorphic axioms at equal, different and constrained-equal universes, sorts of polymorphic bodies, cumulativity on them, polymorphic constants unfolding to equal values) and `PolyIndPairs.v` (non-cumulative universe-polymorphic inductive types) and `ParrayPairs.v` (primitive arrays: literals, the six operations computing, stuck and partially applied, polymorphic constants over `array@{u}`) |
| `tools/difftest/upstream/pushaccmany.v` | Plain Rocq file (no plugin) reproducing the Rocq 9.3.0 VM soundness bug the proof found (PUSHACCMANY reading unwritten stack slots; proof of `False` accepted by `rocq c`, rejected by `rocqchk`); upstream issue rocq-prover/rocq#22930, fixed by #22931 (in 9.2.1, 9.3.1 and 9.4, not in 9.3.0); the target, 9.3.1, and so the verified C copy, have the fix (`c/DISCREPANCIES.md`, row 137, a deviation from 9.3.0 only) |

For each term, the real side runs `Vmbytegen.compile` (what `vm_compute`
runs) and reads the code words before relocation (`Vmemitcodes.to_patch` is
abstract: the plugin reads it through a mirror of its private record type,
`vmemitcodes.ml:86-249` of the switch's Rocq 9.3.1, unchanged since 9.3.0,
with a layout check). The model side
translates the lambda term that Rocq compiled (`Vmlambda.lambda_of_constr`,
after `Genlambda.optimize`) to the model's IR (0-based indices; match return
types, `Lsort`, `Lind` with an empty universe instance, `Lconst` with its
universe instance (its levels as MetaRocq quotes them: `Set` is `lzero`, a
variable `lvar i`, a global level by its name), `Lprod`, `Llet`,
and `Lval` as the structured constant `sconst` of its pre-built block, read
back from the OCaml value with tags of 245 and more un-nested, an immediate
field read as a constructor tag below 2^16 and as an integer above; `Luint`;
`Lprim` of the 30 integer operations of `PrimOps.prim_op`, with the
constant genlambda keeps) and runs
the extracted compiler. The model's `glob_env` is built from the term: the
relocation table of an inductive type (`ge_rtbl`) is the one of its
declaration (`mind_reloc_tbl`, as genlambda's case annotation); inductive
types are numbered by order of appearance and sorts are translated as
MetaRocq quotes them, and the foreign keys `ge_sort_key`/`ge_ind_key` are
these numberings; `Const_sort`/`Const_ind` relocations are printed back as
the Rocq sort or inductive on both sides, `Const_val` as the block,
`Const_univ_instance` (also the slot of `SUBSTINSTANCE`) as the model's
levels (Rocq's instance through the same quoting). A term is compiled in
the `Global` mode, as `Vmbytegen.compile` compiles a term. Both
word streams are disassembled with the opcode names and arities of
`c/src/rocq_instruct.h` and `c/src/rocq_arity.h`; labels (including the
return-type label of `MAKESWITCHBLOCK`) become instruction indices,
relocation slots their contents; the code of return types is compared like
the rest. Verdicts: `EXACT` (same words, same relocations), `OK` (same
listing after the normalisations it lists), `SKIP` (genlambda produced a
node outside the model's IR, with the deviation it corresponds to: `Lind`
of a universe-polymorphic inductive type), `DIFF` (unexplained).

`VMCDiffBody "name" c.` (`bodydiff.ml`) compares the compiled body of the
constant `c` (Rocq's `Vmbytegen.compile_constant_body`, the
`const_body_code` of the kernel) with the model, on one line
`[vmcdiff] name [body, nu universe variables]: ...`. When Rocq compiles
the body, genlambda's lambda term of the body is translated and compiled
by the extracted `Bytegen.compile_link_at` in the mode `Link.v` gives the
constant (`Global` if monomorphic, `Bound nu` with `nu` universe
variables: the closure taking the instance first, as Rocq's
`Bound (0, nu)`), and the code and the masks of unused parameters are
compared (`EXACT`, `OK`, `DIFF`; `ALIAS`/`CONSTANT` when Rocq does not
compile the body); then `ctable:` compares the model's own decision,
`Ctable.ccode` on the quoted environment (alias, constant, `BCdefined`,
`BCdefined_poly nu`, the mask and the code of its own translation):
`EXACT`, `OK`, `OUTSIDE` or `DIFF`.

Each term is also a test of the optimiser port (`theories/Lambda/Optimize.v`):
the plugin takes genlambda's lambda term before `Genlambda.optimize`
(`Vmlambda.Lambda` is not exported, so the plugin instantiates
`Genlambda.Make` exactly as `vmlambda.ml:73-82` does, with the exported
`Vmlambda.as_value`; it checks that `Genlambda.optimize` of that term is
`Vmlambda.lambda_of_constr`'s result), translates it to the model's IR and
compares the extracted `Optimize.optimize` of it with the translation of
`Genlambda.optimize`'s output: `optimize: same` (`same (identity)` when the
pass changes nothing), `SKIP` (the unoptimised term is outside the IR) or
`DIFF` (counted as a failure). Finally the plugin reports as `HAZARD` an
`Llet` whose definition is a variable in the optimised term and a real
`PUSHACCMANY n nb` with `n <= nb - 2`, which Rocq 9.3.0's interpreter executes
wrongly (`tools/difftest/upstream/pushaccmany.v`); Rocq 9.3.1, the target, and
so the verified C copy, have the upstream fix (rocq-prover/rocq#22931), so the
proofs cover these terms.
For each term with a cofixpoint or a `let`, itself or in the body of a
transparent constant it names, an integer or array literal or a primitive
operation, a third verdict (the line
`[vmcdiff] name [translation]: ...`, `trdiff.ml`) tests the model's own
translation, which the comparison above does not use (genlambda's term
has the cofixpoint bodies already eta-expanded by Rocq, its `Llet`s and
the masks of its constants, and the primitive operations already
translated by `lambda_of_prim`): the unexpanded term is quoted to PCUIC as for `scripts/convdiff.sh` (`CoFix`
to `tCoFix`, each `rarg` the number of products of the type, as
MetaRocq's quoter sets it; an integer or array literal to `tPrim`; a constant
whose body is `Primitive op` to an axiom, as TemplateRocq quotes it,
entered in the table of primitive operations together with the inductive
types the kernel registered as `kernel.ind_bool` and `kernel.ind_cmp` and
the types registered as `num.int63.type` and `array.array.type`),
translated by the extracted `vm_code_of_term`
and compiled, and the code is compared with Rocq's: `EXACT`, `OK`,
`OUTSIDE` (a cofixpoint outside `Translate.cofix_eta_ok`, a construct
the quoting rejects, or a constant marked `Register Inline`), `KNOWN` (different code, and Rocq's
`Reduction.eta_expand` differs from the syntactic expansion on a
cofixpoint of the term: the `whd_all` deviation of `Translate.v`) or
`DIFF` (counted as a failure, also when the translation rejects a term
of the fragment); `VMCDiffSummary.` prints a
summary line for them.
`-v` prints the raw and normalised listings of both sides for the tests that differ; with the environment variable `VMC_DIFFTEST_LISTING` set, for every test. In a git worktree
the script uses the main checkout's `_opam/` (run the build with
`--root` the worktree, as the script does). Current corpus, on the
switch's Rocq 9.3.1: 605 terms in
thirteen files, 604 `EXACT`, 1 `SKIP` (a cumulative inductive type),
0 `DIFF`; optimiser: 604 same (83 changed by the pass), 1 `SKIP`,
0 `DIFF`; 9 terms with a `HAZARD` (all in `Lets.v`, 7 with a
`PUSHACCMANY` that 9.3.0's interpreter executes wrongly); translation of
cofixpoints and lets: 134 terms, 119 `EXACT`, 9 `OUTSIDE`, 6 `KNOWN`, 0 `DIFF`;
translation of primitive integers: `Int63.v` 78 terms, 76 `EXACT`, 1
`OK`, 1 `OUTSIDE` (a `Register Inline` constant), 0 `DIFF`; `Int63Carry.v`
31 terms, 31 `EXACT`; translation of primitive arrays (`Parray.v`): 84
terms, 84 `EXACT`; bodies of constants: `Univ.v` 62, code 57
`EXACT`, 5 not compiled by Rocq (aliases, axioms), 0 `DIFF`, `ctable` 62
`EXACT`; `Parray.v` 16, code 16 `EXACT`, `ctable` 16 `EXACT`. Per-file results: [tools/difftest/RESULTS.md](tools/difftest/RESULTS.md).

### Differential test of the conversion test (`scripts/convdiff.sh`)

`scripts/convdiff.sh [-v] [corpus.v ...]` compares Rocq's VM conversion
test (`Vconv`) with the executable model of the conversion test
(`theories/Lambda/ConvFun.v`) on pairs of closed terms (default corpus
`tools/difftest/conv/*.v`); it uses the same plugin and extraction as
`scripts/difftest.sh` and needs nothing beyond the switch.

A pair `VMCConv "name" t1 with t2.` is tested twice, once for each
conversion problem `pb`: CONV (`t1` convertible with `t2`; the line
`[convdiff] name: ...`) and CUMUL (`t1` a subtype of `t2`; the line
`[convdiff] name [CUMUL]: ...`); `VMCConvSummary.` prints one summary line
for each problem. For each problem the plugin (`convdiff.ml`) runs:
- **Vconv**: `Vconv.vm_conv_gen pb` (the VM test without `vm_conv`'s
  syntactic-equality shortcut) at depth 0; both terms are compiled first, so
  that `vm_conv_gen`'s silent fallback to the standard conversion on a
  compilation failure cannot happen;
- **the model**: both terms are quoted to PCUIC terms (binder names and the
  types of match contexts are placeholders: the translation reads only
  lengths and let-bodies of contexts; a cofixpoint is quoted to `tCoFix`
  with each `rarg` the number of products of its type, as MetaRocq's
  quoter sets it), with a PCUIC environment holding,
  for each inductive type met, its number of parameters and the arities of
  its constructors (`Extract.pcuic_env`); then the extracted
  `vm_lambda_of_term` (translation and optimisation passes, the code
  `Conv.conv_term_sound` is about), `eval_fun` and `conv_val_fun`
  (`conv_closed_fun` for the problem `pb`, fuel 100000). `ConvFun.conv_closed_fun_sound` proves
  that a `Some true` of this function is a `Conv.conv_val` derivation, so
  the tested function is the one the soundness theorem is about. The
  model's parameter `sort_cmpb pb'` is the kernel's own universe check
  (`Conversion.sort_cmp_universes pb'`, which `Vconv` also calls: equality
  for CONV, `<=` for CUMUL), where `pb'` is the problem the model has
  reached at that sort: the test is about where the model keeps `pb` (at
  the top, in the codomain of a product) and where it switches to CONV
  (a domain, the body of a function, an argument, a field of a block, the
  return type and the branches of a stuck match), not about the universe
  check itself; the
  plugin also checks that the model's relocation tables (`Conv.rtbl` on the
  quoted environment) are Rocq's `mind_reloc_tbl`;
- **the standard conversion** (`Conversion.conv` for CONV,
  `Conversion.conv_leq` for CUMUL), as a reference.

Verdicts: `AGREE` (Vconv and the model give the same answer; flagged when
the standard conversion differs or the two terms do not have the same type,
which the VM relies on), `KNOWN` (Vconv says convertible, the model and the
standard conversion say not, and the pair matches over an inductive type
with an extended constructor tag, >= 245, with arguments: Rocq 9.3.0's
`Vmvalues.branch_arg` bug, rocq-prover/rocq#22760, fixed by PR #22811,
which is in 9.3.1 and which the model mirrors: it no longer occurs since
the switch runs 9.3.1; also the `Vm.decompose_vfun2` anomaly on a fixpoint
body without a leading lambda, in 9.3.0 and 9.3.1), `SKIP` (outside the fragment: casts,
floats and strings, primitive operations outside the 30 of `PrimOps.prim_op` and the six on arrays, universe-polymorphic inductive types, let-ins in constructor arguments
or indices, cofixpoints outside `Translate.cofix_eta_ok`, e.g. with a type
that is a constant), `DISAGREE` (unexplained; counted as a failure). Current results
on the switch's Rocq 9.3.1: 388 pairs in the seven files before `Int63Pairs.v`, each for both problems;
CONV: 386 `AGREE` (182 convertible, 204 not convertible), 1 `KNOWN`
(`fix_let_before` of `FixPairs.v`, the anomaly), 1 `SKIP`
(`cofix_const_type` of `CoFixPairs.v`); CUMUL: 386 `AGREE`
(210 convertible, 176 not convertible), the same `KNOWN` and `SKIP`; 0
`DISAGREE`; `Int63Pairs.v` (66 pairs, with the conversion model's
integer cases): 66 `AGREE` for each problem, among them 4 ill-typed
pairs of an integer and a constant constructor of the same immediate,
which `Vconv` and the model both accept (equal immediates);
`Int63CarryPairs.v` (28 pairs): 28 `AGREE` for each problem;
`UnivPairs.v` (67 pairs): 65 `AGREE` (CONV: 40 convertible, 25 not;
CUMUL: 49, 16) and 2 `SKIP` (a polymorphic inductive type) for each
problem; `ParrayPairs.v` (64 pairs): 64 `AGREE` (46 convertible, 18
not, 4 flagged, explained in the results) for each problem (per-file results in
[tools/difftest/RESULTS.md](tools/difftest/RESULTS.md)).

### Word-level differential test of the conversion test (`scripts/conv3diff.sh`)

`scripts/conv3diff.sh [-v] [-p own|both] [-r VARIANT]... [corpus.v ...]` compares `Vconv`
with `conv3` (`theories/Refine/ConvL3.v`) on the heap words of real VM
values. It runs `ConvL3Check.cv`, the executable checker of
`theories/Test/ConvL3Check.v`, which is proved sound with respect to
`conv3`. The checker is extracted by `tools/difftest/conv3/` and runs inside
a Rocq built by `scripts/vmbuild.sh` (below), whose live heap it reads and
whose interpreter it re-enters. The design, the verdicts and the corpus are
described in [tools/difftest/conv3/README.md](tools/difftest/conv3/README.md),
and the results in
[tools/difftest/conv3/RESULTS.md](tools/difftest/conv3/RESULTS.md) (on
2026-12-29, with primitive arrays: 864 pairs, among them the 42 of
`tools/difftest/conv3/ArrayPairs.v`, 1720 `AGREE`, 2 `KNOWN`, 6 `OUTSIDE`,
0 `DIFF` on each of `switch` and `hybrid`). The plugin reads an array
handle with `Parray.to_array`, as `Vconv` does; it assumes, without
checking it, that the heap of each re-entry has no dangling pointer
(`so_ptrs`).

Setup:
- Build a variant first: `scripts/vmbuild.sh switch` or `hybrid`. A build
  with threaded bytecode (the switch's own Rocq) cannot be used: the model
  reads opcode numbers.
- The default corpus is `tools/difftest/conv/*.v` and
  `tools/difftest/conv3/*Pairs.v`, with the default variant `hybrid`.
- Every pair is compared for the two conversion problems, CONV and CUMUL
  (`-p own`: only for the problem of its command, `VMCConv` or
  `VMCCumul`). `tools/difftest/conv3/BigTagPairs.v` is generated:
  `python3 tools/difftest/conv3/gen_bigtag.py > tools/difftest/conv3/BigTagPairs.v`.
- macOS (arm64, Apple clang 21): `vmbuild.sh` (variants `hybrid` and
  `switch`) and `conv3diff.sh` run unchanged, with the Homebrew packages of
  the prerequisites above (`coreutils` for `nproc`, `flock`) and Homebrew's
  `rsync` (`brew install rsync`; the system's was not tried);
  `vmbuild.sh hybrid` takes about 10 minutes with 8 jobs, `switch` 2
  minutes after it. The build
  reports itself as "version 9.3.0": that is the version string of the
  sources at the pin.
- The plugin is compiled with `ocamlfind` against
  `$VMBUILD/prefix-VARIANT/lib`, in `$VMBUILD/conv3diff-VARIANT/`.
  `OCAMLFIND_IGNORE_DUPS_IN` silences findlib's warning about the switch's
  `rocq-runtime`, which the prefix shadows on purpose.
- `VMBUILD` defaults to `../vmc-build-931` (the builds at the 9.3.1 pin,
  as for `vmbuild.sh`). The builds in `../vmc-build` were made before the
  re-pin and have 9.3.0's OCaml side: run on them
  (`VMBUILD=../vmc-build scripts/conv3diff.sh`), the rocq-prover/rocq#22760
  pairs are `KNOWN`.

### Proof of the OCaml persistent arrays (`ocaml-proofs/parray/`)

The CFML proof of `kernel/parray.ml` is not part of the dune build and uses
an opam switch of its own, outside the repository (Rocq 9.1.0, TLC, CFML at
a pinned commit); nothing is installed in the project's switch.

```sh
ROOT=$HOME/vmc-ocaml-proofs ocaml-proofs/parray/setup-cfml.sh   # about 30 minutes, once
ROOT=$HOME/vmc-ocaml-proofs ocaml-proofs/parray/cfml/build.sh   # checks the proofs, prints their assumptions
```

`setup-cfml.sh` copies the `dune` executable of the project's switch into
the new one, because building dune there failed on the machine the proof
was made on. See [ocaml-proofs/parray/README.md](ocaml-proofs/parray/README.md).

### Rocq built with the verified interpreter (`scripts/vmbuild.sh`)

A Rocq built from `rocq/` (9.3.1 since the re-pin) whose VM runs the
verified C handlers, built outside the repository and without touching the
switch (it uses the switch's OCaml and libraries); optional, not part of `scripts/setup.sh all`
(`scripts/setup.sh vmbuild` runs it). Needs `rsync` and `python3`.

Build directories (`VMBUILD`): `../vmc-build-931`, next to the main
checkout, is the default and holds the builds at the 9.3.1 pin of `rocq/`;
`../vmc-build` holds older builds, made with 9.3.0's sources before the
re-pin (kept for comparison, no script points at it any more). `stock` is
upstream's Rocq built by `scripts/vmbuild.sh stock` at the same pin
(`$VMBUILD/prefix-stock`); `vmtest.sh` and `vmbench.sh` fall back to the
switch's Rocq (also 9.3.1 at the same pin, threaded code) when it is not built.

| Command | What it does |
|---|---|
| `scripts/vmbuild.sh [stock\|hybrid\|switch\|hybrid-lto\|hybrid-inline\|hybrid-nosync\|hybrid-regs\|hybrid-regs-env\|hybrid-regs-pcsp\|audit\|extracted\|vmc\|extracted-nat\|vmc-nat]` | Copies `rocq/` (the main checkout's) to `$VMBUILD/rocq-<variant>`, generates its `kernel/byterun` with [tools/vmbuild/gen_hybrid.py](tools/vmbuild/gen_hybrid.py) (`stock`: upstream's, unchanged), then `./configure -release -relocatable -native-compiler no` (as the opam package), `make dunestrap`, `dune build -p rocq-runtime,rocq-core`, `dune install --prefix $VMBUILD/prefix-<variant>`; checks that the build's `rocq_instruct.h`/`rocq_arity.h` and the verified files it compiled (`vm_*.c`, `vm_*.h` in `_build`) are `c/src`'s (in the `audit` variant, apart from the lines it adds, which end in `/* VMC audit */`), and writes the C warnings of the VM's files (`-Wall -Wextra`) to `$VMBUILD/cwarn-<variant>.log`. `VMBUILD` defaults to `../vmc-build-931` next to the main checkout, `JOBS` to half the CPUs; about 15 minutes with 6 jobs (incremental after the first build; a new variant starts from a copy of `rocq-hybrid-nosync`'s, `rocq-hybrid`'s or `rocq-switch`'s `_build`: under a minute from `rocq-hybrid-nosync`'s). Run heavy builds one at a time (other agents: under the shared `flock`). The variant `audit` is `hybrid-regs` with a check: every instruction that still runs Rocq's own code (floats, and `CHECKCAMLCALL3` of strings; the thirty `CHECK<OP>INT63` of primitive integers (`vm_int63.c`), the four `CHECKCAMLCALL*` of arrays (`vm_parray.c`), `SUBSTINSTANCE` and the cofixpoint instructions `CLOSURECOFIX`, `SETFIELD` and the cofixpoint cases of `MAKESWITCHBLOCK` and `PROJ` are verified) stops the process with `VMC AUDIT: unverified code executed: NAME`. A file that compiles on this build ran only verified handlers. The variants `extracted` (Rocq's interpreter) and `vmc` (the interpreter of `hybrid-regs`) replace Rocq's bytecode compiler by the extracted compiler of `theories/Compile/` ([tools/vmcompiler](tools/vmcompiler/README.md)): the script builds the extraction in this repository, copies it and the glue into the copy's `kernel/` and applies `tools/vmcompiler/rocq-kernel.patch`. `extracted-nat` and `vmc-nat` do the same with the extraction that keeps `nat` and `Z` as inductive types. At run time `VMC_COMPILER` chooses the compiler (`model`, the default, `strict`, `check` or `stock`) and `VMC_COMPILER_STATS=FILE` collects how many terms each compiler compiled |
| `scripts/vmtest.sh [vm\|all] [VARIANT...]` | The test-suite files of `rocq/` (9.3.1) on stock Rocq (`$VMBUILD/prefix-stock`, else the switch's) and on the builds ([tools/vmbuild/vmtest.py](tools/vmbuild/vmtest.py)): each installation gets its own copy of `test-suite/` (prerequisites compiled first), every file is compiled as the test-suite's Makefile does (`rocq c -q -R prerequisite TestSuite` + the file's `coq-prog-args`), pass = exit 0 (`failure/`: nonzero), and the outputs are compared (timings and installation paths masked). Set `vm`: `success/vm_*.v`, the files of `success/`, `bugs/`, `bugs-nocoqchk/`, `output/`, `failure/` using `vm_compute`, `vm_cast`, `<:` or `native_compute` (no native compiler: it runs the VM), and `primitive/*/`; set `all`: every file of these directories. Then `tools/difftest/upstream/pushaccmany.v` on each, and the files of [tools/vmbuild/tests/](tools/vmbuild/tests/) (e.g. `SubstInstance.v`, universe instances), whose outputs are compared with stock's. Results in `$VMBUILD/test/` |
| `scripts/vmbench.sh [VARIANT...]` | Median of 5 runs (`RUNS`) of the `Time Eval vm_compute` of each [tools/vmbuild/bench/](tools/vmbuild/bench/) file, and of the whole `rocq c` run (wall clock, which includes the compilation of the constants), stock vs builds, same flags ([tools/vmbuild/vmbench.py](tools/vmbuild/vmbench.py)); checks the results are equal. `WORKLOADS="binary church"` runs only the named files |
| `scripts/vmbench-fourcolor.sh [VARIANT...]` | Times the compilation of the Four Color Theorem on each build (default: `stock switch hybrid-regs`). It needs the package `coq-fourcolor` in the switch: `opam install --switch=. coq-fourcolor` (about 10 minutes; it adds MathComp 2.6 and Hierarchy Builder). The script fetches the package's sources into `$VMBUILD/fourcolor-src` and compiles every file again on each build, against the copy installed in the switch, so the files can be compiled in parallel (`JOBS`, default 4). It reports the median over `RUNS` runs (default 3) of the total CPU time, and of the CPU time of the `job*.v` files, which are the ones that run the VM ([tools/vmbuild/fcbench.py](tools/vmbuild/fcbench.py)). Each build uses its own Corelib (`-coqlib` of the build: `rocq c` runs the `rocqworker` found next to the coqlib, and that program contains the VM) and the switch's other compiled libraries and plugins: this works because the builds differ from the switch's Rocq only in the C code of the VM. `RUNS=1 scripts/vmbench-fourcolor.sh audit` checks that the Four Color Theorem runs only verified handlers: it fails if one file stops |

To use a build by hand, findlib must find its plugins and worker binary
(`rocq` execs `rocqworker` from the findlib package `rocq-runtime`):
```bash
eval $(opam env --switch=. --set-switch)
OCAMLPATH=../vmc-build-931/prefix-hybrid/lib ../vmc-build-931/prefix-hybrid/bin/rocq c file.v
```

Variants. **`hybrid`**: upstream's `rocq_interp.c` with `THREADED_CODE`
undefined (switch dispatch; also in `rocq_fix_code.c`, so the bytecode keeps
opcode numbers); each opcode the verified dispatch loop handles
(`c/src/vm_loop.c`, `dispatch_*` and STOP: 118 opcodes and STOP, the fixpoint opcodes of `vm_fix.c`, MAKEACCU and the cofixpoint opcodes `CLOSURECOFIX` and `SETFIELD` of `vm_cofix.c`, the thirty `CHECK<OP>INT63` of `vm_int63.c` and the four `CHECKCAMLCALL*` of arrays of `vm_parray.c` included; the handlers of MAKESWITCHBLOCK and PROJ, with their cofixpoint cases, are `vm_force.c`'s) runs the verified
`step_<OP>` on a `struct vm_state` copied from the register locals before
and back after, followed by `rocq_check_stack` where the verified dispatch
calls it (APPLY*, APPTERM*); the labels `apply1..3` (targets of the
primitives' `CheckPrimArgs`) stay at the start of their cases (`step_RESTART`
runs `CHECK_STACK(num_args)` itself, as `rocq_ensure_stack`,
`c/DISCREPANCIES.md` row 119); upstream's handler is kept
under `#if 0` after each replaced case. The struct's `global_data` and
`atom_tbl` are registered as local GC roots, as `rocq_global_data` and
`rocq_atom_tbl` are. The trusted
functions are implemented in `rocq_interp.c` with upstream's own macros
under the register macros of `vm_state.h`: `rocq_alloc_small` is
`Rocq_alloc_small` (OCaml's `Alloc_small` with `Setup_for_gc`/`Restore_after_gc`),
`rocq_check_stack` is the text of upstream's `check_stack` block,
`rocq_ensure_stack` is `CHECK_STACK(size)`; `caml_alloc_shr` and
`caml_initialize` and `caml_modify` (the writes of CLOSURECOFIX and SETFIELD) are
OCaml's; `rocq_caml_call{1,2,3}_vm`, the OCaml calls of the operations on
arrays, are the bodies of upstream's `CHECKCAMLCALL*` around
`caml_callback{,2,3}_exn` (`Setup_for_caml_call`, `Restore_after_caml_call`,
`Handle_potential_exception`); `rocq_bad_opcode` and `copy_alloc_id` (RefinedC's
`refinedc.h`, the identity) are the C
compiler's side of the verified sources. `vm_slice.c`, `vm_ext.c`, `vm_fix.c`,
`vm_cofix.c`, `vm_force.c`, `vm_int63.c`, `vm_parray.c`, `vm_loop.c` and their
headers are compiled unchanged, in their own translation units, with their
own `vm_runtime.h` (an extra `foreign_stubs` stanza, `-Wno-attributes` for
the RefinedC annotations); the other opcodes (floats, and `CHECKCAMLCALL3`
of strings) are upstream's code. **`switch`**: the control, upstream's interpreter with
switch dispatch and nothing else changed.

Performance experiments, on the same verified sources as `hybrid`:
**`hybrid-lto`**: the C files of `kernel/byterun` compiled with
`-flto=auto -ffat-lto-objects` and the executables linked with
`-ccopt -flto=auto` (a `link_flags` field added to the release env of
Rocq's root `dune`). **`hybrid-inline`**: one translation unit:
`rocq_interp.c` `#include`s `vm_slice.c`, `vm_ext.c`, `vm_fix.c`, `vm_cofix.c`,
`vm_force.c`, `vm_int63.c`, `vm_parray.c` and `vm_loop.c`, after declaring
their functions and the trusted functions `static inline
__attribute__((always_inline))` (the definitions are `c/src`'s, unchanged)
and saving the macros of the verified headers (`#pragma push_macro`,
restored after the `#include`); `rocq_interp.c` is compiled with
`-Wno-attributes -I .`. **`hybrid-nosync`**: `hybrid-inline` with the
interpreter's registers defined as the fields of the `struct vm_state`
(no copy per opcode); the struct's `global_data` and `atom_tbl` are not GC
roots, they are set from upstream's roots `rocq_global_data` and
`rocq_atom_tbl` before each verified step, which is sound for the handlers
that read them before any call that may collect (GETGLOBAL, PUSHGETGLOBAL,
MAKESWITCHBLOCK, checked by hand); the generator finds every other handler
reading one of them (through its helpers; today MAKEACCU, which reads
`atom_tbl` after allocating) and runs it on a second struct whose two
fields are roots. Every helper is inlined too (the cofixpoint cases of
MAKESWITCHBLOCK and PROJ included), so the
first struct's address never escapes. The modes that `#include` the
verified files declare them as `extra_deps` of the stubs (dune does not see
an `#include`d `.c`: without it `_build` kept the copies of the first build
and a rebuild compiled stale verified code) and compile `rocq_interp.c`
with `-falign-jumps=32` (the alignment of the dispatch head decided a
front-end stall costing 12-18 % on `church`/`int63`, see
[c/PERF.md](c/PERF.md)). Experiments of the generator, by environment variable:
`VMC_GLUE=rootall` (no second struct: the first struct's `atom_tbl`
registered as a root), `VMC_CFLAGS` (extra C flags in these modes); rename the
resulting prefix to keep it next to the default build.
**`hybrid-regs`**: `hybrid-nosync` with `pc`, `sp`, `accu` local register
variables pinned to upstream's registers (`PC_REG`, `SP_REG`, `ACCU_REG`
of `rocq_interp.c`: `r15`, `r14`, `r13` on x86-64; `hybrid-nosync` loses
them), copied into the struct before each verified step and back after it
(`rocq_env`, `rocq_extra_args` stay fields); **`hybrid-regs-env`**: also
`rocq_env` pinned (`r12`); **`hybrid-regs-pcsp`**: only `pc` and `sp`.
To check what got inlined, disassemble `rocq_interprete` in the build's
`lib/rocq-runtime/rocqworker` (`bin/rocq` is a shim without the VM):
`objdump -d --disassemble=rocq_interprete $VMBUILD/prefix-<variant>/lib/rocq-runtime/rocqworker | grep -E 'call.*<(step_|rocq_)'`.

Current results, at the 9.3.1 pin (`../vmc-build-931`; details in
[c/PERF.md](c/PERF.md); 81 verified opcodes since MAKEACCU): VM set 169/169 on
`stock`, `switch`, `hybrid` and `hybrid-regs`, and all 2376 files pass on
`stock`, `hybrid` and `hybrid-regs`, with identical outputs except Ltac
profiler timings and one warning wrapped at a different path length;
`pushaccmany.v` is rejected by all, with the correct `vm_compute` results
(9.3.1 has the fix); the benchmark's `hybrid` takes 1.6-3.5 times stock's
time, `hybrid-regs` 1.04-1.23 (0.97-1.01 times `switch`'s), `switch`
1.03-1.26. At 9.3.0 (`../vmc-build`, before the fixpoint handlers were
verified), `pushaccmany.v` proved `False` on stock and `switch`; the
experiments passed the VM set and rejected `pushaccmany.v`; `hybrid-lto`
took 1.3-2.0 times stock's time, `hybrid-inline` 1.2-1.7, `hybrid-nosync`
1.03-1.47 (0.94-1.13 times `switch`'s), `hybrid-regs` 1.03-1.28 (0.96-1.03
times `switch`'s).
With the cofixpoint handlers verified (`vm_cofix.c`, `vm_force.c`; 84
opcodes with STOP, 2026-12-18): VM set 169/169 on `hybrid`, outputs equal to
the switch's Rocq; `scripts/conv3diff.sh -r hybrid` unchanged (570 pairs,
1138 `AGREE`, 2 `KNOWN`, 0 `DIFF`); on `audit`, 103 of the 169 files pass and
the 66 others stop on primitive integers, floats, arrays or strings
(`CHECK*`) or `SUBSTINSTANCE`, none on a cofixpoint instruction.
With the 20 `CHECK<OP>INT63` handlers of primitive integers verified
(`vm_int63.c`, 2026-12-19; `$VMBUILD` = `../vmc-build-int63`): VM set
169/169 on `hybrid`, outputs equal to stock's; on `audit`, 37 opcodes still
stop the process (57 before), and 135 of the 169 files pass. Of the 27 files
of `primitive/uint63/`, the 16 that use only those operations pass; the 11
others stop on `CHECKADDCINT63`, `CHECKADDCARRYCINT63`, `CHECKSUBCINT63`,
`CHECKSUBCARRYCINT63`, `CHECKMULCINT63`, `CHECKADDMULDIVINT63`,
`CHECKDIVEUCLINT63`, `CHECKDIV21INT63`, `CHECKHEAD0INT63` or
`CHECKTAIL0INT63`. These ten handlers were verified next (`vm_int63.c`,
2026-12-20): no integer instruction stops `audit` any more.
With `SUBSTINSTANCE` verified (`vm_ext.c`, 2026-12-24, macOS, against the
switch's Rocq): VM set 169/169 and all 2376 files pass on `hybrid` (output
differences: the load paths `success/Print.v` prints, Ltac profiler
percentages); on `audit` 149 of the 169 files pass, the 20 others stop on
floats, arrays or strings; `tools/vmbuild/tests/SubstInstance.v` passes on
both with stock's output and runs `step_SUBSTINSTANCE` 30 times (lldb
breakpoint). `gen_hybrid.py` renames upstream's definitions in
`rocq_uint63_native.h` of the functions that `vm_int63.c` defines too
(`uint63_mulc`, ...): without it the link of `hybrid` fails on duplicate
symbols.
With universe-polymorphic inductive types in the models and in the extracted
compiler (2026-12-24, macOS, `$VMBUILD` = `../vmc-build-univ`, every variant
built from the same `rocq/`, `stock` included): VM set 169/169 on `hybrid`
(outputs identical), `extracted` (one output difference: the bytecode dump of
`success/vm_univ_poly_match.v`, printed by Rocq's compiler only) and 149/169
on `audit` (the 20 others stop on floats, arrays or strings); all 2376 files
pass on `hybrid` (4 output differences: profiler timings, a path) and on
`extracted` in `check` mode (the same code as Rocq's on 44917 terms);
`pushaccmany.v` is rejected and `cumulind.v`, `cumulind_eq.v` accepted by
every build, as by stock; `tools/vmbuild/tests/` passes on all with stock's
output.

### Continuous integration

[.github/workflows/ci.yml](.github/workflows/ci.yml) runs `scripts/check.sh` on
GitHub's `ubuntu-24.04` runners (4 cores, 16 GB) for every push to `main` and
every pull request, except those that change only logs, reports, the website or
the documentation, and then checks that the generated C proofs are the
committed ones. The opam switch comes from `scripts/setup.sh ci`, which leaves
out the packages the proofs and tests do not need (most of MetaRocq, the MCP
server, the language server). It is cached with the source trees, under the key
`scripts/setup.sh ci-key`, a hash of the pins: changing a pin in
`scripts/setup.sh` rebuilds it. GitHub drops a cache unused for 7 days, so the
workflow also runs twice a week. GitHub disables that schedule after 60 days
without a commit; the next run then rebuilds the switch.

### Source trees and papers

| Path | Contents |
|---|---|
| `rocq/` | Rocq 9.3.1: until the tag `V9.3.1` exists, the backport PR rocq-prover/rocq#23012 (repository `https://github.com/gares/coq.git`, branch `9.3.1-backports`, commit `4ae830a3`); the VM interpreter is in `rocq/kernel/byterun/` |
| `refinedc/` | RefinedC sources (examples, tutorial, Caesium C semantics, Lithium) |
| `metarocq/` | MetaRocq sources (PCUIC, the safe checker and its reduction machinery) |
| `papers/refinedc-pldi21.pdf`, `papers/refinedc-pldi21-appendix.pdf` | Sammler et al., *RefinedC*, PLDI 2021 |
| `papers/gregoire-these-2003.pdf` | B. Grégoire, *Compilation des termes de preuves : un (nouveau) mariage entre Coq et OCaml*, PhD thesis, 2003 (converted from the author's PostScript) |
| `papers/leroy-zinc-tr117-1990.pdf` | X. Leroy, *The ZINC experiment*, INRIA TR 117, 1990 (scanned, no text layer) |
| `papers/gregoire-leroy-icfp02-strong-reduction.pdf` | Grégoire and Leroy, *A compiled implementation of strong reduction*, ICFP 2002 |
| `papers/main_popl.pdf` | Gilbert, Cockx, Sozeau and Tabareau, *Definitional Proof-Irrelevance without K*, POPL 2019 (relevance marks); downloaded by hand from HAL, hal-01859964, which refuses scripted downloads |
| `papers/2019IMTA0169_Gilbert-Gaetan.pdf` | G. Gilbert, *A type theory with definitional proof-irrelevance*, PhD thesis, IMT Atlantique, 2019 (thesis 2019IMTA0169); downloaded by hand from HAL |

## Tracking Claude Code prompts and token usage

This repository records every prompt sent to Claude Code and the tokens each
one consumed. Two independent mechanisms write into the repository, so the
history is versioned with the code:

| Output | Written by | Contents |
|---|---|---|
| `logs/claude-usage.jsonl` | hooks ([.claude/hooks/log-usage.sh](.claude/hooks/log-usage.sh)) | One line per prompt and one line per turn with summed tokens (input, output, cache write, cache read). Simple, needs only `jq`. Does not include subagent usage. |
| `telemetry/otel.jsonl` (current) and `telemetry/otel-<time>.jsonl.gz` (closed chunks) | OpenTelemetry, via a local collector in Docker | One event per API request (including subagents) with model, tokens, cost estimate and duration, plus prompts, responses and cumulative metrics. |

Both are configured in [.claude/settings.json](.claude/settings.json), which is
committed, so they apply to anyone who opens the project in Claude Code. The VS
Code extension needs one extra, per-machine setting for telemetry (step 3 below).

### Setup on a new machine

Prerequisites: Claude Code, `jq`, and Docker.

On macOS, Docker Desktop is not needed: `colima` provides the Docker engine
and Homebrew's `docker` formula the client.
```bash
brew install colima docker
brew services start colima   # starts now and at every login
docker info                  # answers once the VM is up (about a minute the first time)
```
The repository must be under the home directory, which is the part of the
file system that colima shares with its VM (the collector writes into
`telemetry/`).

1. Clone the repository.
2. Start the collector (once; Docker restarts it after reboots):
   ```bash
   ./otel/start-collector.sh
   ```
   It runs the `otel/opentelemetry-collector-contrib` image as a container named
   `vmc-otel`, listening on `localhost:4317` (gRPC) and `localhost:4318` (HTTP),
   with the config in [otel/collector.yaml](otel/collector.yaml).
   The collector rotates `telemetry/otel.jsonl` at 20 MB into
   `telemetry/otel-<time>.jsonl`; [otel/archive.sh](otel/archive.sh) gzips those
   closed chunks (about 20x smaller). Run it before committing the telemetry,
   so that only the small current file keeps changing (GitHub rejects files
   over 100 MB):
   ```bash
   ./otel/archive.sh && git add telemetry/
   ```
   Claude Code's session transcripts (`~/.claude/projects/<project>/`, with the
   subagents' transcripts) hold what the telemetry lacks: every tool input and
   result, and the thinking share of the output tokens. Claude Code deletes
   them after `cleanupPeriodDays` (30 by default), and the cost report needs
   them. [otel/archive-transcripts.sh](otel/archive-transcripts.sh) copies them
   gzipped into `transcripts/`, replacing the account email with `<email>`; it
   rewrites only the files that changed. Run it at the end of a session or round
   (not at every commit, since the live transcript changes on every turn):
   ```bash
   ./otel/archive-transcripts.sh && git add transcripts/
   ```
3. **VS Code extension only:** the extension does not apply the `env` block of
   [.claude/settings.json](.claude/settings.json), so telemetry has to be
   enabled in the VS Code user settings. (The hooks work without this step, and
   `claude` run in a terminal needs no extra setup.) Run **Preferences: Open
   User Settings (JSON)** from the Command Palette and add:
   ```json
   "claudeCode.environmentVariables": [
     { "name": "CLAUDE_CODE_ENABLE_TELEMETRY", "value": "1" },
     { "name": "OTEL_METRICS_EXPORTER", "value": "otlp" },
     { "name": "OTEL_LOGS_EXPORTER", "value": "otlp" },
     { "name": "OTEL_EXPORTER_OTLP_PROTOCOL", "value": "grpc" },
     { "name": "OTEL_EXPORTER_OTLP_ENDPOINT", "value": "http://localhost:4317" },
     { "name": "OTEL_LOG_USER_PROMPTS", "value": "1" }
   ],
   ```
   This setting can only be set per machine, not per workspace, so it applies to
   every project opened in VS Code: their telemetry also ends up in this
   repository's `telemetry/otel.jsonl` while the collector is running.
4. Start Claude Code in the repository and accept the prompt to trust the
   folder: project hooks and environment variables apply only to trusted folders.
   Settings are read at startup, so restart any session that was already open
   (in VS Code, open a new conversation or run **Developer: Reload Window**).

Check that it works: after one prompt, `logs/claude-usage.jsonl` has new lines
immediately, and `telemetry/otel.jsonl` within a few seconds (events are
exported every 5 s, metrics every 60 s).

If the collector is not running, Claude Code works normally; telemetry for that
period is lost, while the hook log is unaffected.

If the hook log grows but `telemetry/otel.jsonl` does not while the collector
is running, check whether the session has the variables:
`env | grep ENABLE_TELEMETRY` (typed as `! env | grep ENABLE_TELEMETRY` in
Claude Code) must print `CLAUDE_CODE_ENABLE_TELEMETRY=1` (the `OTEL_*`
variables are not shown to the commands of a session). If it prints nothing,
the `env` block of `.claude/settings.json` was not applied: start Claude Code through
[otel/claude.sh](otel/claude.sh), which sets them in the environment first:
```bash
otel/claude.sh              # or: otel/claude.sh --continue
```

### Reading the data

Totals from the hook log:
```bash
jq -s '[.[] | select(.event == "usage")]
  | {turns: length,
     input:       (map(.input_tokens) | add),
     output:      (map(.output_tokens) | add),
     cache_write: (map(.cache_creation_input_tokens) | add),
     cache_read:  (map(.cache_read_input_tokens) | add)}' logs/claude-usage.jsonl
```

A summary of the telemetry (totals, usage by model and call type, and usage
per prompt, including subagent and background calls):
```bash
./otel/report.sh                       # all sessions, every chunk in telemetry/
./otel/report.sh telemetry 913e3f57    # one session (id prefix)
./otel/report.sh telemetry/otel.jsonl  # one file only
```

Every API request from the telemetry, as tab-separated
`time  model  input  output  cache_read  cache_write  cost_usd`:
```bash
jq -r '.resourceLogs[]?.scopeLogs[].logRecords[]
  | (.attributes | map({(.key): (.value | to_entries[0].value)}) | add)
  | select(.["event.name"] == "api_request")
  | [.["event.timestamp"], .model, (.input_tokens|tonumber), (.output_tokens|tonumber),
     (.cache_read_tokens|tonumber), (.cache_creation_tokens|tonumber), .cost_usd] | @tsv' \
  <(zcat -f telemetry/otel-*.jsonl.gz telemetry/otel.jsonl)
```

`cost_usd` is Claude Code's estimate at list prices, not a billed amount; the
token counts are exact.

### Cost report (`scripts/proof-timing.sh`, `scripts/cost-report.sh`)

Meant to run once at the very end, when everything is complete. Two steps:

1. **Proof-checking CPU**: `scripts/proof-timing.sh --frontend --lock LOCK`
   compiles every `.v` of `theories/` and `c/src/proofs/**` (the files in git)
   one at a time with the flags dune passes (as `scripts/rocq-timing.sh`), with
   `rocq c -time-file`, under the 20 GB memory cap and the 180 s per-command
   limit, and measures each compilation's user+sys CPU with `/usr/bin/time`.
   `dune rocq top` builds each file's dependencies first (untimed), so every
   file is timed once, on one core. It writes `logs/proof-timing/<date>.tsv`
   (`file cpu_s user_s sys_s wall_s max_rss_mb status slowest_s
   slowest_sentence`, after a `#` header with the date, commit and CPU count);
   commit it. `--frontend` adds one row per `c/src/*.c` for RefinedC's front
   end (`refinedc check --no-build --no-locs`, a fraction of a second; the files it
   regenerates are put back as they were). The whole run holds the shared
   lock: `--lock FILE` (default `$VMC_LOCK`, else `${TMPDIR:-/tmp}/vmc-rc.lock`;
   agents pass the session's `rc.lock`). `--files F.v...` times a subset (for
   testing), `--out FILE` writes elsewhere. The full run takes as long as a
   sequential build of the whole development.
2. **Report**: `scripts/cost-report.sh` (`tools/cost/report.py`, Python 3
   standard library only) reads the telemetry (`telemetry/`, as
   `otel/report.sh`), the agent transcripts, the newest timing log and the
   layer mapping [tools/cost/layers.json](tools/cost/layers.json), and writes
   `reports/cost-<date>.md` (tables and the method) plus
   `-layers.tsv`, `-opcodes.tsv`, `-agents.tsv` and `.json`. Options:
   `--telemetry DIR`, `--timing FILE`, `--projects-dir DIR` (default
   `~/.claude/projects/<main checkout path, / and . as ->`, where Claude Code
   keeps the transcripts: on a new machine point it at the copied directory),
   `--sessions DIR...` (default: every session directory there),
   `--out-dir`, `--date`. The transcripts are only read, never copied; the
   agents table carries only agent ids, the task descriptions and figures.

How usage is attributed (estimates; the report repeats this):
- Usage per agent is exact (telemetry `api_request` events by `agent_id`).
  Main-session requests go to *coordination*; requests of sessions of other
  projects (the collector is per machine) are excluded.
- An agent's usage is split over layers in proportion to its **write
  operations** per layer: `Edit`/`Write` calls and `Bash` commands that write
  files (redirections, `sed -i`, `tee`, `cp`/`mv`/`rm`, `refinedc check
  FILE.c`, paths in inline Python scripts that write files), one per (call,
  file), with worktree paths mapped back to the repository and scratch copies
  matched by path suffix or unique base name. Top-level docs count only for
  an agent that wrote nothing else; `logs/`/`telemetry/` never. An agent that
  wrote nothing is *coordination*; files outside every layer are
  *unattributed*. Subagents of subagents are attributed by their own edits; a
  fork's transcript repeats its parent's messages, so each API request counts
  only in the shallowest transcript that has it.
- Per instruction (L4): proof CPU of `generated_proof_step_<OP>.v` plus the
  helpers extracted for it (`opcode_helpers` in `layers.json`), the dispatch
  loop in its own row; the L3+L4 part of each agent's usage split by the
  agent's mentions of the opcode (as a word: `step_GRAB`, `handler prog GRAB`,
  the proof file name, its helpers) in its own edits and commands; status
  (verified / trusted / unverified / not implemented) from `c/src/*.c` and the
  generated proof files.

### What is committed, and privacy

Neither file is committed automatically: commit them like any other change.

Both files contain the full text of prompts, and the telemetry also contains
Claude's responses. The telemetry carries account identifiers
(`user.account_uuid`, `user.id`, `organization.id`, `session.id`); the
collector deletes `user.email` before writing (see the `scrub` processors in
[otel/collector.yaml](otel/collector.yaml)). Review this before pushing the
repository anywhere public.

To stop logging prompt text in the telemetry, remove `OTEL_LOG_USER_PROMPTS`
from [.claude/settings.json](.claude/settings.json).

### Stopping or removing

```bash
docker stop vmc-otel      # pause the collector
docker rm -f vmc-otel     # remove it (restart with ./otel/start-collector.sh)
```

To turn off telemetry or the hooks for yourself only, override them in
`.claude/settings.local.json` (git-ignored), e.g.
`{"env": {"CLAUDE_CODE_ENABLE_TELEMETRY": "0"}}`, or `"disableAllHooks": true`.
