# VMC: project conventions

VMC proves Rocq's bytecode VM (`vm_compute` / VM conversion) correct with
respect to MetaRocq. The plan, with progress checkboxes, is [PLAN.md](PLAN.md);
the environment setup is [README.setup.md](README.setup.md).

## Environment

- Work inside the local opam switch: `eval $(opam env --switch=. --set-switch)`,
  or prefix commands with `opam exec --switch=. --`.
- `rocq/`, `refinedc/`, `metarocq/`, `papers/` and `_opam/` are git-ignored and
  recreated by `scripts/setup.sh`. Never edit `rocq/`, `refinedc/` or
  `metarocq/`: they are the pinned upstream references.
- The `rocq` MCP server (rocq-mcp-evolve) is available for interactive proofs.

## Working conventions

- **Progress reports every 10 minutes** while work is running: done, in
  progress, blockers.
- **Delegate to subagents**, especially proofs: give each one the relevant
  definitions, the exact statement and the files it may touch. Check their
  results by building before accepting them.
- **Commit messages are short and say what changed, not how**
  (e.g. "Prove ACC handler").
- **Tick the box in PLAN.md** for a finished task in the same commit as the work.
- **PLAN.md is a work file, not part of the final product**: no other
  documentation, comment or script refers to it. Each fact a reader needs
  (a decision, a deviation, an assumption) is stated where it is used, or in
  [README.theorems.md](README.theorems.md) (main theorems, trusted base),
  [c/DISCREPANCIES.md](c/DISCREPANCIES.md) or the directory READMEs.
  Milestone names (M1, M2, …) are PLAN.md vocabulary: do not use them
  elsewhere either.
- Document every setup step in README.setup.md (and `scripts/setup.sh` when it
  can be scripted): the project may move to another machine.
- Push after every commit.
- **Pull requests opened by others are merged only by Enrico Tassi and
  Benjamin Grégoire.** An agent never merges them, in any way (`gh`, the API,
  auto-merge, or pushing their commits to `main`). It may read them and
  report on them.
- Commit `logs/claude-usage.jsonl` and `telemetry/` along with the work; run
  `otel/archive.sh` first, so that rotated telemetry chunks are committed
  gzipped (`git add telemetry/`).
- **Heavy runs take turns through a lock, never through polling.** Agents
  share the machine, so wrap each RefinedC check or large Rocq build in
  `flock <lockfile> <command>` with one lock file shared by all agents (e.g.
  `rc.lock` in the session scratchpad); `flock` blocks until the lock is free.
  Never wait with `until ! pgrep -f PATTERN; do sleep …; done`: the waiting
  shell's own command line contains PATTERN, so the loop matches itself and
  never ends. To wait for a command run in the background, wait for its
  completion notification.
- **Memory cap on every Rocq/RefinedC run: 20 GB.** Run builds, `rocq c`,
  `refinedc check` and the rocq MCP server's heavy work under
  `ulimit -v 20000000` (virtual memory, KB), e.g.
  `flock <lockfile> bash -c 'ulimit -v 20000000; opam exec --switch=. -- dune build --root .'`.
  `scripts/check.sh` and `scripts/rocq-timing.sh` set it themselves
  (`MEM_LIMIT_KB` overrides). On macOS, which refuses `ulimit -v`, use
  `scripts/memcap.sh COMMAND...` instead (e.g.
  `flock <lockfile> scripts/memcap.sh opam exec --switch=. -- dune build --root .`):
  a watchdog kills any process of the run over 20 GB of resident memory
  (`memcap: killing ...` on stderr); the scripts and the rocq MCP server use
  it by themselves there. A proof that hits it fails with `Out_of_memory`
  and must be reworked like one that hits the time limit (a 42 GB
  `rocqworker` once triggered the kernel's OOM killer and took the whole
  session down).

## C code under verification (`c/`)

The C under verification is a copy of `rocq/kernel/byterun`, rewritten only
where Cerberus/Caesium rejects a construct or treats it as undefined behaviour
(e.g. `*sp++`, nested or compound assignments, signed right shifts).

- Every rewrite keeps the upstream code in a comment directly next to it, in
  exactly this format: `/* ORIG: <upstream code> */`.
- Every rewrite is listed in `c/DISCREPANCIES.md` (location, original,
  rewritten, category, why it preserves behaviour), in the same commit.
- Do not change behaviour: a rewrite that cannot be justified as equivalent
  must instead be raised with the user.

## Rocq development (`theories/`)

- **Mirror the VM as closely as possible** in every model (L1 lambda
  semantics, L2 abstract machine, L3 memory model): same data layout, same
  dispatch decisions (e.g. a match dispatches on the tag alone), same
  representation of accumulators and argument arrays. Deviate only when
  unavoidable, and document each deviation in the file and in PLAN.md.
  Assumptions the VM relies on (e.g. well-typedness) become explicit
  hypotheses, not extra checks in the models.

- Built with dune (`(using rocq 0.11)`), on top of MetaRocq; never fork
  MetaRocq, add extensions in `theories/Spec/`.
- No `Admitted` in finished work; `Print Assumptions` on the main theorems
  must show only the trusted base listed in PLAN.md.
- **Prefer SSReflect-style proofs** (`From Stdlib Require Import ssreflect
  ssrfun ssrbool.`; `move=>`, `case:`, `elim:`, `rw`, `have`, `//`, `/=`),
  in new files and new proofs. MetaRocq's own lemmas are used as they are.
  Since Rocq 9.3 ssreflect's rewrite tactic is named `rw` (`rewrite` is a
  compatibility alias): use `rw`.
- **Proof-step time limits.** A proof step or command over its threshold must
  be reported as a warning (to the user, and in the commit that introduces it)
  and is a candidate for rework:
  - hand-written Rocq (`theories/`): any step over **2 seconds**;
  - RefinedC's generated proofs (`c/src/proofs/**`), which run the automation
    over a whole C function in one step: any step over **10 seconds**, or a
    whole function (one `generated_proof_*.v` file) over **2 minutes** (user decision: files up to 2 minutes are acceptable; optimising slower proofs is deferred, not a blocker).

  Any command is **stopped after 3 minutes**, everywhere; a step that hits this
  limit must be reworked (split the C function, add Lithium rules, simplify
  side conditions) before the work is merged. The limits are enforced by:
  - builds: `theories/dune` passes `-set "Default Timeout=180"`;
  - interactive work through the `rocq` MCP server: `ROCQ_STEP_TIMEOUT` and
    `ROCQ_QED_TIMEOUT` are 180 in `.mcp.json`;
  - before committing proofs, run `scripts/rocq-timing.sh FILE.v...` on the
    changed files (theories or RefinedC's `c/src/proofs/**`): it prints a
    `WARNING` for every step and file over the thresholds above and stops any
    command after 180 s (RefinedC's generated dune files take no extra flags,
    so this script is the 3-minute guard for them).
- Never delete parts of `_build` by hand; use `dune clean`.
- **Every directory containing `.v` files has a `README.md`** that explains
  what each file does, in a few lines at most per file (a table
  `| File | Contents |`, naming the key definitions and theorems). Adding,
  removing, renaming or changing the role of a file updates the README in
  the same commit. Generated files (e.g. RefinedC's `generated_proof_*.v`)
  may be described by their naming pattern instead of one by one.
  [README.theorems.md](README.theorems.md) indexes these READMEs by layer.
