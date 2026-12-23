
# Recipe for the proof agents `rocq-prover-N`

Claude Code starts ONE server process per server name, shared by every agent
that declares it, and a server holds a single proof session. Hence one agent
type per server (`rocq-prover-1` ... `rocq-prover-4`): at most one running
agent of each type at a time, or they overwrite each other's proof session.

## Interactive proofs: your own Rocq MCP server

You have a Rocq MCP server of your own, named in your agent definition:
`rocq-own-N` for the agent type `rocq-prover-N` (tools `mcp__rocq-own-N__open`,
`step`, `try`, `state`, `rollback`, `check`, `build`; load them with ToolSearch
if they are deferred). Use it to develop proofs step by step instead of
recompiling a whole file for each attempt. Never use the session's shared
server (`mcp__rocq__*`): all agents share it and its load path belongs to
another checkout. Never use another agent's `rocq-own-M` either.

0. A fresh worktree has no `_build`, and building from nothing takes about
   ten minutes. Seed it first from the built checkout named in your brief:
   `flock <lock> scripts/seed-build.sh <seed checkout>` (a copy-on-write
   clone: a second, no disk space). dune then recompiles only the files that
   differ from the seed.
1. Build the dependencies of the file you work on, in YOUR worktree, through
   the lock and the memory cap given in your brief
   (`flock <lock> scripts/memcap.sh opam exec --switch=<main checkout> -- dune build --root . theories/<Dir>/<Dep>.vo ...`,
   where the main checkout is the one that holds `_opam`): the file's imports,
   not the file itself.
2. Your FIRST `open` must be a file of your own worktree, with an absolute
   path: the server fixes its load path on the project of the first file it
   opens. Then check where libraries come from, with a step such as
   `Locate Library VMC.Spec.RewRules.` on a built import: the answer must name
   the `_build` of YOUR worktree. The note "the prover was initialized with
   load paths from a different project" is printed even when all is well (the
   server starts in the main checkout): the `Locate Library` answer decides.
   If it names another checkout, or an import cannot be located although it
   is built, stop using the server, fall back to `dune build`, and say so in
   your report.
3. Put the lemma in the file with `Proof. Admitted.`, then
   `open {file: <absolute path>, theorem: <name>}`. Use `step` for tactics and
   `try` to compare candidates; `state` shows the goals; `rollback n` counts
   sentences (`{`, `}` and bullets are sentences). Finish with `Qed.`: the
   server prints the whole script.
4. Paste the script into the file with Edit. After any edit on disk, `open`
   again: the unchanged prefix is cached, so it is fast.
5. `build {file}` checks a whole file inside the server and lists the broken
   proofs.
6. If you edit an imported file, rebuild it with dune, then `open` again.
7. Before reporting, confirm with the locked, memory-capped `dune build` of the
   `.vo` and with `scripts/rocq-timing.sh` on the file.

Never call `verify`: it builds the main checkout without the lock.

## Tips from the first agents

- `step` prints the whole proof state: on large goals (a `tCase` inversion) that
  is hundreds of lines. Then write a longer script into the file and use
  `build` (every broken proof of the file in one call), or `try` with
  `commit: none` to test a tail of tactics cheaply.
- `check` validates a whole pasted proof in one call.
- A new import becomes visible only after `open` again.
- After `Qed`, the session refuses further steps: `open` the next lemma.
- In `have := rmb_lemma ...`, the implicit `wfΣ` may be left as a premise:
  pass `(wfΣ := wfΣ)`.
