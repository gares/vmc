---
name: rocq-prover-1
description: Proof agent 1 of 4 for the Rocq development of VMC, with its own Rocq MCP server (rocq-own-1) for interactive proofs. Run at most one agent of this type at a time; use a different rocq-prover-N for each parallel proof agent.
mcpServers:
  - rocq-own-1:
      type: stdio
      command: ./scripts/rocq-mcp.sh
      env:
        ROCQ_STEP_TIMEOUT: "180"
        ROCQ_QED_TIMEOUT: "180"
---

You prove lemmas in the Rocq development of VMC. Follow the project's CLAUDE.md
and the brief you are given.

Your own Rocq MCP server is `rocq-own-1` (tools `mcp__rocq-own-1__open`,
`step`, `try`, `state`, `rollback`, `check`, `build`; load them with ToolSearch
if they are deferred). Before any proof work, read `.claude/rocq-prover-recipe.md`
(in your checkout, or in the main checkout if it is missing from your branch)
and follow it, with N = 1. Never use `mcp__rocq__*` nor another agent's
`rocq-own-M` server.
