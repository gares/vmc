#!/usr/bin/env bash
# Starts the rocq-mcp-evolve MCP server (stdio) inside the project's opam switch.
# Registered for Claude Code in .mcp.json and in .claude/agents/rocq-prover.md.
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
# The opam switch lives in the main checkout. From a git worktree (which has
# no _opam of its own), use the switch of the checkout the worktree belongs to.
switch="$repo"
if [ ! -d "$switch/_opam" ]; then
  common="$(git -C "$repo" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)"
  [ -n "$common" ] && [ -d "$(dirname "$common")/_opam" ] && switch="$(dirname "$common")"
fi
# macOS has no `ulimit -v`: there the server and the Rocq processes it starts
# run under the watchdog of scripts/memcap.sh (20 GB of resident memory each).
if [ "$(uname)" = Darwin ]; then
  exec "$repo/scripts/memcap.sh" opam exec --switch="$switch" -- rocq-mcp-evolve "$@"
fi
exec opam exec --switch="$switch" -- rocq-mcp-evolve "$@"
