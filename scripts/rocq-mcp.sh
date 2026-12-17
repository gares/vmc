#!/usr/bin/env bash
# Starts the rocq-mcp-evolve MCP server (stdio) inside the project's opam switch.
# Registered for Claude Code in .mcp.json.
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
# macOS has no `ulimit -v`: there the server and the Rocq processes it starts
# run under the watchdog of scripts/memcap.sh (20 GB of resident memory each).
if [ "$(uname)" = Darwin ]; then
  exec "$repo/scripts/memcap.sh" opam exec --switch="$repo" -- rocq-mcp-evolve "$@"
fi
exec opam exec --switch="$repo" -- rocq-mcp-evolve "$@"
