#!/usr/bin/env bash
# Starts the rocq-mcp-evolve MCP server (stdio) inside the project's opam switch.
# Registered for Claude Code in .mcp.json.
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
exec opam exec --switch="$repo" -- rocq-mcp-evolve "$@"
