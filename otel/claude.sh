#!/usr/bin/env bash
# Starts Claude Code with the telemetry variables of .claude/settings.json set
# in its environment. Use it where the `env` block of the project settings is
# not applied (check: `env | grep ENABLE_TELEMETRY` in a session prints nothing).
# Usage: otel/claude.sh [claude arguments...]   e.g. otel/claude.sh --continue
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
while IFS='=' read -r key value; do
  export "$key=$value"
done < <(jq -r '.env | to_entries[] | "\(.key)=\(.value)"' "$repo/.claude/settings.json")
exec claude "$@"
