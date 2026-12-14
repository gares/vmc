#!/usr/bin/env bash
# Copies Claude Code's session transcripts for this project
# (~/.claude/projects/<project>/, subagent transcripts and stored tool results
# included, the memory/ folder excluded) into transcripts/, gzipped, next to
# telemetry/. Claude Code deletes local transcripts after cleanupPeriodDays
# (30 by default); the cost report (tools/cost/report.py) needs them to split
# usage by agent, layer and instruction.
#
# The account email is replaced by <email> (it is read at run time, never
# stored here), as the collector does for the telemetry. A file is rewritten
# only when its source changed; gzip -n keeps unchanged files byte-identical.
# Run it at the end of a session or round, not at every commit: the live
# session's transcript changes on every turn.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
src="${CLAUDE_TRANSCRIPTS:-$HOME/.claude/projects/$(printf '%s' "$repo" | sed 's|[^A-Za-z0-9]|-|g')}"
dst="$repo/transcripts"
[ -d "$src" ] || { echo "no transcripts in $src" >&2; exit 1; }

emails=()
e="$(jq -r '.oauthAccount.emailAddress // empty' "$HOME/.claude.json" 2>/dev/null || true)"
[ -n "$e" ] && emails+=("$e")
e="$(git -C "$repo" config user.email || true)"
[ -n "$e" ] && emails+=("$e")
scrub=(cat)
if [ ${#emails[@]} -gt 0 ]; then
  expr=""
  for e in "${emails[@]}"; do
    expr+="s/$(printf '%s' "$e" | sed 's/[][\\.*^$/]/\\&/g')/<email>/g;"
  done
  scrub=(sed "$expr")
fi

n=0
while IFS= read -r -d '' f; do
  rel="${f#$src/}"
  out="$dst/$rel.gz"
  [ -f "$out" ] && [ "$out" -nt "$f" ] && continue
  mkdir -p "$(dirname "$out")"
  "${scrub[@]}" < "$f" | gzip -9 -n > "$out.tmp"
  mv "$out.tmp" "$out"
  n=$((n + 1))
done < <(find "$src" -path "$src/memory" -prune -o -type f -print0)
echo "archived $n file(s) into ${dst#$repo/}/ ($(du -sh "$dst" | cut -f1))"
