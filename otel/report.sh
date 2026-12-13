#!/usr/bin/env bash
# Summarizes Claude Code telemetry from telemetry/ (the current otel.jsonl and
# the rotated chunks otel-*.jsonl[.gz], read in time order):
#   totals, usage by model and call type, and usage per prompt.
# Each API request is linked to the prompt that caused it via prompt.id, so the
# per-prompt figures include subagent and background calls.
#
# Usage: otel/report.sh [telemetry-file-or-dir] [session-id-prefix]
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
src="${1:-$repo/telemetry}"
session="${2:-}"

# Flattens every telemetry event into {attr: value}, numbers converted.
prelude='
def events:
  [ .[] | .resourceLogs[]? | .scopeLogs[].logRecords[]
    | .attributes | map({(.key): (.value | to_entries[0].value)}) | add
    | select(($session == "") or ((.["session.id"] // "") | startswith($session))) ];
def num: if . == null then 0 else tonumber end;
def requests:
  events | map(select(.["event.name"] == "api_request")
    | . + {in: (.input_tokens|num), out: (.output_tokens|num),
           cr: (.cache_read_tokens|num), cw: (.cache_creation_tokens|num),
           cost: (.cost_usd|num), ms: (.duration_ms|num)});
def r4: . * 10000 | round / 10000;
def total(f): map(f) | add // 0;
def sums: {calls: length, in: total(.in), out: total(.out),
           cr: total(.cr), cw: total(.cw), cost: (total(.cost) | r4),
           secs: (total(.ms) / 1000 | round)};
def row(f): [f.calls, f.in, f.out, f.cr, f.cw, f.cost, f.secs];
def head(cols): (cols + ["calls","input","output","cache_read","cache_write","cost_usd","api_secs"]) | @tsv;
'

# All telemetry as one stream: rotated chunks (oldest first), then the current file.
if [ -d "$src" ]; then
  files=$(ls "$src"/otel-*.jsonl.gz "$src"/otel-*.jsonl 2>/dev/null | sort; [ -s "$src/otel.jsonl" ] && echo "$src/otel.jsonl")
else
  files="$src"
fi
[ -n "$files" ] || { echo "No telemetry in $src"; exit 0; }
tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
for f in $files; do zcat -f "$f"; done > "$tmp"

table() { jq -rs --arg session "$session" "$prelude $1" "$tmp" | column -t -s $'\t'; }

echo "== Totals"
table 'head([]), (requests | sums | row(.) | @tsv)'

echo
echo "== By model and call type (query_source)"
table 'head(["model","source"]),
  (requests | group_by([.model, .query_source])[]
   | [.[0].model, (.[0].query_source // "-")] + (sums | row(.)) | @tsv)'

echo
echo "== Per prompt"
table '
  (events | map(select(.["event.name"] == "user_prompt")
     | {key: .["prompt.id"], value: .}) | from_entries) as $prompts
  | head(["time","prompt"]),
    (requests | group_by(.["prompt.id"]) | sort_by(.[0]["event.timestamp"])[]
     | $prompts[.[0]["prompt.id"] // ""] as $p
     | [ (($p["event.timestamp"] // .[0]["event.timestamp"])[0:19] | sub("T"; " ")),
         (($p.prompt // "(no prompt)") | gsub("\\s+"; " ") | .[0:50]) ]
       + (sums | row(.)) | @tsv)'
