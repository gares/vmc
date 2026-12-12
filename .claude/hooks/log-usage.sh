#!/usr/bin/env bash
# Logs Claude Code prompts and per-turn token usage to logs/claude-usage.jsonl.
#
# Wired in .claude/settings.json:
#   UserPromptSubmit -> log-usage.sh prompt   (records the prompt text)
#   Stop             -> log-usage.sh stop     (records tokens used since the prompt)
#
# Token counts come from message.usage of the assistant entries in the session
# transcript. One API response is written as several transcript lines sharing a
# message.id, so usage is deduplicated per message.id (last occurrence wins).
set -euo pipefail

mode="${1:?usage: log-usage.sh prompt|stop}"
input="$(cat)"

project_dir="${CLAUDE_PROJECT_DIR:-$(pwd)}"
log_file="$project_dir/logs/claude-usage.jsonl"
state_dir="$project_dir/.claude/.usage-state"
mkdir -p "$(dirname "$log_file")" "$state_dir"

session_id="$(jq -r '.session_id' <<<"$input")"
transcript="$(jq -r '.transcript_path // empty' <<<"$input")"
state_file="$state_dir/$session_id"
now="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

line_count() { [ -n "$transcript" ] && [ -f "$transcript" ] && wc -l <"$transcript" || echo 0; }

case "$mode" in
  prompt)
    # Remember where the transcript stood when this prompt was submitted.
    line_count >"$state_file"
    # The VS Code extension prepends IDE context (<ide_opened_file>, <ide_selection>, ...)
    # to the prompt; drop it so the log holds only what was typed.
    jq -c --arg ts "$now" \
      '{ts: $ts, event: "prompt", session_id,
        prompt: (.prompt | gsub("<(?<t>ide_[a-z_]+)>[\\s\\S]*?</\\k<t>>\\s*"; ""))}' \
      <<<"$input" >>"$log_file"
    ;;

  stop)
    start="$(cat "$state_file" 2>/dev/null || echo 0)"
    end="$(line_count)"
    echo "$end" >"$state_file"   # a later Stop in the same turn won't double-count
    [ -n "$transcript" ] && [ -f "$transcript" ] || exit 0

    tail -n +"$((start + 1))" "$transcript" | head -n "$((end - start))" |
      jq -cs --arg ts "$now" --arg sid "$session_id" '
        [ .[] | select(.type == "assistant" and .message.usage != null) ]
        | group_by(.message.id) | map(last)
        | {
            ts: $ts, event: "usage", session_id: $sid,
            api_calls: length,
            models: (map(.message.model) | unique),
            input_tokens:                (map(.message.usage.input_tokens                // 0) | add // 0),
            output_tokens:               (map(.message.usage.output_tokens               // 0) | add // 0),
            cache_creation_input_tokens: (map(.message.usage.cache_creation_input_tokens // 0) | add // 0),
            cache_read_input_tokens:     (map(.message.usage.cache_read_input_tokens     // 0) | add // 0)
          }' >>"$log_file"
    ;;

  *) echo "unknown mode: $mode" >&2; exit 1 ;;
esac
