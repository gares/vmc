# vmc

## Tracking Claude Code prompts and token usage

This repository records every prompt sent to Claude Code and the tokens each
one consumed. Two independent mechanisms write into the repository, so the
history is versioned with the code:

| Output | Written by | Contents |
|---|---|---|
| `logs/claude-usage.jsonl` | hooks ([.claude/hooks/log-usage.sh](.claude/hooks/log-usage.sh)) | One line per prompt and one line per turn with summed tokens (input, output, cache write, cache read). Simple, needs only `jq`. Does not include subagent usage. |
| `telemetry/otel.jsonl` | OpenTelemetry, via a local collector in Docker | One event per API request (including subagents) with model, tokens, cost estimate and duration, plus prompts, responses and cumulative metrics. |

Both are configured in [.claude/settings.json](.claude/settings.json), which is
committed, so they apply to anyone who opens the project in Claude Code. The VS
Code extension needs one extra, per-machine setting for telemetry (step 3 below).

### Setup on a new machine

Prerequisites: Claude Code, `jq`, and Docker.

1. Clone the repository.
2. Start the collector (once; Docker restarts it after reboots):
   ```bash
   ./otel/start-collector.sh
   ```
   It runs the `otel/opentelemetry-collector-contrib` image as a container named
   `vmc-otel`, listening on `localhost:4317` (gRPC) and `localhost:4318` (HTTP),
   with the config in [otel/collector.yaml](otel/collector.yaml).
3. **VS Code extension only:** the extension does not apply the `env` block of
   [.claude/settings.json](.claude/settings.json), so telemetry has to be
   enabled in the VS Code user settings. (The hooks work without this step, and
   `claude` run in a terminal needs no extra setup.) Run **Preferences: Open
   User Settings (JSON)** from the Command Palette and add:
   ```json
   "claudeCode.environmentVariables": [
     { "name": "CLAUDE_CODE_ENABLE_TELEMETRY", "value": "1" },
     { "name": "OTEL_METRICS_EXPORTER", "value": "otlp" },
     { "name": "OTEL_LOGS_EXPORTER", "value": "otlp" },
     { "name": "OTEL_EXPORTER_OTLP_PROTOCOL", "value": "grpc" },
     { "name": "OTEL_EXPORTER_OTLP_ENDPOINT", "value": "http://localhost:4317" },
     { "name": "OTEL_LOG_USER_PROMPTS", "value": "1" }
   ],
   ```
   This setting can only be set per machine, not per workspace, so it applies to
   every project opened in VS Code: their telemetry also ends up in this
   repository's `telemetry/otel.jsonl` while the collector is running.
4. Start Claude Code in the repository and accept the prompt to trust the
   folder: project hooks and environment variables apply only to trusted folders.
   Settings are read at startup, so restart any session that was already open
   (in VS Code, open a new conversation or run **Developer: Reload Window**).

Check that it works: after one prompt, `logs/claude-usage.jsonl` has new lines
immediately, and `telemetry/otel.jsonl` within a few seconds (events are
exported every 5 s, metrics every 60 s).

If the collector is not running, Claude Code works normally; telemetry for that
period is lost, while the hook log is unaffected.

### Reading the data

Totals from the hook log:
```bash
jq -s '[.[] | select(.event == "usage")]
  | {turns: length,
     input:       (map(.input_tokens) | add),
     output:      (map(.output_tokens) | add),
     cache_write: (map(.cache_creation_input_tokens) | add),
     cache_read:  (map(.cache_read_input_tokens) | add)}' logs/claude-usage.jsonl
```

A summary of the telemetry (totals, usage by model and call type, and usage
per prompt, including subagent and background calls):
```bash
./otel/report.sh                                  # all sessions
./otel/report.sh telemetry/otel.jsonl 913e3f57    # one session (id prefix)
```

Every API request from the telemetry, as tab-separated
`time  model  input  output  cache_read  cache_write  cost_usd`:
```bash
jq -r '.resourceLogs[]?.scopeLogs[].logRecords[]
  | (.attributes | map({(.key): (.value | to_entries[0].value)}) | add)
  | select(.["event.name"] == "api_request")
  | [.["event.timestamp"], .model, (.input_tokens|tonumber), (.output_tokens|tonumber),
     (.cache_read_tokens|tonumber), (.cache_creation_tokens|tonumber), .cost_usd] | @tsv' \
  telemetry/otel.jsonl
```

`cost_usd` is Claude Code's estimate at list prices, not a billed amount; the
token counts are exact.

### What is committed, and privacy

Neither file is committed automatically: commit them like any other change.

Both files contain the full text of prompts, and the telemetry also contains
Claude's responses. The telemetry carries account identifiers
(`user.account_uuid`, `user.id`, `organization.id`, `session.id`); the
collector deletes `user.email` before writing (see the `scrub` processors in
[otel/collector.yaml](otel/collector.yaml)). Review this before pushing the
repository anywhere public.

To stop logging prompt text in the telemetry, remove `OTEL_LOG_USER_PROMPTS`
from [.claude/settings.json](.claude/settings.json).

### Stopping or removing

```bash
docker stop vmc-otel      # pause the collector
docker rm -f vmc-otel     # remove it (restart with ./otel/start-collector.sh)
```

To turn off telemetry or the hooks for yourself only, override them in
`.claude/settings.local.json` (git-ignored), e.g.
`{"env": {"CLAUDE_CODE_ENABLE_TELEMETRY": "0"}}`, or `"disableAllHooks": true`.
