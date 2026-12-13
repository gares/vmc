#!/usr/bin/env bash
# Gzips the telemetry chunks the collector has rotated
# (telemetry/otel-<timestamp>.jsonl -> .jsonl.gz). Closed chunks never change
# again, so each is committed once; only the small current otel.jsonl keeps
# changing. Run before committing the telemetry.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
shopt -s nullglob
for f in "$repo"/telemetry/otel-*.jsonl; do
  gzip -9 "$f"
  echo "archived ${f#$repo/}.gz"
done
