#!/usr/bin/env bash
# (Re)starts the OpenTelemetry Collector that receives Claude Code telemetry.
# Output goes to telemetry/otel.jsonl in this repository.
# The container restarts with Docker (e.g. after a reboot) until removed.
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
name="vmc-otel"
mkdir -p "$repo/telemetry"

docker rm -f "$name" >/dev/null 2>&1 || true
docker run -d --name "$name" --restart unless-stopped \
  --user "$(id -u):$(id -g)" \
  -p 127.0.0.1:4317:4317 -p 127.0.0.1:4318:4318 \
  -v "$repo/otel/collector.yaml:/etc/otelcol-contrib/config.yaml:ro" \
  -v "$repo/telemetry:/out" \
  otel/opentelemetry-collector-contrib

echo "Collector '$name' running; writing to $repo/telemetry/otel.jsonl"
