#!/usr/bin/env bash
# Cost report of the development (run at the very end, when everything is
# complete): tokens and USD from the telemetry, CPU time of checking the
# proofs from the newest logs/proof-timing/*.tsv (scripts/proof-timing.sh),
# per layer of the architecture and, for L4, per VM instruction.
# Writes reports/cost-<date>.md plus -layers.tsv, -opcodes.tsv, -agents.tsv
# and .json. Arguments are passed to tools/cost/report.py (--help).
#
# Usage: scripts/cost-report.sh [--timing FILE] [--telemetry DIR]
#          [--projects-dir DIR] [--sessions DIR...] [--out-dir DIR] [--date D]
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
exec python3 "$repo/tools/cost/report.py" --repo "$repo" "$@"
