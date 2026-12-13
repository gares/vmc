#!/usr/bin/env bash
# Times the vm_compute workloads of tools/vmbuild/bench/ on the switch's
# stock Rocq and on the builds of scripts/vmbuild.sh (tools/vmbuild/vmbench.py).
#
# Usage: scripts/vmbench.sh [VARIANT...]   (default: switch hybrid, if built)
# Environment: VMBUILD (as scripts/vmbuild.sh), RUNS (default 5).
# Run it on an otherwise idle machine.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build}"
[ $# -gt 0 ] || for v in switch hybrid; do [ -x "$VMBUILD/prefix-$v/bin/rocq" ] && set -- "$@" "$v"; done
eval "$(opam env --switch="$main" --set-switch)"
rocqs=(stock=stock)
for v in "$@"; do rocqs+=("$v=$VMBUILD/prefix-$v"); done
python3 -I "$repo/tools/vmbuild/vmbench.py" -n "${RUNS:-5}" --work "$VMBUILD/bench" \
  "$repo"/tools/vmbuild/bench/*.v -- "${rocqs[@]}"
