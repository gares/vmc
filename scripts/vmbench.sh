#!/usr/bin/env bash
# Times the vm_compute workloads of tools/vmbuild/bench/ on stock Rocq
# ($VMBUILD/prefix-stock if built, else the switch's) and on the builds of scripts/vmbuild.sh (tools/vmbuild/vmbench.py).
#
# Usage: scripts/vmbench.sh [VARIANT...]   (default: switch hybrid, if built)
# Environment: VMBUILD (as scripts/vmbuild.sh), RUNS (default 5),
#   WORKLOADS (names of tools/vmbuild/bench/*.v to run, without .v, separated
#   by spaces; default all of them).
# Run it on an otherwise idle machine.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build-931}"
[ $# -gt 0 ] || for v in switch hybrid; do [ -x "$VMBUILD/prefix-$v/bin/rocq" ] && set -- "$@" "$v"; done
eval "$(opam env --switch="$main" --set-switch)"
# stock: upstream's Rocq at the rocq/ pin (scripts/vmbuild.sh stock) when
# built, else the switch's Rocq (which may be another version).
if [ -x "$VMBUILD/prefix-stock/bin/rocq" ]; then rocqs=(stock="$VMBUILD/prefix-stock"); else rocqs=(stock=stock); fi
for v in "$@"; do rocqs+=("$v=$VMBUILD/prefix-$v"); done
files=()
if [ -n "${WORKLOADS:-}" ]; then
  for w in $WORKLOADS; do files+=("$repo/tools/vmbuild/bench/$w.v"); done
else
  files=("$repo"/tools/vmbuild/bench/*.v)
fi
python3 -I "$repo/tools/vmbuild/vmbench.py" -n "${RUNS:-5}" --work "$VMBUILD/bench" \
  "${files[@]}" -- "${rocqs[@]}"
