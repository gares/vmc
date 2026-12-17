#!/usr/bin/env bash
# Times the compilation of the Four Color Theorem (the coq-fourcolor package)
# on the builds of scripts/vmbuild.sh (tools/vmbuild/fcbench.py).
#
# Usage: scripts/vmbench-fourcolor.sh [VARIANT...]   (default: stock switch hybrid-regs)
# Environment: VMBUILD (as scripts/vmbuild.sh), RUNS (default 3),
#   JOBS (parallel compilations, default 4), MEM_LIMIT_KB (default 20000000).
# Needs coq-fourcolor installed in the project's opam switch (README.setup.md):
# the benchmark recompiles its files against that installed copy.
# Run it on an otherwise idle machine.
# With the variant audit (RUNS=1 scripts/vmbench-fourcolor.sh audit), it checks
# that the proof runs only verified handlers: a file that runs an unverified
# instruction stops, and the script fails.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build-931}"
[ $# -gt 0 ] || set -- stock switch hybrid-regs
eval "$(opam env --switch="$main" --set-switch)"
switch="$(opam var --switch="$main" prefix)"
version="$(opam var --switch="$main" coq-fourcolor:version 2>/dev/null || true)"
[ -n "$version" ] && [ "$version" != "#undefined" ] ||
  { echo "coq-fourcolor is not installed in the switch: opam install coq-fourcolor" >&2; exit 1; }
src="$VMBUILD/fourcolor-src/coq-fourcolor.$version"
if [ ! -d "$src/theories" ]; then
  mkdir -p "$VMBUILD/fourcolor-src"
  (cd "$VMBUILD/fourcolor-src" && opam source --switch="$main" "coq-fourcolor.$version")
fi
rocqs=()
for v in "$@"; do
  [ -x "$VMBUILD/prefix-$v/bin/rocq" ] || { echo "no $VMBUILD/prefix-$v: run scripts/vmbuild.sh $v" >&2; exit 1; }
  rocqs+=("$v=$VMBUILD/prefix-$v")
done
ulimit -v "${MEM_LIMIT_KB:-20000000}"
python3 -I "$repo/tools/vmbuild/fcbench.py" -n "${RUNS:-3}" -j "${JOBS:-4}" \
  --src "$src" --switch "$switch" --work "$VMBUILD/bench-fourcolor" -- "${rocqs[@]}"
