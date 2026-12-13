#!/usr/bin/env bash
# Runs the VM part of the test-suite of rocq/ (Rocq 9.3.1) on stock Rocq
# ($VMBUILD/prefix-stock if built, else the switch's) and on the builds of
# scripts/vmbuild.sh, and compares them
# (tools/vmbuild/vmtest.py); then the PUSHACCMANY reproducer
# tools/difftest/upstream/pushaccmany.v on each.
#
# Usage: scripts/vmtest.sh [vm|all] [VARIANT...]   (default: vm hybrid)
# Environment: VMBUILD (as scripts/vmbuild.sh), JOBS (parallel files, default 6).
# Results in $VMBUILD/test/: results-<set>.tsv, logs-<name>/, ts-<name>/.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build-931}"
set="${1:-vm}"; shift || true
[ $# -gt 0 ] || set -- hybrid
eval "$(opam env --switch="$main" --set-switch)"
# stock: upstream's Rocq at the rocq/ pin (scripts/vmbuild.sh stock) when
# built, else the switch's Rocq (which may be another version).
if [ -x "$VMBUILD/prefix-stock/bin/rocq" ]; then rocqs=(stock="$VMBUILD/prefix-stock"); else rocqs=(stock=stock); fi
for v in "$@"; do
  [ -x "$VMBUILD/prefix-$v/bin/rocq" ] || { echo "no $VMBUILD/prefix-$v: run scripts/vmbuild.sh $v" >&2; exit 1; }
  rocqs+=("$v=$VMBUILD/prefix-$v")
done
python3 -I "$repo/tools/vmbuild/vmtest.py" --testsuite "$main/rocq/test-suite" \
  --work "$VMBUILD/test" --set "$set" -j "${JOBS:-6}" "${rocqs[@]}"

echo "== tools/difftest/upstream/pushaccmany.v (accepted = proves False)"
for r in "${rocqs[@]}"; do
  name="${r%%=*}"; prefix="${r#*=}"
  d="$VMBUILD/test/pam-$name"; mkdir -p "$d"
  cp "$repo/tools/difftest/upstream/pushaccmany.v" "$d/"
  if [ "$prefix" = stock ]; then cmd=(rocq); else cmd=(env OCAMLPATH="$prefix/lib" "$prefix/bin/rocq"); fi
  if (cd "$d" && "${cmd[@]}" c -q pushaccmany.v > out.log 2>&1); then verdict="accepted"; else verdict="rejected"; fi
  echo "$name: $verdict; vm_compute results: $({ grep -E '^ +=' "$d/out.log" || true; } | tr -s ' ' | paste -sd ';' -)"
  { grep -E -A1 '^File' "$d/out.log" || true; } | head -4 | sed 's/^/    /'
done
