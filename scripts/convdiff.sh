#!/usr/bin/env bash
# Differential test of the conversion test: Rocq's
# Vconv against the executable model of theories/Lambda/ConvFun.v, extracted
# with the compiler model (tools/difftest/model/). Builds the Rocq plugin of
# tools/difftest/, then runs the corpus files (default:
# tools/difftest/conv/*.v). Each pair is tested for both conversion problems,
# CONV and CUMUL (the lines "name [CUMUL]"), and prints AGREE, KNOWN (the upstream
# Rocq 9.3.0 bug rocq-prover/rocq#22760, fixed in 9.3.1; the plugin runs on
# the switch's Rocq; the anomaly of Vm.decompose_vfun2), SKIP (outside the fragment) or
# DISAGREE; the run fails if there is any DISAGREE.
# Usage: scripts/convdiff.sh [-v] [corpus.v ...]   (-v: the whole compiler output)
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored opam switch (_opam/) lives in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
if [ -d "$repo/_opam" ]; then switch="$repo"; else switch="$main"; fi
export OPAMSWITCH="$switch"
verbose=0
if [ "${1:-}" = "-v" ]; then verbose=1; shift; fi
if [ $# -eq 0 ]; then set -- "$repo"/tools/difftest/conv/*.v; fi

cd "$repo"
opam exec -- dune build --display=quiet --root "$repo" tools/difftest/plugin/vmc_difftest_plugin.cmxs \
  _build/install/default/lib/vmc/META _build/install/default/lib/vmc/difftest-plugin/vmc_difftest_plugin.cmxs
export OCAMLPATH="$repo/_build/install/default/lib${OCAMLPATH:+:$OCAMLPATH}"
export VMC_DIFFTEST_ROOT="$repo"
out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT
status=0
for f in "$@"; do
  printf '== %s\n' "${f#"$repo"/}"
  if opam exec -- rocq compile -q -o "$out/$(basename "${f%.v}").vo" "$f" > "$out/log" 2>&1; then :; else status=1; fi
  if [ "$verbose" = 1 ]; then cat "$out/log"; else grep -E '^\[convdiff\]|^  |Error|rror:' "$out/log" || true; fi
done
exit $status
