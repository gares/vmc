#!/usr/bin/env bash
# Differential test of the compiler model against Rocq's bytecode compiler.
# It builds the extracted model and the Rocq plugin of
# tools/difftest/, then runs the corpus files (default: tools/difftest/corpus/*.v).
# Each test prints EXACT, OK (equal after the listed normalisations),
# SKIP (outside the model's IR) or DIFF for the code, and the comparison of
# the optimiser port with Genlambda.optimize; a term with a cofixpoint, an
# integer literal or a primitive operation also gets a [translation]
# verdict (the model's own translation of the quoted term: EXACT, OK,
# OUTSIDE, KNOWN or DIFF). The run fails if there is any DIFF.
# Usage: scripts/difftest.sh [-v] [corpus.v ...]   (-v: listings of every test)
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored opam switch (_opam/) lives in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
if [ -d "$repo/_opam" ]; then switch="$repo"; else switch="$main"; fi
export OPAMSWITCH="$switch"
verbose=0
if [ "${1:-}" = "-v" ]; then verbose=1; shift; fi
if [ $# -eq 0 ]; then set -- "$repo"/tools/difftest/corpus/*.v; fi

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
  if [ "$verbose" = 1 ]; then cat "$out/log"; else grep -E '^\[vmcdiff\]|Error|rror:' "$out/log" || true; fi
done
exit $status
