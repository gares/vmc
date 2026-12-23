#!/usr/bin/env bash
# Extracts the write-once arrays (theories/Util/WriteOnceArray.v), tests the
# mutable implementations of tools/writeonce/ against the proved one, and runs
# the microbenchmark (about 20 s; run it on an idle machine).
# Usage: scripts/writeonce-bench.sh [--test]   (--test: only the test)
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored opam switch (_opam/) lives in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
if [ -d "$repo/_opam" ]; then export OPAMSWITCH="$repo"; else export OPAMSWITCH="$main"; fi
cd "$repo"
# The release profile: the dev profile of dune turns off inlining between modules.
scripts/memcap.sh opam exec -- dune build --display=quiet --root "$repo" --profile release \
  tools/writeonce/test.exe tools/writeonce/bench.exe
_build/default/tools/writeonce/test.exe
[ "${1:-}" = "--test" ] || _build/default/tools/writeonce/bench.exe
