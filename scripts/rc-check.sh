#!/usr/bin/env bash
# Runs RefinedC on C files of c/src/: `refinedc check --no-locs FILE.c`, which
# regenerates c/src/proofs/<file>/ and checks the proofs. Always use this script
# instead of calling `refinedc check` directly.
#
# --no-locs leaves the source positions out of the generated Rocq files (no
# `loc_N`/`file_N` definitions, no `LocInfoE`/`locinfo:` around the code).
# With positions, adding one line to a C file or to a header it includes
# rewrites thousands of lines of the committed generated files, and the files
# differ between machines (they name the absolute path of RefinedC's
# refinedc.h). The proofs do not depend on the positions.
#
# --locs keeps the positions, for debugging only: a failing side condition then
# also gets a `Location:` line (the C file and a line:column of the preprocessed
# file, headers included); without it the error still names the function, the
# proof file and the unsolved goal. Do not commit the files it writes; run the
# script again without --locs (or `git checkout c/src/proofs`) afterwards.
#
# Runs under the memory cap (scripts/memcap.sh, MEM_LIMIT_KB). Take the lock
# shared by the agents yourself (CLAUDE.md): `flock LOCK scripts/rc-check.sh ...`.
#
# Usage: scripts/rc-check.sh [--locs] [REFINEDC-CHECK-OPTION...] FILE.c...
#   e.g. scripts/rc-check.sh c/src/vm_slice.c
#        scripts/rc-check.sh --no-build c/src/*.c   (regenerate without checking)
# Exit status: that of the first failing `refinedc check`, else 0.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MEM_LIMIT_KB="${MEM_LIMIT_KB:-20000000}"   # about 20 GB of virtual memory
. "$repo/scripts/memcap.sh"   # ulimit -v, or a watchdog where it is refused (macOS)
# The opam switch lives in the main checkout (also from a git worktree).
main_repo="$(cd "$(git -C "$repo" rev-parse --git-common-dir)/.." && pwd)"
export OPAMSWITCH="${OPAMSWITCH:-$main_repo}"
# RefinedC runs `dune build` itself: make dune use this checkout, not the main
# checkout around a git worktree (.claude/worktrees/), as its root.
export DUNE_ROOT="$repo"

locs=(--no-locs); opts=(); files=()
for a in "$@"; do
  case "$a" in
    --locs) locs=() ;;
    -*) opts+=("$a") ;;
    *) files+=("$a") ;;
  esac
done
[ ${#files[@]} -gt 0 ] || { sed -n '2,/^set /p' "$0" | sed '$d; s/^# \{0,1\}//' >&2; exit 2; }
if [ ${#locs[@]} -eq 0 ]; then
  echo "rc-check: generating WITH source positions (debugging): do not commit c/src/proofs/" >&2
fi
for f in "${files[@]}"; do
  opam exec -- refinedc check ${locs[@]+"${locs[@]}"} ${opts[@]+"${opts[@]}"} "$f"
done
