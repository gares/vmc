#!/usr/bin/env bash
# Seeds the _build directory of this checkout (typically a fresh git worktree)
# with a copy of another checkout's _build, so that the next `dune build` only
# recompiles the files that differ between the two checkouts instead of the
# whole project. dune decides what to rebuild from file digests, not paths or
# times, so a copy of a build of the same sources is reused as it is.
#
# Usage: scripts/seed-build.sh SOURCE_CHECKOUT
#
# Run it under the lock shared by builds, so that the source is not copied in
# the middle of a build:
#   flock <lockfile> scripts/seed-build.sh /path/to/built/checkout
#
# The copy is a copy-on-write clone where the file system supports it (APFS on
# macOS, Btrfs or XFS on Linux): it takes a second and no disk space.
set -euo pipefail
src="${1:?usage: scripts/seed-build.sh SOURCE_CHECKOUT}"
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
src="$(cd "$src" && pwd)"
[ -d "$src/_build/default" ] || { echo "seed-build: no _build in $src" >&2; exit 1; }
[ "$src" != "$repo" ] || { echo "seed-build: source is this checkout" >&2; exit 1; }
if [ -e "$repo/_build" ]; then
  echo "seed-build: $repo/_build exists; run 'dune clean' first if you want a fresh seed" >&2
  exit 1
fi
if [ "$(uname)" = Darwin ]; then
  cp -c -R "$src/_build" "$repo/_build"
else
  cp -R --reflink=auto "$src/_build" "$repo/_build"
fi
echo "seed-build: $repo/_build seeded from $src"
