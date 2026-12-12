#!/usr/bin/env bash
# Rewrite check (PLAN.md, workstream F): every `/* ORIG: ... */` comment in
# c/src/ matches the upstream code (rocq/kernel/byterun, OCaml's headers in
# the switch) at the location recorded in c/DISCREPANCIES.md, every rewrite has
# a row there, and every row's quoted original occurs upstream.
# Exits non-zero on failure. See tools/check_rewrites.py for the details.
# Usage: scripts/check-rewrites.sh [--window N] [--verbose]
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored trees (rocq/, _opam/) live in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
pick() { if [ -e "$repo/$1" ]; then echo "$repo/$1"; else echo "$main/$1"; fi; }
export REPO="$repo"
export ROCQ_SRC="${ROCQ_SRC:-$(pick rocq)}"
export OCAML_CAML_DIR="${OCAML_CAML_DIR:-$(pick _opam)/lib/ocaml/caml}"
exec python3 -I "$repo/tools/check_rewrites.py" "$@"
