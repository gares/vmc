#!/usr/bin/env bash
# Builds and checks the whole development:
#   1. generated opcode files are up to date with rocq/kernel/genOpcodeFiles.ml
#   2. rewrite check: ORIG comments vs upstream and c/DISCREPANCIES.md
#   3. dune build of theories/ (every command stopped after 180 s)
#   4. refinedc check of every C file in c/src/ (scripts/rc-check.sh: no source
#      positions in the generated files)
#   5. no Admitted / admit in theories/ (reported, does not fail)
#   6. Print Assumptions of the main theorems: only the trusted base
# Usage: scripts/check.sh
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# Memory cap (CLAUDE.md): a runaway proof fails with Out_of_memory instead of
# exhausting the machine (a 42 GB rocqworker once triggered the OOM killer).
MEM_LIMIT_KB="${MEM_LIMIT_KB:-20000000}"   # about 20 GB of virtual memory
. "$repo/scripts/memcap.sh"   # ulimit -v, or a watchdog where it is refused (macOS)
cd "$repo"
export OPAMSWITCH="$repo"
step() { printf '\n== %s\n' "$*"; }

step "Opcode files up to date"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
opam exec -- ocaml tools/gen_opcodes.ml rocq/kernel/genOpcodeFiles.ml > "$tmp/Opcodes.v"
opam exec -- ocaml rocq/kernel/genOpcodeFiles.ml enum  > "$tmp/rocq_instruct.h"
opam exec -- ocaml rocq/kernel/genOpcodeFiles.ml arity > "$tmp/rocq_arity.h"
diff -q "$tmp/Opcodes.v" theories/Machine/Opcodes.v
diff -q "$tmp/rocq_instruct.h" c/src/rocq_instruct.h
diff -q "$tmp/rocq_arity.h" c/src/rocq_arity.h
echo "ok (regenerate with scripts/gen-opcodes.sh if this fails)"

step "Rewrite check (c/src ORIG comments, c/DISCREPANCIES.md)"
scripts/check-rewrites.sh

step "dune build"
opam exec -- dune build --root "$repo"
echo ok

step "refinedc check"
shopt -s nullglob
c_files=(c/src/*.c)
if [ ${#c_files[@]} -eq 0 ]; then echo "no C files yet"; fi
for f in "${c_files[@]}"; do scripts/rc-check.sh "$f"; done

step "Admitted proofs"
if grep -rnE '\b(Admitted|admit)\b' theories --include='*.v'; then
  echo "(listed above; must be empty in finished work)"
else
  echo "none"
fi

step "Print Assumptions of the main theorems"
scripts/assumptions.sh
