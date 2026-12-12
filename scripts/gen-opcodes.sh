#!/usr/bin/env bash
# Regenerates every opcode-derived file from rocq/kernel/genOpcodeFiles.ml:
#   theories/Machine/Opcodes.v                    (tools/gen_opcodes.ml)
#   c/src/rocq_instruct.h, c/src/rocq_arity.h     (Rocq's own generator, unmodified)
# Run after changing the pinned Rocq version; commit the results.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
src=rocq/kernel/genOpcodeFiles.ml
run() { opam exec --switch="$repo" -- ocaml "$@"; }

mkdir -p theories/Machine c/src
run tools/gen_opcodes.ml "$src" > theories/Machine/Opcodes.v
run "$src" enum  > c/src/rocq_instruct.h
run "$src" arity > c/src/rocq_arity.h
echo "Generated theories/Machine/Opcodes.v, c/src/rocq_instruct.h, c/src/rocq_arity.h from $src"
