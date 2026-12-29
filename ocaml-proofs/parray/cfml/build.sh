#!/usr/bin/env bash
# Generates the characteristic formulae of Parray.ml with CFML and checks the
# proofs. Not part of the project's dune build; see ../README.md for the setup.
#   CFML_SRC  CFML checkout whose generator and Coq library are built
#   SWITCH    opam switch with OCaml 4.14, Rocq 9.1 and TLC
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
CFML_SRC="${CFML_SRC:-/Users/bgregoir/gitolite/vmc-ocaml-proofs/src/cfml}"
SWITCH="${SWITCH:-/Users/bgregoir/gitolite/vmc-ocaml-proofs/cfml-switch}"
OUT="$HERE/_out"
WARN="-w -notation-overridden,-implicit-core-hint-db,-ambiguous-paths,-deprecated,-deprecated-dirpath-Coq,-notation-incompatible-prefix,-automatic-prop-lowering"

mkdir -p "$OUT"
cp "$HERE"/Parray.ml "$HERE"/*.v "$OUT"/
cd "$OUT"
"$CFML_SRC/_build/default/generator/cfmlc.exe" -I "$CFML_SRC/lib/stdlib" -I . Parray.ml
for f in ParrayAcc Parray_ml Parray_proof; do
  echo "rocq compile $f.v"
  opam exec --switch="$SWITCH" -- rocq compile $WARN \
    -Q "$CFML_SRC/lib/coq" CFML -R "$CFML_SRC/lib/stdlib" CFML.Stdlib \
    -R . EXAMPLES "$f.v"
done
