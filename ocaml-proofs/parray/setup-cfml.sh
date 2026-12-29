#!/usr/bin/env bash
# Creates, outside the repository, the opam switch and the CFML checkout that
# cfml/build.sh uses. Never touches the project's switch, except for reading
# its dune binary (see the dune step).
#   ROOT  directory of the switch and of the sources
set -euo pipefail
ROOT="${ROOT:-/Users/bgregoir/gitolite/vmc-ocaml-proofs}"
PROJECT_SWITCH="${PROJECT_SWITCH:-/Users/bgregoir/gitolite/vmc}"
SW="$ROOT/cfml-switch"
CFML_COMMIT=4359c19

mkdir -p "$ROOT/src"
opam switch create "$SW" ocaml-base-compiler.4.14.2 \
  --repos default,rocq-released=https://rocq-prover.org/opam/released --yes --no-install
# Bootstrapping dune 3.23/3.25 in this switch died (a child process was
# killed); dune is a standalone executable, so the project's one is copied
# and registered without building.
cp "$PROJECT_SWITCH/_opam/bin/dune" "$SW/_opam/bin/dune"
opam install --switch="$SW" --fake --yes dune.3.23.1
opam install --switch="$SW" --yes menhir pprint rocq-core.9.1.0 rocq-stdlib coq-tlc.20260120

cd "$ROOT/src"
[ -d cfml ] || git clone https://github.com/charguer/cfml.git
cd cfml
git checkout -q "$CFML_COMMIT"
opam exec --switch="$SW" -- dune build --profile release generator/cfmlc.exe
C=_build/default/generator/cfmlc.exe
$C -nostdlib -nopervasives -I lib/stdlib lib/stdlib/Pervasives.ml
for f in Sys List Array; do $C -nostdlib -I lib/stdlib lib/stdlib/$f.ml; done
# CFML's own Makefile also processes its examples, some of which fail
# ("Unbound module MList"): the library is built on its own.
W="-arg -w -arg -notation-overridden,-implicit-core-hint-db,-omega-is-deprecated,-ambiguous-paths,-irrelevant-format-only-parsing,-deprecated-hint-without-locality,-deprecated-ident-entry,-custom-entry-overriden,-deprecated-hint-rewrite-without-locality,-deprecated-instance-without-locality,-notation-incompatible-prefix,-automatic-prop-lowering,-deprecated-dirpath-Coq,-deprecated"
{ echo "-Q lib/coq CFML"; echo "-R lib/stdlib CFML.Stdlib"; echo "$W"; ls lib/coq/*.v lib/stdlib/*.v; } > _CoqProject.lib
opam exec --switch="$SW" -- rocq makefile -f _CoqProject.lib -o Makefile.lib
opam exec --switch="$SW" -- make -f Makefile.lib -j6
