#!/usr/bin/env bash
# Recreates the VMC working environment from scratch (idempotent):
#   1. source trees next to the switch: rocq/ (for kernel/byterun), refinedc/, metarocq/
#   2. reference papers in papers/
#   3. the local opam switch ./_opam with Rocq 9.3.1 (rocq/ at ROCQ_COMMIT), Iris,
#      stdpp, RefinedC, MetaRocq and the rocq-mcp-evolve MCP server
# Every external dependency is pinned to an exact commit (see below).
#
# Usage: scripts/setup.sh [sources|papers|switch|all|ci|ci-key|vmbuild]   (default: all)
#   ci (continuous integration): the sources and the switch with only the packages
#   the build and the tests need: of MetaRocq, rocq-metarocq-template-pcuic and what
#   it depends on, and neither the MCP server nor the editor's language server
#   ci-key: a hash of the pins that `ci` installs (the key of the CI cache)
#   vmbuild (optional, not part of all): a Rocq (rocq/ as checked out) whose VM runs the
#   verified C handlers, built into ../vmc-build-931 by scripts/vmbuild.sh
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"

# --- pinned versions -------------------------------------------------------
# The target is Rocq 9.3.1. Until the V9.3.1 tag exists, 9.3.1 is the backport
# PR rocq-prover/rocq#23012 (branch 9.3.1-backports of gares/coq), at this commit.
ROCQ_REPO=https://github.com/gares/coq.git
ROCQ_REF=9.3.1-backports
ROCQ_COMMIT=4ae830a3f263495474eb814e658f680bce553f47     # PR #23012, 2026-12-13
# opam version given to the pins of rocq-runtime, rocq-core, coq-core, coqide-server
# at ROCQ_COMMIT (see switch()): 9.3.0, because the sources there still call
# themselves 9.3.0 (rocq --version) and RefinedC's coq-lithium requires coq = 9.3.0.
ROCQ_CORE=9.3.0
REFINEDC_URL=https://gitlab.mpi-sws.org/iris/refinedc.git
REFINEDC_COMMIT=e52b77f616f905c20db2757d09afcaaacbda832b     # master, 2026-12-04
# sha256 of include/refinedc.h at REFINEDC_COMMIT (installed in lib/refinedc/include);
# scripts/rc-check.sh checks it, and the commit, before generating proofs.
REFINEDC_H_SHA256=9678791208905f0004727926cf71118022cd09dfa46a6cc716dae5e4ecee859a
METAROCQ_URL=https://github.com/MetaRocq/metarocq.git
METAROCQ_COMMIT=1e7e0c8d8f7ece44be1a151073c091c30508cb2b     # branch 9.3, 2026-11-11
CERBERUS_COMMIT=f11e6b335a687c1b77539f7e5695607d09dfc3ea     # as required by RefinedC's README
EVOLVE_URL=https://github.com/LLM4Rocq/rocq-mcp-evolve.git
EVOLVE_COMMIT=a7249733aa90a0f4201e9dad865c986c22c9fb30       # branch rocq-9.3, 2026-11-30
VSROCQ_VERSION=2.5.1                                         # vsrocq-language-server (vsrocqtop)
FOURCOLOR_VERSION=1.4.3                                      # coq-fourcolor (Test/TopApplicable.v)
MATHCOMP_VERSION=2.6.0                                       # MathComp, for coq-fourcolor
DUNE_VERSION=3.23.1                                         # see the pin in switch()
OCAML_COMPILER="ocaml-variants.4.14.2+options,ocaml-option-flambda"  # RefinedC's CI compiler
REPOS="default,rocq-released=https://rocq-prover.org/opam/released,iris-dev=git+https://gitlab.mpi-sws.org/iris/opam.git"

# --- parallel jobs -----------------------------------------------------------
# One build job of MetaRocq/Iris/RefinedC can take about 2 GB of RAM, and
# nproc jobs at once exhausted memory (taking down whatever else was running).
# Default: one job per 2 GB of available memory, at least 1, at most nproc.
# Override with JOBS=n.
if [ -z "${JOBS:-}" ]; then
  if [ -r /proc/meminfo ]; then
    avail_kb=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  else
    # macOS: no /proc; count half of the physical memory as available.
    avail_kb=$(( $(sysctl -n hw.memsize) / 2048 ))
  fi
  JOBS=$(( avail_kb / (2 * 1024 * 1024) ))
  [ "$JOBS" -ge 1 ] || JOBS=1
  [ "$JOBS" -le "$(nproc)" ] || JOBS=$(nproc)
fi

checkout() {  # checkout <dir> <url> <commit-or-tag> [<branch holding it>]
  local dir=$1 url=$2 rev=$3 ref=${4:-}
  if [ ! -d "$dir/.git" ]; then git clone -q "$url" "$dir"; fi
  git -C "$dir" remote set-url origin "$url"   # an existing clone follows a changed pin
  git -C "$dir" fetch -q --tags origin "$rev" 2>/dev/null || git -C "$dir" fetch -q --tags origin ${ref:+"$ref"}
  git -C "$dir" -c advice.detachedHead=false checkout -q "$rev"
  echo "$dir @ $(git -C "$dir" log -1 --format='%h %ci')"
}

sources() {
  checkout rocq     "$ROCQ_REPO" "$ROCQ_COMMIT" "$ROCQ_REF"
  checkout refinedc "$REFINEDC_URL" "$REFINEDC_COMMIT"
  checkout metarocq "$METAROCQ_URL" "$METAROCQ_COMMIT"
}

papers() {
  mkdir -p papers
  local ua='Mozilla/5.0 (X11; Linux x86_64)'
  fetch() { [ -s "papers/$1" ] || curl -sSfL -A "$ua" --max-time 300 -o "papers/$1" "$2"; echo "papers/$1"; }
  fetch refinedc-pldi21.pdf                        https://pub.ista.ac.at/~msammler/paper/refinedc.pdf
  fetch refinedc-pldi21-appendix.pdf               https://plv.mpi-sws.org/refinedc/appendix.pdf
  fetch leroy-zinc-tr117-1990.pdf                  https://xavierleroy.org/publi/ZINC.pdf
  fetch gregoire-leroy-icfp02-strong-reduction.pdf https://xavierleroy.org/publi/strong-reduction.pdf
  if [ ! -s papers/gregoire-these-2003.pdf ]; then
    fetch gregoire-these-2003.ps.gz http://www-sop.inria.fr/everest/personnel/Benjamin.Gregoire/Publi/gregoire_these.ps.gz
    gunzip -c papers/gregoire-these-2003.ps.gz | ps2pdf - papers/gregoire-these-2003.pdf
    echo papers/gregoire-these-2003.pdf
  fi
}

switch() {  # switch [ci]
  # the pins below build from the source trees
  [ -d rocq/.git ] && [ -d refinedc/.git ] && [ -d metarocq/.git ] || sources
  if [ ! -d _opam ]; then
    opam switch create . --packages="$OCAML_COMPILER" --repos="$REPOS" --no-install -y
  fi
  export OPAMSWITCH="$repo" OPAMYES=1
  # A repository that cannot be fetched (e.g. gitlab.mpi-sws.org down) is not
  # fatal: the pinned packages build from their local sources, and the others
  # resolve against the last copy of the repositories opam has.
  opam update || echo "setup.sh: opam update failed (exit $?); continuing with the cached repositories" >&2
  opam pin add -n cerberus-lib "git+https://github.com/rems-project/cerberus.git#$CERBERUS_COMMIT"
  # Cerberus still uses dune's (using coq ...) extension, removed in dune 3.24;
  # RefinedC needs (using rocq 0.11) and rocq-mcp-evolve dune >= 3.23.
  opam pin add -n dune "$DUNE_VERSION"
  opam pin add -n "git+file://$repo/refinedc#$REFINEDC_COMMIT"   # coq-lithium, refinedc, ...
  opam pin add -n "git+file://$repo/metarocq#$METAROCQ_COMMIT"   # all rocq-metarocq-* packages
  [ "${1:-}" = ci ] || opam pin add -n rocq-mcp-evolve "git+$EVOLVE_URL#$EVOLVE_COMMIT"
  # Rocq 9.3.1 = rocq/ at ROCQ_COMMIT, with the opam version ROCQ_CORE (see above);
  # the coq metapackage stays the opam repository's coq.$ROCQ_CORE.
  for p in rocq-runtime rocq-core coq-core coqide-server; do
    opam pin add -n --with-version="$ROCQ_CORE" "$p" "git+file://$repo/rocq#$ROCQ_COMMIT"
  done
  local packages=("rocq-core.$ROCQ_CORE" rocq-stdlib rocq-stdpp rocq-iris refinedc
    "coq-mathcomp-ssreflect.$MATHCOMP_VERSION" "coq-fourcolor.$FOURCOLOR_VERSION")
  if [ "${1:-}" = ci ]; then
    packages+=(rocq-metarocq-template-pcuic)   # PCUIC, and the quoting of theories/Test/
  else
    packages+=(rocq-metarocq rocq-mcp-evolve "vsrocq-language-server.$VSROCQ_VERSION")
  fi
  opam install -j "$JOBS" "${packages[@]}"
  opam exec -- rocq --version
}

ci_key() {
  { echo "$ROCQ_REPO $ROCQ_COMMIT $ROCQ_CORE" "$REFINEDC_URL $REFINEDC_COMMIT" \
         "$METAROCQ_URL $METAROCQ_COMMIT" "$CERBERUS_COMMIT $DUNE_VERSION" "$OCAML_COMPILER $REPOS" \
         "$FOURCOLOR_VERSION $MATHCOMP_VERSION"
    declare -f switch; } | sha256sum | cut -c1-16
}

case "${1:-all}" in
  sources) sources ;;
  papers)  papers ;;
  switch)  switch ;;
  ci)      sources; switch ci ;;
  ci-key)  ci_key ;;
  all)     sources; papers; switch ;;
  vmbuild) scripts/vmbuild.sh hybrid ;;
  *) echo "usage: $0 [sources|papers|switch|all|ci|ci-key|vmbuild]" >&2; exit 1 ;;
esac
