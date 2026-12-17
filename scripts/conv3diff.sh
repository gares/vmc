#!/usr/bin/env bash
# Word-level differential test of the conversion test
# (tools/difftest/conv3/README.md): Rocq's Vconv against the L3 model
# conv3 (theories/Refine/ConvL3.v), through its executable checker
# (theories/Test/ConvL3Check.v, extracted by tools/difftest/conv3/), run on
# the heap words of the real VM values inside a Rocq built by
# scripts/vmbuild.sh (unthreaded bytecode: code words are opcode numbers).
#
# Builds the extraction with the switch's Rocq, then the plugin
# (tools/difftest/conv3/plugin/) against the Rocq of $VMBUILD/prefix-VARIANT,
# then runs the corpus files (default: convdiff's tools/difftest/conv/*.v
# and tools/difftest/conv3/*Pairs.v) with that Rocq; the corpus's
# `Declare ML Module "vmc.difftest-plugin"` is replaced by this plugin.
# Each pair is compared for a conversion problem: CONV (conversion, the
# command VMCConv) or CUMUL (cumulativity, the command VMCCumul); by
# default every pair is compared for both, whatever its command. Each
# comparison prints AGREE, KNOWN, GAP, OUTSIDE, SKIP or DIFF; the run fails
# if there is any DIFF.
#
# Usage: scripts/conv3diff.sh [-v] [-p own|both] [-r VARIANT] [corpus.v ...]
#   -p both     every pair for CONV, then for CUMUL (default)
#   -p own      every pair for the problem of its command only
#   -r VARIANT  the vmbuild variant to run (default: hybrid, the verified C
#               handlers; switch: upstream's interpreter); several -r run
#               the corpus on each
#   -v          the whole output of each file
# Environment: VMBUILD (default <main checkout>/../vmc-build-931, as vmbuild.sh).
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored opam switch (_opam/) lives in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
if [ -d "$repo/_opam" ]; then switch="$repo"; else switch="$main"; fi
export OPAMSWITCH="$switch"
# The vmbuild prefix shadows the switch's rocq-runtime on purpose (OCAMLPATH).
export OCAMLFIND_IGNORE_DUPS_IN="$switch/_opam/lib"
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build-931}"
verbose=0; variants=(); pb=both
while [ $# -gt 0 ]; do
  case "$1" in
    -v) verbose=1; shift ;;
    -r) variants+=("$2"); shift 2 ;;
    -p) pb="$2"; shift 2 ;;
    *) break ;;
  esac
done
[ ${#variants[@]} -gt 0 ] || variants=(hybrid)
case "$pb" in own|both) ;; *) echo "-p $pb: own or both expected" >&2; exit 1 ;; esac
export VMC_CONV3_PB="$pb"   # read by the plugin
if [ $# -eq 0 ]; then set -- "$repo"/tools/difftest/conv/*.v "$repo"/tools/difftest/conv3/*Pairs.v; fi

cd "$repo"
# 1. The extracted checker (switch's Rocq, MetaRocq, the VMC theory).
opam exec -- dune build --display=quiet --root "$repo" tools/difftest/conv3/vmc_conv3_model.ml 2>&1 \
  | { grep -v -e extraction-default-directory -e "Setting extraction output" -e "^\"/" -e "Use \"Set Extraction" -e "-output-directory" -e "appear in" -e "^File \"./Extract.v\"" || true; }
model="$repo/_build/default/tools/difftest/conv3"
status=0
for variant in "${variants[@]}"; do
  prefix="$VMBUILD/prefix-$variant"
  [ -x "$prefix/bin/rocq" ] || { echo "no $prefix: run scripts/vmbuild.sh $variant" >&2; exit 1; }
  # 2. The plugin, against that Rocq's libraries (findlib package vmc-conv3).
  b="$VMBUILD/conv3diff-$variant"
  rm -rf "$b"; mkdir -p "$b/src" "$b/lib/vmc-conv3"
  for f in ml mli; do
    { echo '[@@@warning "-a"]'; cat "$model/vmc_conv3_model.$f"; } > "$b/src/vmc_conv3_model.$f"
  done
  cp tools/difftest/conv3/plugin/conv3diff.ml tools/difftest/conv3/plugin/g_conv3diff.mlg "$b/src/"
  (
    cd "$b/src"
    export OCAMLPATH="$prefix/lib"
    opam exec -- "$prefix/bin/rocq" pp-mlg g_conv3diff.mlg
    ocf=(opam exec -- ocamlfind ocamlopt -package rocq-runtime.vernac -thread -w -a)
    "${ocf[@]}" -c vmc_conv3_model.mli vmc_conv3_model.ml
    "${ocf[@]}" -c conv3diff.ml
    "${ocf[@]}" -c g_conv3diff.ml
    "${ocf[@]}" -shared -o ../lib/vmc-conv3/vmc_conv3_plugin.cmxs \
      vmc_conv3_model.cmx conv3diff.cmx g_conv3diff.cmx
  )
  cat > "$b/lib/vmc-conv3/META" <<'EOF'
package "plugin" (
  directory = "."
  description = "VMC word-level conversion difftest"
  requires = "rocq-runtime.vernac"
  plugin(native) = "vmc_conv3_plugin.cmxs"
)
EOF
  # 3. The corpus, with that Rocq.
  out="$b/run"; mkdir -p "$out"
  for f in "$@"; do
    printf '== [%s] %s\n' "$variant" "${f#"$repo"/}"
    t="$out/$(basename "$f")"
    sed 's/Declare ML Module "vmc.difftest-plugin"\./Declare ML Module "vmc-conv3.plugin"./' "$f" > "$t"
    if (cd "$out" && OCAMLPATH="$b/lib:$prefix/lib" opam exec -- "$prefix/bin/rocq" compile -q "$t") \
         > "$out/log" 2>&1; then :; else status=1; fi
    if [ "$verbose" = 1 ]; then cat "$out/log"; else grep -E '^\[conv3diff\]|^  |Error|rror:' "$out/log" || true; fi
  done
done
exit $status
