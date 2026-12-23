#!/usr/bin/env bash
# Builds Rocq (rocq-runtime, rocq-core) from rocq/ (9.3.1) whose VM runs the verified C
# handlers of c/src, into its own prefix, outside the repository and without
# touching the project's opam switch (whose OCaml and libraries it uses).
#
# Usage: scripts/vmbuild.sh [VARIANT]        (default: hybrid)
#   hybrid  upstream's rocq_interp.c with switch dispatch, every opcode of the
#           verified dispatch loop running the verified step_<OP> of
#           c/src/vm_slice.c / vm_ext.c / vm_fix.c / vm_cofix.c / vm_force.c /
#           vm_int63.c
#           (tools/vmbuild/gen_hybrid.py)
#   stock   upstream's sources unchanged (threaded code), built the same way:
#           the reference at the rocq/ pin, whatever the switch's Rocq is
#   switch  control build: upstream's interpreter with switch dispatch only
#           (THREADED_CODE off), to separate dispatch cost from sync cost
#   hybrid-lto     hybrid, the VM's C files compiled and the executables
#                  linked with -flto (cross-file inlining of step_<OP>)
#   hybrid-inline  hybrid, the verified files #included into rocq_interp.c
#                  (one translation unit), every step function inlined
#   hybrid-nosync  hybrid-inline, the interpreter's registers kept in the
#                  struct vm_state itself (no copy in/out per opcode)
#   hybrid-regs    hybrid-nosync, but pc, sp, accu local register variables
#                  pinned to upstream's registers (r15, r14, r13 on x86-64),
#                  copied to/from the struct around each verified step
#   hybrid-regs-env   hybrid-regs, rocq_env pinned too (r12)
#   hybrid-regs-pcsp  hybrid-regs, only pc and sp pinned
#   (performance experiments, tools/vmbuild/gen_hybrid.py)
#   audit   hybrid-regs, but every instruction that still runs upstream's
#           code (SUBSTINSTANCE, the primitive integer operations other
#           than CHECK<OP>INT63, floats) aborts
#           the process with
#           "VMC AUDIT: unverified code executed: NAME": a file that compiles
#           on this build ran only verified handlers
#   extracted  upstream's interpreter (as stock), but the bytecode compiler
#           is the compiler of theories/Compile/, extracted to OCaml
#           (tools/extraction: the extraction; tools/vmcompiler: the glue
#           to Rocq's data and the patch of kernel/vmbytegen.ml and
#           kernel/vmemitcodes.ml)
#   vmc     hybrid-regs, the extracted compiler and the extracted
#           conversion test (tools/vmconv): the compiler, the interpreter
#           and the conversion test are the verified ones
#   extracted-nat, vmc-nat  as extracted and vmc, but the numbers of the
#           extracted compiler are unary/binary inductive types instead of
#           OCaml's int (tools/vmcompiler/nat)
#
# Environment: VMBUILD (work directory, default <main checkout>/../vmc-build-931:
# the builds at the 9.3.1 pin; ../vmc-build holds the older ones, 9.3.0),
# JOBS (default: half the CPUs).
# Result: $VMBUILD/rocq-<variant> (copied sources and _build),
#         $VMBUILD/prefix-<variant> (installed Rocq), and
#         $VMBUILD/build-<variant>.log, $VMBUILD/cwarn-<variant>.log
#         (C compiler warnings of the VM's C files, -Wall -Wextra).
# Use the result with scripts/vmtest.sh, scripts/vmbench.sh, or by hand with
# OCAMLPATH=$VMBUILD/prefix-<variant>/lib (README.setup.md).
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# In a git worktree the git-ignored trees (rocq/, _opam/) live in the main checkout.
main="$(cd "$repo" && cd "$(git rev-parse --git-common-dir)/.." && pwd)"
variant="${1:-hybrid}"
case "$variant" in
  stock|hybrid|switch|hybrid-lto|hybrid-inline|hybrid-nosync|hybrid-regs|hybrid-regs-env|hybrid-regs-pcsp|audit|extracted|vmc|extracted-nat|vmc-nat) ;;
  *) echo "usage: $0 [stock|hybrid|switch|hybrid-lto|hybrid-inline|hybrid-nosync|hybrid-regs|hybrid-regs-env|hybrid-regs-pcsp|audit|extracted|vmc|extracted-nat|vmc-nat]" >&2; exit 1 ;;
esac
VMBUILD="${VMBUILD:-$(dirname "$main")/vmc-build-931}"
JOBS="${JOBS:-$(( $(nproc) / 2 ))}"
src="$VMBUILD/rocq-$variant"
prefix="$VMBUILD/prefix-$variant"
log="$VMBUILD/build-$variant.log"
run() { opam exec --switch="$main" -- "$@"; }
# The verified .c files (c/src), as tools/vmbuild/gen_hybrid.py's VERIFIED_C.
verified="vm_slice.c vm_ext.c vm_fix.c vm_cofix.c vm_force.c vm_int63.c vm_loop.c"

[ -f "$main/rocq/kernel/byterun/rocq_interp.c" ] || { echo "no $main/rocq: run scripts/setup.sh sources" >&2; exit 1; }
mkdir -p "$VMBUILD"
echo "== copying $main/rocq to $src"
# _build is kept (incremental rebuilds); the copy never writes to rocq/.
rsync -a --delete --exclude=.git --exclude=/_build "$main/rocq/" "$src/"
# A new variant starts from another variant's _build (dune rebuilds what differs).
if [ ! -d "$src/_build" ]; then
  for v in hybrid-regs hybrid-nosync hybrid switch; do
    if [ -d "$VMBUILD/rocq-$v/_build" ]; then
      echo "== seeding $src/_build from rocq-$v"; cp -a "$VMBUILD/rocq-$v/_build" "$src/_build"; break
    fi
  done
fi

# The interpreter of the variants with the extracted compiler.
case "$variant" in extracted*) cmode=stock ;; vmc*) cmode=hybrid-regs ;; *) cmode="$variant" ;; esac
if [ "$cmode" = stock ]; then
  echo "== kernel/byterun: upstream's, unchanged (stock)"
else
  echo "== generating kernel/byterun ($cmode)"
  python3 "$repo/tools/vmbuild/gen_hybrid.py" --mode "$cmode" \
    --upstream "$main/rocq/kernel/byterun" --verified "$repo/c/src" \
    --refinedc-h "$main/_opam/lib/refinedc/include/refinedc.h" \
    --out "$src/kernel/byterun" --root-dune "$main/rocq/dune" "$src/dune"
fi

case "$variant" in extracted*|vmc*)
  case "$variant" in *-nat) xdir=tools/vmcompiler/nat; num=nat ;; *) xdir=tools/extraction; num=int ;; esac
  echo "== kernel: the extracted compiler ($xdir)"
  (cd "$repo" && run dune build --display=quiet --root "$repo" "$xdir/vmc_compiler.ml") 2>&1 \
    | grep -v -e 'extraction-reserved-identifier' -e 'is reserved for the' || true
  for f in vmc_compiler.ml vmc_compiler.mli; do
    { echo '[@@@warning "-a"]'; cat "$repo/_build/default/$xdir/$f"; } > "$src/kernel/$f"
  done
  cp "$repo/tools/vmcompiler/vmcglue.ml" "$src/kernel/vmcglue.ml"
  cp "$repo/tools/vmcompiler/vmcnum_$num.ml" "$src/kernel/vmcnum.ml"
  # the write-once array of the emitter
  { echo '[@@@warning "-a"]'; cat "$repo/tools/writeonce/wobuf/wobuf.ml"; } > "$src/kernel/wobuf.ml"
  patch -d "$src" -p1 < "$repo/tools/vmcompiler/rocq-kernel.patch" ;;
esac

# The variant vmc also runs the extracted conversion test (tools/vmconv),
# which reads code words as opcode numbers: it needs unthreaded bytecode.
case "$variant" in vmc)
  echo "== kernel: the extracted conversion test (tools/vmconv)"
  (cd "$repo" && run dune build --display=quiet --root "$repo" tools/extraction/vmc_conv.ml) 2>&1 \
    | grep -v -e 'extraction-reserved-identifier' -e 'is reserved for the' || true
  # the checker and its heap readers: a library of their own (kernel/vmcconv),
  # compiled with other flags (tools/vmconv/kernel-vmcconv.dune)
  mkdir -p "$src/kernel/vmcconv"
  for f in vmc_conv.ml vmc_conv.mli; do
    { echo '[@@@warning "-a"]'; cat "$repo/_build/default/tools/extraction/$f"; } > "$src/kernel/vmcconv/$f"
  done
  cp "$repo/tools/vmconv/vmcheap.ml" "$repo/tools/vmconv/vmcheap_stubs.c" "$src/kernel/vmcconv/"
  cp "$repo/tools/vmconv/kernel-vmcconv.dune" "$src/kernel/vmcconv/dune"
  cp "$repo/tools/vmconv/vmcconv.ml" "$src/kernel/vmcconv.ml"
  patch -d "$src" -p1 < "$repo/tools/vmconv/rocq-kernel.patch" ;;
esac

cd "$src"
{
  echo "== configure"
  # as the opam package rocq-runtime (no native compiler in the switch)
  run ./configure -release -relocatable -native-compiler no
  echo "== dunestrap"
  run make dunestrap
  echo "== dune build -p rocq-runtime,rocq-core -j $JOBS"
  run dune build -p rocq-runtime,rocq-core -j "$JOBS" --promote-install-files=false @install
  echo "== install into $prefix"
  rm -rf "$prefix"
  run dune install -p rocq-runtime,rocq-core --prefix "$prefix" rocq-runtime rocq-core
} 2>&1 | tee "$log"

# The opcode numbering the verified C was written against is the build's.
gen=_build/default/kernel/byterun
cmp "$gen/rocq_instruct.h" "$repo/c/src/rocq_instruct.h"
cmp "$gen/rocq_arity.h" "$repo/c/src/rocq_arity.h"
# The verified files the build compiled are c/src's (not stale _build copies);
# in the audit build, apart from the lines it adds, marked /* VMC audit */.
case "$cmode" in stock|switch) ;; *)
  for f in $verified vm_slice.h vm_ext.h vm_fix.h vm_cofix.h vm_force.h vm_int63.h vm_state.h vm_runtime.h; do
    grep -vF '/* VMC audit */' "$gen/$f" | cmp - "$repo/c/src/$f"
  done ;;
esac

# Warnings of the VM's C files with Rocq's flags plus -Wextra (the build
# itself uses -Wall -Wno-unused, config/dune.c_flags).
cflags="$(run ocamlfind ocamlc -config | sed -n 's/^ocamlc_cflags: //p') $(run ocamlfind ocamlc -config | sed -n 's/^ocamlc_cppflags: //p')"
cc="$(run ocamlfind ocamlc -config | sed -n 's/^c_compiler: //p')"
ocamlinc="$(run ocamlfind ocamlc -where)"
files="rocq_interp.c rocq_fix_code.c"
case "$variant" in hybrid|hybrid-lto) files="$files $verified" ;; esac
{
  echo "C compiler: $($cc --version | head -1); flags: $cflags -Wall -Wextra -Wno-attributes"
  for f in $files; do
    echo "== $f"
    (cd "$gen" && $cc $cflags -Wall -Wextra -Wno-attributes -I . -I "$ocamlinc" -c "$f" -o /dev/null 2>&1 \
       | grep -E 'warning:|error:' | sed 's/^[^ ]*: //' | sort | uniq -c) || true
  done
} > "$VMBUILD/cwarn-$variant.log"
cat "$VMBUILD/cwarn-$variant.log"
echo "== installed: $prefix ($("$prefix/bin/rocq" --version | head -1))"
