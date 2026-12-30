#!/usr/bin/env bash
# Print Assumptions audit of the main theorems: `Print Assumptions` must show
# only the trusted base.
#
# Runs `Print Assumptions` on every main theorem against the current dune build
# (`dune build --root .` first) and checks that every axiom is in the allowed
# set: MetaRocq's base (the guard checker and its correctness, functional
# extensionality) and the axioms of Rocq's primitive types (int63, float,
# string). Exits 1 and lists the offending axioms otherwise.
#
# Usage: scripts/assumptions.sh [-v]     (-v: also print every axiom found)
# Environment: MEM_LIMIT_KB (default 20000000), TIMEOUT_SECS (default 900, for
# the whole run; each command stops after 180 s).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
common=$(git -C "$root" rev-parse --path-format=absolute --git-common-dir)
switch=$(dirname "$common")            # the main checkout holds the opam switch,
[ ! -d "$root/_opam" ] || switch=$root # unless this git worktree has its own
build="$root/_build/default/theories"
verbose=0; [ "${1:-}" = -v ] && verbose=1

# Module : theorem, one per line.
theorems='
Main.Slice            slice_theorem_co
Main.Slice            slice_theorem_full
Main.SliceSafe        vm_safe_full_compiled
Main.SliceSafe        vm_safe_full_compiled_pa
Main.SliceSafe        vm_safe_full_compiled_nolink_pa
Main.SliceSafe        vm_safe_pi_compiled
Main.Main             side_pre
Main.Main             side_pre_pa
Main.Main             side_pre_pi
Main.VmSafe           vm_ran_safe_open
Main.VmSafe           vm_ran_safe
Main.VmSafe           vm_safe_check_open
Main.VmSafe           vm_safe_check
Main.VmSafeConv       vm_conv_safe_open
Main.VmSafeConv       vm_conv_safe_check_open
Main.VmSafeConv       vm_conv_safe_check
Main.Main             vm_conv_sound
Main.HaltingTyped     vm_conv_sound_m_halting_typed
Main.MainL3           vm_conv_sound_l3
Main.MainL3Typed      vm_conv_sound_l3_typed'"'"'
Main.MainL3Typed      vm_conv_sound_l3_types
Main.Top              vm_conv_sound
Main.Top              vm_conv_sound_same_type
Test.TopApplicable    Ring.ring_sound
Test.TopApplicable    Fix.fix_sound
Test.TopApplicable    FourColor.cf001_sound
Test.TypesApplicable  types_sound
Test.TypesApplicable  types_not_conv
Test.SafeApplicable   Ring.safe1
Test.SafeApplicable   Ring.safe2
Test.SafeApplicable   Fix.safe1
Test.SafeApplicable   Fix.safe2
Test.SafeApplicable   FourColor.safe1
Test.SafeApplicable   FourColor.safe2
Test.SafeApplicable   Types.safe1
Test.SafeApplicable   Types.safe2
Test.UnivApplicable   Univ.val_sound
Test.UnivApplicable   Univ.A_sound
Test.UnivApplicable   Univ.T_sound
Test.UnivVarApplicable UnivVar.A_sound
Test.UnivVarApplicable UnivVar.T_sound
Test.SafeApplicable   Univ.safe_v
Test.SafeApplicable   Univ.safe_4
Test.SafeApplicable   Univ.safe_A
Test.SafeApplicable   Univ.safe_T
Test.SafeApplicable   Univ.safe_W
Test.PolyIndApplicable PolyInd.val_sound
Test.PolyIndApplicable PolyInd.partial_sound
Test.PolyIndApplicable PolyInd.I_sound
Test.PolyIndApplicable PolyInd.PL_sound
Test.SafeApplicable   PolyInd.safe_v
Test.SafeApplicable   PolyInd.safe_2
Test.SafeApplicable   PolyInd.safe_I
Test.SafeApplicable   PolyInd.safe_I'"'"'
Test.SafeApplicable   PolyInd.safe_S
Test.SafeApplicable   PolyInd.safe_PL
Test.SafeApplicable   PolyInd.safe_fI
Test.SafeApplicable   PolyInd.safe_fPL
Test.ReentrySafeApplicable Fix.reentries_safe
Test.ReentrySafeApplicable Types.reentries_safe
Test.ReentrySafeApplicable PolyInd.partial_reentries_safe
Test.ParraySound      Arrays.b12_sound
Test.ParraySound      Arrays.b13_sound
Test.ParraySound      Arrays.safe_b1
Test.ParraySound      Arrays.safe_b2
Test.ParraySound      Arrays.safe_b3
Test.ParraySound      Arrays.b12_reentries_safe
Test.ParraySound      Arrays.b13_reentries_safe
Test.ParrayOpsSound   Ops.blob_sound
Test.ParrayOpsSound   Ops.get_sound
Test.ParrayOpsSound   Ops.set_sound
Test.ParrayOpsSound   Ops.make_sound
Test.ParrayOpsSound   Ops.length_sound
Test.ParrayOpsSound   Ops.default_sound
Test.ParrayOpsSound   Ops.ran_stuck
Test.ParrayOpsSound   Ops.safe_blob
Test.ParrayOpsSound   Ops.safe_get
Test.ParrayOpsSound   Ops.safe_set
Test.ParrayOpsSound   Ops.safe_make
Test.ParrayOpsSound   Ops.safe_length
Test.ParrayOpsSound   Ops.safe_default
Test.ParrayOpsSound   Ops.safe_stuck
Test.ParrayOpsSound   Ops.exec_blob
Test.ParrayOpsSound   Ops.exec_mk
'

# Allowed axioms (extended regexps on the fully qualified name).
allowed='^(FunctionalExtensionality\.functional_extensionality_dep|PCUICTyping\.guard_checking|PCUICGuardCondition\.guard_checking_correct|Prim(Int63|Float|String|StringAxioms|Array)\.[A-Za-z0-9_]+|(Uint63Axioms|Sint63Axioms)\.[A-Za-z0-9_]+|FloatAxioms\.[A-Za-z0-9_]+|SpecFloat\.[A-Za-z0-9_]+|PrimOps\.diveucl_21_ge)$'

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
{
  echo "$theorems" | awk 'NF {print $1}' | sort -u | sed 's/^/From VMC Require /; s/$/./'
  echo "$theorems" | awk 'NF {printf "Print Assumptions VMC.%s.%s.\n", $1, $2}'
} > "$tmp/Audit.v"

# Rocq's timeout counts wall-clock time: on macOS keep the system from idling.
awake=; command -v caffeinate >/dev/null && awake="caffeinate -i"
(cd "$tmp" && . "$here/memcap.sh" &&
  $awake timeout "${TIMEOUT_SECS:-900}" opam exec --switch="$switch" -- \
    rocq c -set "Default Timeout=180" -R "$build" VMC Audit.v) > "$tmp/out" 2>&1 || {
  echo "assumptions: rocq failed:"; cat "$tmp/out"; exit 2; }

# Axiom names: lines "Name : type" at column 0; "Closed under the global context"
# for theorems without axioms.
grep -E '^[A-Za-z_][A-Za-z0-9_.'"'"']* :' "$tmp/out" | sed 's/ :.*//' | sort -u > "$tmp/axioms"
[ "$verbose" = 1 ] && { echo "Axioms used by the main theorems:"; sed 's/^/  /' "$tmp/axioms"; }
bad=$(grep -Ev "$allowed" "$tmp/axioms" || true)
n=$(echo "$theorems" | awk 'NF' | wc -l)
if [ -n "$bad" ]; then
  echo "assumptions: axioms outside the trusted base:"; echo "$bad" | sed 's/^/  /'; exit 1
fi
echo "assumptions: ok ($n theorems, $(wc -l < "$tmp/axioms") axioms, all in the trusted base)"
