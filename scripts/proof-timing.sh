#!/usr/bin/env bash
# CPU time of checking the proofs, per file, for the cost report
# (scripts/cost-report.sh). Compiles every .v of theories/ and RefinedC's
# generated proofs c/src/proofs/** with per-sentence timing (the method of
# scripts/rocq-timing.sh: the flags dune would pass, `rocq c -time-file`),
# under the 20 GB memory cap and the 180 s per-command limit, and measures the
# user+sys CPU of each compilation with /usr/bin/time. `dune rocq top` builds
# each file's dependencies first (not timed), so every file is timed once, on
# its own (no parallelism inside a file).
#
# Writes a TSV (default logs/proof-timing/<date>.tsv) with one row per file:
#   file  cpu_s  user_s  sys_s  wall_s  max_rss_mb  status  slowest_s  slowest_sentence
# status is ok, failed or frontend (a `refinedc check --no-build --no-locs` run of a C
# file: RefinedC's front end, which regenerates c/src/proofs/<file>/ without
# checking it; only with --frontend; the files it rewrites are put back as
# they were).
#
# The whole run holds the shared lock (CLAUDE.md: heavy runs take turns
# through flock), so it waits until no other heavy run is going.
#
# Usage: scripts/proof-timing.sh [--lock FILE] [--out FILE] [--frontend]
#                                [--files FILE.v...]
#   --files      time only these files (paths relative to the repository root)
#   --frontend   also time `refinedc check --no-build` of every c/src/*.c
#   --lock FILE  the lock file shared by all agents (default $VMC_LOCK, else
#                ${TMPDIR:-/tmp}/vmc-rc.lock)
#   --out FILE   output TSV (default logs/proof-timing/<date>.tsv)
# Exit status: 1 if a file fails to compile, else 0.
set -uo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
lock="${VMC_LOCK:-${TMPDIR:-/tmp}/vmc-rc.lock}"
out=""; frontend=0; files=()
while [ $# -gt 0 ]; do
  case "$1" in
    --lock) lock="$2"; shift 2 ;;
    --out) out="$2"; shift 2 ;;
    --frontend) frontend=1; shift ;;
    --files) shift; files=("$@"); [ ${#files[@]} -gt 0 ] || { echo "--files needs files" >&2; exit 2; }; break ;;
    -h|--help) sed -n '2,/^set /p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done
# Hold the lock for the whole run: re-execute under flock.
if [ -z "${VMC_PROOF_TIMING_LOCKED:-}" ]; then
  export VMC_PROOF_TIMING_LOCKED=1
  args=(--lock "$lock"); [ -n "$out" ] && args+=(--out "$out")
  [ $frontend = 1 ] && args+=(--frontend)
  [ ${#files[@]} -gt 0 ] && args+=(--files "${files[@]}")
  echo "proof-timing: waiting for the lock $lock" >&2
  exec flock "$lock" "$0" "${args[@]}"
fi

MEM_LIMIT_KB="${MEM_LIMIT_KB:-20000000}"   # about 20 GB of virtual memory (CLAUDE.md)
. "$repo/scripts/memcap.sh"   # ulimit -v, or a watchdog where it is refused (macOS)
TIMEOUT_SECS="${TIMEOUT_SECS:-180}"
# GNU time (-f): /usr/bin/time on Linux, gtime (Homebrew's gnu-time) on macOS.
gnu_time=$(command -v gtime || echo /usr/bin/time)
cd "$repo"
# The opam switch lives in the main checkout (also from a git worktree).
main_repo="$(cd "$(git -C "$repo" rev-parse --git-common-dir)/.." && pwd)"
eval "$(opam env --switch="$main_repo" --set-switch)"

[ -n "$out" ] || out="logs/proof-timing/$(date +%F).tsv"
mkdir -p "$(dirname "$out")"
if [ ${#files[@]} -eq 0 ]; then
  mapfile -t files < <(git ls-files 'theories/*.v' 'c/src/proofs/*.v' | sort)
fi
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

{
  printf '# proof-timing %s commit %s host-cpus %s files %s\n' \
    "$(date -Iseconds)" "$(git rev-parse --short HEAD)" "$(nproc)" "${#files[@]}"
  printf 'file\tcpu_s\tuser_s\tsys_s\twall_s\tmax_rss_mb\tstatus\tslowest_s\tslowest_sentence\n'
} > "$out"

# One row; $1 file, $2 status, $3 /usr/bin/time output, $4 time-file (or empty).
row() {
  local f="$1" st="$2" rus="$3" tf="$4" u s e m slow
  read -r u s e m < <(tail -1 "$rus")
  slow=$(gawk 'match($0, /^Chars ([0-9]+) - ([0-9]+) \[(.*)\] ([0-9.]+) secs/, a) {
           if (a[4] + 0 > best + 0) { best = a[4]; txt = "chars " a[1] "-" a[2] ": " substr(a[3], 1, 80) } }
         END { gsub(/\t/, " ", txt); gsub(/~/, " ", txt); printf "%s\t%s", (best == "" ? 0 : best), txt }' "${tf:-/dev/null}" 2>/dev/null)
  printf '%s\t%.2f\t%.2f\t%.2f\t%.2f\t%.0f\t%s\t%s\n' "$f" "$(echo "$u + $s" | bc)" "$u" "$s" "$e" \
    "$(echo "$m / 1024" | bc)" "$st" "$slow" >> "$out"
}

status=0; n=0
for f in "${files[@]}"; do
  n=$((n + 1)); echo "proof-timing: [$n/${#files[@]}] $f" >&2
  # The flags dune passes to rocq for this file (as scripts/rocq-timing.sh).
  args="$(dune rocq top --root "$repo" --toplevel=echo "$f" 2>"$tmp/dune.err")" || {
    cat "$tmp/dune.err" >&2; printf '0 0 0 0\n' > "$tmp/rus"; row "$f" failed "$tmp/rus" ""; status=1; continue; }
  read -r -a argv <<<"$args"
  src=""; cmd=()
  for ((i = 0; i < ${#argv[@]}; i++)); do
    if [ "${argv[$i]}" = "-topfile" ]; then src="${argv[$((i + 1))]}"; i=$((i + 1))
    elif [ "${argv[$i]}" = "-set" ]; then
      while [ $((i + 1)) -lt ${#argv[@]} ]; do
        i=$((i + 1)); [[ "${argv[$i]}" == *=* ]] && break
      done
    else cmd+=("${argv[$i]}"); fi
  done
  [ -n "$src" ] || src="$repo/_build/default/$f"
  rm -f "$tmp/time"
  if "$gnu_time" -f '%U %S %e %M' -o "$tmp/rus" \
       rocq c "${cmd[@]}" -set "Default Timeout=$TIMEOUT_SECS" -time-file "$tmp/time" \
       -o "$tmp/$(basename "${src%.v}").vo" "$src" > "$tmp/out" 2>&1; then
    row "$f" ok "$tmp/rus" "$tmp/time"
  else
    tail -5 "$tmp/out" >&2; row "$f" failed "$tmp/rus" "$tmp/time"; status=1
  fi
done

if [ $frontend = 1 ]; then
  # The front end rewrites c/src/proofs/ (and may append to _CoqProject); its
  # output can differ in location info from the committed files, so put back
  # exactly what was there before (committed or not).
  cp -a c/src/proofs "$tmp/proofs.bak"; cp -a _CoqProject "$tmp/CoqProject.bak"
  for c in c/src/*.c; do
    echo "proof-timing: refinedc front end $c" >&2
    if "$gnu_time" -f '%U %S %e %M' -o "$tmp/rus" refinedc check --no-build --no-locs "$c" > "$tmp/out" 2>&1; then
      row "$c" frontend "$tmp/rus" ""
    else
      tail -5 "$tmp/out" >&2; row "$c" failed "$tmp/rus" ""; status=1
    fi
  done
  rm -rf c/src/proofs; cp -a "$tmp/proofs.bak" c/src/proofs; cp -a "$tmp/CoqProject.bak" _CoqProject
fi
echo "proof-timing: wrote $out" >&2
exit $status
