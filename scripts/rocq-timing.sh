#!/usr/bin/env bash
# Recompiles Rocq files with per-sentence timing and prints a WARNING for every
# sentence (proof step or command) that takes more than $WARN_SECS seconds
# (default 2). RefinedC's generated proofs (c/src/proofs/**) run the automation
# over a whole C function in one sentence, so for them the threshold is
# $RC_WARN_SECS (default 10), plus a WARNING when the whole file (one C
# function) takes more than $RC_FILE_SECS seconds (default 120).
# Every command is stopped after $TIMEOUT_SECS seconds (default 180).
#
# Usage: scripts/rocq-timing.sh FILE.v...   (paths relative to the repository root)
# Exit status: 1 if a file fails to compile (including a timeout), else 0.
set -uo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# Memory cap (CLAUDE.md): a runaway proof fails with Out_of_memory instead of
# exhausting the machine (a 42 GB rocqworker once triggered the OOM killer).
MEM_LIMIT_KB="${MEM_LIMIT_KB:-20000000}"   # about 20 GB of virtual memory
. "$repo/scripts/memcap.sh"   # ulimit -v, or a watchdog where it is refused (macOS)
cd "$repo"
# The opam switch lives in the main checkout; in a git worktree (e.g. an
# agent's under .claude/worktrees/) use the main checkout's switch, unless the
# worktree has its own.
main_repo="$(cd "$(git -C "$repo" rev-parse --git-common-dir)/.." && pwd)"
export OPAMSWITCH="$main_repo"
[ ! -d "$repo/_opam" ] || export OPAMSWITCH="$repo"
WARN_SECS="${WARN_SECS:-2}"
RC_WARN_SECS="${RC_WARN_SECS:-10}"
RC_FILE_SECS="${RC_FILE_SECS:-120}"
TIMEOUT_SECS="${TIMEOUT_SECS:-180}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

status=0
for f in "$@"; do
  # The flags dune passes to rocq for this file (this also builds its dependencies).
  args="$(opam exec -- dune rocq top --root "$repo" --toplevel=echo "$f" 2>"$tmp/dune.err")" || {
    cat "$tmp/dune.err"; status=1; continue; }
  read -r -a argv <<<"$args"
  # Replace -topfile PATH by compiling PATH itself, with timing, into a scratch .vo.
  src=""; cmd=()
  for ((i = 0; i < ${#argv[@]}; i++)); do
    if [ "${argv[$i]}" = "-topfile" ]; then src="${argv[$((i + 1))]}"; i=$((i + 1))
    elif [ "${argv[$i]}" = "-set" ]; then
      # dune echoes "-set Default Timeout=180" unquoted: skip up to the word with
      # "="; the timeout is passed again below.
      while [ $((i + 1)) -lt ${#argv[@]} ]; do
        i=$((i + 1)); [[ "${argv[$i]}" == *=* ]] && break
      done
    else cmd+=("${argv[$i]}"); fi
  done
  [ -n "$src" ] || src="$repo/_build/default/$f"
  if ! opam exec -- rocq c "${cmd[@]}" -set "Default Timeout=$TIMEOUT_SECS" \
       -time-file "$tmp/time" -o "$tmp/$(basename "${src%.v}").vo" "$src"; then
    echo "FAILED $f"; status=1
  fi
  # Lines look like: Chars 120 - 135 [tactic~...] 2.345 secs (2.3u,0.01s)
  case "$f" in
    c/src/proofs/*|*/c/src/proofs/*) w="$RC_WARN_SECS"; total="$RC_FILE_SECS" ;;
    *) w="$WARN_SECS"; total="" ;;
  esac
  gawk -v f="$f" -v w="$w" -v total="$total" '
    match($0, /^Chars ([0-9]+) - ([0-9]+) \[(.*)\] ([0-9.]+) secs/, m) {
      sum += m[4]
      if (m[4] + 0 > w)
        printf "WARNING %s:chars %s-%s took %.2fs: %s\n", f, m[1], m[2], m[4], substr(m[3], 1, 80) }
    END { if (total != "" && sum > total + 0)
            printf "WARNING %s: whole file took %.2fs (over %ss)\n", f, sum, total }' \
    "$tmp/time" 2>/dev/null
  rm -f "$tmp/time"
done
exit $status
