#!/usr/bin/env bash
# Memory cap for Rocq and RefinedC runs: a runaway proof is stopped instead of
# exhausting the machine (a 42 GB rocqworker once triggered the OOM killer).
#
#   scripts/memcap.sh COMMAND [ARG...]   run COMMAND under the cap
#   . scripts/memcap.sh                  cap the calling script and what it starts
#
# The cap is MEM_LIMIT_KB (default 20000000, about 20 GB), per process.
# - Where the system supports it (Linux), it is `ulimit -v`: a limit on virtual
#   memory, and the process that hits it fails with Out_of_memory.
# - Elsewhere (macOS refuses `ulimit -v`), a watchdog looks every
#   MEMCAP_INTERVAL seconds (default 2) at the resident memory of the command
#   and of the processes it started, and kills (SIGKILL) each one over the
#   cap, with a "memcap: killing ..." line on stderr. The command then fails
#   as "Killed"; rework the proof as for Out_of_memory.
MEM_LIMIT_KB="${MEM_LIMIT_KB:-20000000}"

_memcap_watch() {  # _memcap_watch PID: watch PID and its descendants while PID lives
  local root=$1 pid rss name
  while kill -0 "$root" 2>/dev/null; do
    ps -axo pid=,ppid=,rss=,comm= | awk -v root="$root" -v lim="$MEM_LIMIT_KB" '
      { ppid[$1] = $2; rss[$1] = $3; name[$1] = $4 }
      END {
        for (p in ppid) {
          q = p; n = 0
          while (q != root && (q in ppid) && q > 1 && n++ < 64) q = ppid[q]
          if (q == root && rss[p] + 0 > lim + 0) print p, rss[p], name[p]
        }
      }' |
    while read -r pid rss name; do
      echo "memcap: killing $name (pid $pid): $rss KB resident, over the cap of $MEM_LIMIT_KB KB" >&2
      kill -9 "$pid" 2>/dev/null
    done
    sleep "${MEMCAP_INTERVAL:-2}"
  done
}

if [ "${BASH_SOURCE[0]}" != "$0" ]; then
  # Sourced: cap the calling script ($$ is its pid, in a subshell too).
  if ! ulimit -v "$MEM_LIMIT_KB" 2>/dev/null; then
    _memcap_watch $$ > /dev/null &
    disown
  fi
else
  [ $# -gt 0 ] || { echo "usage: $0 COMMAND [ARG...]" >&2; exit 2; }
  if ! ulimit -v "$MEM_LIMIT_KB" 2>/dev/null; then
    # The command replaces this shell and keeps its pid, standard input and
    # exit status; the watchdog, started first, is one of its children.
    _memcap_watch $$ > /dev/null &
  fi
  exec "$@"
fi
