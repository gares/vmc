#!/usr/bin/env python3
"""Time vm_compute workloads on several Rocq installations
(scripts/vmbench.sh is the entry point).

Usage: vmbench.py [-n RUNS] --work DIR FILE.v... -- NAME=ROCQ_PREFIX_OR_stock...

Each FILE.v has one "Time Eval vm_compute in ..." command; it is compiled
RUNS times per installation, the installations interleaved (run r of every
installation before run r+1), with the same flags (rocq c -q). The time
reported is the median of the "Finished transaction in X secs" times (wall
clock of the command, i.e. compilation to bytecode, execution and readback).
The printed results must be the same for every installation.
"""
import argparse
import os
import re
import statistics
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmtest import rocq_cmd, rocq_env  # noqa: E402

FIN = re.compile(r"Finished transaction in ([0-9.]+) secs \(([0-9.]+)u,([0-9.]+)s\)")


def main():
    argv = sys.argv[1:]
    if "--" not in argv:
        sys.exit("usage: vmbench.py [-n RUNS] --work DIR FILE.v... -- NAME=PREFIX...")
    k = argv.index("--")
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=5)
    ap.add_argument("--work", required=True)
    ap.add_argument("files", nargs="+")
    a = ap.parse_args(argv[:k])
    rocqs = [r.split("=", 1) for r in argv[k + 1:]]
    os.makedirs(a.work, exist_ok=True)
    times = {}
    walls = {}  # the whole rocq c run (also compiles the constants)
    results = {}
    for f in a.files:
        base = os.path.basename(f)
        for r in range(a.n):
            for name, prefix in rocqs:
                d = os.path.join(a.work, name)
                os.makedirs(d, exist_ok=True)
                with open(f) as src, open(os.path.join(d, base), "w") as dst:
                    dst.write(src.read())
                t0 = time.monotonic()
                p = subprocess.run(rocq_cmd(prefix) + ["c", "-q", base], cwd=d, env=rocq_env(prefix),
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                walls.setdefault((base, name), []).append(time.monotonic() - t0)
                out = p.stdout.decode(errors="replace")
                m = FIN.search(out)
                if p.returncode != 0 or not m:
                    sys.exit("%s on %s failed:\n%s" % (base, name, out))
                times.setdefault((base, name), []).append(float(m.group(1)))
                results.setdefault(base, {})[name] = FIN.sub("", out).strip()
        res = set(results[base].values())
        if len(res) != 1:
            sys.exit("%s: different results: %r" % (base, results[base]))
    names = [n for n, _ in rocqs]
    print("median of %d runs, seconds (Time Eval vm_compute; ratio to %s)" % (a.n, names[0]))
    print("%-16s" % "file" + "".join("%18s" % n for n in names))
    for f in a.files:
        base = os.path.basename(f)
        ref = statistics.median(times[(base, names[0])])
        row = "%-16s" % base
        for n in names:
            med = statistics.median(times[(base, n)])
            row += "%10.3f (%4.2fx)" % (med, med / ref)
        print(row)
    print("median of %d runs, seconds (the whole rocq c run, wall clock; ratio to %s)" % (a.n, names[0]))
    print("%-16s" % "file" + "".join("%18s" % n for n in names))
    for f in a.files:
        base = os.path.basename(f)
        ref = statistics.median(walls[(base, names[0])])
        row = "%-16s" % base
        for n in names:
            med = statistics.median(walls[(base, n)])
            row += "%10.3f (%4.2fx)" % (med, med / ref)
        print(row)
    print("all runs: " + "; ".join("%s/%s: %s" % (b, n, " ".join("%.3f" % t for t in ts))
                                    for (b, n), ts in sorted(times.items())))


if __name__ == "__main__":
    main()
