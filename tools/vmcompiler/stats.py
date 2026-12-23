#!/usr/bin/env python3
"""Sum the files written by VMC_COMPILER_STATS (one line per Rocq process,
tools/vmcompiler/vmcglue.ml).

Usage: stats.py FILE...

For each file: the number of terms each compiler compiled, the reasons for
which the extracted compiler did not compile the others, and, for the runs in
check mode, the CPU time and the allocated memory of each compiler on the
terms both compiled, the part of the time spent in the extracted code itself
(the rest is the glue), the term on which the extracted compiler took
longest, and the largest peak heap of a process.
"""
import sys
from collections import Counter


def summary(path):
    n = Counter()
    outside = Counter()
    worst = (0.0, 0.0)
    top = 0
    procs = 0
    prof = {}
    for k in ("bytegen", "maxlabel", "emit1", "finish", "list", "array", "emit", "labelarr", "labels", "assemble"):
        prof[k] = [0.0, 0.0]
    with open(path) as f:
        for line in f:
            procs += 1
            for field in line.rstrip("\n").split("\t"):
                key, _, rest = field.partition(" ")
                v = rest.split(" ")
                if key in ("model", "stock"):
                    n[key] += int(v[0])
                elif key == "time":
                    n["t_model"] += float(v[0])
                    n["t_stock"] += float(v[1])
                elif key == "core":
                    n["t_core"] += float(v[0])
                elif key == "split":
                    n["t_bytegen"] += float(v[0])
                    n["t_tomem"] += float(v[1])
                    n["t_slots"] += float(v[2])
                elif key == "alloc":
                    n["a_model"] += float(v[0])
                    n["a_stock"] += float(v[1])
                elif key == "worst":
                    w = (float(v[0]), float(v[1]))
                    if w[0] > worst[0]:
                        worst = w
                elif key == "top_heap":
                    top = max(top, int(v[0]))
                elif key == "profile":
                    for i in range(0, len(v) - 2, 3):
                        prof.setdefault(v[i], [0.0, 0.0])
                        prof[v[i]][0] += float(v[i + 1])
                        prof[v[i]][1] += float(v[i + 2])
                elif key == "outside":
                    outside[rest.partition(" ")[2]] += int(v[0])
    print("== %s (%d processes)" % (path, procs))
    print("terms: extracted compiler %d, Rocq's compiler %d" % (n["model"], n["stock"]))
    for why, k in outside.most_common():
        print("  outside the model: %6d %s" % (k, why))
    if n["t_stock"] > 0:
        print("CPU time on the terms both compile: extracted %.3f s (of which the extracted code %.3f s,"
              " the glue %.3f s), Rocq's %.3f s: %.1fx"
              % (n["t_model"], n["t_core"], n["t_model"] - n["t_core"], n["t_stock"],
                 n["t_model"] / n["t_stock"]))
        print("  the extracted code: Bytegen.compile %.3f s, the emitter %.3f s,"
              " conversion of the words %.3f s"
              % (n["t_bytegen"], n["t_tomem"], n["t_slots"]))
        print("allocated memory: extracted %.1f MB, Rocq's %.1f MB: %.1fx"
              % (n["a_model"] / 1e6, n["a_stock"] / 1e6, n["a_model"] / n["a_stock"]))
        print("slowest term for the extracted compiler: %.4f s (Rocq's: %.4f s)" % worst)
    if any(t for t, _ in prof.values()):
        print("profile of the extracted code (VMC_COMPILER_PROFILE; time, allocated):")
        for k, (t, a) in prof.items():
            print("  %-9s %8.3f s %10.1f MB" % (k, t, a / 1e6))
    print("largest peak heap of a process: %.1f MB" % (top / 1e6))


for p in sys.argv[1:]:
    summary(p)
