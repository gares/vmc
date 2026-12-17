#!/usr/bin/env python3
"""Time the compilation of the Four Color Theorem on several Rocq installations
(scripts/vmbench-fourcolor.sh is the entry point).

Usage: fcbench.py [-n RUNS] [-j JOBS] --src DIR --switch DIR --work DIR -- NAME=ROCQ_PREFIX...

DIR given to --src is the source tree of the coq-fourcolor package. Every .v file
of theories/reals and theories/proof is compiled with "rocq c", once per run and
per installation. Each file is compiled against the copy of the library already
installed in the opam switch (--switch), so the files are independent and can
be compiled in any order and in parallel (-j). The output goes to --work, never
to the switch.

Every installation uses its own Corelib (-coqlib PREFIX/lib/coq) and the
switch's Stdlib, MathComp and Four Color .vo files and plugins (elpi,
micromega). The -coqlib matters: "rocq c" runs the rocqworker program found
next to the coqlib, and that program contains the VM; with the switch's coqlib
every installation would run the switch's interpreter. This is sound because the
installations of scripts/vmbuild.sh are built from the same Rocq sources as the
switch's Rocq and differ from it only in the C code of the VM interpreter
(kernel/byterun), which no .vo or plugin depends on.

The time of a file is the CPU time (user + system) of its "rocq c" process,
which parallel jobs disturb less than the wall-clock time. The time of a run is
the sum over the files, i.e. the time of a sequential build of the library. The
report gives, for each installation, the median over the runs of the total and
of the files that run the VM (the job*.v files: CheckReducible proves each
configuration reducible with "exact <: isT", a vm_cast).
"""
import argparse
import concurrent.futures
import glob
import os
import statistics
import subprocess
import sys


def files_of(src):
    out = []
    for sub in ("reals", "proof"):
        for f in sorted(glob.glob(os.path.join(src, "theories", sub, "*.v"))):
            name = os.path.splitext(os.path.basename(f))[0]
            out.append((f, "fourcolor.%s.%s" % (sub, name)))
    if not out:
        sys.exit("no .v files under %s/theories" % src)
    return out


def env_of(prefix, switch):
    env = dict(os.environ)
    # The installation's own rocq-runtime first, then the switch's plugins.
    env["OCAMLPATH"] = os.path.join(prefix, "lib") + os.pathsep + os.path.join(switch, "lib")
    env["ROCQPATH"] = os.path.join(switch, "lib", "coq", "user-contrib")
    return env


def compile_one(task):
    prefix, switch, src, logical, outdir = task
    # rocq c wants the .vo named as the .v: one directory per library part.
    outdir = os.path.join(outdir, logical.split(".")[1])
    os.makedirs(outdir, exist_ok=True)
    base = os.path.splitext(os.path.basename(src))[0]
    vo = os.path.join(outdir, base + ".vo")
    cmd = [os.path.join(prefix, "bin", "rocq"), "c", "-q",
           "-coqlib", os.path.join(prefix, "lib", "coq"),
           "-w", "-all", "-top", logical, "-o", vo, src]
    p = subprocess.Popen(cmd, cwd=outdir, env=env_of(prefix, switch),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.read().decode(errors="replace")
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode != 0:
        raise RuntimeError("%s failed (exit %d):\n%s\n%s" % (logical, p.returncode, " ".join(cmd), out))
    os.remove(vo)
    for ext in (".glob", ".vos", ".vok"):
        try:
            os.remove(os.path.join(outdir, base + ext))
        except FileNotFoundError:
            pass
    return ru.ru_utime + ru.ru_stime


def main():
    argv = sys.argv[1:]
    if "--" not in argv:
        sys.exit(__doc__.split("\n\n")[1])
    k = argv.index("--")
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=3)
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--src", required=True)
    ap.add_argument("--switch", required=True)
    ap.add_argument("--work", required=True)
    a = ap.parse_args(argv[:k])
    rocqs = [r.split("=", 1) for r in argv[k + 1:]]
    files = files_of(a.src)
    # Run r of every installation before run r+1; inside a run, the files of
    # the installations are interleaved, so that a parallel job of one
    # installation competes with the jobs of the others alike.
    tasks = []
    for r in range(a.n):
        for f, logical in files:
            for name, prefix in rocqs:
                tasks.append(((r, name, logical),
                              (prefix, a.switch, f, logical, os.path.join(a.work, name))))
    times = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.j) as ex:
        futs = {ex.submit(compile_one, t): key for key, t in tasks}
        done = 0
        for fut in concurrent.futures.as_completed(futs):
            times[futs[fut]] = fut.result()
            done += 1
            if done % 50 == 0 or done == len(tasks):
                print("%d/%d files compiled" % (done, len(tasks)), file=sys.stderr, flush=True)
    names = [n for n, _ in rocqs]
    vm = [l for _, l in files if l.startswith("fourcolor.proof.job")]

    def total(name, r, subset):
        return sum(times[(r, name, l)] for l in subset)

    allf = [l for _, l in files]
    print("Four Color Theorem: %d files (%d run the VM), CPU seconds, median of %d runs; ratio to %s"
          % (len(allf), len(vm), a.n, names[0]))
    print("%-14s%22s%22s" % ("build", "all files", "VM files (job*.v)"))
    ref_all = statistics.median(total(names[0], r, allf) for r in range(a.n))
    ref_vm = statistics.median(total(names[0], r, vm) for r in range(a.n))
    for n in names:
        t_all = statistics.median(total(n, r, allf) for r in range(a.n))
        t_vm = statistics.median(total(n, r, vm) for r in range(a.n))
        print("%-14s%14.1f (%4.2fx)%14.1f (%4.2fx)" % (n, t_all, t_all / ref_all, t_vm, t_vm / ref_vm))
    print("all runs: " + "; ".join(
        "%s: %s / %s" % (n, " ".join("%.1f" % total(n, r, allf) for r in range(a.n)),
                         " ".join("%.1f" % total(n, r, vm) for r in range(a.n))) for n in names))


if __name__ == "__main__":
    main()
