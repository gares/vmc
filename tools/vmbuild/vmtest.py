#!/usr/bin/env python3
"""Run the test-suite files of rocq/ (Rocq 9.3.1) on several Rocq installations and
compare them (scripts/vmtest.sh is the entry point).

Usage: vmtest.py --testsuite DIR --work DIR [--set vm|all] [-j N]
                 [--timeout S] NAME=ROCQ_PREFIX_OR_stock ...

For each installation NAME the test-suite is copied to WORK/ts-NAME (the
.vo files must not mix), prerequisite/*.v is compiled, then every selected
file is compiled as the test-suite's Makefile does
(rocq c -q -R prerequisite TestSuite <coq-prog-args of the file>).
Results: WORK/results-SET.tsv (file, expected, then per installation:
exit status, seconds) and WORK/logs-NAME/<file>.log (stdout+stderr).
A file passes if rocq c exits with 0 (failure/ files test errors with
Fail), except output/ files, which pass if their output, produced and
filtered as the Makefile does (-test-mode -async-proofs off, LANG=C, the
exit code appended if nonzero), is their .out file. The outputs of the installations are compared after removing
timings ("Finished transaction in ...", "(real: ...") .

Sets: vm  = success/vm_*.v and the files of success/, bugs/,
            bugs-nocoqchk/, output/, failure/ that use the VM (vm_compute,
            vm_cast, <:, native_compute: there is no native compiler in
            these builds, so it falls back to the VM), plus primitive/*/*.v
      all = every file of success/, bugs/, bugs-nocoqchk/, output/,
            failure/, primitive/*/.
"""
import argparse
import concurrent.futures as cf
import glob
import os
import re
import shlex
import shutil
import subprocess
import sys
import time

VM_RE = re.compile(r"vm_compute|vm_cast|<:|native_compute|VMcast")
DIRS = ["success", "bugs", "bugs-nocoqchk", "output", "failure"]


def select(ts, which):
    files = []
    for d in DIRS:
        for f in sorted(glob.glob(os.path.join(ts, d, "*.v"))):
            rel = os.path.relpath(f, ts)
            if which == "all" or os.path.basename(f).startswith("vm_") or \
               VM_RE.search(open(f, errors="replace").read()):
                files.append(rel)
    files += sorted(os.path.relpath(f, ts) for f in glob.glob(os.path.join(ts, "primitive", "*", "*.v")))
    return files


def prog_args(path):
    # as the Makefile's get_coq_prog_args (first match, shell words)
    for line in open(path, errors="replace"):
        m = re.search(r"coq-prog-args:\s*\(([^)]*)\)", line)
        if m:
            return shlex.split(m.group(1))
    return []


def rocq_cmd(prefix):
    return ["rocq"] if prefix == "stock" else [os.path.join(prefix, "bin", "rocq")]


def rocq_env(prefix):
    env = dict(os.environ)
    if prefix != "stock":
        # plugins and the worker binary are found through findlib
        env["OCAMLPATH"] = os.path.join(prefix, "lib")
    return env


OUT_DROP = re.compile(r"Welcome to Rocq|\[Loading ML file|Skipping rcfile loading|^<W>")


def compile_one(prefix, tsdir, rel, timeout):
    interactive = ["-test-mode", "-async-proofs", "off"] if rel.startswith("output/") else []
    cmd = rocq_cmd(prefix) + ["c", "-q", "-R", "prerequisite", "TestSuite"] + interactive + \
        [rel] + prog_args(os.path.join(tsdir, rel))
    env = rocq_env(prefix)
    if interactive:
        env.update(LC_CTYPE="C", LANG="C")
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=tsdir, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout)
        status, out = p.returncode, p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as e:
        status, out = "timeout", (e.stdout or b"").decode(errors="replace")
    secs = time.monotonic() - t0
    if interactive and status != "timeout":
        if status != 0:
            out += "\ncoqc exited with code %s\n" % status
        out = "".join(l for l in out.splitlines(True) if not OUT_DROP.search(l))
        expected = open(os.path.join(tsdir, rel[:-2] + ".out"), errors="replace").read()
        status = 0 if out.replace("\r", "") == expected.replace("\r", "") else "out-diff"
    return status, secs, out


def prepare(name, prefix, src_ts, work, timeout):
    tsdir = os.path.join(work, "ts-" + name)
    if os.path.isdir(tsdir):
        shutil.rmtree(tsdir)
    shutil.copytree(src_ts, tsdir, symlinks=True)
    todo = sorted(os.path.relpath(f, tsdir) for f in glob.glob(os.path.join(tsdir, "prerequisite", "*.v")))
    for _ in range(4):  # prerequisites may depend on each other
        failed = [f for f in todo if compile_one(prefix, tsdir, f, timeout)[0] != 0]
        if not failed or len(failed) == len(todo):
            todo = failed
            break
        todo = failed
    if todo:
        print("%s: prerequisites not compiled: %s" % (name, " ".join(todo)), file=sys.stderr)
    return tsdir


TIMING = re.compile(r"Finished transaction in.*|\(real: [^)]*\)|[0-9.]+ secs \([^)]*\)")


def normalise(out, paths):
    for p, tag in paths:
        out = out.replace(p, tag)
    return TIMING.sub("<time>", out)


def where(prefix):
    p = subprocess.run(rocq_cmd(prefix) + ["-where"], env=rocq_env(prefix),
                       stdout=subprocess.PIPE, check=True)
    return p.stdout.decode().strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--testsuite", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--set", choices=["vm", "all"], default="vm")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--no-prepare", action="store_true")
    ap.add_argument("rocqs", nargs="+")
    a = ap.parse_args()

    rocqs = [r.split("=", 1) for r in a.rocqs]
    os.makedirs(a.work, exist_ok=True)
    files = select(a.testsuite, a.set)
    print("%d files (set %s)" % (len(files), a.set))
    res = {}
    for name, prefix in rocqs:
        tsdir = os.path.join(a.work, "ts-" + name)
        if not a.no_prepare:
            tsdir = prepare(name, prefix, a.testsuite, a.work, a.timeout)
        logdir = os.path.join(a.work, "logs-" + name)
        t0 = time.monotonic()
        with cf.ThreadPoolExecutor(a.j) as ex:
            futs = {f: ex.submit(compile_one, prefix, tsdir, f, a.timeout) for f in files}
            for f, fu in futs.items():
                st, secs, out = fu.result()
                res[(name, f)] = (st, secs, out)
                lp = os.path.join(logdir, f + ".log")
                os.makedirs(os.path.dirname(lp), exist_ok=True)
                open(lp, "w").write(out)
        print("%s: %d files in %.0f s" % (name, len(files), time.monotonic() - t0))

    names = [n for n, _ in rocqs]
    # paths that differ between the installations, for the output comparison
    paths = {n: [(os.path.join(a.work, "ts-" + n), "<TS>"), (where(p), "<COQLIB>")] +
             ([] if p == "stock" else [(p, "<PREFIX>")]) for n, p in rocqs}
    tsv = os.path.join(a.work, "results-%s.tsv" % a.set)
    summary = {n: [0, 0] for n in names}
    diffs = []
    with open(tsv, "w") as fh:
        fh.write("file\texpected\t" + "\t".join("%s_status\t%s_secs" % (n, n) for n in names) + "\tsame_output\n")
        for f in files:
            row = [f, "out" if f.startswith("output/") else "ok"]
            verdicts = []
            for n in names:
                st, secs, _ = res[(n, f)]
                ok = st == 0
                summary[n][0 if ok else 1] += 1
                verdicts.append(ok)
                row += [str(st), "%.2f" % secs]
            outs = {normalise(res[(n, f)][2], paths[n]) for n in names}
            same = len(outs) == 1
            row.append("yes" if same else "no")
            fh.write("\t".join(row) + "\n")
            if len(set(verdicts)) > 1 or not same:
                diffs.append((f, [res[(n, f)][0] for n in names], same))
    for n in names:
        print("%-8s pass %4d  fail %4d" % (n, summary[n][0], summary[n][1]))
    for n in names:
        fails = [f for f in files if res[(n, f)][0] != 0]
        if fails:
            print("%s failures: %s" % (n, " ".join(fails)))
    print("differences between %s (status, same output):" % "/".join(names))
    for f, sts, same in diffs:
        print("  %s  %s  %s" % (f, " ".join(map(str, sts)), "same output" if same else "OUTPUT DIFFERS"))
    if not diffs:
        print("  none")
    print("results: " + tsv)


if __name__ == "__main__":
    main()
