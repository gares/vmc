#!/usr/bin/env python3
"""Check the C rewrites of c/src/ against upstream and c/DISCREPANCIES.md.

Checks (PLAN.md, workstream F, "Rewrite check"):

 1. Format: every comment mentioning ORIG is exactly `/* ORIG: <code> */`.
 2. Upstream: the code of every ORIG comment occurs in the upstream sources
    (Rocq's kernel/byterun, OCaml's runtime headers), compared up to
    whitespace and C comments; `...` in the quoted code matches anything.
    An ORIG inside `step_<OP>` must occur in upstream's `Instruct(<OP>)`
    handler (following `/* Fallthrough */`).
 3. Bookkeeping: every ORIG comment is covered by a row of
    c/DISCREPANCIES.md whose quoted original contains it (or is contained in
    it) and whose `file:line(s)` lists the upstream occurrence, up to a small
    line window (drift inside the window is reported, beyond it is an error).
 4. Every quoted original (backtick span of the "Original" column) occurs in
    the upstream file(s) of its row, near the recorded lines; every recorded
    single line holds an occurrence of one of the row's quoted originals.

Rows of category `upstream-fix` (a later upstream bug fix applied on purpose,
the only rewrites that change behaviour) are checked in the same way, their
ORIG quoting the pinned upstream code, and are listed in the report (none
since the pin moved to Rocq 9.3.1, which contains the fixes).

Exit status 0 when everything passes (drift warnings allowed), 1 otherwise.

Usage: check_rewrites.py [--window N] [--verbose]
       REPO, ROCQ_SRC and OCAML_CAML_DIR can be set in the environment;
       scripts/check-rewrites.sh sets them.
"""

import argparse
import os
import re
import sys
from dataclasses import dataclass, field

WINDOW = 5

# ---------------------------------------------------------------------------
# Text utilities


def strip_comments(text):
    """Blank C comments and preprocessor conditionals (#if/#ifdef/#ifndef/
    #else/#elif/#endif lines), preserving offsets and newlines. ORIG comments
    quote the configuration that is built (no THREADED_CODE, no PC_REG), so
    the conditional lines themselves are not part of the quoted code."""
    def blank(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    text = re.sub(r"/\*.*?\*/", blank, text, flags=re.S)
    return re.sub(r"^[ \t]*#[ \t]*(?:if|ifdef|ifndef|else|elif|endif)\b[^\n]*", blank, text, flags=re.M)


def norm(s):
    return " ".join(s.split())


def pattern_regex(code):
    """Regex matching `code` up to whitespace and comments; `...` = anything."""
    code = norm(re.sub(r"/\*.*?\*/", " ", code, flags=re.S))
    parts = []
    for i, chunk in enumerate(code.split("...")):
        chars = [re.escape(c) for c in chunk if not c.isspace()]
        parts.append(r"\s*".join(chars))
    rx = r"\s*[\s\S]*?\s*".join(p for p in parts)
    if code[:1].isalnum() or code[:1] == "_":
        rx = r"(?<![\w])" + rx
    if code[-1:].isalnum() or code[-1:] == "_":
        rx = rx + r"(?![\w])"
    return re.compile(rx, re.S)


TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|\.\.\.|[A-Za-z_]\w*|\d\w*|->|\+\+|--'
                   r'|<<=?|>>=?|[<>=!+\-*/%&|^]=|&&|\|\||\S')


def tokens(code):
    return TOKEN.findall(re.sub(r"/\*.*?\*/", " ", code, flags=re.S))


def statement_like(code):
    """Quoted code that is a statement or definition (not a bare identifier or
    expression): these must be at the recorded location, and only these
    cover ORIG comments."""
    return any(c in code for c in ";={") or code.lstrip().startswith("#")


def tok_search(pat, toks):
    """Does the token list `pat` (with "..." wildcards) occur in `toks`?"""
    sep = "\x01"
    hay = sep + sep.join(toks) + sep
    rx = r"(?:[^\x01]*\x01)*?".join(
        "".join(re.escape(t) + sep for t in frag)
        for frag in split_wild(pat))
    return re.search(sep + rx, hay) is not None


def split_wild(toks):
    frags, cur = [], []
    for t in toks:
        if t == "...":
            frags.append(cur)
            cur = []
        else:
            cur.append(t)
    frags.append(cur)
    return frags


def line_of(text, offset):
    return text.count("\n", 0, offset) + 1


class Upstream:
    def __init__(self, path):
        self.path = path
        with open(path, encoding="utf-8", errors="replace") as f:
            self.text = f.read()
        self.stripped = strip_comments(self.text)
        self.nocomment = re.sub(r"/\*.*?\*/", lambda m: re.sub(r"[^\n]", " ", m.group(0)),
                                self.text, flags=re.S)
        self.lines = self.text.split("\n")

    def occurrences(self, code):
        """Line intervals (first, last) of the matches of `code`, in the code
        without comments and conditionals, or else without comments only."""
        rx = pattern_regex(code)
        for text in (self.stripped, self.nocomment):
            res = set()
            pos = 0
            while True:
                m = rx.search(text, pos)
                if not m:
                    break
                start, end = m.start(), m.end()
                while start < end and text[start].isspace():
                    start += 1
                while end > start and text[end - 1].isspace():
                    end -= 1
                res.add((line_of(text, start), line_of(text, max(start, end - 1))))
                pos = m.start() + 1
            if res:
                return sorted(res)
        return []

    def handler_region(self, op):
        """(first, last) line of `Instruct(op)` and its fallthroughs."""
        rx = re.compile(r"^\s*Instruct\(%s\)" % re.escape(op))
        start = None
        for i, l in enumerate(self.lines):
            if rx.match(l):
                start = i
                break
        if start is None:
            return None
        end = len(self.lines) - 1
        j = start + 1
        while j < len(self.lines):
            if re.match(r"^\s*Instruct\(", self.lines[j]):
                # fallthrough: a "Fallthrough" comment since the last Next/goto
                seg = "\n".join(self.lines[start:j])
                last = seg.split("Instruct(")[-1]
                if "fallthrough" in last.lower():
                    j += 1
                    continue
                end = j - 1
                break
            j += 1
        return (start + 1, end + 1)


# ---------------------------------------------------------------------------
# DISCREPANCIES.md


@dataclass
class Row:
    num: str
    lineno: int  # line in DISCREPANCIES.md
    location: str
    original: str
    category: str = ""
    files: list = field(default_factory=list)  # [(name, [(lo, hi)])]
    spans: list = field(default_factory=list)


def split_row(line):
    cells, cur, tick = [], "", False
    for c in line.strip()[1:]:
        if c == "`":
            tick = not tick
        if c == "|" and not tick:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += c
    return cells


def parse_location(loc):
    s = re.sub(r"`[^`]*`", " ", loc)
    while re.search(r"\([^()]*\)", s):
        s = re.sub(r"\([^()]*\)", " ", s)
    files = []
    for m in re.finditer(r"([\w./]+\.[ch])(?::\s*((?:\d+(?:\s*-\s*\d+)?\s*,?\s*)+))?", s):
        rngs = []
        if m.group(2):
            for r in m.group(2).split(","):
                r = r.strip()
                if not r:
                    continue
                if "-" in r:
                    lo, hi = r.split("-")
                    rngs.append((int(lo), int(hi)))
                else:
                    rngs.append((int(r), int(r)))
        files.append((m.group(1), rngs))
    return files


def parse_discrepancies(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    in_entries = False
    for i, l in enumerate(lines, 1):
        if l.startswith("## Entries"):
            in_entries = True
            continue
        if not in_entries or not l.startswith("|"):
            continue
        cells = split_row(l)
        if len(cells) < 6 or not re.match(r"^\d+$", cells[0]):
            continue
        r = Row(cells[0], i, cells[1], cells[2], cells[4])
        r.files = parse_location(cells[1])
        r.spans = [s for s in re.findall(r"`([^`]*)`", cells[2])]
        rows.append(r)
    return rows


# ---------------------------------------------------------------------------
# ORIG comments


@dataclass
class Orig:
    file: str
    line: int
    code: str
    func: str  # enclosing function, or ""


def find_origs(src_dir, report):
    origs = []
    for name in sorted(os.listdir(src_dir)):
        if not name.endswith((".c", ".h")):
            continue
        path = os.path.join(src_dir, name)
        with open(path, encoding="utf-8") as f:
            text = f.read()
        rel = os.path.relpath(path, REPO)
        # format check: any comment mentioning ORIG must be "/* ORIG: ... */"
        for m in re.finditer(r"/\*.*?\*/", text, re.S):
            c = m.group(0)
            if (re.search(r"\bORIG\s*:", c) or re.match(r"/\*\s*ORIG", c)) and not re.match(r"/\* ORIG: \S.*? \*/\Z", c, re.S):
                report.error("%s:%d: malformed ORIG comment %r (expected `/* ORIG: <code> */`)"
                             % (rel, line_of(text, m.start()), c))
        for m in re.finditer(r"/\* ORIG: (.*?) \*/", text, re.S):
            ln = line_of(text, m.start())
            # enclosing function: last definition header before the comment
            func = ""
            for fm in re.finditer(r"^\w[\w\s\*]*?\b(\w+)\s*\([^;{]*\)\s*\{", text[:m.start()], re.M):
                func = fm.group(1)
            origs.append(Orig(rel, ln, m.group(1), func))
    return origs


# ---------------------------------------------------------------------------


class Report:
    def __init__(self):
        self.errors, self.warnings, self.infos = [], [], []

    def error(self, s):
        self.errors.append(s)

    def warn(self, s):
        self.warnings.append(s)

    def info(self, s):
        self.infos.append(s)


def resolve(name):
    base = os.path.basename(name)
    if name.startswith("caml/") or base in ("mlvalues.h", "config.h", "gc.h", "memory.h",
                                            "alloc.h", "fail.h", "signals.h", "misc.h",
                                            "minor_gc.h", "domain_state.h"):
        return os.path.join(OCAML_CAML_DIR, base)
    return os.path.join(ROCQ_SRC, "kernel", "byterun", base)


UP = {}


def upstream(name):
    p = resolve(name)
    if p not in UP:
        UP[p] = Upstream(p) if os.path.exists(p) else None
    return UP[p]


def dist(occ, rngs):
    """Distance in lines between the interval `occ` and the recorded ranges."""
    if not rngs:
        return 0
    a, b = occ
    return min(max(0, lo - b, a - hi) for lo, hi in rngs)


def lstr(occ):
    return str(occ[0]) if occ[0] == occ[1] else "%d-%d" % occ


def text_matches(orig_code, span):
    """The row's quoted original `span` covers the ORIG code: one contains the
    other, token-wise, `...` matching any tokens."""
    if not statement_like(span):
        return False
    to, ts = tokens(orig_code), tokens(span)
    if not to or not ts:
        return False
    if tok_search(ts, to) or tok_search(to, ts):
        return True
    # the ORIG is a piece of one fragment of a span with "..."
    return any(frag and tok_search([t for t in to if t != "..."], frag) for frag in split_wild(ts))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--window", type=int, default=WINDOW)
    ap.add_argument("--verbose", "-v", action="store_true")
    args = ap.parse_args()
    rep = Report()

    for p in (ROCQ_SRC, OCAML_CAML_DIR):
        if not os.path.isdir(p):
            print("error: %s not found (run scripts/setup.sh)" % p)
            return 2

    rows = parse_discrepancies(os.path.join(REPO, "c", "DISCREPANCIES.md"))
    origs = find_origs(os.path.join(REPO, "c", "src"), rep)

    # --- 2./3. every ORIG matches upstream and is covered by a row
    covered_rows = set()
    for o in origs:
        where = "%s:%d" % (o.file, o.line)
        op = o.func[5:] if o.func.startswith("step_") else None
        cands = [r for r in rows if any(text_matches(o.code, s) for s in r.spans)]
        # upstream occurrences, in the files of the candidate rows (or the default files)
        files = []
        for r in cands:
            for fname, _ in r.files:
                if fname not in files:
                    files.append(fname)
        for fname in ("rocq_interp.c", "caml/mlvalues.h"):
            if fname not in files:
                files.append(fname)
        occs = {}
        for fname in files:
            up = upstream(fname)
            if up is None:
                continue
            ls = up.occurrences(o.code)
            if op and ls:
                reg = up.handler_region(op)
                if reg is not None:
                    ls = [l for l in ls if reg[0] <= l[0] <= reg[1]]
            if ls:
                occs[fname] = ls
        if not occs:
            hint = " (expected in upstream handler Instruct(%s))" % op if op else ""
            rep.error("%s: ORIG does not match upstream%s: %s" % (where, hint, o.code))
            continue
        best = None  # (dist, row, file, line)
        for r in cands:
            for fname, rngs in r.files:
                for l in occs.get(fname, []):
                    d = dist(l, rngs)
                    if best is None or d < best[0]:
                        best = (d, r, fname, l)
        occ_s = ", ".join("%s:%s" % (f, ",".join(map(lstr, ls))) for f, ls in occs.items())
        if best is None or best[0] > args.window:
            if cands:
                rep.error("%s: ORIG (upstream %s) has no DISCREPANCIES row at that location; "
                          "rows with this original: %s: %s"
                          % (where, occ_s, ", ".join("#" + r.num + " (" + r.location + ")" for r in cands), o.code))
            else:
                rep.error("%s: ORIG (upstream %s) is not listed in c/DISCREPANCIES.md: %s"
                          % (where, occ_s, o.code))
            continue
        d, r, fname, l = best
        for r2 in cands:
            if any(dist(l2, rngs) <= args.window
                   for fname2, rngs in r2.files for l2 in occs.get(fname2, [])):
                covered_rows.add(r2.num)
        if d > 0:
            rep.warn("%s: ORIG is at upstream %s:%s, row #%s records %s (drift %d lines)"
                     % (where, fname, lstr(l), r.num, r.location, d))
        elif args.verbose:
            rep.info("%s: ok, upstream %s:%s, row #%s" % (where, fname, lstr(l), r.num))

    # --- 4. rows: quoted originals occur upstream near the recorded lines
    for r in rows:
        tag = "DISCREPANCIES.md:%d (row #%s)" % (r.lineno, r.num)
        if not r.files:
            rep.error("%s: no upstream file:line in the location column: %s" % (tag, r.location))
            continue
        missing = [f for f, _ in r.files if upstream(f) is None]
        for f in missing:
            rep.error("%s: upstream file %s not found (%s)" % (tag, f, resolve(f)))
        if missing:
            continue
        if not r.spans:
            rep.info("%s: no quoted code in the Original column, not checked: %s" % (tag, r.original))
            continue
        hits = []  # all occurrence lines of all spans, per file
        for s in r.spans:
            best = None
            for fname, rngs in r.files:
                for l in upstream(fname).occurrences(s):
                    d = dist(l, rngs)
                    hits.append((fname, l))
                    if best is None or d < best[0]:
                        best = (d, fname, l)
            if best is None:
                rep.error("%s: quoted original `%s` does not occur in %s"
                          % (tag, s, ", ".join(f for f, _ in r.files)))
            elif not statement_like(s):
                continue  # identifier or expression: occurring in the file is enough
            elif best[0] > args.window:
                rep.error("%s: quoted original `%s` occurs at %s:%s, not at the recorded %s"
                          % (tag, s, best[1], lstr(best[2]), r.location))
            elif best[0] > 0:
                rep.warn("%s: quoted original `%s` occurs at %s:%s, row records %s (drift %d lines)"
                         % (tag, s, best[1], lstr(best[2]), r.location, best[0]))
        # every recorded single line holds one of the quoted originals
        for fname, rngs in r.files:
            for lo, hi in rngs:
                if lo != hi:
                    continue
                ds = [dist(l, [(lo, lo)]) for f, l in hits if f == fname]
                if not ds or min(ds) > args.window:
                    rep.error("%s: recorded line %s:%d holds none of the quoted originals" % (tag, fname, lo))
                elif min(ds) > 0:
                    rep.warn("%s: recorded line %s:%d: nearest quoted original at distance %d"
                             % (tag, fname, lo, min(ds)))

    # rows of category `upstream-fix`: deliberate behaviour changes (a later
    # upstream bug fix applied to the pinned code); their ORIG quotes the
    # pinned code and is checked as above
    fixes = [r.num for r in rows if "upstream-fix" in r.category]
    if fixes:
        rep.info("deliberate behaviour changes (upstream-fix rows): %s"
                 % ", ".join("#" + n for n in fixes))

    uncovered = [r.num for r in rows if r.num not in covered_rows]
    rep.info("rows without an ORIG comment (attribute-only, runtime-model or extraction rows): %s"
             % ", ".join("#" + n for n in uncovered))

    print("check-rewrites: %d ORIG comments, %d DISCREPANCIES rows, upstream %s, OCaml headers %s"
          % (len(origs), len(rows), ROCQ_SRC, OCAML_CAML_DIR))
    for s in rep.infos:
        print("info:    " + s)
    for s in rep.warnings:
        print("WARNING: " + s)
    for s in rep.errors:
        print("ERROR:   " + s)
    print("check-rewrites: %s (%d errors, %d drift warnings)"
          % ("FAILED" if rep.errors else "ok", len(rep.errors), len(rep.warnings)))
    return 1 if rep.errors else 0


REPO = os.environ.get("REPO") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROCQ_SRC = os.environ.get("ROCQ_SRC") or os.path.join(REPO, "rocq")
OCAML_CAML_DIR = os.environ.get("OCAML_CAML_DIR") or os.path.join(REPO, "_opam", "lib", "ocaml", "caml")

if __name__ == "__main__":
    sys.exit(main())
