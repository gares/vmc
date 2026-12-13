#!/usr/bin/env python3
"""Cost report of the VMC development: tokens and USD (from the telemetry) and
CPU time of checking the proofs (from scripts/proof-timing.sh), per layer of
the architecture, and per VM instruction for L4 (the verified C).

Python 3 standard library only. Run through scripts/cost-report.sh; see
README.setup.md ("Cost report") for the method and its heuristics, which are
also printed in the report itself.

Inputs
  telemetry/otel.jsonl and telemetry/otel-*.jsonl[.gz]   api_request events
  ~/.claude/projects/<project>/<session>/subagents/       agent transcripts
      agent-<id>.jsonl, agent-<id>.meta.json               (read, never copied)
  logs/proof-timing/<date>.tsv                            per-file CPU time
  tools/cost/layers.json                                  layer mapping
Outputs (in --out-dir, default reports/)
  cost-<date>.md, cost-<date>-layers.tsv, cost-<date>-opcodes.tsv,
  cost-<date>-agents.tsv, cost-<date>.json
"""

import argparse
import collections
import datetime
import glob
import gzip
import json
import os
import re
import shlex
import subprocess
import sys

METRICS = ["calls", "input", "output", "cache_read", "cache_write", "cost_usd", "api_s"]


def zero():
    return dict.fromkeys(METRICS, 0.0)


def add(acc, m, k=1.0):
    for f in METRICS:
        acc[f] += m[f] * k


def tokens(m):
    return m["input"] + m["output"] + m["cache_read"] + m["cache_write"]


# --------------------------------------------------------------------------
# Telemetry


def attr_value(v):
    if not v:
        return None
    k, x = next(iter(v.items()))
    if k in ("intValue",):
        return int(x)
    if k == "doubleValue":
        return float(x)
    return x


def read_telemetry(tdir):
    """api_request events, as dicts of attributes, from every chunk."""
    if os.path.isdir(tdir):
        files = sorted(glob.glob(os.path.join(tdir, "otel-*.jsonl.gz")) +
                       glob.glob(os.path.join(tdir, "otel-*.jsonl")))
        cur = os.path.join(tdir, "otel.jsonl")
        if os.path.exists(cur):
            files.append(cur)
    else:
        files = [tdir]
    seen, out = set(), []
    for f in files:
        op = gzip.open if f.endswith(".gz") else open
        with op(f, "rt", encoding="utf-8") as fh:
            for line in fh:
                try:
                    d = json.loads(line)
                except ValueError:
                    continue
                for rl in d.get("resourceLogs") or []:
                    for sl in rl.get("scopeLogs") or []:
                        for lr in sl.get("logRecords") or []:
                            a = {x["key"]: attr_value(x.get("value")) for x in lr.get("attributes", [])}
                            if a.get("event.name") != "api_request":
                                continue
                            key = a.get("request_id") or (a.get("session.id"), a.get("event.timestamp"), a.get("event.sequence"))
                            if key in seen:
                                continue
                            seen.add(key)
                            out.append(a)
    return out


def metrics_of(a):
    def num(k):
        v = a.get(k)
        return float(v) if v is not None else 0.0
    return {"calls": 1.0, "input": num("input_tokens"), "output": num("output_tokens"),
            "cache_read": num("cache_read_tokens"), "cache_write": num("cache_creation_tokens"),
            "cost_usd": num("cost_usd"), "api_s": num("duration_ms") / 1000.0}


# --------------------------------------------------------------------------
# Layers


class Layers:
    def __init__(self, cfg):
        self.layers = cfg["layers"]
        self.ids = [l["id"] for l in self.layers]
        self.names = {l["id"]: l["name"] for l in self.layers}
        self.ignore = cfg.get("ignore", [])
        self.opcode_layers = cfg.get("opcode_layers", ["L3", "L4"])
        self.helpers = [(re.compile(k), v) for k, v in cfg.get("opcode_helpers", {}).items()]
        self.dispatch = re.compile(cfg.get("dispatch", "dispatch"))

    @staticmethod
    def _match(prefix, rel):
        if prefix == "*.md":
            return "/" not in rel and rel.endswith(".md")
        if prefix.endswith("/"):
            return rel.startswith(prefix)
        return rel == prefix

    def of(self, rel):
        """Layer id of a repository-relative path, 'ignore', or None."""
        if any(self._match(p, rel) for p in self.ignore):
            return "ignore"
        for l in self.layers:
            if any(self._match(p, rel) for p in l["prefixes"]):
                return l["id"]
        return None


# --------------------------------------------------------------------------
# Transcripts: files written and opcodes mentioned by each agent

FILE_TOKEN = re.compile(r"^[\w./~+-]*[\w-]\.(?:v|c|h|md|ml|mli|py|sh|json|toml|txt|tsv|yaml|yml)$")
PY_WRITES = re.compile(r"open\([^)]*,\s*['\"][wax]|\.write\(|write_text|shutil\.(?:copy|move)|os\.(?:replace|rename|remove)")
PY_LITERAL = re.compile(r"""['"]([^'"\n]+)['"]""")
HEREDOC = re.compile(r"<<-?\s*(['\"]?)([A-Za-z_][\w]*)\1")


def split_heredocs(cmd):
    """(shell text without heredoc bodies, [(head line, body)])."""
    lines = cmd.split("\n")
    shell, docs, i = [], [], 0
    while i < len(lines):
        line = lines[i]
        shell.append(line)
        tags = [m.group(2) for m in HEREDOC.finditer(line)]
        i += 1
        for tag in tags:
            body = []
            while i < len(lines) and lines[i].strip() != tag:
                body.append(lines[i])
                i += 1
            i += 1
            docs.append((line, "\n".join(body)))
    return "\n".join(shell), docs


def shell_segments(text):
    """Commands of a shell text, split on ; && || | and newlines (quotes kept)."""
    segs, cur, q, i = [], [], None, 0
    while i < len(text):
        ch = text[i]
        if q:
            cur.append(ch)
            if ch == q:
                q = None
            elif ch == "\\" and q == '"' and i + 1 < len(text):
                cur.append(text[i + 1])
                i += 1
        elif ch in "'\"":
            q = ch
            cur.append(ch)
        elif ch in ";|\n" or text.startswith("&&", i):
            segs.append("".join(cur))
            cur = []
            if text.startswith("&&", i) or text.startswith("||", i):
                i += 1
        else:
            cur.append(ch)
        i += 1
    segs.append("".join(cur))
    return [s.strip() for s in segs if s.strip()]


def tokens_of(seg):
    try:
        return shlex.split(seg, comments=False)
    except ValueError:
        return seg.split()


def bash_writes(cmd):
    """Paths (as written, with the cwd changes before them) that a Bash command
    modifies, by heuristics: redirections, sed/perl -i, tee, cp/mv/install/rm
    targets, git mv/rm, refinedc check (regenerates the proofs of a C file),
    and every path literal of an inline Python script that writes files."""
    shell, docs = split_heredocs(cmd)
    out = []  # (cd prefix list, path)
    cds = []
    for seg in shell_segments(shell):
        toks = tokens_of(seg)
        if not toks:
            continue
        if toks[0] == "cd" and len(toks) > 1:
            cds.append(toks[1])
            continue
        for j, t in enumerate(toks):
            m = re.match(r"^[0-9&]?>>?(.*)$", t)
            if not m:
                continue
            tgt = m.group(1) or (toks[j + 1] if j + 1 < len(toks) else "")
            if tgt and not tgt.startswith("&") and tgt != "/dev/null":
                out.append((list(cds), tgt))
        name = os.path.basename(toks[0])
        args = toks[1:]
        if name in ("opam", "timeout", "flock", "env", "nice", "time"):
            # opam exec -- CMD, flock LOCK CMD ...: look at the wrapped command.
            rest = [t for t in args if not t.startswith("-")]
            for j, t in enumerate(args):
                if os.path.basename(t) in ("sed", "perl", "refinedc", "cp", "mv", "tee", "rm"):
                    name, args = os.path.basename(t), args[j + 1:]
                    break
        if name in ("sed", "perl") and any(re.match(r"^-[a-zA-Z]*i", a) or a.startswith("--in-place") for a in args):
            out += [(list(cds), a) for a in args if FILE_TOKEN.match(a)]
        elif name == "tee":
            out += [(list(cds), a) for a in args if not a.startswith("-")]
        elif name in ("cp", "mv", "install", "ln"):
            targets = [a for a in args if not a.startswith("-")]
            if targets:
                out.append((list(cds), targets[-1]))
        elif name == "rm":
            out += [(list(cds), a) for a in args if FILE_TOKEN.match(a)]
        elif name == "git" and args[:1] in (["mv"], ["rm"]):
            targets = [a for a in args[1:] if not a.startswith("-")]
            out += [(list(cds), a) for a in (targets[-1:] if args[0] == "mv" else targets)]
        elif name == "refinedc" and args[:1] == ["check"]:
            out += [(list(cds), a) for a in args[1:] if a.endswith(".c")]
        elif name.startswith("python") and "-c" in args:
            code = args[args.index("-c") + 1] if args.index("-c") + 1 < len(args) else ""
            if PY_WRITES.search(code):
                out += [(list(cds), p) for p in PY_LITERAL.findall(code) if FILE_TOKEN.match(p)]
    for head, body in docs:
        if re.search(r"\bpython", head) and PY_WRITES.search(body):
            out += [(list(cds), p) for p in PY_LITERAL.findall(body) if FILE_TOKEN.match(p)]
    return out


def strings_of(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, dict):
        for v in x.values():
            yield from strings_of(v)
    elif isinstance(x, list):
        for v in x:
            yield from strings_of(v)


class Repo:
    def __init__(self, repo, extra_roots, layers):
        self.repo = repo
        main = subprocess.run(["git", "-C", repo, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                              capture_output=True, text=True).stdout.strip()
        roots = {os.path.dirname(main) if main else repo, repo} | set(extra_roots)
        alt = "|".join(re.escape(os.path.normpath(r)) for r in sorted(roots, key=len, reverse=True))
        self.root_re = re.compile(r"^(?:%s)(?:/\.claude/worktrees/[^/]+)?(?:/(.*))?$" % alt)
        files = subprocess.run(["git", "-C", repo, "ls-files"], capture_output=True, text=True).stdout.split()
        self.files = set(files)
        self.by_base = collections.defaultdict(list)
        for f in files:
            self.by_base[os.path.basename(f)].append(f)
        self.layers = layers

    def classify(self, path, cwd):
        """('repo', rel); ('base', rel) for a scratch copy of a repository file
        (.v/.c/.h), recognised by its path suffix or its unique base name;
        ('out', path); or None for what is not a file (a directory, a stray
        token taken for a redirection target)."""
        p = os.path.expanduser(path)
        if "$" not in p:
            if not os.path.isabs(p):
                p = os.path.join(cwd or self.repo, p)
            p = os.path.normpath(p)
            m = self.root_re.match(p)
            if m:
                rel = m.group(1) or ""
                if rel in self.files:
                    return ("repo", rel)
                if not FILE_TOKEN.match(rel):
                    return None
                if self.layers.of(rel) is not None:
                    return ("repo", rel)  # a new file
                # Otherwise maybe relative to a directory we did not track
                # (e.g. after a cd inside a script): try the base name below.
        b = os.path.basename(p)
        if re.search(r"\.(v|c|h)$", b) and b in self.by_base:
            cands = self.by_base[b]
            suff = [f for f in cands if p.endswith("/" + f)]
            if len(suff) >= 1:
                return ("base", max(suff, key=len))
            if len(cands) == 1:
                return ("base", cands[0])
        m = self.root_re.match(p)
        if m and FILE_TOKEN.match(m.group(1) or ""):
            return ("repo", m.group(1))
        if FILE_TOKEN.match(b):
            return ("out", p)
        return None


def load_meta(path):
    try:
        with open(path) as fh:
            return json.load(fh)
    except (OSError, ValueError):
        return {}


def scan_sessions(session_dirs, project_dir):
    """Agents (with meta) and the owner of each request id: a forked agent's
    transcript repeats its parent's messages, so a request belongs to the
    shallowest transcript that has it (the main session is depth 0)."""
    agents, owner, main_cwds = {}, {}, collections.Counter()
    for sd in session_dirs:
        sid = os.path.basename(os.path.normpath(sd))
        main_tr = os.path.join(project_dir, sid + ".jsonl")
        if os.path.exists(main_tr):
            with open(main_tr, encoding="utf-8") as fh:
                for line in fh:
                    if '"requestId"' not in line and '"cwd"' not in line:
                        continue
                    try:
                        d = json.loads(line)
                    except ValueError:
                        continue
                    if d.get("cwd") and d.get("type") in ("user", "assistant"):
                        main_cwds[d["cwd"]] += 1
                    if d.get("type") == "assistant" and d.get("requestId"):
                        owner[d["requestId"]] = ("main:" + sid, 0)
        for tr in sorted(glob.glob(os.path.join(sd, "subagents", "agent-*.jsonl"))):
            aid = os.path.basename(tr)[len("agent-"):-len(".jsonl")]
            meta = load_meta(tr[:-len(".jsonl")] + ".meta.json")
            depth = meta.get("spawnDepth", 1)
            agents[aid] = {"id": aid, "session": sid, "meta": meta, "depth": depth,
                           "parent": meta.get("parentAgentId"), "transcript": tr}
            with open(tr, encoding="utf-8") as fh:
                for line in fh:
                    if '"requestId"' not in line:
                        continue
                    d = json.loads(line)
                    r = d.get("requestId")
                    if d.get("type") == "assistant" and r:
                        if r not in owner or owner[r][1] > depth:
                            owner[r] = (aid, depth)
    return agents, owner, main_cwds


def scan_agent(ag, owner, repo, layers, op_re, helper_res, dispatch_re):
    """Write operations per path and opcode mentions in the agent's own calls."""
    writes = []           # (kind, rel/abs path)
    mentions = collections.Counter()
    seen_tools = set()
    with open(ag["transcript"], encoding="utf-8") as fh:
        for line in fh:
            if '"tool_use"' not in line:
                continue
            d = json.loads(line)
            if d.get("type") != "assistant":
                continue
            r = d.get("requestId")
            if r and owner.get(r, (ag["id"],))[0] != ag["id"]:
                continue  # inherited from the parent (fork)
            cwd = d.get("cwd")
            for c in d.get("message", {}).get("content", []) or []:
                if c.get("type") != "tool_use" or c.get("id") in seen_tools:
                    continue
                seen_tools.add(c.get("id"))
                name, inp = c.get("name"), c.get("input") or {}
                paths = []
                if name in ("Edit", "Write", "MultiEdit", "NotebookEdit"):
                    p = inp.get("file_path") or inp.get("notebook_path")
                    if p:
                        paths.append(([], p))
                elif name == "Bash":
                    paths += bash_writes(inp.get("command", ""))
                for cds, p in set((tuple(cd), p) for cd, p in paths):
                    base = cwd
                    for cd in cds:
                        base = os.path.join(base or repo.repo, os.path.expanduser(cd))
                    w = repo.classify(p, base)
                    if w:
                        writes.append(w)
                if name in ("Agent", "SendMessage", "SubagentHandback", "Read", "ToolSearch"):
                    continue  # delegation and reading are not work on an opcode
                for s in strings_of(inp):
                    for m in op_re.finditer(s):
                        mentions[m.group(1)] += 1
                    for rx, op in helper_res:
                        mentions[op] += len(rx.findall(s))
                    mentions["dispatch"] += len(dispatch_re.findall(s))
    return writes, +mentions


def layer_shares(writes, layers):
    """Fractions of the agent's work per layer, from its write operations.
    Top-level docs count only for an agent that wrote nothing else."""
    cnt = collections.Counter()
    outside = 0
    for kind, p in writes:
        if kind == "out":
            outside += 1
            continue
        l = layers.of(p)
        if l == "ignore":
            continue
        cnt[l or "unattributed"] += 1
    work = {l: n for l, n in cnt.items() if l != "docs"}
    if work:
        tot = sum(work.values())
        return {l: n / tot for l, n in work.items()}, cnt, outside
    if cnt.get("docs"):
        return {"docs": 1.0}, cnt, outside
    if outside:
        return {"unattributed": 1.0}, cnt, outside
    return {"coordination": 1.0}, cnt, outside


# --------------------------------------------------------------------------
# Opcodes, C status and proof timing


def read_opcodes(repo):
    h = os.path.join(repo, "c/src/rocq_instruct.h")
    with open(h) as fh:
        txt = fh.read()
    body = txt[txt.index("{") + 1:txt.index("}")]
    return [x.strip() for x in body.split(",") if x.strip()]


def c_status(repo, opcodes):
    """verified / trusted / unverified / not implemented, per opcode."""
    impl, trusted = set(), set()
    for f in glob.glob(os.path.join(repo, "c/src/*.c")):
        with open(f, encoding="utf-8") as fh:
            src = fh.read()
        last = 0
        for m in re.finditer(r"^[\w ]*?\bstep_(\w+)\s*\([^)]*\)\s*\{", src, re.M):
            impl.add(m.group(1))
            if "rc::trust_me" in src[last:m.start()]:
                trusted.add(m.group(1))
            last = m.end()
    proofs = {os.path.basename(p)[len("generated_proof_step_"):-2]
              for p in glob.glob(os.path.join(repo, "c/src/proofs/*/generated_proof_step_*.v"))}
    st = {}
    for op in opcodes:
        if op not in impl:
            st[op] = "not implemented"
        elif op in trusted:
            st[op] = "trusted"
        elif op in proofs:
            st[op] = "verified"
        else:
            st[op] = "unverified"
    return st


def proof_owner(path, opcodes, layers):
    """Row of the per-instruction table for a RefinedC proof file."""
    b = os.path.basename(path)
    if b in ("generated_code.v", "generated_spec.v"):
        return "(code and specs)"
    m = re.match(r"generated_proof_(\w+)\.v$", b)
    if not m:
        return "(other)"
    fn = m.group(1)
    if fn.startswith("step_") and fn[5:] in opcodes:
        return fn[5:]
    for rx, op in layers.helpers:
        if rx.fullmatch(fn):
            return op
    if layers.dispatch.fullmatch(fn) or re.fullmatch(r"dispatch(_\w)?|rocq_interprete\w*", fn):
        return "dispatch"
    return "(other)"


def read_timing(path):
    rows, header = [], []
    if not path or not os.path.exists(path):
        return rows, header
    with open(path, encoding="utf-8") as fh:
        cols = None
        for line in fh:
            line = line.rstrip("\n")
            if line.startswith("#"):
                header.append(line[1:].strip())
                continue
            parts = line.split("\t")
            if cols is None:
                cols = parts
                continue
            r = dict(zip(cols, parts))
            for k in ("cpu_s", "user_s", "sys_s", "wall_s", "max_rss_mb", "slowest_s"):
                try:
                    r[k] = float(r.get(k) or 0)
                except ValueError:
                    r[k] = 0.0
            rows.append(r)
    return rows, header


# --------------------------------------------------------------------------
# Output helpers


def fmt_tok(x):
    return "%.2fM" % (x / 1e6) if x >= 1e5 else "%.0fk" % (x / 1e3) if x >= 1e3 else "%.0f" % x


def fmt_s(x):
    if x >= 3600:
        return "%.1f h" % (x / 3600)
    if x >= 60:
        return "%.1f min" % (x / 60)
    return "%.1f s" % x


def md_table(head, rows, align=None):
    out = ["| " + " | ".join(head) + " |",
           "|" + "|".join((align or ["---"] * len(head))) + "|"]
    out += ["| " + " | ".join(str(c) for c in r) + " |" for r in rows]
    return "\n".join(out)


def write_tsv(path, head, rows):
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\t".join(head) + "\n")
        for r in rows:
            fh.write("\t".join(str(c).replace("\t", " ") for c in r) + "\n")


def r4(x):
    if isinstance(x, float) and x == int(x):
        return int(x)
    return round(x, 4)


# --------------------------------------------------------------------------


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    repo_default = os.path.normpath(os.path.join(here, "..", ".."))
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default=repo_default)
    ap.add_argument("--telemetry", help="telemetry directory or file (default REPO/telemetry)")
    ap.add_argument("--projects-dir", help="Claude Code project directory with the session transcripts "
                    "(default ~/.claude/projects/<main checkout path with / and . as ->)")
    ap.add_argument("--sessions", nargs="*", help="session directories (default: all in --projects-dir)")
    ap.add_argument("--timing", help="proof-timing TSV (default: newest REPO/logs/proof-timing/*.tsv)")
    ap.add_argument("--layers", default=os.path.join(here, "layers.json"))
    ap.add_argument("--out-dir", help="default REPO/reports")
    ap.add_argument("--date", default=datetime.date.today().isoformat())
    ap.add_argument("--top-agents", type=int, default=20)
    args = ap.parse_args()

    repo = os.path.abspath(args.repo)
    with open(args.layers) as fh:
        layers = Layers(json.load(fh))
    main_checkout = os.path.dirname(subprocess.run(
        ["git", "-C", repo, "rev-parse", "--path-format=absolute", "--git-common-dir"],
        capture_output=True, text=True).stdout.strip()) or repo
    project_dir = args.projects_dir or os.path.expanduser(
        "~/.claude/projects/" + re.sub(r"[^A-Za-z0-9]", "-", main_checkout))
    session_dirs = args.sessions if args.sessions is not None else sorted(
        d for d in glob.glob(os.path.join(project_dir, "*")) if os.path.isdir(os.path.join(d, "subagents")))
    tdir = args.telemetry or os.path.join(repo, "telemetry")
    timing = args.timing
    if timing is None:
        cands = sorted(glob.glob(os.path.join(repo, "logs/proof-timing/*.tsv")))
        timing = cands[-1] if cands else None
    out_dir = args.out_dir or os.path.join(repo, "reports")
    os.makedirs(out_dir, exist_ok=True)

    # ---- telemetry
    print("cost-report: reading telemetry %s" % tdir, file=sys.stderr)
    reqs = read_telemetry(tdir)
    sessions = {os.path.basename(os.path.normpath(s)) for s in session_dirs}
    # Sessions without a transcript directory but with a main transcript count too.
    sessions |= {os.path.basename(p)[:-6] for p in glob.glob(os.path.join(project_dir, "*.jsonl"))}
    print("cost-report: reading transcripts of %d sessions in %s" % (len(session_dirs), project_dir), file=sys.stderr)
    agents, owner, main_cwds = scan_sessions(session_dirs, project_dir)
    rp = Repo(repo, [c for c, _ in main_cwds.most_common(1)], layers)

    per_agent = collections.defaultdict(zero)
    main_m, excluded, orphan = zero(), zero(), collections.defaultdict(zero)
    times = []
    for a in reqs:
        m = metrics_of(a)
        if a.get("session.id") not in sessions:
            add(excluded, m)
            continue
        times.append(a.get("event.timestamp") or "")
        aid = a.get("agent_id")
        if not aid:
            add(main_m, m)
        elif aid in agents:
            add(per_agent[aid], m)
        else:
            add(orphan[aid], m)

    # ---- attribution
    opcodes = read_opcodes(repo)
    op_re = re.compile(r"(?<![A-Za-z0-9])(%s)(?![A-Za-z0-9])" %
                       "|".join(re.escape(o) for o in sorted(opcodes, key=len, reverse=True)))
    helper_res = [(re.compile(r"(?<![A-Za-z0-9])%s(?![A-Za-z0-9])" % k.pattern), v) for k, v in layers.helpers]
    dispatch_re = re.compile(r"(?<![A-Za-z0-9])(?:%s)(?![A-Za-z0-9])" % layers.dispatch.pattern)

    layer_ids = layers.ids + ["coordination", "unattributed"]
    layer_names = dict(layers.names, coordination="Coordination (main session, agents that edited nothing)",
                       unattributed="Unattributed (files outside the layers or the repository, no transcript)")
    by_layer = {l: zero() for l in layer_ids}
    layer_agents = collections.defaultdict(set)
    by_op = collections.defaultdict(zero)
    op_agents = collections.defaultdict(set)
    agent_rows = []
    add(by_layer["coordination"], main_m)
    for aid, m in orphan.items():
        add(by_layer["unattributed"], m)
        layer_agents["unattributed"].add(aid)
    print("cost-report: scanning %d agent transcripts" % len(agents), file=sys.stderr)
    for aid, ag in sorted(agents.items()):
        writes, mentions = scan_agent(ag, owner, rp, layers, op_re, helper_res, dispatch_re)
        shares, cnt, outside = layer_shares(writes, layers)
        m = per_agent.get(aid, zero())
        for l, s in shares.items():
            add(by_layer[l], m, s)
            if s > 0:
                layer_agents[l].add(aid)
        op_share = sum(s for l, s in shares.items() if l in layers.opcode_layers)
        if op_share > 0:
            tot = sum(mentions.values())
            if tot:
                for op, n in mentions.items():
                    add(by_op[op], m, op_share * n / tot)
                    op_agents[op].add(aid)
            else:
                add(by_op["(no opcode named)"], m, op_share)
                op_agents["(no opcode named)"].add(aid)
        agent_rows.append({
            "agent": aid, "session": ag["session"], "parent": ag["parent"] or "", "depth": ag["depth"],
            "type": ag["meta"].get("agentType", ""), "description": ag["meta"].get("description", ""),
            "metrics": m, "shares": shares, "writes": dict(cnt), "writes_outside": outside,
            "top_opcodes": [o for o, _ in mentions.most_common(5)] if op_share > 0 else []})

    # ---- CPU
    trows, theader = read_timing(timing)
    cpu_layer = collections.defaultdict(float)
    files_layer = collections.Counter()
    frontend = collections.defaultdict(float)
    cpu_op = collections.defaultdict(float)
    files_op = collections.defaultdict(list)
    slow_op = collections.defaultdict(lambda: (0.0, ""))
    failed = [r["file"] for r in trows if r.get("status") == "failed"]
    for r in trows:
        f = r["file"]
        l = layers.of(f) or "unattributed"
        if r.get("status") == "frontend":
            frontend[l] += r["cpu_s"]
            continue
        cpu_layer[l] += r["cpu_s"]
        files_layer[l] += 1
        if f.startswith("c/src/proofs/"):
            op = proof_owner(f, opcodes, layers)
            cpu_op[op] += r["cpu_s"]
            files_op[op].append(f)
            if r["slowest_s"] > slow_op[op][0]:
                slow_op[op] = (r["slowest_s"], os.path.basename(f))
    status = c_status(repo, opcodes)

    # ---- tables
    commit = subprocess.run(["git", "-C", repo, "rev-parse", "--short", "HEAD"],
                            capture_output=True, text=True).stdout.strip()
    total = zero()
    for l in layer_ids:
        add(total, by_layer[l])
    total_cpu = sum(cpu_layer.values())
    total_fe = sum(frontend.values())

    def pct(x, t):
        return "%.1f%%" % (100 * x / t) if t else "-"

    lrows = []
    for l in layer_ids:
        m = by_layer[l]
        lrows.append([l, layer_names[l], len(layer_agents[l]) if l != "coordination" else "%d + main" % len(layer_agents[l]),
                      "%.0f" % m["calls"], fmt_tok(m["input"]), fmt_tok(m["output"]), fmt_tok(m["cache_read"]),
                      fmt_tok(m["cache_write"]), fmt_tok(tokens(m)), "%.2f" % m["cost_usd"], pct(m["cost_usd"], total["cost_usd"]),
                      fmt_s(m["api_s"]), files_layer.get(l, 0), fmt_s(cpu_layer.get(l, 0)) if files_layer.get(l) else "-",
                      fmt_s(frontend[l]) if frontend.get(l) else ""])
    lrows.append(["", "**Total**", len(agents), "%.0f" % total["calls"], fmt_tok(total["input"]), fmt_tok(total["output"]),
                  fmt_tok(total["cache_read"]), fmt_tok(total["cache_write"]), fmt_tok(tokens(total)),
                  "**%.2f**" % total["cost_usd"], "100%", fmt_s(total["api_s"]), sum(files_layer.values()),
                  "**%s**" % fmt_s(total_cpu), fmt_s(total_fe) if total_fe else ""])
    lhead = ["layer", "what", "agents", "API calls", "input", "output", "cache read", "cache write", "tokens",
             "USD (est.)", "USD share", "API time", "proof files", "proof CPU", "RefinedC front end"]

    op_keys = [o for o in opcodes if status[o] != "not implemented" or by_op.get(o) or cpu_op.get(o)]
    extra = [k for k in ("dispatch", "(code and specs)", "(other)", "(no opcode named)") if k in by_op or k in cpu_op]
    op_total = zero()
    for k in by_op:
        add(op_total, by_op[k])
    orows = []
    for k in op_keys + extra:
        m = by_op.get(k, zero())
        sl = slow_op.get(k, (0.0, ""))
        orows.append([k, status.get(k, ""), len(files_op.get(k, [])),
                      fmt_s(cpu_op[k]) if k in cpu_op else "-", "%.1f s" % sl[0] if sl[0] else "-",
                      fmt_tok(tokens(m)), "%.2f" % m["cost_usd"], len(op_agents.get(k, ()))])
    not_impl = [o for o in opcodes if o not in op_keys]
    l4_cpu = sum(cpu_op.values())
    orows.append(["**Total**", "", sum(len(v) for v in files_op.values()), "**%s**" % fmt_s(l4_cpu), "",
                  fmt_tok(tokens(op_total)), "**%.2f**" % op_total["cost_usd"], ""])
    ohead = ["instruction", "status", "proof files", "proof CPU", "slowest sentence", "tokens (est.)", "USD (est.)", "agents"]

    arows = sorted(agent_rows, key=lambda r: -r["metrics"]["cost_usd"])

    # ---- outputs
    base = os.path.join(out_dir, "cost-%s" % args.date)
    write_tsv(base + "-layers.tsv", ["layer", "name", "agents"] + METRICS + ["tokens", "proof_files", "proof_cpu_s", "frontend_cpu_s"],
              [[l, layer_names[l], len(layer_agents[l])] + [r4(by_layer[l][f]) for f in METRICS] +
               [r4(tokens(by_layer[l])), files_layer.get(l, 0), r4(cpu_layer.get(l, 0)), r4(frontend.get(l, 0))]
               for l in layer_ids])
    write_tsv(base + "-opcodes.tsv", ["instruction", "status", "proof_files", "proof_cpu_s", "slowest_s", "slowest_file"] + METRICS + ["tokens", "agents"],
              [[k, status.get(k, ""), len(files_op.get(k, [])), r4(cpu_op.get(k, 0)), slow_op.get(k, (0, ""))[0], slow_op.get(k, (0, ""))[1]] +
               [r4(by_op.get(k, zero())[f]) for f in METRICS] + [r4(tokens(by_op.get(k, zero()))), len(op_agents.get(k, ()))]
               for k in opcodes + extra])
    write_tsv(base + "-agents.tsv", ["agent", "session", "parent", "depth", "type", "description"] + METRICS +
              ["shares", "writes_per_layer", "writes_outside_repo", "top_opcodes"],
              [[r["agent"], r["session"], r["parent"], r["depth"], r["type"], r["description"]] +
               [r4(r["metrics"][f]) for f in METRICS] +
               [json.dumps({k: round(v, 3) for k, v in r["shares"].items()}), json.dumps(r["writes"]),
                r["writes_outside"], ",".join(r["top_opcodes"])] for r in arows])
    with open(base + ".json", "w", encoding="utf-8") as fh:
        json.dump({"date": args.date, "commit": commit, "telemetry": tdir, "timing": timing, "timing_header": theader,
                   "window": [min(times) if times else None, max(times) if times else None],
                   "total": total, "excluded_other_sessions": excluded,
                   "layers": {l: {"name": layer_names[l], "metrics": by_layer[l], "agents": sorted(layer_agents[l]),
                                  "proof_cpu_s": cpu_layer.get(l, 0), "proof_files": files_layer.get(l, 0),
                                  "frontend_cpu_s": frontend.get(l, 0)} for l in layer_ids},
                   "opcodes": {k: {"status": status.get(k, ""), "proof_files": files_op.get(k, []),
                                   "proof_cpu_s": cpu_op.get(k, 0), "metrics": by_op.get(k, zero()),
                                   "agents": sorted(op_agents.get(k, ()))} for k in opcodes + extra},
                   "agents": arows}, fh, indent=1, default=list)

    md = []
    md.append("# VMC cost report, %s\n" % args.date)
    md.append("Commit `%s`. Generated by `scripts/cost-report.sh` (`tools/cost/report.py`). "
              "**Token counts are exact per agent; their split over layers and instructions is a heuristic "
              "estimate (see Method). USD figures are Claude Code's list-price estimates (`cost_usd`), not billed amounts.**\n" % commit)
    md.append("- Telemetry: `%s`, %d API requests of this project's %d session(s), %s to %s; "
              "%d requests of other projects' sessions excluded (USD %.2f)." % (
                  os.path.relpath(tdir, repo) if tdir.startswith(repo) else tdir, int(total["calls"]), len(session_dirs),
                  (min(times) if times else "-")[:16], (max(times) if times else "-")[:16],
                  int(excluded["calls"]), excluded["cost_usd"]))
    md.append("- Agents: %d with transcripts (%d nested); %d agent ids in the telemetry without a transcript." % (
        len(agents), sum(1 for a in agents.values() if a["depth"] > 1), len(orphan)))
    if timing:
        md.append("- Proof timing: `%s` (%s), %d files%s%s." % (
            os.path.relpath(timing, repo) if timing.startswith(repo) else timing, "; ".join(theader) or "no header",
            len([r for r in trows if r.get("status") != "frontend"]),
            "; RefinedC front end for %d C files" % len([r for r in trows if r.get("status") == "frontend"]) if total_fe else "",
            "; **FAILED: %s**" % ", ".join(failed) if failed else ""))
    else:
        md.append("- Proof timing: none (run `scripts/proof-timing.sh`); CPU columns are empty.")
    md.append("\n## Totals\n")
    md.append(md_table(["", "value"], [
        ["tokens (input + output + cache read + cache write)", fmt_tok(tokens(total))],
        ["of which output", fmt_tok(total["output"])],
        ["USD (list-price estimate)", "%.2f" % total["cost_usd"]],
        ["API time (sum of request durations)", fmt_s(total["api_s"])],
        ["CPU time to check the proofs (user+sys, one core)", fmt_s(total_cpu)],
        ["RefinedC front end CPU", fmt_s(total_fe) if total_fe else "-"],
    ]))
    md.append("\n## Per layer\n")
    md.append(md_table(lhead, lrows))
    md.append("\n## L4: per instruction\n")
    md.append("Proof CPU: RefinedC files `c/src/proofs/*/generated_proof_step_<OP>.v` plus the helper functions "
              "extracted for the handler (%s); the dispatch loop (`%s`) in its own row; `generated_code.v`/"
              "`generated_spec.v` under \"(code and specs)\". Tokens: the L3 and L4 part of each agent's usage, split by "
              "its mentions of the instruction (estimate). Status from `c/src/*.c`: verified = `step_<OP>` with a "
              "generated proof; trusted = `rc::trust_me`; unverified = no proof file.\n" % (
                  ", ".join("`%s`→%s" % (k.pattern, v) for k, v in layers.helpers), layers.dispatch.pattern))
    md.append(md_table(ohead, orows))
    if not_impl:
        md.append("\nNot implemented in the verified C (and never mentioned): %d instructions: %s.\n" % (
            len(not_impl), ", ".join(not_impl)))
    md.append("\n## Agents by cost (top %d of %d)\n" % (min(args.top_agents, len(arows)), len(arows)))
    md.append(md_table(["agent", "depth", "description", "USD", "tokens", "layers (share)", "main instructions"],
                       [[r["agent"][:9], r["depth"], r["description"][:60], "%.2f" % r["metrics"]["cost_usd"],
                         fmt_tok(tokens(r["metrics"])),
                         ", ".join("%s %.0f%%" % (l, 100 * s) for l, s in sorted(r["shares"].items(), key=lambda x: -x[1])),
                         " ".join(r["top_opcodes"][:4])] for r in arows[:args.top_agents]]))
    md.append("""
## Method (heuristics, estimates)

- **Usage per agent** is exact: the telemetry's `api_request` events (tokens, `cost_usd`, `duration_ms`) summed per
  `agent_id`; main-session requests (no `agent_id`, including prompt suggestions, titles, compaction) go to
  *coordination*. Requests of sessions with no transcript in the project directory (other projects sharing the
  collector) are excluded.
- **Edits per agent**, from its transcript: every `Edit`/`Write` call, and every `Bash` command that writes files
  (redirections, `sed -i`/`perl -i`, `tee`, `cp`/`mv`/`install`/`rm`, `git mv`/`git rm`, `refinedc check FILE.c`
  (which regenerates that file's proofs), and every path literal of an inline Python script that writes files).
  One write operation per (call, file). Paths are made repository-relative through the main checkout and its
  `.claude/worktrees/*`; a scratch copy outside the repository counts for the repository file with the same base
  name when that name is unique (`.v`, `.c`, `.h`). A forked agent's transcript repeats its parent's messages:
  each API request is counted only in the shallowest transcript that contains it.
- **Layer shares**: an agent's usage is split over layers in proportion to its write operations per layer
  (`tools/cost/layers.json`). Top-level docs (`PLAN.md`, `README*.md`, `CLAUDE.md`) count only for an agent that
  wrote nothing else; bookkeeping (`logs/`, `telemetry/`) never counts. No writes at all: *coordination*
  (planning, review, delegation; a coordinator's work is also visible in its subagents' rows, which are
  attributed by their own edits). Writes only outside the repository: *unattributed*.
- **Per instruction**: the L3+L4 part of each agent's usage is split in proportion to its mentions, in its own tool
  inputs (edits, commands, proof steps; not delegation prompts or reads), of each opcode name (as a word,
  e.g. in `step_GRAB`, `generated_proof_step_GRAB.v`, `handler prog GRAB`), of the helpers mapped to an opcode,
  and of the dispatch loop's functions; an agent that names none goes to *(no opcode named)*.
- **CPU** is user+sys time of `rocq c` on each file (`scripts/proof-timing.sh`: sequential, one file at a time,
  dependencies built beforehand by dune and not timed), so it is the single-core cost of re-checking the
  development; wall-clock time of a parallel build is lower.
""")
    with open(base + ".md", "w", encoding="utf-8") as fh:
        fh.write("\n".join(md))
    print("cost-report: wrote %s.md, %s-{layers,opcodes,agents}.tsv, %s.json" % (base, base, base), file=sys.stderr)


if __name__ == "__main__":
    main()
