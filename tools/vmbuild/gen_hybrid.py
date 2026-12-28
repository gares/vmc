#!/usr/bin/env python3
"""Generate the sources of a Rocq build (rocq/, 9.3.1) whose VM runs the verified C.

Usage: gen_hybrid.py --mode MODE --upstream BYTERUN --verified CSRC
                     --refinedc-h REFINEDC_H --out BYTERUN_OUT
                     [--root-dune ROOT_DUNE_IN ROOT_DUNE_OUT]

MODE is one of hybrid, switch, hybrid-lto, hybrid-inline, hybrid-nosync,
hybrid-regs, hybrid-regs-env, hybrid-regs-pcsp, audit.

BYTERUN is upstream's kernel/byterun (read only), CSRC the verified copy
(c/src), BYTERUN_OUT the kernel/byterun of the copied Rocq tree to write
(it may be BYTERUN's copy itself). Files written:

  rocq_interp.c   upstream's, with THREADED_CODE off (switch dispatch); in
                  mode hybrid also: every opcode the verified dispatch loop
                  (vm_loop.c, rocq_interprete_slice and dispatch_*) handles
                  runs the verified step_<OP> on a struct vm_state synced
                  from/to the register locals, with the calls the verified
                  dispatch makes after it (rocq_check_stack for the opcodes
                  whose upstream handler ends in goto check_stack); the
                  trusted functions of c/src/vm_state.h are implemented
                  with upstream's macros (Rocq_alloc_small, CHECK_STACK,
                  the check_stack block, Setup_for_caml_call around
                  rocq_subst_instance and the OCaml callbacks of
                  CHECKCAMLCALL*).
  rocq_fix_code.c upstream's, with THREADED_CODE off (the opcodes in the
                  bytecode stay opcode numbers, as the switch expects).
  dune            (hybrid) upstream's, plus a foreign_stubs stanza compiling
                  the verified files.
  vm_slice.c vm_slice.h vm_ext.c vm_ext.h vm_fix.c vm_fix.h vm_cofix.c
  vm_cofix.h vm_force.c vm_force.h vm_int63.c vm_int63.h vm_parray.c
  vm_parray.h vm_loop.c vm_state.h vm_runtime.h
                  copied unchanged.
  refinedc.h      (hybrid) copied unchanged (rocq_instruct.h and
                  rocq_arity.h are not copied: dune generates them, and the
                  build script checks they equal c/src's).

Mode switch is the control: upstream's interpreter with switch dispatch and
nothing else changed, to separate the cost of the dispatch from the cost of
the sync.

The other modes are performance experiments on top of hybrid, with the
same verified sources (compiled unchanged) and the same glue semantics:

  hybrid-lto     as hybrid, the C files of kernel/byterun compiled with
                 -flto -ffat-lto-objects and the executables linked with
                 -flto (an env stanza in Rocq's root dune file, written
                 from ROOT_DUNE_IN to ROOT_DUNE_OUT), so that GCC can inline
                 the step functions of vm_slice.c / vm_ext.c / vm_fix.c /
                 vm_cofix.c / vm_force.c / vm_int63.c / vm_parray.c into
                 rocq_interprete at
                 link time.
  hybrid-inline  one translation unit: rocq_interp.c #includes vm_slice.c,
                 vm_ext.c, vm_fix.c, vm_cofix.c, vm_force.c, vm_int63.c, vm_parray.c and vm_loop.c (the macros
                 they define are saved and
                 restored around the #include with push_macro/pop_macro,
                 so upstream's code keeps OCaml's). Every function they
                 define, and the trusted functions, is first declared
                 static inline always_inline (a later declaration without
                 storage class keeps internal linkage, C11 6.2.2p5), so the
                 definitions are those of c/src, unchanged; dispatch_* and
                 rocq_interprete_slice are declared static, unused, dropped.
                 The sync is unchanged.
  hybrid-nosync  as hybrid-inline, and the interpreter's registers pc, sp,
                 accu, rocq_env, rocq_extra_args are the fields of the
                 struct vm_state (macros) instead of locals copied in and
                 out around each verified step. The struct's global_data
                 and atom_tbl are not GC roots (upstream's CAMLparam
                 rocq_global_data and rocq_atom_tbl are): they are set
                 from rocq_global_data and rocq_atom_tbl before each
                 verified step and never copied back. Sound for the
                 handlers that read them only before their first call
                 that may collect (GETGLOBAL, PUSHGETGLOBAL, and
                 MAKESWITCHBLOCK before rocq_makeswitchblock_save,
                 SUBSTINSTANCE before rocq_subst_instance_vm, the four
                 CHECKCAMLCALL* of arrays before rocq_caml_call{1,2,3}_vm;
                 GD_BEFORE_ALLOC, checked by hand). Every other handler
                 that reads one of them (root_readers, through its
                 helpers: today MAKEACCU, which reads atom_tbl after its
                 allocation) runs on a second struct, vmc_rst, copied
                 from and back to the first, whose two fields are local
                 roots (CAMLxparamN). With every function inlined
                 the first struct's address does not
                 escape, so GCC keeps its fields in registers, and the
                 stores of global_data and atom_tbl before the handlers
                 that do not read them are dead and removed.
  hybrid-regs    as hybrid-nosync, but pc, sp, accu are local register
                 variables pinned to upstream's registers (PC_REG, SP_REG,
                 ACCU_REG: r15, r14, r13 on x86-64), copied into the struct
                 before each verified step and back after it (as hybrid's
                 sync, without the GC root); rocq_env, rocq_extra_args stay
                 the struct's fields.
  hybrid-regs-env  hybrid-regs, and rocq_env a local pinned to r12 (x86-64;
                 x22 on AArch64) too.
  hybrid-regs-pcsp hybrid-regs with only pc and sp pinned (accu a field).

Mode audit is hybrid-regs, plus a check that no code outside the verified
handlers runs: every opcode whose case still runs upstream's handler (the
opcodes the verified dispatch loop does not handle: floats, and
CHECKCAMLCALL3 of strings; the thirty CHECK<OP>INT63 of vm_int63.c, the
four CHECKCAMLCALL* of arrays of vm_parray.c, CLOSURECOFIX, SETFIELD,
SUBSTINSTANCE and the cofixpoint cases of MAKESWITCHBLOCK and PROJ are
verified) first call
vmc_audit_unverified, which prints "VMC AUDIT: unverified code executed: NAME"
on stderr and aborts. A proof that compiles on this build ran only verified
handlers. The inserted lines end in the comment VMC_AUDIT_MARK, so that
scripts/vmbuild.sh can compare the copied verified files with c/src without
them.
"""
import argparse
import hashlib
import os
import re
import shutil
import sys

# The verified files (c/src) the builds compile; VERIFIED_C are the .c files,
# in the order of their #include (hybrid-inline and after).
VERIFIED_C = ["vm_slice.c", "vm_ext.c", "vm_fix.c", "vm_cofix.c", "vm_force.c", "vm_int63.c", "vm_parray.c",
              "vm_loop.c"]
VERIFIED_FILES = VERIFIED_C + ["vm_slice.h", "vm_ext.h", "vm_fix.h", "vm_cofix.h", "vm_force.h", "vm_int63.h",
                               "vm_parray.h", "vm_state.h",
                               "vm_runtime.h"]


def die(msg):
    print("gen_hybrid: error: " + msg, file=sys.stderr)
    sys.exit(1)


def match_brace(text, i):
    """Index of the '}' matching the '{' at text[i] (C comments, strings
    and character literals skipped)."""
    assert text[i] == "{"
    depth, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = j + 2
            continue
        if text.startswith("//", i):
            i = text.find("\n", i)
            continue
        if c in "\"'":
            j = i + 1
            while text[j] != c:
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    die("unbalanced braces")


def strip_rc_attributes(text):
    """Remove the RefinedC annotations [[rc::...]] (C2x attributes)."""
    out, i = [], 0
    while True:
        j = text.find("[[rc::", i)
        if j < 0:
            out.append(text[i:])
            return "".join(out)
        out.append(text[i:j])
        k, depth = j, 0
        while True:
            c = text[k]
            if c == '"':
                k += 1
                while text[k] != '"':
                    k += 2 if text[k] == "\\" else 1
            elif c == "[":
                depth += 1
            elif c == "]":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        i = k + 1


def verified_dispatch(slice_c):
    """The verified loop's dispatch: {OP: [calls]} from the dispatch_*
    functions of vm_loop.c (case OP: call(s); ... break;), plus STOP from
    rocq_interprete_slice."""
    table = {}
    for m in re.finditer(r"\nvoid (dispatch_\w+)\(struct vm_state \*s, opcode_t op\) \{", slice_c):
        body = slice_c[m.end() - 1: match_brace(slice_c, m.end() - 1) + 1]
        if "switch (op)" not in body:
            continue
        for cm in re.finditer(r"case (\w+):(.*?)break;", body, re.S):
            op, stmts = cm.group(1), cm.group(2)
            code = re.sub(r"/\*.*?\*/", "", stmts, flags=re.S)
            calls = re.findall(r"(\w+)\(s\);", code)
            if not calls or calls[0] != "step_" + op:
                die("unexpected dispatch of %s: %r" % (op, code))
            if any(c not in ("step_" + op, "rocq_check_stack") for c in calls) or len(calls) > 2:
                die("unexpected calls for %s: %r" % (op, calls))
            if op in table:
                die("opcode %s dispatched twice" % op)
            table[op] = calls
    if "if (curr_instr == STOP) return step_STOP(s);" not in slice_c:
        die("STOP case of rocq_interprete_slice not found")
    table["STOP"] = ["step_STOP"]
    return table


def step_prototypes(sources):
    protos = {}
    for src in sources:
        for m in re.finditer(r"^(void|value) (step_\w+)\(struct vm_state \*s\) \{", src, re.M):
            protos[m.group(2)] = "%s %s(struct vm_state *s);" % (m.group(1), m.group(2))
    return protos


def vm_state_struct(state_h):
    m = re.search(r"\nstruct \[\[rc::refined_by.*?\nvm_state \{.*?\n\};", state_h, re.S)
    if not m:
        die("struct vm_state not found in vm_state.h")
    s = strip_rc_attributes(m.group(0).strip())
    s = re.sub(r"\n\s*\n", "\n", s)
    s = re.sub(r"struct\s+vm_state", "struct vm_state", s)
    return s


def register_macros(state_h):
    names = ["pc", "sp", "accu", "rocq_env", "rocq_extra_args", "rocq_global_data"]
    lines = []
    for n in names:
        m = re.search(r"^#define %s \(s->\w+\)$" % n, state_h, re.M)
        if not m:
            die("register macro %s not found in vm_state.h" % n)
        lines.append(m.group(0))
    return names, lines


def after_line(text, anchor, insert):
    i = text.find(anchor)
    if i < 0:
        die("anchor %r not found" % anchor)
    j = text.index("\n", i) + 1
    return text[:j] + insert + text[j:]


NO_THREADED = ("\n/* VMC: switch dispatch (THREADED_CODE off, as the verified copy;\n"
               "   tools/vmbuild/gen_hybrid.py). caml/config.h defines it. */\n"
               "#undef THREADED_CODE\n\n")


def gen_fix_code(fix_c):
    return after_line(fix_c, '#include "rocq_fix_code.h"', NO_THREADED)


def function_definitions(sources):
    """[(ret, name, params)] of the top-level function definitions of the
    verified .c files (unindented `ret name(params) {`; `ret` may be a
    pointer, as `value *rocq_closurerec_funs(...)`)."""
    defs = []
    for src in sources:
        for m in re.finditer(r"^(void|value|int)( \*| )(\w+)\(([^()]*)\) \{", src, re.M):
            defs.append((m.group(1) + m.group(2).rstrip(), m.group(3), m.group(4)))
    return defs


UINT63_H = "rocq_uint63_native.h"


def rename_upstream_duplicates(text, uint63_h, sources):
    """Rename upstream's definitions in rocq_uint63_native.h of the functions
    that vm_int63.c defines too (uint63_mulc, ...): rocq_interp.c includes
    that header, so without it the build has two definitions of each (a
    duplicate symbol in mode hybrid, a redefinition in the modes that
    #include the verified files). Upstream's copies were used only by the
    handlers the verified ones replace."""
    pat = r"^(?:static )?value (\w+)\("
    ours = {m.group(1) for src in sources for m in re.finditer(pat, src, re.M)}
    dups = sorted(n for n in re.findall(pat, uint63_h, re.M) if n in ours)
    inc = '#include "%s"\n' % UINT63_H
    if text.count(inc) != 1:
        die("%s include not found" % UINT63_H)
    before = "".join("#define %s vmc_upstream_%s\n" % (n, n) for n in dups)
    after = "".join("#undef %s\n" % n for n in dups)
    return text.replace(inc, before + inc + after, 1), dups


def defined_macros(sources):
    names = []
    for src in sources:
        for m in re.finditer(r"^\s*#\s*define\s+(\w+)", src, re.M):
            if m.group(1) not in names and not m.group(1).endswith("_H"):
                names.append(m.group(1))
    return names


def check_stack_block(interp):
    """The text of upstream's check_stack block, without its label and the
    final Next."""
    m = re.search(r"\n    check_stack:\n(.*?)\n      Next;\n", interp, re.S)
    if not m:
        die("check_stack block not found")
    return m.group(1)


VMC_INLINE = "static inline __attribute__((always_inline))"
# Field modes: the opcodes whose handler reads the struct's global_data
# (rocq_global_data) and that were checked by hand to read it only before
# their first call that may run a collection (rocq_alloc_small,
# caml_alloc_shr, rocq_check_stack, rocq_subst_instance_vm,
# rocq_caml_call{1,2,3}_vm): they run on the
# unrooted struct.
# Every other handler reading global_data or atom_tbl (found by
# root_readers) runs on a second struct whose two fields are GC roots.
GD_BEFORE_ALLOC = ["GETGLOBAL", "PUSHGETGLOBAL", "MAKESWITCHBLOCK", "SUBSTINSTANCE",
                   "CHECKCAMLCALL1", "CHECKCAMLCALL2", "CHECKCAMLCALL2_1", "CHECKCAMLCALL3_1"]
# Experiments (environment variable VMC_GLUE, comma-separated): rootall
# (field modes: no second struct, the struct's atom_tbl registered as a
# root);
# VMC_CFLAGS: extra C flags of kernel/byterun's stubs in the modes that
# #include the verified files (e.g. -falign-jumps=32).
GLUE = os.environ.get("VMC_GLUE", "").split(",")

# Modes whose registers are the struct's fields, except the ones listed:
# local register variables pinned to the registers of REG_MACROS, copied
# into the struct before each verified step and back after it.
FIELD_MODES = {
    "hybrid-nosync": [],
    "hybrid-regs": ["pc", "sp", "accu"],
    "hybrid-regs-env": ["pc", "sp", "accu", "rocq_env"],
    "hybrid-regs-pcsp": ["pc", "sp"],
}
REG_TYPES = {"pc": "code_t", "sp": "value *", "accu": "value", "rocq_env": "value"}
REG_FIELDS = {"pc": "pc", "sp": "sp", "accu": "accu", "rocq_env": "env",
              "rocq_extra_args": "extra_args"}
# The register macro of each local: upstream's PC_REG, SP_REG, ACCU_REG, and
# for rocq_env a callee-saved register upstream leaves free.
REG_MACROS = {"pc": "PC_REG", "sp": "SP_REG", "accu": "ACCU_REG", "rocq_env": "VMC_ENV_REG"}
ENV_REG_DEF = ("#if defined(PC_REG) && defined(__x86_64__)\n#define VMC_ENV_REG asm(\"%r12\")\n"
               "#elif defined(PC_REG) && defined(__aarch64__)\n#define VMC_ENV_REG asm(\"%x22\")\n"
               "#else\n#define VMC_ENV_REG\n#endif\n")


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", " ", text)


def root_readers(texts, table):
    """({OP}, {OP}): the opcodes whose handler (step_OP and the functions it
    calls, transitively; the definitions of the verified .c files and the
    static inline ones of the headers, compiled for the C compiler) reads
    rocq_global_data, resp. rocq_atom_tbl (vm_state.h's macros for the
    struct's fields global_data and atom_tbl)."""
    bodies = {}
    for src in texts:
        for m in re.finditer(r"^(?:static inline )?\w+\s+\**(\w+)\([^()]*\)\s*\{", src, re.M):
            bodies[m.group(1)] = strip_comments(src[m.end() - 1: match_brace(src, m.end() - 1) + 1])
    def reads(f, name, seen):
        if f in seen or f not in bodies:
            return False
        seen.add(f)
        b = bodies[f]
        return re.search(r"\b%s\b" % name, b) is not None or any(
            reads(g, name, seen) for g in re.findall(r"\b(\w+)\s*\(", b) if g != f)
    gd = {op for op in table if any(reads(c, "rocq_global_data", set()) for c in table[op])}
    at = {op for op in table if any(reads(c, "rocq_atom_tbl", set()) for c in table[op])}
    return gd, at


def gen_interp(interp, mode, table=None, protos=None, struct=None, regs=None,
               inline=None, rooted=()):
    """inline: None (hybrid), or (defs, macros, digest) for the single
    translation unit of modes hybrid-inline, hybrid-nosync, hybrid-regs*.
    rooted: (field modes) the opcodes run on the struct vmc_rst whose
    global_data and atom_tbl are GC roots."""
    text = after_line(interp, '#include "rocq_values.h"', NO_THREADED)
    if mode == "switch":
        return text, []
    nosync = mode in FIELD_MODES
    locals_ = FIELD_MODES.get(mode, [])
    fields = [r for r in REG_FIELDS if r not in locals_]
    names, reg_lines = regs
    cs = check_stack_block(interp)
    if inline is None:
        head = [
            "",
            "/* ==== VMC hybrid (tools/vmbuild/gen_hybrid.py) ====",
            "   The machine state of the verified handlers (c/src/vm_state.h, RefinedC",
            "   annotations removed; same declaration otherwise), the verified step",
            "   functions (c/src/vm_slice.c, vm_ext.c, vm_fix.c, vm_cofix.c, vm_force.c, vm_int63.c,",
            "   vm_parray.c,",
            "   compiled unchanged in their own translation units), and the trusted",
            "   functions they call, implemented here with upstream's own macros",
            "   (caml_alloc_shr, caml_initialize and caml_modify are OCaml's). */",
            "",
            struct,
            "",
            "_Static_assert(sizeof(struct vm_state) == 7 * sizeof(value), \"struct vm_state layout\");",
            "",
        ] + [protos[f] for f in sorted(protos)]
        tstatic = ""
    else:
        defs, macros, digest = inline
        head = [
            "",
            "/* ==== VMC %s (tools/vmbuild/gen_hybrid.py) ====" % mode,
            "   The verified handlers and loop (c/src/vm_slice.c, vm_ext.c, vm_fix.c,",
            "   vm_cofix.c, vm_force.c, vm_int63.c, vm_parray.c, vm_loop.c; sha256 of the verified",
            "   files: %s)" % digest,
            "   are #included below, in this translation unit, unchanged. Their",
            "   functions and the trusted functions are first declared static inline",
            "   always_inline, so that they are inlined into rocq_interprete as",
            "   upstream's handlers are; the verified loop (dispatch_*,",
            "   rocq_interprete_slice) is declared static and, unused, dropped. The",
            "   macros of the verified headers are saved before and restored after",
            "   the #include: upstream's code keeps OCaml's definitions. */",
            "",
            "struct vm_state;",
            "%s value rocq_alloc_small(struct vm_state *s, mlsize_t wosize, tag_t tag);" % VMC_INLINE,
            "%s void rocq_check_stack(struct vm_state *s);" % VMC_INLINE,
            "%s void rocq_ensure_stack(struct vm_state *s, int size);" % VMC_INLINE,
            "%s value rocq_subst_instance_vm(struct vm_state *s, value tosubst);" % VMC_INLINE,
            "%s value rocq_caml_call1_vm(struct vm_state *s, value f);" % VMC_INLINE,
            "%s value rocq_caml_call2_vm(struct vm_state *s, value f, value arg);" % VMC_INLINE,
            "%s value rocq_caml_call3_vm(struct vm_state *s, value f, value arg1, value arg2);" % VMC_INLINE,
        ]
        for ret, name, params in defs:
            st = "static" if name.startswith("dispatch") or name == "rocq_interprete_slice" else VMC_INLINE
            head.append("%s %s %s(%s);" % (st, ret, name, params))
        head += ['#pragma push_macro("%s")' % m for m in macros]
        head += ["#undef %s" % m for m in macros]
        head += ['#include "%s"' % f for f in VERIFIED_C]
        head += ["#undef %s" % m for m in macros]
        head += ['#pragma pop_macro("%s")' % m for m in macros]
        head += [
            "",
            "_Static_assert(sizeof(struct vm_state) == 7 * sizeof(value), \"struct vm_state layout\");",
        ]
        tstatic = VMC_INLINE + " "
    SYNC_GD = "vmc_st.global_data = rocq_global_data; vmc_st.atom_tbl = rocq_atom_tbl;"
    if locals_:
        sync = [
            "/* %s: the registers %s are local register" % (mode, ", ".join(locals_)),
            "   variables, copied into the struct before each verified step and",
            "   back after it; the other registers are the struct's fields (macros",
            "   in rocq_interprete); its global_data and atom_tbl (not GC roots) are",
            "   set from rocq_global_data and rocq_atom_tbl before each verified step",
            "   (dead stores, removed, before the handlers that do not read them). */",
            "#define VMC_SYNC_IN do { %s %s } while (0)"
            % (" ".join("vmc_st.%s = %s;" % (REG_FIELDS[r], r) for r in locals_), SYNC_GD),
            "#define VMC_SYNC_OUT do { %s } while (0)"
            % " ".join("%s = vmc_st.%s;" % (r, REG_FIELDS[r]) for r in locals_),
        ]
        if "rocq_env" in locals_:
            sync.append(ENV_REG_DEF)
    elif nosync:
        sync = [
            "/* hybrid-nosync: the registers are the struct's fields (macros in",
            "   rocq_interprete); its global_data and atom_tbl (not GC roots) are set",
            "   from rocq_global_data and rocq_atom_tbl before each verified step. */",
            "#define VMC_SYNC_IN do { %s } while (0)" % SYNC_GD,
            "#define VMC_SYNC_OUT do { } while (0)",
        ]
    else:
        sync = [
            "/* Register locals -> struct before a verified step, struct -> locals",
            "   after it. rocq_global_data and rocq_atom_tbl are not changed by the handlers; their",
            "   copies in the struct are set before each step (CAMLparam2 roots). */",
            "#define VMC_SYNC_IN do { vmc_st.pc = pc; vmc_st.sp = sp; vmc_st.accu = accu; \\",
            "    vmc_st.env = rocq_env; vmc_st.extra_args = rocq_extra_args; \\",
            "    vmc_st.global_data = rocq_global_data; vmc_st.atom_tbl = rocq_atom_tbl; } while (0)",
            "#define VMC_SYNC_OUT do { pc = vmc_st.pc; sp = vmc_st.sp; accu = vmc_st.accu; \\",
            "    rocq_env = vmc_st.env; rocq_extra_args = vmc_st.extra_args; \\",
            "    rocq_global_data = vmc_st.global_data; } while (0)",
        ]
    trusted = head + [
        "",
        "/* The register macros of c/src/vm_state.h: inside the trusted functions",
        "   below, upstream's macros (Setup_for_gc, Restore_after_gc, CHECK_STACK,",
        "   Handle_potential_exception) act on the struct. */",
    ] + reg_lines + [
        "",
        "/* Rocq_alloc_small(result, wosize, tag) of rocq_interp.c:118-129, i.e.",
        "   OCaml's Alloc_small with Setup_for_gc/Restore_after_gc around the",
        "   minor collection. */",
        tstatic + "value rocq_alloc_small(struct vm_state *s, mlsize_t wosize, tag_t tag) {",
        "  value vmc_result;",
        "  Rocq_alloc_small(vmc_result, wosize, tag);",
        "  return vmc_result;",
        "}",
        "",
        "/* The check_stack block of rocq_interprete (text copied from upstream;",
        "   its Next is the return). */",
        tstatic + "void rocq_check_stack(struct vm_state *s) {",
        cs,
        "}",
        "",
        "/* CHECK_STACK(size) (rocq_interp.c:103-109). */",
        tstatic + "void rocq_ensure_stack(struct vm_state *s, int size) {",
        "  CHECK_STACK(size);",
        "}",
        "",
        "/* The body of SUBSTINSTANCE around its call (rocq_interp.c:1408-1411). */",
        tstatic + "value rocq_subst_instance_vm(struct vm_state *s, value tosubst) {",
        "  value vmc_result;",
        "  Setup_for_caml_call;",
        "  vmc_result = rocq_subst_instance(accu, tosubst);",
        "  Restore_after_caml_call;",
        "  Handle_potential_exception(vmc_result);",
        "  return vmc_result;",
        "}",
        "",
        "/* The bodies of CHECKCAMLCALL1, CHECKCAMLCALL2(_1) and CHECKCAMLCALL3(_1)",
        "   around their callback (rocq_interp.c:1998-2001, 2013-2017, 2031-2035,",
        "   2071-2075); f is Field(rocq_global_data, *pc). */",
        tstatic + "value rocq_caml_call1_vm(struct vm_state *s, value f) {",
        "  value vmc_result;",
        "  Setup_for_caml_call;",
        "  vmc_result = caml_callback_exn(f, accu);",
        "  Restore_after_caml_call;",
        "  Handle_potential_exception(vmc_result);",
        "  return vmc_result;",
        "}",
        "",
        tstatic + "value rocq_caml_call2_vm(struct vm_state *s, value f, value arg) {",
        "  value vmc_result;",
        "  Setup_for_caml_call;",
        "  vmc_result = caml_callback2_exn(f, accu, arg);",
        "  Restore_after_caml_call;",
        "  Handle_potential_exception(vmc_result);",
        "  return vmc_result;",
        "}",
        "",
        tstatic + "value rocq_caml_call3_vm(struct vm_state *s, value f, value arg1, value arg2) {",
        "  value vmc_result;",
        "  Setup_for_caml_call;",
        "  vmc_result = caml_callback3_exn(f, accu, arg1, arg2);",
        "  Restore_after_caml_call;",
        "  Handle_potential_exception(vmc_result);",
        "  return vmc_result;",
        "}",
        "",
    ] + ["#undef %s" % n for n in names] + [""] + sync + [
        "/* ==== end VMC hybrid ==== */",
        "",
    ]
    anchor = "/* The interpreter itself */"
    if anchor not in text:
        die("interpreter anchor not found")
    text = text.replace(anchor, "\n".join(trusted) + "\n" + anchor, 1)

    decl_anchor = "  opcode_t curr_instr;\n#endif\n"
    if decl_anchor not in text:
        die("declaration anchor not found")
    if nosync:
        regs_decl = ("#ifdef PC_REG\n  register code_t pc PC_REG;\n  register value * sp SP_REG;\n"
                     "  register value accu ACCU_REG;\n#else\n  register code_t pc;\n"
                     "  register value * sp;\n  register value accu;\n#endif\n")
        if text.count(regs_decl) != 1:
            die("register declarations not found")
        if locals_:
            comment = (
                "  /* VMC %s: the registers %s are local register\n"
                "     variables (upstream's PC_REG, SP_REG, ACCU_REG where it pins them),\n"
                "     copied into the struct handed to the verified step functions\n"
                "     before each step and back after it; the other registers are the\n"
                "     struct's fields; its global_data and atom_tbl (not GC roots) are\n"
                "     set from rocq_global_data and rocq_atom_tbl before each step. */\n"
                % (mode, ", ".join(locals_)))
            decls = "".join(
                "#ifdef %s\n  register %s %s %s;\n#else\n  register %s %s;\n#endif\n"
                % (REG_MACROS[r], REG_TYPES[r], r, REG_MACROS[r], REG_TYPES[r], r)
                for r in locals_)
        else:
            comment = (
                "  /* VMC hybrid-nosync: the registers are the fields of the struct\n"
                "     handed to the verified step functions (no copy in and out); its\n"
                "     global_data and atom_tbl (not GC roots) are set from\n"
                "     rocq_global_data and rocq_atom_tbl before each step. */\n")
            decls = ""
        text = text.replace(regs_decl, (
            comment + "  struct vm_state vmc_st;\n" + decls
            + "".join("#define %s (vmc_st.%s)\n" % (r, REG_FIELDS[r]) for r in fields)
            + "  rocq_env = vmc_arg_env;\n  rocq_extra_args = vmc_arg_extra_args;\n"
            "  vmc_st.global_data = rocq_global_data;\n  vmc_st.atom_tbl = rocq_atom_tbl;\n"
            + ("  value *vmc_at_root = &vmc_st.atom_tbl;\n  CAMLxparamN(vmc_at_root, 1);\n" if "rootall" in GLUE else "")
            + ("  /* The struct of the handlers that read global_data or atom_tbl\n"
               "     after a call that may collect (%s): its two fields are roots. */\n"
               % ", ".join(sorted(rooted))
               + "  struct vm_state vmc_rst;\n  value *vmc_rgd_root = &vmc_rst.global_data, *vmc_rat_root = &vmc_rst.atom_tbl;\n"
               "  vmc_rst.global_data = rocq_global_data;\n  vmc_rst.atom_tbl = rocq_atom_tbl;\n"
               "  CAMLxparamN(vmc_rgd_root, 1);\n  CAMLxparamN(vmc_rat_root, 1);\n" if rooted else "")), 1)
        sig = "value rocq_env, long rocq_extra_args)\n{"
        if text.count(sig) != 1:
            die("signature of rocq_interprete not found")
        text = text.replace(sig, "value vmc_arg_env, long vmc_arg_extra_args)\n{", 1)
    else:
        text = text.replace(decl_anchor, decl_anchor + (
            "  /* VMC hybrid: the machine state handed to the verified step functions;\n"
            "     its global_data and atom_tbl are registered as local roots, as\n"
            "     rocq_global_data and rocq_atom_tbl. */\n"
            "  struct vm_state vmc_st;\n"
            "  value *vmc_gd_root = &vmc_st.global_data, *vmc_at_root = &vmc_st.atom_tbl;\n"
            "  vmc_st.global_data = rocq_global_data;\n"
            "  vmc_st.atom_tbl = rocq_atom_tbl;\n"
            "  CAMLxparamN(vmc_gd_root, 1);\n"
            "  CAMLxparamN(vmc_at_root, 1);\n"), 1)

    out, pos, done = [], 0, []
    for m in re.finditer(r"Instruct\s*\((\w+)\)\s*\{", text):
        op = m.group(1)
        if m.start() < pos or op not in table:
            continue
        ob = m.end() - 1
        cb = match_brace(text, ob)
        body = text[ob:cb + 1]
        labels = [l for l in re.findall(r"^\s*(\w+):\s*$", body, re.M) if l != "default"]
        calls = table[op]
        g = ["{ /* VMC hybrid: the verified handler (%s) */" % ", ".join(c + "()" for c in calls)]
        for lb in labels:
            g.append("      %s:" % lb)
        g.append("        VMC_SYNC_IN;")
        st = "vmc_st"
        if nosync and op in rooted:
            g.append("        vmc_rst = vmc_st; vmc_rst.global_data = rocq_global_data; vmc_rst.atom_tbl = rocq_atom_tbl;")
            st = "vmc_rst"
        if op == "STOP":
            g.append("        { value vmc_res = step_STOP(&vmc_st); CAMLreturn(vmc_res); }")
        else:
            for c in calls:
                g.append("        %s(&%s);" % (c, st))
            if st != "vmc_st":
                g.append("        vmc_st = %s;" % st)
            g.append("        VMC_SYNC_OUT;")
            g.append("        Next;")
        g.append("      }")
        out.append(text[pos:ob])
        out.append("\n".join(g))
        out.append("\n#if 0 /* VMC hybrid: upstream's handler */\n      Instruct(%s)" % op)
        out.append(body)
        out.append("\n#endif")
        pos = cb + 1
        done.append(op)
    out.append(text[pos:])
    missing = sorted(set(table) - set(done))
    if missing:
        die("verified opcodes without an upstream handler: %s" % missing)
    text = "".join(out)
    if nosync:
        m = re.search(r"\nvalue rocq_interprete\n\(code_t rocq_pc[^)]*\)\n\{", text)
        if not m:
            die("rocq_interprete not found")
        end = match_brace(text, m.end() - 1) + 1
        text = (text[:end] + "\n" + "".join("#undef %s\n" % r for r in fields)
                + text[end:])
    return text, done


LTO_CFLAGS = "-flto=auto -ffat-lto-objects"
# The modes that #include the verified files: jump targets aligned on 32
# bytes. The dispatch head (opcode load, bound check, table jump: 34 bytes)
# is the target of every handler's Next; its placement decided, from one
# build to the next, a front-end stall of up to 6.8 G cycles on int63.v
# (i7-1165G7, idq_uops_not_delivered.core; fewer instructions, +12-18 % time
# on church/int63). Aligned (32 or 64), the stall was gone.
ALIGN_FLAGS = ["-falign-jumps=32"]


def gen_dune(dune, mode):
    stanza = ("  (names rocq_fix_code rocq_float64 rocq_memory rocq_values rocq_interp)\n"
              "  (flags :standard (:include %{project_root}/config/dune.c_flags)))")
    if stanza not in dune:
        die("foreign_stubs stanza of kernel/byterun/dune not found")
    if mode == "hybrid-inline" or mode in FIELD_MODES:
        # rocq_interp.c includes the verified files: their RefinedC
        # annotations (-Wno-attributes) and <refinedc.h> (-I .).
        # ALIGN_FLAGS: see its definition. extra_deps: dune does not see the #include of .c files; without it
        # _build keeps the copies of the first build (stale verified code).
        return dune.replace(stanza, stanza[:-2] + (
            "\n  ; VMC %s: rocq_interp.c #includes %s\n"
            "  -Wno-attributes -I .%s)\n  (extra_deps %s))"
            % (mode, ", ".join(VERIFIED_C), "".join(" " + f for f in ALIGN_FLAGS + os.environ.get("VMC_CFLAGS", "").split()),
               " ".join(VERIFIED_C))), 1)
    extra = ("\n ; VMC hybrid: the verified handlers (c/src), compiled unchanged; GCC\n"
             " ; ignores their RefinedC annotations (C2x attributes), hence\n"
             " ; -Wno-attributes; -I . for <refinedc.h> (dune compiles in this\n"
             " ; directory; (include_dirs .) would make the stubs depend on the\n"
             " ; library built from them).\n"
             " (foreign_stubs\n"
             "  (language c)\n"
             "  (names VMC_NAMES)\n"
             "  (flags :standard (:include %{project_root}/config/dune.c_flags) -Wno-attributes\n"
             "   -I .))").replace("VMC_NAMES", " ".join(f[:-2] for f in VERIFIED_C))
    dune = dune.replace(stanza, stanza + extra, 1)
    if mode == "hybrid-lto":
        flags = "(:include %{project_root}/config/dune.c_flags)"
        if dune.count(flags) != 2:
            die("flags of the foreign_stubs stanzas not found")
        dune = dune.replace(flags, flags + " " + LTO_CFLAGS)
    return dune


def gen_root_dune(dune):
    """hybrid-lto: the executables (which link kernel/byterun's stubs) are
    linked with -flto, in the release profile used by -p."""
    rel = "(ocamlopt_flags :standard -O3 -unbox-closures))\n"
    if dune.count(rel) < 1:
        die("release env of the root dune file not found")
    return dune.replace(rel, rel[:-2] + (
        "\n          ; VMC hybrid-lto: link-time optimisation of the C stubs\n"
        "          (link_flags (:standard -ccopt -flto=auto)))\n"), 1)


VMC_AUDIT_MARK = "/* VMC audit */"


def audit_interp(text):
    """Insert vmc_audit_unverified at the top of every live case that runs
    upstream's handler (outside the #if 0 blocks that keep the replaced
    upstream handlers), and define it after the rocq_values.h include."""
    out, skip, names = [], False, []
    for line in text.split("\n"):
        out.append(line)
        if line.startswith("#if 0 /* VMC hybrid"):
            skip = True
            continue
        if skip and line.startswith("#endif"):
            skip = False
            continue
        m = re.search(r"Instruct\s*\(([A-Z0-9_]+)\)\s*\{", line)
        if not skip and m and "VMC hybrid" not in line and "#" not in line:
            out.append('        vmc_audit_unverified("%s"); %s' % (m.group(1), VMC_AUDIT_MARK))
            names.append(m.group(1))
    if not names:
        die("audit: no upstream handler found")
    defn = "\n".join([
        "",
        "/* VMC audit build (tools/vmbuild/gen_hybrid.py): stop when code that is",
        "   not verified runs. */",
        "#include <stdio.h>",
        "#include <stdlib.h>",
        "static void vmc_audit_unverified(const char *what) {",
        '  fprintf(stderr, "VMC AUDIT: unverified code executed: %s\\n", what);',
        "  fflush(stderr);",
        "  abort();",
        "}",
        ""])
    return after_line("\n".join(out), '#include "rocq_values.h"', defn), names


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True,
                    choices=["hybrid", "switch", "hybrid-lto", "hybrid-inline", "audit"] + list(FIELD_MODES))
    ap.add_argument("--root-dune", nargs=2, metavar=("IN", "OUT"))
    ap.add_argument("--upstream", required=True)
    ap.add_argument("--verified", required=True)
    ap.add_argument("--refinedc-h", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    audit = a.mode == "audit"
    if audit:
        a.mode = "hybrid-regs"

    rd = lambda d, f: open(os.path.join(d, f)).read()
    interp = rd(a.upstream, "rocq_interp.c")
    fix_c = rd(a.upstream, "rocq_fix_code.c")
    dune = rd(a.upstream, "dune")
    if "THREADED_CODE" not in interp or "VMC" in interp:
        die("%s/rocq_interp.c is not upstream's" % a.upstream)

    os.makedirs(a.out, exist_ok=True)
    wr = lambda f, s: open(os.path.join(a.out, f), "w").write(s)
    wr("rocq_fix_code.c", gen_fix_code(fix_c))
    if a.mode == "switch":
        wr("rocq_interp.c", gen_interp(interp, "switch")[0])
        wr("dune", dune)
        print("gen_hybrid: switch dispatch, upstream handlers")
        return

    sources = [rd(a.verified, f) for f in VERIFIED_C]
    slice_c = sources[VERIFIED_C.index("vm_loop.c")]
    state_h = rd(a.verified, "vm_state.h")
    table = verified_dispatch(slice_c)
    protos = step_prototypes(sources)
    for op, calls in table.items():
        if calls[0] not in protos:
            die("no definition of %s" % calls[0])
    inline = None
    if a.mode == "hybrid-inline" or a.mode in FIELD_MODES:
        h = hashlib.sha256()
        for f in VERIFIED_FILES:
            h.update(rd(a.verified, f).encode())
        verified_texts = [rd(a.verified, f) for f in VERIFIED_FILES]
        inline = (function_definitions(sources), defined_macros(verified_texts),
                  h.hexdigest())
    rooted = set()
    if a.mode in FIELD_MODES:
        gd, at = root_readers([rd(a.verified, f) for f in VERIFIED_FILES], table)
        if not set(GD_BEFORE_ALLOC) <= gd:
            die("GD_BEFORE_ALLOC lists opcodes that do not read global_data: %s"
                % sorted(set(GD_BEFORE_ALLOC) - gd))
        rooted = at | (gd - set(GD_BEFORE_ALLOC))
        print("gen_hybrid: read global_data: %s; atom_tbl: %s; run on the rooted struct: %s"
              % (" ".join(sorted(gd)), " ".join(sorted(at)), " ".join(sorted(rooted))))
        if "rootall" in GLUE:
            if gd - set(GD_BEFORE_ALLOC):
                die("rootall: global_data read by %s" % sorted(gd - set(GD_BEFORE_ALLOC)))
            rooted = set()
    text, done = gen_interp(interp, a.mode, table, protos, vm_state_struct(state_h),
                            register_macros(state_h), inline, rooted)
    text, dups = rename_upstream_duplicates(text, rd(a.upstream, UINT63_H), sources)
    print("gen_hybrid: upstream's %s renamed (defined by the verified files)" % " ".join(dups))
    if audit:
        text, unverified = audit_interp(text)
    wr("rocq_interp.c", text)
    wr("dune", gen_dune(dune, a.mode))
    if a.mode == "hybrid-lto":
        if not a.root_dune:
            die("mode hybrid-lto needs --root-dune")
        root = open(a.root_dune[0]).read()
        open(a.root_dune[1], "w").write(gen_root_dune(root))
    for f in VERIFIED_FILES:
        shutil.copyfile(os.path.join(a.verified, f), os.path.join(a.out, f))
    shutil.copyfile(a.refinedc_h, os.path.join(a.out, "refinedc.h"))
    if audit:
        print("gen_hybrid (audit): %d opcodes stop the run: %s"
              % (len(unverified), " ".join(unverified)))
    cs = sorted(op for op in done if "rocq_check_stack" in table[op])
    print("gen_hybrid (%s): %d opcodes run the verified step functions: %s"
          % (a.mode, len(done), " ".join(sorted(done))))
    print("gen_hybrid: followed by rocq_check_stack: %s" % " ".join(cs))


if __name__ == "__main__":
    main()
