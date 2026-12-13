#!/usr/bin/env python3
"""Generate the sources of a Rocq build (rocq/, 9.3.1) whose VM runs the verified C.

Usage: gen_hybrid.py --mode MODE --upstream BYTERUN --verified CSRC
                     --refinedc-h REFINEDC_H --out BYTERUN_OUT
                     [--root-dune ROOT_DUNE_IN ROOT_DUNE_OUT]

MODE is one of hybrid, switch, hybrid-lto, hybrid-inline, hybrid-nosync,
hybrid-regs, hybrid-regs-env, hybrid-regs-pcsp.

BYTERUN is upstream's kernel/byterun (read only), CSRC the verified copy
(c/src), BYTERUN_OUT the kernel/byterun of the copied Rocq tree to write
(it may be BYTERUN's copy itself). Files written:

  rocq_interp.c   upstream's, with THREADED_CODE off (switch dispatch); in
                  mode hybrid also: every opcode the verified dispatch loop
                  (vm_slice.c, rocq_interprete_slice and dispatch_*) handles
                  runs the verified step_<OP> on a struct vm_state synced
                  from/to the register locals, with the calls the verified
                  dispatch makes after it (rocq_check_stack for the opcodes
                  whose upstream handler ends in goto check_stack); the
                  trusted functions of c/src/vm_state.h are implemented
                  with upstream's macros (Rocq_alloc_small, CHECK_STACK,
                  the check_stack block).
  rocq_fix_code.c upstream's, with THREADED_CODE off (the opcodes in the
                  bytecode stay opcode numbers, as the switch expects).
  dune            (hybrid) upstream's, plus a foreign_stubs stanza compiling
                  the verified files.
  vm_slice.c vm_ext.c vm_ext.h vm_fix.c vm_fix.h vm_state.h vm_runtime.h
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
                 the step functions of vm_slice.c / vm_ext.c / vm_fix.c into
                 rocq_interprete at link time.
  hybrid-inline  one translation unit: rocq_interp.c #includes vm_slice.c,
                 vm_ext.c and vm_fix.c (the macros they define are saved and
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
                 is not a GC root (upstream's CAMLparam rocq_global_data
                 is): it is set from rocq_global_data before each verified
                 step and never copied back; the verified handlers read it
                 only before any allocation (GETGLOBAL, PUSHGETGLOBAL,
                 MAKESWITCHBLOCK before rocq_makeswitchblock_save). Its
                 atom_tbl, set from rocq_atom_tbl in the same way, is a
                 local root (CAMLxparam1): MAKEACCU reads it after its
                 allocation. With
                 every function inlined the struct's address does not
                 escape, so GCC can keep its fields in registers.
  hybrid-regs    as hybrid-nosync, but pc, sp, accu are local register
                 variables pinned to upstream's registers (PC_REG, SP_REG,
                 ACCU_REG: r15, r14, r13 on x86-64), copied into the struct
                 before each verified step and back after it (as hybrid's
                 sync, without the GC root); rocq_env, rocq_extra_args stay
                 the struct's fields.
  hybrid-regs-env  hybrid-regs, and rocq_env a local pinned to r12 (x86-64;
                 x22 on AArch64) too.
  hybrid-regs-pcsp hybrid-regs with only pc and sp pinned (accu a field).
"""
import argparse
import hashlib
import os
import re
import shutil
import sys

# The verified files (c/src) the builds compile; VERIFIED_C are the .c files,
# in the order of their #include (hybrid-inline and after).
VERIFIED_C = ["vm_slice.c", "vm_ext.c", "vm_fix.c"]
VERIFIED_FILES = VERIFIED_C + ["vm_ext.h", "vm_fix.h", "vm_state.h", "vm_runtime.h"]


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
    functions of vm_slice.c (case OP: call(s); ... break;), plus STOP from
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
    verified .c files (unindented `ret name(params) {`)."""
    defs = []
    for src in sources:
        for m in re.finditer(r"^(void|value|int) (\w+)\(([^()]*)\) \{", src, re.M):
            defs.append((m.group(1), m.group(2), m.group(3)))
    return defs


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


def gen_interp(interp, mode, table=None, protos=None, struct=None, regs=None,
               inline=None):
    """inline: None (hybrid), or (defs, macros, digest) for the single
    translation unit of modes hybrid-inline, hybrid-nosync, hybrid-regs*."""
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
            "   functions (c/src/vm_slice.c, vm_ext.c, vm_fix.c, compiled unchanged in",
            "   their own translation units), and the trusted functions they call,",
            "   implemented here with upstream's own macros. */",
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
            "   The verified handlers (c/src/vm_slice.c, vm_ext.c, vm_fix.c, sha256 of",
            "   the verified files: %s)" % digest,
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
    if locals_:
        sync = [
            "/* %s: the registers %s are local register" % (mode, ", ".join(locals_)),
            "   variables, copied into the struct before each verified step and",
            "   back after it; the other registers are the struct's fields (macros",
            "   in rocq_interprete); its global_data (not a GC root) and atom_tbl (a",
            "   local root: MAKEACCU reads it after its allocation) are set from",
            "   rocq_global_data and rocq_atom_tbl before each verified step. */",
            "#define VMC_SYNC_IN do { %s vmc_st.global_data = rocq_global_data; vmc_st.atom_tbl = rocq_atom_tbl; } while (0)"
            % " ".join("vmc_st.%s = %s;" % (REG_FIELDS[r], r) for r in locals_),
            "#define VMC_SYNC_OUT do { %s } while (0)"
            % " ".join("%s = vmc_st.%s;" % (r, REG_FIELDS[r]) for r in locals_),
        ]
        if "rocq_env" in locals_:
            sync.append(ENV_REG_DEF)
    elif nosync:
        sync = [
            "/* hybrid-nosync: the registers are the struct's fields (macros in",
            "   rocq_interprete); its global_data (not a GC root) and atom_tbl (a local",
            "   root: MAKEACCU reads it after its allocation) are set from",
            "   rocq_global_data and rocq_atom_tbl before each verified step. */",
            "#define VMC_SYNC_IN do { vmc_st.global_data = rocq_global_data; vmc_st.atom_tbl = rocq_atom_tbl; } while (0)",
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
                "     struct's fields; its global_data is set from rocq_global_data\n"
                "     before each step. */\n" % (mode, ", ".join(locals_)))
            decls = "".join(
                "#ifdef %s\n  register %s %s %s;\n#else\n  register %s %s;\n#endif\n"
                % (REG_MACROS[r], REG_TYPES[r], r, REG_MACROS[r], REG_TYPES[r], r)
                for r in locals_)
        else:
            comment = (
                "  /* VMC hybrid-nosync: the registers are the fields of the struct\n"
                "     handed to the verified step functions (no copy in and out); its\n"
                "     global_data is set from rocq_global_data before each step. */\n")
            decls = ""
        text = text.replace(regs_decl, (
            comment + "  struct vm_state vmc_st;\n" + decls
            + "".join("#define %s (vmc_st.%s)\n" % (r, REG_FIELDS[r]) for r in fields)
            + "  rocq_env = vmc_arg_env;\n  rocq_extra_args = vmc_arg_extra_args;\n"
            "  vmc_st.global_data = rocq_global_data;\n  vmc_st.atom_tbl = rocq_atom_tbl;\n"
            "  CAMLxparam1(vmc_st.atom_tbl);\n"), 1)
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
            "  vmc_st.global_data = rocq_global_data;\n"
            "  vmc_st.atom_tbl = rocq_atom_tbl;\n"
            "  CAMLxparam2(vmc_st.global_data, vmc_st.atom_tbl);\n"), 1)

    out, pos, done = [], 0, []
    for m in re.finditer(r"Instruct\((\w+)\)\s*\{", text):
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
        if op == "STOP":
            g.append("        { value vmc_res = step_STOP(&vmc_st); CAMLreturn(vmc_res); }")
        else:
            for c in calls:
                g.append("        %s(&vmc_st);" % c)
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


def gen_dune(dune, mode):
    stanza = ("  (names rocq_fix_code rocq_float64 rocq_memory rocq_values rocq_interp)\n"
              "  (flags :standard (:include %{project_root}/config/dune.c_flags)))")
    if stanza not in dune:
        die("foreign_stubs stanza of kernel/byterun/dune not found")
    if mode == "hybrid-inline" or mode in FIELD_MODES:
        # rocq_interp.c includes the verified files: their RefinedC
        # annotations (-Wno-attributes) and <refinedc.h> (-I .).
        return dune.replace(stanza, stanza[:-2] + (
            "\n  ; VMC %s: rocq_interp.c #includes vm_slice.c, vm_ext.c, vm_fix.c\n"
            "  -Wno-attributes -I .))" % mode), 1)
    extra = ("\n ; VMC hybrid: the verified handlers (c/src), compiled unchanged; GCC\n"
             " ; ignores their RefinedC annotations (C2x attributes), hence\n"
             " ; -Wno-attributes; -I . for <refinedc.h> (dune compiles in this\n"
             " ; directory; (include_dirs .) would make the stubs depend on the\n"
             " ; library built from them).\n"
             " (foreign_stubs\n"
             "  (language c)\n"
             "  (names vm_slice vm_ext vm_fix)\n"
             "  (flags :standard (:include %{project_root}/config/dune.c_flags) -Wno-attributes\n"
             "   -I .))")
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True,
                    choices=["hybrid", "switch", "hybrid-lto", "hybrid-inline"] + list(FIELD_MODES))
    ap.add_argument("--root-dune", nargs=2, metavar=("IN", "OUT"))
    ap.add_argument("--upstream", required=True)
    ap.add_argument("--verified", required=True)
    ap.add_argument("--refinedc-h", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()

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
    slice_c = sources[0]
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
    text, done = gen_interp(interp, a.mode, table, protos, vm_state_struct(state_h),
                            register_macros(state_h), inline)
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
    cs = sorted(op for op in done if "rocq_check_stack" in table[op])
    print("gen_hybrid (%s): %d opcodes run the verified step functions: %s"
          % (a.mode, len(done), " ".join(sorted(done))))
    print("gen_hybrid: followed by rocq_check_stack: %s" % " ".join(cs))


if __name__ == "__main__":
    main()
