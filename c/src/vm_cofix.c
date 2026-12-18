/* The cofixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1,
   rocq_interp.c:916-972 and 1143-1148): CLOSURECOFIX and SETFIELD;
   specifications in vm_cofix.h. Every rewrite is next to its ORIG comment
   and listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_fix.h"
#include "vm_cofix.h"

//@rc::import RulesExt from VMC.Repr (for proofs only)
//@rc::import RulesCofix from VMC.Repr (for proofs only)

void step_SETFIELD(struct vm_state *s) {
        print_instr("SETFIELD");
        caml_modify(&Field(accu, *pc),*sp);
        sp++; pc++;
}

/* One accumulator of CLOSURECOFIX (vm_cofix.h, c/DISCREPANCIES.md row 197):
   the body of the loop of the handler. */
void rocq_closurecofix_accu(struct vm_state *s) {
          /* ORIG: Rocq_alloc_small(accu, 3, Closure_tag); */
          accu = rocq_alloc_small(s, 3, Closure_tag);
          /* ORIG: Code_val(accu) = accumulate; */
          Field(accu, 0) = (value)accumulate;
          Field(accu, 1) = Val_int(2);
          Field(accu, 2) = Val_int(1);
          /* ORIG: *--sp=accu; */
          sp = sp - 1;
          *sp = accu;
}

/* The accumulators of CLOSURECOFIX (vm_cofix.h, c/DISCREPANCIES.md row
   197): the loop of the handler, its body in rocq_closurecofix_accu. */
void rocq_closurecofix_accus(struct vm_state *s, int nfunc) {
        int i;
        /* ORIG: for(i=0; i < nfunc; i++) { Rocq_alloc_small(accu, 3, Closure_tag); ... *--sp=accu; } */
        for(i=0; i < nfunc; i++) {
          rocq_closurecofix_accu(s);
        }
}

/* The closure of the body of a cofixpoint, allocated in the minor heap
   (vm_cofix.h, c/DISCREPANCIES.md row 198): its environment copied from
   the stack, the code pointer and field 1 not yet written. */
void rocq_closurecofix_small(struct vm_state *s, value *p, int nfunc, int nvars, int size) {
            int j;
            /* ORIG: Rocq_alloc_small(accu, size, Closure_tag); */
            accu = rocq_alloc_small(s, size, Closure_tag);
            for (j = 0; j < nfunc; ++j) Field(accu, j + 2) = p[j];
            Field(accu, size - 1) = p[nfunc];
            for (j = nfunc + 1; j <= nfunc + nvars; ++j) Field(accu, j + 1) = p[j];
}

/* The same in the major heap (vm_cofix.h, c/DISCREPANCIES.md row 198). */
void rocq_closurecofix_shr(struct vm_state *s, value *p, int nfunc, int nvars, int size) {
            int j;
            accu = caml_alloc_shr(size, Closure_tag);
            for (j = 0; j < nfunc; ++j) caml_initialize(&Field(accu, j + 2), p[j]);
            caml_initialize(&Field(accu, size - 1), p[nfunc]);
            for (j = nfunc + 1; j <= nfunc + nvars; ++j) caml_initialize(&Field(accu, j + 1), p[j]);
}

/* The closure of the body of the cofixpoint i (vm_cofix.h,
   c/DISCREPANCIES.md row 198): allocated, filled, complete on return. */
void rocq_closurecofix_clos(struct vm_state *s, value *p, int nfunc, int nvars, int size, int i) {
          if (size <= Max_young_wosize) {
            /* ORIG: Rocq_alloc_small(accu, size, Closure_tag); for (j = 0; j < nfunc; ++j) Field(accu, j + 2) = p[j]; Field(accu, size - 1) = p[nfunc]; for (j = nfunc + 1; j <= nfunc + nvars; ++j) Field(accu, j + 1) = p[j]; */
            rocq_closurecofix_small(s, p, nfunc, nvars, size);
          } else {
            /* ORIG: accu = caml_alloc_shr(size, Closure_tag); for (j = 0; j < nfunc; ++j) caml_initialize(&Field(accu, j + 2), p[j]); caml_initialize(&Field(accu, size - 1), p[nfunc]); for (j = nfunc + 1; j <= nfunc + nvars; ++j) caml_initialize(&Field(accu, j + 1), p[j]); */
            rocq_closurecofix_shr(s, p, nfunc, nvars, size);
          }
          /* ORIG: Code_val(accu) = pc+pc[i]; */
          Field(accu, 0) = (value)(pc+pc[i]);
          Field(accu, 1) = Val_int(2);
}

/* The cofixpoint i (vm_cofix.h, c/DISCREPANCIES.md row 198): the body of
   the second loop of the handler. */
void rocq_closurecofix_fun(struct vm_state *s, value *p, int nfunc, int nvars, int size, int i) {
          value block;
          /* ORIG: if (size <= Max_young_wosize) { ... } else { ... } Code_val(accu) = pc+pc[i]; Field(accu, 1) = Val_int(2); */
          rocq_closurecofix_clos(s, p, nfunc, nvars, size, i);
          /* ORIG: Rocq_alloc_small(block, 1, ATOM_COFIX_TAG); */
          block = rocq_alloc_small(s, 1, ATOM_COFIX_TAG);
          Field(block, 0) = accu;
          /* update the accumulate block */
          caml_modify(&Field(p[i], 2), block);
}

/* The cofixpoints of CLOSURECOFIX (vm_cofix.h, c/DISCREPANCIES.md row 198):
   the second loop of the handler, its body in rocq_closurecofix_fun. */
void rocq_closurecofix_funs(struct vm_state *s, value *p, int nfunc, int nvars, int size) {
        int i;
        /* ORIG: for (i=0; i < nfunc; i++) { value block; ... caml_modify(&Field(p[i], 2), block); } */
        for (i=0; i < nfunc; i++) {
          rocq_closurecofix_fun(s, p, nfunc, nvars, size, i);
        }
}

/* CLOSURECOFIX after the push of accu (vm_cofix.h, c/DISCREPANCIES.md row
   199): the code of the handler. */
void rocq_closurecofix_rest(struct vm_state *s, int nfunc, int nvars, int start) {
        int size;
        value * p;
        /* construction du vecteur de type */
        /* ORIG: if (nfunc <= Max_young_wosize) { ... } else { ... } for(i = 0; i < nfunc; i++) { ... } */
        rocq_closurerec_types(s, nfunc);
        pc += nfunc;
        /* ORIG: *--sp=accu; */
        sp = sp - 1;
        *sp = accu;

        /* Creation des blocks accumulate */
        /* ORIG: for(i=0; i < nfunc; i++) { ... } */
        rocq_closurecofix_accus(s, nfunc);
        /* creation des fonction cofix */

        p = sp;
        size = nfunc + nvars + 3;
        /* ORIG: for (i=0; i < nfunc; i++) { ... } */
        rocq_closurecofix_funs(s, p, nfunc, nvars, size);
        pc += nfunc;
        accu = p[start];
        sp = p + nfunc + 1 + nvars;
}

void step_CLOSURECOFIX(struct vm_state *s) {
        /* ORIG: int nfunc = *pc++; */
        int nfunc = *pc;
        pc++;
        /* ORIG: int nvars = *pc++; */
        int nvars = *pc;
        pc++;
        /* ORIG: int start = *pc++; */
        int start = *pc;
        pc++;
        int i, j , size;
        value * p;
        print_instr("CLOSURECOFIX");
        /* ORIG: if (nvars > 0) *--sp = accu; */
        if (nvars > 0) { sp = sp - 1; *sp = accu; }
        /* ORIG: if (nfunc <= Max_young_wosize) { ... } ... sp = p + nfunc + 1 + nvars; */
        rocq_closurecofix_rest(s, nfunc, nvars, start);
        print_instr("ici4");
}
