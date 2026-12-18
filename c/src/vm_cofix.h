/* The cofixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1): CLOSURECOFIX and SETFIELD. One function step_<OP> each, and the
   parts of CLOSURECOFIX moved into helper functions, defined in
   vm_cofix.c; the specifications are here so that the dispatch loop
   (vm_slice.c) and the definitions share them. */
#ifndef VM_COFIX_H
#define VM_COFIX_H
#include "vm_state.h"

void step_SETFIELD(struct vm_state *s);

void rocq_closurecofix_accu(struct vm_state *s);
void rocq_closurecofix_accus(struct vm_state *s, int nfunc);
void rocq_closurecofix_small(struct vm_state *s, value *p, int nfunc, int nvars, int size);
void rocq_closurecofix_shr(struct vm_state *s, value *p, int nfunc, int nvars, int size);
void rocq_closurecofix_clos(struct vm_state *s, value *p, int nfunc, int nvars, int size, int i);
void rocq_closurecofix_fun(struct vm_state *s, value *p, int nfunc, int nvars, int size, int i);
void rocq_closurecofix_funs(struct vm_state *s, value *p, int nfunc, int nvars, int size);
void rocq_closurecofix_rest(struct vm_state *s, int nfunc, int nvars, int start);
void step_CLOSURECOFIX(struct vm_state *s);

#endif /* VM_COFIX_H */
