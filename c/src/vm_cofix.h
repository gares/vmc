/* The cofixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1): CLOSURECOFIX and SETFIELD. One function step_<OP> each, and the
   parts of CLOSURECOFIX moved into helper functions, defined in
   vm_cofix.c; the specifications are here so that the dispatch loop
   (vm_slice.c) and the definitions share them. */
#ifndef VM_COFIX_H
#define VM_COFIX_H
#include "vm_state.h"

//@rc::import ModelCofix from VMC.Repr

/* SETFIELD n (rocq_interp.c:1143-1148): caml_modify(&Field(accu, n), *sp),
   the plain field write of ModelCofix.hz_setfield; the heap after it is
   ModelCofix.setfield_heap. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl w rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat ∧ stk = w :: rest}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc0 + 1, drop 1 stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))]",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) SETFIELD (St pc0 stk a e x h)\
                  (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_setfield; first [eassumption|done|lia|(apply: operand_lookup; eassumption)].")]]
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
