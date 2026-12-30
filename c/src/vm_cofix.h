/* The cofixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1): CLOSURECOFIX and SETFIELD. One function step_<OP> each, and the
   parts of CLOSURECOFIX moved into helper functions, defined in
   vm_cofix.c; the specifications are here so that the dispatch loop
   (vm_loop.c) and the definitions share them. */
#ifndef VM_COFIX_H
#define VM_COFIX_H
#include "vm_state.h"

//@rc::import ModelCofix from VMC.Repr
//@rc::import CofixAlloc from VMC.Repr

/* SETFIELD n (rocq_interp.c:1143-1148): caml_modify(&Field(accu, n), *sp),
   the plain field write of ModelCofix.hz_setfield; the heap after it is
   ModelCofix.setfield_heap. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl w rest, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat ∧ stk = w :: rest}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some n}",
              "own p : {(L, pc0 + 1, drop 1 stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))]",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) SETFIELD (St pc0 stk a e x h)\
                  (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_setfield; first [eassumption|done|lia|(apply: operand_lookup; eassumption)].")]]
void step_SETFIELD(struct vm_state *s);

/* One accumulator of CLOSURECOFIX (rocq_interp.c:938-942, c/DISCREPANCIES.md
   row 197): [accumulate | Val_int(2) | Val_int(1)], allocated after a
   collection, pushed; accu points to it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{(3 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, WPtr b :: stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (WPtr b :: stk) (WPtr b) e x (<[b := cofix_accu0 acc]> h2))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_closurecofix_accu(struct vm_state *s);

/* The accumulators of CLOSURECOFIX (rocq_interp.c:937-943, c/DISCREPANCIES.md
   row 197): nf of them pushed (the last allocated on top), with the
   collections of CofixAlloc.accus_inv. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "nf @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ nf}",
               "{(truncn nf + 2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "bas : {list blk}", "aw : word", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0, (WPtr <$> bas) ++ stk, aw, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 ((WPtr <$> bas) ++ stk) aw e x H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}", "{vl_stk L2 = vl_stk L}",
              "{length bas = truncn nf}", "{accus_inv acc (e :: stk ++ ir_list (vl_gdp L)) h bas H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by cofix_side.")]]
void rocq_closurecofix_accus(struct vm_state *s, int nfunc);
/* The closure of the body of a cofixpoint, without its first two fields
   (rocq_interp.c:950-954, c/DISCREPANCIES.md rows 198, 201), allocated
   in the minor heap: the stack is ws1 (the nf accumulators), w (the type
   vector), ws2 (the free variables first); the fields from 2 are ws1, the
   nv free variables and w. */
[[rc::parameters("L : vmlay", "pc0 : Z", "ws1 : {list word}", "w : word", "ws2 : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, ws1 ++ w :: ws2, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>", "sz @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)]", "[vm_state_ptr p]",
               "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(truncn nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
               "{sz ≤ Max_young_wosize}", "{(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (truncn nv) ws2 ++ [w]) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_block_fill_next.",
              "all: try by vm_block_fill_start.", "all: try by cofix_blk.")]]
void rocq_closurecofix_small(struct vm_state *s, int nfunc, int nvars, int size);

/* The same in the major heap (rocq_interp.c:955-960). */
[[rc::parameters("L : vmlay", "pc0 : Z", "ws1 : {list word}", "w : word", "ws2 : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, ws1 ++ w :: ws2, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>", "sz @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)]", "[vm_state_ptr p]",
               "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(truncn nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
               "{Max_young_wosize < sz}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (truncn nv) ws2 ++ [w]) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_block_fill_next.",
              "all: try by vm_block_fill_start.", "all: try by cofix_blk.")]]
void rocq_closurecofix_shr(struct vm_state *s, int nfunc, int nvars, int size);
/* The closure of the body of the cofixpoint i (rocq_interp.c:947-962,
   c/DISCREPANCIES.md rows 198, 201): the block of rocq_closurecofix_small
   or _shr, then its code pointer pc + pc[i] (pc0 is the pc at the first
   body label) and Val_int(2). */
[[rc::parameters("L : vmlay", "pc0 : Z", "ws1 : {list word}", "w : word", "ws2 : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "sz : Z", "i : Z")]]
[[rc::args("p @ &own<{(L, pc0, ws1 ++ w :: ws2, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>",
           "sz @ int<i32>", "i @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)]", "[vm_state_ptr p]",
               "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(truncn nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}",
               "{sz ≤ max_int i32}", "{(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat}", "{0 ≤ i < nf}",
               "{0 ≤ pc0}", "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode (lbl_at (vl_prog L) pc0 (truncn i)) :: WInt 2 ::\
                     ws1 ++ take (truncn nv) ws2 ++ [w])]> h2))]",
              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by cofix_close.", "all: try by cofix_lbl.")]]
void rocq_closurecofix_clos(struct vm_state *s, int nfunc, int nvars, int size, int i);
/* The cofixpoint i (rocq_interp.c:946-967, c/DISCREPANCIES.md rows 198,
   201): its closure (rocq_closurecofix_clos), its atom [ATOM_COFIX_TAG |
   closure], written into field 2 of its accumulator bas !!! i
   (caml_modify). The stack is the nf accumulators, the type vector bt,
   then ws2, the free variables first; the step of CofixAlloc.funs_inv. */
[[rc::parameters("L : vmlay", "pc0 : Z", "bas : {list blk}", "bt : blk", "ws2 : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "sz : Z", "i : Z",
                 "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)} @ vm_state>", "nf @ int<i32>",
           "nv @ int<i32>", "sz @ int<i32>", "i @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)]", "[vm_state_ptr p]",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}",
               "{nf = Z.of_nat (length bas)}", "{0 ≤ nv}", "{(truncn nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}",
               "{sz ≤ max_int i32}", "{(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat}", "{0 ≤ i < nf}",
               "{0 ≤ pc0}", "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}",
               "{∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas\
                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 (truncn i) h}")]]
[[rc::exists("L2 : vmlay", "bf : blk", "bx : blk", "h3 : {gmap blk block}", "ba : blk")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, WPtr bf, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) (WPtr bf) e x\
                  (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx)))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}", "{vl_stk L2 = vl_stk L}",
              "{bas !! truncn i = Some ba}",
              "{funs_imp acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas\
                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) (truncn i) h (S (truncn i))\
                    (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by cofix_fun_post.", "all: try by cofix_proj.",
              "all: try by apply: tys_le_eq; reflexivity.")]]
void rocq_closurecofix_fun(struct vm_state *s, int nfunc, int nvars, int size, int i);
/* The cofixpoints of CLOSURECOFIX (rocq_interp.c:946-967,
   c/DISCREPANCIES.md rows 198, 201): rocq_closurecofix_fun for each. */
[[rc::parameters("L : vmlay", "pc0 : Z", "bas : {list blk}", "bt : blk", "ws2 : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "sz : Z",
                 "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)} @ vm_state>", "nf @ int<i32>",
           "nv @ int<i32>", "sz @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)]", "[vm_state_ptr p]",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}",
               "{nf = Z.of_nat (length bas)}", "{0 ≤ nv}", "{(truncn nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}",
               "{sz ≤ max_int i32}", "{(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat}",
               "{0 ≤ pc0}", "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}",
               "{∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas\
                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 0 h}")]]
[[rc::exists("L2 : vmlay", "aw : word", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, aw, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) aw e x H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}", "{vl_stk L2 = vl_stk L}",
              "{funs_imp acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas\
                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) 0 h (truncn nf) H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by cofix_funs_side.", "all: try by cofix_proj.")]]
void rocq_closurecofix_funs(struct vm_state *s, int nfunc, int nvars, int size);
/* CLOSURECOFIX after the push of accu (rocq_interp.c:924-971,
   c/DISCREPANCIES.md rows 199, 201): the type vector
   (rocq_closurerec_types, vm_fix.h), pushed, the accumulators, the
   cofixpoints, accu the accumulator start, the pops. pc0 is the pc at the
   first type label; the heap is CofixAlloc.funs_inv at nf. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "st : Z",
                 "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>", "st @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ pc0}", "{0 < nf}", "{0 ≤ nv}",
               "{0 ≤ st < nf}", "{nf + nv + 3 < 2 ^ 31}", "{(truncn (pc0 + 2 * nf) ≤ length (vl_prog L))%nat}",
               "{(truncn nv ≤ length stk)%nat}",
               "{∀ j, (j < truncn nf)%nat →\
                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧\
                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))}",
               "{(truncn nf + 7 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "stk2 : {list word}", "H : {gmap blk block}", "ba : blk")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0 + nf + nf, stk2, WPtr ba, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + nf + nf) stk2 (WPtr ba) e x H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{stk2 = drop (truncn nv) stk}",
              "{∃ bt bas h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧\
                  length bas = truncn nf ∧ bas !! truncn st = Some ba ∧\
                  funs_inv acc (lbls_at (vl_prog L) (pc0 + nf) (truncn nf)) (take (truncn nv) stk) bt bas\
                    (e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))\
                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2) (truncn nf) H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_label_bounds_lia.",
              "all: try by cofix_rest_side.", "all: try by cofix_rest_post.", "all: try by cofix_stack_le.",
              "all: try by cofix_proj.")]]
void rocq_closurecofix_rest(struct vm_state *s, int nfunc, int nvars, int start);

/* CLOSURECOFIX (rocq_interp.c:916-972): ModelCofix.hz_closurecofix
   (CofixAlloc.closurecofix_step). The collection of the allocation of the
   type vector is before the handler, the later ones inside it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ nf nv st, vl_operand L pc0 = Some nf ∧ vl_operand L (pc0 + 1) = Some nv ∧\
                  vl_operand L (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf + nv + 3 < 2 ^ 31 ∧\
                  (truncn (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧\
                  (truncn nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧\
                  (truncn nf + 8 ≤ stack_free L stk)%nat ∧\
                  ∀ j, (j < truncn nf)%nat →\
                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧\
                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{∃ h1 σ', rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧\
                  handler_z (vl_prog L) acc (vl_gdp L) CLOSURECOFIX (St pc0 stk a e x h1) σ' ∧\
                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_label_bounds_lia.",
              "all: try by cofix_step_side.")]]
void step_CLOSURECOFIX(struct vm_state *s);

#endif /* VM_COFIX_H */
