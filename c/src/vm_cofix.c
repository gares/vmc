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
        [[rc::exists("L1 : vmlay", "ws : {list word}", "aw : word", "H : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                       "s : p @ &own<{(L1, pc0, ws, aw, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem L1 (St pc0 ws aw e x H)]",
                          "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
                          "{vl_prog L1 = vl_prog L}", "{vl_cap L1 = vl_cap L}", "{vl_atoms L1 = vl_atoms L}",
                          "{vl_gdp L1 = vl_gdp L}", "{vl_code L1 = vl_code L}", "{vl_stk L1 = vl_stk L}",
                          "{(k ≤ Z.to_nat nf)%nat}",
                          "{∃ bas, ws = (WPtr <$> bas) ++ stk ∧ length bas = k ∧\
                              accus_inv acc (e :: stk ++ ir_list (vl_gdp L)) h bas H}")]]
        /* ORIG: for(i=0; i < nfunc; i++) { Rocq_alloc_small(accu, 3, Closure_tag); ... *--sp=accu; } */
        for(i=0; i < nfunc; i++) {
          rocq_closurecofix_accu(s);
        }
}

/* The closure of the body of a cofixpoint, allocated in the minor heap
   (vm_cofix.h, c/DISCREPANCIES.md rows 198, 201): its environment copied
   from the stack, the code pointer and field 1 not yet written. */
void rocq_closurecofix_small(struct vm_state *s, int nfunc, int nvars, int size) {
            int j;
            /* ORIG: Rocq_alloc_small(accu, size, Closure_tag); */
            accu = rocq_alloc_small(s, size, Closure_tag);
            /* ORIG: for (j = 0; j < nfunc; ++j) Field(accu, j + 2) = p[j]; */
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("j : {Z.of_nat k} @ int<i32>",
                           "s : p @ &own<{(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
                              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(Z.to_nat nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
                              "{(k ≤ length ws1)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k ws1) (Z.to_nat sz - 2 - k))]")]]
            for (j = 0; j < nfunc; ++j) Field(accu, j + 2) = sp[j];
            /* ORIG: Field(accu, size - 1) = p[nfunc]; */
            Field(accu, size - 1) = sp[nfunc];
            /* ORIG: for (j = nfunc + 1; j <= nfunc + nvars; ++j) Field(accu, j + 1) = p[j]; */
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : Z")]]
            [[rc::inv_vars("j : {k} @ int<i32>",
                           "s : p @ &own<{(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
                              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(Z.to_nat nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
                              "{nf + 1 ≤ k ≤ nf + nv + 1}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (cofix_ctys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (Z.to_nat (k - nf - 1)) ws2) (Z.to_nat (nf + nv + 1 - k)) (w @ vmword (vmlay_set_addr L A)))]")]]
            for (j = nfunc + 1; j <= nfunc + nvars; ++j) Field(accu, j + 1) = sp[j];
}

/* The same in the major heap (vm_cofix.h, c/DISCREPANCIES.md rows 198,
   201). */
void rocq_closurecofix_shr(struct vm_state *s, int nfunc, int nvars, int size) {
            int j;
            accu = caml_alloc_shr(size, Closure_tag);
            /* ORIG: for (j = 0; j < nfunc; ++j) caml_initialize(&Field(accu, j + 2), p[j]); */
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("j : {Z.of_nat k} @ int<i32>",
                           "s : p @ &own<{(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
                              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(Z.to_nat nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
                              "{(k ≤ length ws1)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k ws1) (Z.to_nat sz - 2 - k))]")]]
            for (j = 0; j < nfunc; ++j) caml_initialize(&Field(accu, j + 2), sp[j]);
            /* ORIG: caml_initialize(&Field(accu, size - 1), p[nfunc]); */
            caml_initialize(&Field(accu, size - 1), sp[nfunc]);
            /* ORIG: for (j = nfunc + 1; j <= nfunc + nvars; ++j) caml_initialize(&Field(accu, j + 1), p[j]); */
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : Z")]]
            [[rc::inv_vars("j : {k} @ int<i32>",
                           "s : p @ &own<{(vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)} @ vm_state>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)]",
                              "{collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{nf = Z.of_nat (length ws1)}", "{0 ≤ nv}", "{(Z.to_nat nv ≤ length ws2)%nat}", "{sz = (nf + nv + 3)%Z}", "{sz ≤ max_int i32}",
                              "{nf + 1 ≤ k ≤ nf + nv + 1}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (cofix_ctys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (Z.to_nat (k - nf - 1)) ws2) (Z.to_nat (nf + nv + 1 - k)) (w @ vmword (vmlay_set_addr L A)))]")]]
            for (j = nfunc + 1; j <= nfunc + nvars; ++j) caml_initialize(&Field(accu, j + 1), sp[j]);
}

/* The closure of the body of the cofixpoint i (vm_cofix.h,
   c/DISCREPANCIES.md row 198): allocated, filled, complete on return. */
void rocq_closurecofix_clos(struct vm_state *s, int nfunc, int nvars, int size, int i) {
          if (size <= Max_young_wosize) {
            /* ORIG: Rocq_alloc_small(accu, size, Closure_tag); for (j = 0; j < nfunc; ++j) Field(accu, j + 2) = p[j]; Field(accu, size - 1) = p[nfunc]; for (j = nfunc + 1; j <= nfunc + nvars; ++j) Field(accu, j + 1) = p[j]; */
            rocq_closurecofix_small(s, nfunc, nvars, size);
          } else {
            /* ORIG: accu = caml_alloc_shr(size, Closure_tag); for (j = 0; j < nfunc; ++j) caml_initialize(&Field(accu, j + 2), p[j]); caml_initialize(&Field(accu, size - 1), p[nfunc]); for (j = nfunc + 1; j <= nfunc + nvars; ++j) caml_initialize(&Field(accu, j + 1), p[j]); */
            rocq_closurecofix_shr(s, nfunc, nvars, size);
          }
          /* ORIG: Code_val(accu) = pc+pc[i]; */
          Field(accu, 0) = (value)(pc+pc[i]);
          Field(accu, 1) = Val_int(2);
}

/* The cofixpoint i (vm_cofix.h, c/DISCREPANCIES.md rows 198, 201): the
   body of the second loop of the handler. */
void rocq_closurecofix_fun(struct vm_state *s, int nfunc, int nvars, int size, int i) {
          value block;
          /* ORIG: if (size <= Max_young_wosize) { ... } else { ... } Code_val(accu) = pc+pc[i]; Field(accu, 1) = Val_int(2); */
          rocq_closurecofix_clos(s, nfunc, nvars, size, i);
          /* ORIG: Rocq_alloc_small(block, 1, ATOM_COFIX_TAG); */
          block = rocq_alloc_small(s, 1, ATOM_COFIX_TAG);
          Field(block, 0) = accu;
          /* update the accumulate block */
          /* ORIG: caml_modify(&Field(p[i], 2), block); */
          caml_modify(&Field(sp[i], 2), block);
}

/* The cofixpoints of CLOSURECOFIX (vm_cofix.h, c/DISCREPANCIES.md rows 198,
   201): the second loop of the handler, its body in rocq_closurecofix_fun. */
void rocq_closurecofix_funs(struct vm_state *s, int nfunc, int nvars, int size) {
        int i;
        /* ORIG: for (i=0; i < nfunc; i++) { value block; ... caml_modify(&Field(p[i], 2), block); } */
        [[rc::exists("L1 : vmlay", "aw : word", "H : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                       "s : p @ &own<{(L1, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, aw, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem L1 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) aw e x H)]",
                          "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
                          "{vl_prog L1 = vl_prog L}", "{vl_cap L1 = vl_cap L}", "{vl_atoms L1 = vl_atoms L}",
                          "{vl_gdp L1 = vl_gdp L}", "{vl_code L1 = vl_code L}", "{vl_stk L1 = vl_stk L}",
                          "{(k ≤ Z.to_nat nf)%nat}",
                          "{funs_imp acc (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (take (Z.to_nat nv) ws2) bt bas(e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) 0 h k H}")]]
        for (i=0; i < nfunc; i++) {
          rocq_closurecofix_fun(s, nfunc, nvars, size, i);
        }
}

/* CLOSURECOFIX after the push of accu (vm_cofix.h, c/DISCREPANCIES.md rows
   199, 201): the code of the handler. */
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

        /* ORIG: p = sp; */
        size = nfunc + nvars + 3;
        /* ORIG: for (i=0; i < nfunc; i++) { ... } */
        rocq_closurecofix_funs(s, nfunc, nvars, size);
        pc += nfunc;
        /* ORIG: accu = p[start]; */
        accu = sp[start];
        /* ORIG: sp = p + nfunc + 1 + nvars; */
        sp = sp + nfunc + 1 + nvars;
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
