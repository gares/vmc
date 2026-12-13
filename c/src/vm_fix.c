/* The fixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1,
   rocq_interp.c:772-1001); specifications in vm_fix.h. Every rewrite is
   next to its ORIG comment and listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_fix.h"

//@rc::import RulesExt from VMC.Repr (for proofs only)
//@rc::import RulesSave from VMC.Repr (for proofs only)
//@rc::import RulesMsb from VMC.Repr (for proofs only)
//@rc::import RulesGrabrec from VMC.Repr (for proofs only)

void step_PUSHOFFSETCLOSURE(struct vm_state *s) {
        print_instr("PUSHOFFSETCLOSURE");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (OFFSETCLOSURE) */
        print_instr("OFFSETCLOSURE");
        /* ORIG: accu = rocq_env - *pc++ * 3 * sizeof(value); */
        accu = (value) ((value *) rocq_env - *pc * 3);
        pc++;
}

void step_OFFSETCLOSURE(struct vm_state *s) {
        print_instr("OFFSETCLOSURE");
        /* ORIG: accu = rocq_env - *pc++ * 3 * sizeof(value); */
        accu = (value) ((value *) rocq_env - *pc * 3);
        pc++;
}

void step_PUSHOFFSETCLOSURE0(struct vm_state *s) {
        print_instr("PUSHOFFSETCLOSURE0");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (OFFSETCLOSURE0) */
        print_instr("OFFSETCLOSURE0");
        accu = rocq_env;
}

void step_OFFSETCLOSURE0(struct vm_state *s) {
        print_instr("OFFSETCLOSURE0");
        accu = rocq_env;
}

void step_PUSHOFFSETCLOSURE1(struct vm_state *s) {
        print_instr("PUSHOFFSETCLOSURE1");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (OFFSETCLOSURE1) */
        print_instr("OFFSETCLOSURE1");
        /* ORIG: accu = rocq_env - 3 * sizeof(value); */
        accu = (value) ((value *) rocq_env - 3);
}

void step_OFFSETCLOSURE1(struct vm_state *s) {
        print_instr("OFFSETCLOSURE1");
        /* ORIG: accu = rocq_env - 3 * sizeof(value); */
        accu = (value) ((value *) rocq_env - 3);
}

void rocq_grabrec_partial(struct vm_state *s) {
          mlsize_t num_args, i;
          num_args = 1 + rocq_extra_args; /* arg1 + extra args */
          if (num_args + 3 <= Max_young_wosize) {
            /* ORIG: Rocq_alloc_small(accu, num_args + 3, Closure_tag); */
            accu = rocq_alloc_small(s, num_args + 3, Closure_tag);
            Field(accu, 2) = rocq_env;
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>",
                           "i : {Z.of_nat k} @ int<u64>", "num_args : {1 + x} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}", "{3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))}",
                              "{∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest}",
                              "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{(k ≤ Z.to_nat (1 + x))%nat}", "{(Z.to_nat (1 + x) ≤ length stk)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k))]")]]
            for (i = 0; i < num_args; i++) Field(accu, i + 3) = sp[i];
          } else {
            accu = caml_alloc_shr(num_args + 3, Closure_tag);
            caml_initialize(&Field(accu, 2), rocq_env);
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>",
                           "i : {Z.of_nat k} @ int<u64>", "num_args : {1 + x} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}", "{3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))}",
                              "{∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest}",
                              "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{(k ≤ Z.to_nat (1 + x))%nat}", "{(Z.to_nat (1 + x) ≤ length stk)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k))]")]]
            for (i = 0; i < num_args; i++) caml_initialize(&Field(accu, i + 3), sp[i]);
          }
          /* ORIG: Code_val(accu) = pc - 3; */ /* Point to the preceding RESTART instr. */
          Field(accu, 0) = (value)(pc - 3);
          Field(accu, 1) = Val_int(2);
          sp += num_args;
          pc = LoadRA(sp[0]);
          rocq_env = sp[1];
          rocq_extra_args = Long_val(sp[2]);
          sp += 3;
}

int rocq_is_accu(value v) {
        return Is_accu(v);
}

void rocq_grabrec_closure(struct vm_state *s, int rec_pos) {
            mlsize_t i;
            if (rec_pos + 3 <= Max_young_wosize) {
              /* ORIG: Rocq_alloc_small(accu, rec_pos + 3, Closure_tag); */
              accu = rocq_alloc_small(s, rec_pos + 3, Closure_tag);
              Field(accu, 2) = rocq_env; // We store the fixpoint in the first field
              [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
              [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                             "s : p @ &own<{(vmlay_set_addr L A, pc0, drop k stk, WPtr b, e, x)} @ vm_state>")]]
              [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop k stk) (WPtr b) e x h2)]",
                                "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                                "{(k ≤ n)%nat}", "{(n ≤ length stk)%nat}",
                                "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat n + 3) Closure_tag]",
                                "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                    [uninit value_ly; uninit value_ly; e @ vmword (vmlay_set_addr L A)] (take k stk) (n - k))]")]]
              /* ORIG: for (i = 0; i < rec_pos; i++) Field(accu, i + 3) = *sp++; */ // Storing args
              for (i = 0; i < rec_pos; i++) { Field(accu, i + 3) = *sp; sp++; }
            } else {
              accu = caml_alloc_shr(rec_pos + 3, Closure_tag);
              caml_initialize(&Field(accu, 2), rocq_env);
              [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
              [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                             "s : p @ &own<{(vmlay_set_addr L A, pc0, drop k stk, WPtr b, e, x)} @ vm_state>")]]
              [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop k stk) (WPtr b) e x h2)]",
                                "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                                "{(k ≤ n)%nat}", "{(n ≤ length stk)%nat}",
                                "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat n + 3) Closure_tag]",
                                "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                    [uninit value_ly; uninit value_ly; e @ vmword (vmlay_set_addr L A)] (take k stk) (n - k))]")]]
              /* ORIG: for (i = 0; i < rec_pos; i++) caml_initialize(&Field(accu, i + 3), *sp++); */
              for (i = 0; i < rec_pos; i++) { caml_initialize(&Field(accu, i + 3), *sp); sp++; }
            }
            /* ORIG: Code_val(accu) = pc; */ /* Point to the next RESTART instr. */
            Field(accu, 0) = (value)pc;
            Field(accu, 1) = Val_int(2);
}

void rocq_grabrec_atom(struct vm_state *s) {
            value block;
            /* ORIG: Rocq_alloc_small(block, 2, ATOM_FIX_TAG); */
            block = rocq_alloc_small(s, 2, ATOM_FIX_TAG);
            /* ORIG: Field(block, 0) = *sp++; */
            Field(block, 0) = *sp;
            sp++;
            Field(block, 1) = accu;
            accu = block;
}

void rocq_grabrec_accu(struct vm_state *s, mlsize_t sz) {
            mlsize_t i;
            value block;
            if (sz <= Max_young_wosize) {
              /* ORIG: Rocq_alloc_small(block, sz, Closure_tag); */
              block = rocq_alloc_small(s, sz, Closure_tag);
              Field(block, 2) = accu;
              [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "j : nat")]]
              [[rc::inv_vars("i : {Z.of_nat j} @ int<u64>",
                             "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (j - 3) stk, a, e, x)} @ vm_state>",
                             "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>")]]
              [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (j - 3) stk) a e x h2)]",
                                "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                                "{(3 ≤ j)%nat}", "{(j - 3 ≤ Z.to_nat (sz - 3))%nat}", "{3 ≤ sz}", "{(Z.to_nat (sz - 3) ≤ length stk)%nat}",
                                "{∃ c e' x' rest, drop (Z.to_nat (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest}",
                                "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
                                "{n0 = length (vl_prog L)}", "{(0 < length (vl_prog L))%nat}", "{0 ≤ (vl_code L).2}",
                                "{(vl_code L).2 + 4 * length (vl_prog L) < max_int i64}",
                                "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                                "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                    [uninit value_ly; uninit value_ly; a @ vmword (vmlay_set_addr L A)] (take (j - 3) stk) (Z.to_nat (sz - 3) - (j - 3)))]")]]
              /* ORIG: for (i = 3; i < sz; ++i) Field(block, i) = *sp++; */
              for (i = 3; i < sz; ++i) { Field(block, i) = *sp; sp++; }
            } else {
              block = caml_alloc_shr(sz, Closure_tag);
              caml_initialize(&Field(block, 2), accu);
              [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "j : nat")]]
              [[rc::inv_vars("i : {Z.of_nat j} @ int<u64>",
                             "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (j - 3) stk, a, e, x)} @ vm_state>",
                             "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>")]]
              [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (j - 3) stk) a e x h2)]",
                                "{collect (a :: e :: stk ++ [vl_gdp L]) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                                "{(3 ≤ j)%nat}", "{(j - 3 ≤ Z.to_nat (sz - 3))%nat}", "{3 ≤ sz}", "{(Z.to_nat (sz - 3) ≤ length stk)%nat}",
                                "{∃ c e' x' rest, drop (Z.to_nat (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest}",
                                "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
                                "{n0 = length (vl_prog L)}", "{(0 < length (vl_prog L))%nat}", "{0 ≤ (vl_code L).2}",
                                "{(vl_code L).2 + 4 * length (vl_prog L) < max_int i64}",
                                "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag]",
                                "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                    [uninit value_ly; uninit value_ly; a @ vmword (vmlay_set_addr L A)] (take (j - 3) stk) (Z.to_nat (sz - 3) - (j - 3)))]")]]
              /* ORIG: for (i = 3; i < sz; ++i) caml_initialize(&Field(block, i), *sp++); */
              for (i = 3; i < sz; ++i) { caml_initialize(&Field(block, i), *sp); sp++; }
            }
            /* ORIG: Code_val(block) = accumulate; */
            Field(block, 0) = (value)accumulate;
            Field(block, 1) = Val_int(2);
            accu = block;
            pc = LoadRA(sp[0]);
            rocq_env = sp[1];
            rocq_extra_args = Long_val(sp[2]);
            sp += 3;
}

void rocq_grabrec_env(struct vm_state *s) {
          pc++; /* Skip the next RESTART, then point rocq_env at the free variables. */
          /* ORIG: rocq_env = rocq_env + (Int_val(Field(rocq_env, 1)) - 2) * sizeof(value); */
          rocq_env = (value) ((value *) rocq_env + (Int_val(Field(rocq_env, 1)) - 2));
}

void rocq_grabrec_accumulator(struct vm_state *s, int rec_pos) {
            mlsize_t num_args, sz, i;
            value block;
            /* Construction of fixpoint applied to its [rec_pos-1] first arguments */
            /* ORIG: if (rec_pos + 3 <= Max_young_wosize) { ... } else { ... } Code_val(accu) = pc; Field(accu, 1) = Val_int(2); */
            rocq_grabrec_closure(s, rec_pos);
            /* Construction of the atom */
            /* ORIG: Rocq_alloc_small(block, 2, ATOM_FIX_TAG); Field(block, 0) = *sp++; Field(block, 1) = accu; accu = block; */
            rocq_grabrec_atom(s);
            /* Construction of the accumulator */
            num_args = rocq_extra_args - rec_pos;
            sz = 3 + num_args;
            /* ORIG: if (sz <= Max_young_wosize) { ... } else { ... } Code_val(block) = accumulate; Field(block, 1) = Val_int(2); accu = block; pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
            rocq_grabrec_accu(s, sz);
}

void step_GRABREC(struct vm_state *s) {
        /* ORIG: int rec_pos = *pc++; */ /* commence a zero */
        int rec_pos = *pc;
        pc++;
        print_instr("GRABREC");
        /* ORIG: if (rec_pos <= rocq_extra_args && !Is_accu(sp[rec_pos])) { */
        if (rec_pos <= rocq_extra_args && !rocq_is_accu(sp[rec_pos])) {
          /* ORIG: pc++; rocq_env = rocq_env + (Int_val(Field(rocq_env, 1)) - 2) * sizeof(value); */
          rocq_grabrec_env(s);
        } else {
          if (rocq_extra_args < rec_pos) {
            /* Partial application */
            /* ORIG: mlsize_t num_args, i; num_args = 1 + rocq_extra_args; if (num_args + 3 <= Max_young_wosize) { ... } else { ... } Code_val(accu) = pc - 3; Field(accu, 1) = Val_int(2); sp += num_args; pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
            rocq_grabrec_partial(s);
          } else {
            /* The recursive argument is an accumulator */
            /* ORIG: mlsize_t num_args, sz, i; value block; ... sp += 3; */
            rocq_grabrec_accumulator(s, rec_pos);
          }
        }
}
