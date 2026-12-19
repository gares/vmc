/* Verification-friendly slice of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1): the handlers of ACC, ACCn, PUSH, MAKEBLOCK*, APPLY*, GRAB, RETURN,
   CLOSURE, SWITCH, ACCUMULATE and STOP, one function step_<OP> each;
   specifications in vm_slice.h, dispatch loop in vm_loop.c.

   The bodies are copied from rocq_interp.c. The machine registers, which are
   locals of rocq_interprete upstream, are the fields of struct vm_state; the
   register macros of vm_state.h make the copied bodies refer to them
   unchanged. Every other change keeps the upstream code next to it as an
   ORIG comment and is listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_slice.h"

void step_ACC0(struct vm_state *s) {
        print_instr("ACC0");
        accu = sp[0];
}

void step_ACC1(struct vm_state *s) {
        print_instr("ACC1");
        accu = sp[1];
}

void step_ACC2(struct vm_state *s) {
        print_instr("ACC2");
        accu = sp[2];
}

void step_ACC3(struct vm_state *s) {
        print_instr("ACC3");
        accu = sp[3];
}

void step_ACC4(struct vm_state *s) {
        print_instr("ACC4");
        accu = sp[4];
}

void step_ACC5(struct vm_state *s) {
        print_instr("ACC5");
        accu = sp[5];
}

void step_ACC6(struct vm_state *s) {
        print_instr("ACC6");
        accu = sp[6];
}

void step_ACC7(struct vm_state *s) {
        print_instr("ACC7");
        accu = sp[7];
}

void step_ACC(struct vm_state *s) {
        print_instr("ACC");
        /* ORIG: accu = sp[*pc++]; */
        accu = sp[*pc];
        pc++;
}

void step_PUSH(struct vm_state *s) {
        print_instr("PUSH");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
}

void step_MAKEBLOCK1(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK1, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 1, tag); */
        block = rocq_alloc_small(s, 1, tag);
        Field(block, 0) = accu;
        accu = block;
}

void step_MAKEBLOCK2(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK2, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 2, tag); */
        block = rocq_alloc_small(s, 2, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        sp += 1;
        accu = block;
}

void step_MAKEBLOCK3(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK3, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 3, tag); */
        block = rocq_alloc_small(s, 3, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        Field(block, 2) = sp[1];
        sp += 2;
        accu = block;
}

void step_MAKEBLOCK4(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK4, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 4, tag); */
        block = rocq_alloc_small(s, 4, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        Field(block, 2) = sp[1];
        Field(block, 3) = sp[2];
        sp += 3;
        accu = block;
}

void step_MAKEBLOCK(struct vm_state *s) {
        /* ORIG: mlsize_t wosize = *pc++; */
        mlsize_t wosize = *pc;
        pc++;
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        mlsize_t i;
        value block;
        print_instr("MAKEBLOCK, tag=");
        if (wosize == 0) {
          accu = Atom(tag);
        } else if (wosize <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(block, wosize, tag); */
          block = rocq_alloc_small(s, wosize, tag);
          Field(block, 0) = accu;
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat", "ws : Z", "tag : Z")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)} @ vm_state>",
                         "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>",
                         "wosize : ws @ int<u64>", "tag : tag @ int<u32>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{vl_prog L !! Z.to_nat pc0 = Some ws}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some tag}",
                            "{0 < ws ≤ Max_young_wosize}", "{ws ≠ 0}", "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(1 ≤ k ≤ Z.to_nat ws)%nat}", "{(Z.to_nat ws - 1 ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) ws tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k))]")]]
          /* ORIG: for (i = 1; i < wosize; i++) Field(block, i) = *sp++; */
          for (i = 1; i < wosize; i++) { Field(block, i) = *sp; sp++; }
          accu = block;
        } else {
          block = caml_alloc_shr(wosize, tag);
          caml_initialize(&Field(block, 0), accu);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat", "ws : Z", "tag : Z")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)} @ vm_state>",
                         "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>",
                         "wosize : ws @ int<u64>", "tag : tag @ int<u32>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{vl_prog L !! Z.to_nat pc0 = Some ws}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some tag}",
                            "{Max_young_wosize < ws}", "{ws ≠ 0}", "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(1 ≤ k ≤ Z.to_nat ws)%nat}", "{(Z.to_nat ws - 1 ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) ws tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k))]")]]
          /* ORIG: for (i = 1; i < wosize; i++) caml_initialize(&Field(block, i), *sp++); */
          for (i = 1; i < wosize; i++) { caml_initialize(&Field(block, i), *sp); sp++; }
          accu = block;
        }
}

void step_APPLY(struct vm_state *s) {
        print_instr("APPLY");
        rocq_extra_args = *pc - 1;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPLY1(struct vm_state *s) {
        value arg1;
      apply1:
        print_instr("APPLY1");
        arg1 = sp[0];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = StoreRA(pc);
        sp[2] = rocq_env;
        sp[3] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 0;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPLY2(struct vm_state *s) {
        value arg1;
        value arg2;
      apply2:
        print_instr("APPLY2");
        arg1 = sp[0];
        arg2 = sp[1];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = StoreRA(pc);
        sp[3] = rocq_env;
        sp[4] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 1;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPLY3(struct vm_state *s) {
        value arg1;
        value arg2;
        value arg3;
      apply3:
        print_instr("APPLY3");
        arg1 = sp[0];
        arg2 = sp[1];
        arg3 = sp[2];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = arg3;
        sp[3] = StoreRA(pc);
        sp[4] = rocq_env;
        sp[5] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 2;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPLY4(struct vm_state *s) {
        value arg1 = sp[0];
        value arg2 = sp[1];
        value arg3 = sp[2];
        value arg4 = sp[3];
        print_instr("APPLY4");
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = arg3;
        sp[3] = arg4;
        sp[4] = StoreRA(pc);
        sp[5] = rocq_env;
        sp[6] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 3;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

/* The return frame pop (vm_state.h, c/DISCREPANCIES.md row 187): the
   code of the handlers, unchanged. */
void rocq_pop_frame(struct vm_state *s) {
        pc = LoadRA(sp[0]);
        rocq_env = sp[1];
        rocq_extra_args = Long_val(sp[2]);
        sp += 3;
}

void step_RETURN(struct vm_state *s) {
        print_instr("RETURN");
        print_int(*pc);
        /* ORIG: sp += *pc++; */
        sp += *pc;
        pc++;
        print_instr("stack=");
        print_lint(sp[0]);
        print_lint(sp[1]);
        print_lint(sp[2]);
        if (rocq_extra_args > 0) {
          print_instr("extra args > 0");
          print_lint(rocq_extra_args);
          rocq_extra_args--;
          /* ORIG: pc = Code_val(accu); */
          pc = (code_t) Field(accu, 0);
          rocq_env = accu;
        } else {
          print_instr("extra args = 0");
          /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
          rocq_pop_frame(s);
        }
}

void rocq_grab_closure(struct vm_state *s, mlsize_t num_args) {
          mlsize_t i;
          if (num_args + 3 <= Max_young_wosize) {
            /* ORIG: Rocq_alloc_small(accu, num_args + 3, Closure_tag); */
            accu = rocq_alloc_small(s, num_args + 3, Closure_tag);
            Field(accu, 2) = rocq_env;
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>",
                           "i : {Z.of_nat k} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}",
                              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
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
                           "i : {Z.of_nat k} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}",
                              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{(k ≤ Z.to_nat (1 + x))%nat}", "{(Z.to_nat (1 + x) ≤ length stk)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k))]")]]
            for (i = 0; i < num_args; i++) caml_initialize(&Field(accu, i + 3), sp[i]);
          }
}

void step_GRAB(struct vm_state *s) {
        /* ORIG: int required = *pc++; */
        int required = *pc;
        pc++;
        print_instr("GRAB");
        /*      printf("GRAB %d\n",required); */
        if (rocq_extra_args >= required) {
          rocq_extra_args -= required;
        } else {
          mlsize_t num_args, i;
          num_args = 1 + rocq_extra_args; /* arg1 + extra args */
          /* ORIG: if (num_args + 3 <= Max_young_wosize) { ... } else { ... } */
          rocq_grab_closure(s, num_args);
          Field(accu, 1) = Val_int(2);
          /* ORIG: Code_val(accu) = pc - 3; */ /* Point to the preceding RESTART instr. */
          Field(accu, 0) = (value)(pc - 3);
          sp += num_args;
          /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
          rocq_pop_frame(s);
        }
}

void rocq_closure_alloc(struct vm_state *s, int nvars) {
        int i;
        if (2 + nvars <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, 2 + nvars, Closure_tag); */
          accu = rocq_alloc_small(s, 2 + nvars, Closure_tag);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                            "{0 ≤ nv}", "{2 + nv < 2 ^ 31}",
                            "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(k ≤ Z.to_nat nv)%nat}", "{(Z.to_nat nv ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k))]")]]
          for (i = 0; i < nvars; i++) {
            print_lint(sp[i]);
            Field(accu, i + 2) = sp[i];
          }
        } else {
          accu = caml_alloc_shr(2 + nvars, Closure_tag);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                            "{0 ≤ nv}", "{2 + nv < 2 ^ 31}",
                            "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(k ≤ Z.to_nat nv)%nat}", "{(Z.to_nat nv ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k))]")]]
          for (i = 0; i < nvars; i++) {
            print_lint(sp[i]);
            caml_initialize(&Field(accu, i + 2), sp[i]);
          }
        }
}

void step_CLOSURE(struct vm_state *s) {
        /* ORIG: int nvars = *pc++; */
        int nvars = *pc;
        pc++;
        int i;
        print_instr("CLOSURE");
        print_int(nvars);
        /* ORIG: if (nvars > 0) *--sp = accu; */
        if (nvars > 0) { sp = sp - 1; *sp = accu; }
        /* ORIG: if (2 + nvars <= Max_young_wosize) { ... } else { ... } */
        rocq_closure_alloc(s, nvars);
        Field(accu, 1) = Val_int(2);
        /* ORIG: Code_val(accu) = pc + *pc; */
        Field(accu, 0) = (value)(pc + *pc);
        pc++;
        sp += nvars;
}

void step_SWITCH(struct vm_state *s) {
        /* ORIG: uint32_t sizes = *pc++; */
        uint32_t sizes = *pc;
        pc++;
        print_instr("SWITCH");
        if (Is_block(accu)) {
          long index = Tag_val(accu);
          if (index == Closure_tag) index = 0;
          print_instr("block");
          print_lint(index);
          pc += pc[(sizes >> 8) + index];
        } else {
          /* ORIG: long index = Long_val(accu); */
          long index_int = Long_val(accu);
          print_instr("constant");
          /* ORIG: print_lint(index); */
          print_lint(index_int);
          /* ORIG: pc += pc[index]; */
          pc += pc[index_int];
        }
}

void rocq_accumulate_small(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        mlsize_t i;
        /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); */
        accu = rocq_alloc_small(s, sz, Closure_tag);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}", "{(k ≤ length (env_fields h e))%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))\
                              (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        for (i = 0; i < size; ++i)
          Field(accu, i) = Field(rocq_env, i);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}",
                          "{(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat}",
                          "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I\
                              (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        /* ORIG: for (i = size; i < sz; ++i) Field(accu, i) = *sp++; */
        for (i = size; i < sz; ++i) {
          Field(accu, i) = *sp;
          sp++;
        }
}

void rocq_accumulate_shr(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        mlsize_t i;
        accu = caml_alloc_shr(sz, Closure_tag);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}", "{(k ≤ length (env_fields h e))%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))\
                              (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        for (i = 0; i < size; ++i)
          caml_initialize(&Field(accu, i), Field(rocq_env, i));
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}",
                          "{(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat}",
                          "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I\
                              (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        /* ORIG: for (i = size; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
        for (i = size; i < sz; ++i) {
          caml_initialize(&Field(accu, i), *sp);
          sp++;
        }
}

void rocq_accumulate_fill(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        if (sz <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); for (i = 0; i < size; ++i) Field(accu, i) = Field(rocq_env, i); for (i = size; i < sz; ++i) Field(accu, i) = *sp++; */
          rocq_accumulate_small(s, size, sz);
        } else {
          /* ORIG: accu = caml_alloc_shr(sz, Closure_tag); for (i = 0; i < size; ++i) caml_initialize(&Field(accu, i), Field(rocq_env, i)); for (i = size; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
          rocq_accumulate_shr(s, size, sz);
        }
}

void step_ACCUMULATE(struct vm_state *s) {
        mlsize_t i, size, sz;
        print_instr("ACCUMULATE");
        size = Wosize_val(rocq_env);
        sz = size + rocq_extra_args + 1;
        /* ORIG: if (sz <= Max_young_wosize) { ... } else { ... } */
        rocq_accumulate_fill(s, size, sz);
        /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
        rocq_pop_frame(s);
}

value step_STOP(struct vm_state *s) {
        print_instr("STOP");
        rocq_sp = sp;
        /* ORIG: CAMLreturn(accu); */
        return accu;
}
