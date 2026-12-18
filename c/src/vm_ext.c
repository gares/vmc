/* Further handlers of rocq_interp.c; see vm_ext.h. The bodies are copied
   from rocq_interp.c; every change keeps the upstream code next to it as an
   ORIG comment and is listed in c/DISCREPANCIES.md. */
#include "vm_ext.h"
#include "vm_force.h"

//@rc::import RulesExt from VMC.Repr (for proofs only)
//@rc::import ModelExt2 from VMC.Repr (for proofs only)
//@rc::import RulesExt2 from VMC.Repr (for proofs only)
//@rc::import ModelSwitch from VMC.Repr (for proofs only)
//@rc::import RulesPenv from VMC.Repr (for proofs only)
//@rc::import RulesSave from VMC.Repr (for proofs only)
//@rc::import RulesMsb from VMC.Repr (for proofs only)
//@rc::import RulesAccu from VMC.Repr (for proofs only)
//@rc::import RulesProj from VMC.Repr (for proofs only)
//@rc::import RulesForce from VMC.Repr (for proofs only)
//@rc::import RulesCoStep from VMC.Repr (for proofs only)

void step_CONST0(struct vm_state *s) {
        print_instr("CONST0");
        accu = Val_int(0);
}

void step_CONST1(struct vm_state *s) {
        print_instr("CONST1");
        accu = Val_int(1);
}

void step_CONST2(struct vm_state *s) {
        print_instr("CONST2");
        accu = Val_int(2);
}

void step_CONST3(struct vm_state *s) {
        print_instr("CONST3");
        accu = Val_int(3);
}

void step_PUSHCONST0(struct vm_state *s) {
        print_instr("PUSHCONST0");
        /* ORIG: *--sp = accu; accu = Val_int(0); */
        sp = sp - 1;
        *sp = accu;
        accu = Val_int(0);
}

void step_PUSHCONST1(struct vm_state *s) {
        print_instr("PUSHCONST1");
        /* ORIG: *--sp = accu; accu = Val_int(1); */
        sp = sp - 1;
        *sp = accu;
        accu = Val_int(1);
}

void step_PUSHCONST2(struct vm_state *s) {
        print_instr("PUSHCONST2");
        /* ORIG: *--sp = accu; accu = Val_int(2); */
        sp = sp - 1;
        *sp = accu;
        accu = Val_int(2);
}

void step_PUSHCONST3(struct vm_state *s) {
        print_instr("PUSHCONST3");
        /* ORIG: *--sp = accu; accu = Val_int(3); */
        sp = sp - 1;
        *sp = accu;
        accu = Val_int(3);
}

void step_CONSTINT(struct vm_state *s) {
        print_instr("CONSTINT");
        print_int(*pc);
        accu = Val_int(*pc);
        pc++;
}

void step_PUSHCONSTINT(struct vm_state *s) {
        print_instr("PUSHCONSTINT");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (CONSTINT) */
        print_instr("CONSTINT");
        print_int(*pc);
        accu = Val_int(*pc);
        pc++;
}

void step_ENVACC0(struct vm_state *s) {
        print_instr("ENVACC0");
        accu = Field(rocq_env, 2);
}

void step_PUSHENVACC0(struct vm_state *s) {
        print_instr("PUSHENVACC0");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        accu = Field(rocq_env, 2);
}

void step_ENVACC1(struct vm_state *s) {
        print_instr("ENVACC1");
        accu = Field(rocq_env, 3);
}

void step_PUSHENVACC1(struct vm_state *s) {
        print_instr("PUSHENVACC1");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        accu = Field(rocq_env, 3);
}

void step_ENVACC2(struct vm_state *s) {
        print_instr("ENVACC2");
        accu = Field(rocq_env, 4);
}

void step_PUSHENVACC2(struct vm_state *s) {
        print_instr("PUSHENVACC2");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        accu = Field(rocq_env, 4);
}

void step_ENVACC3(struct vm_state *s) {
        print_instr("ENVACC3");
        accu = Field(rocq_env, 5);
}

void step_PUSHENVACC3(struct vm_state *s) {
        print_instr("PUSHENVACC3");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        accu = Field(rocq_env, 5);
}

void step_ENVACC(struct vm_state *s) {
        print_instr("ENVACC");
        print_int(*pc);
        /* ORIG: accu = Field(rocq_env, 2 + *pc++); */
        accu = Field(rocq_env, 2 + *pc);
        pc++;
}

void step_PUSHENVACC(struct vm_state *s) {
        print_instr("PUSHENVACC");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (ENVACC) */
        print_instr("ENVACC");
        print_int(*pc);
        /* ORIG: accu = Field(rocq_env, 2 + *pc++); */
        accu = Field(rocq_env, 2 + *pc);
        pc++;
}

void step_GETFIELD0(struct vm_state *s) {
        print_instr("GETFIELD0");
        accu = Field(accu, 0);
}

void step_GETFIELD1(struct vm_state *s) {
        print_instr("GETFIELD1");
        accu = Field(accu, 1);
}

void step_GETFIELD(struct vm_state *s) {
        print_instr("GETFIELD");
        accu = Field(accu, *pc);
        pc++;
}

void step_POP(struct vm_state *s) {
        print_instr("POP");
        /* ORIG: sp += *pc++; */
        sp += *pc;
        pc++;
}

void step_PUSHACC1(struct vm_state *s) {
        print_instr("PUSHACC1");
        /* ORIG: *--sp = accu; accu = sp[1]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[1];
}

void step_PUSHACC2(struct vm_state *s) {
        print_instr("PUSHACC2");
        /* ORIG: *--sp = accu; accu = sp[2]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[2];
}

void step_PUSHACC3(struct vm_state *s) {
        print_instr("PUSHACC3");
        /* ORIG: *--sp = accu; accu = sp[3]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[3];
}

void step_PUSHACC4(struct vm_state *s) {
        print_instr("PUSHACC4");
        /* ORIG: *--sp = accu; accu = sp[4]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[4];
}

void step_PUSHACC5(struct vm_state *s) {
        print_instr("PUSHACC5");
        /* ORIG: *--sp = accu; accu = sp[5]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[5];
}

void step_PUSHACC6(struct vm_state *s) {
        print_instr("PUSHACC6");
        /* ORIG: *--sp = accu; accu = sp[6]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[6];
}

void step_PUSHACC7(struct vm_state *s) {
        print_instr("PUSHACC7");
        /* ORIG: *--sp = accu; accu = sp[7]; */
        sp = sp - 1;
        *sp = accu;
        accu = sp[7];
}

void step_PUSHACC(struct vm_state *s) {
        print_instr("PUSHACC");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (ACC) */
        print_instr("ACC");
        /* ORIG: accu = sp[*pc++]; */
        accu = sp[*pc];
        pc++;
}

void step_PUSH_RETADDR(struct vm_state *s) {
        print_instr("PUSH_RETADDR");
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = StoreRA(pc + *pc);
        sp[1] = rocq_env;
        sp[2] = Val_long(rocq_extra_args);
        rocq_extra_args = 0;
        pc++;
}

void step_APPTERM1(struct vm_state *s) {
        value arg1 = sp[0];
        print_instr("APPTERM1");
        sp = sp + *pc - 1;
        sp[0] = arg1;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPTERM2(struct vm_state *s) {
        value arg1 = sp[0];
        value arg2 = sp[1];
        print_instr("APPTERM2");
        sp = sp + *pc - 2;
        sp[0] = arg1;
        sp[1] = arg2;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args += 1;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_APPTERM3(struct vm_state *s) {
        value arg1 = sp[0];
        value arg2 = sp[1];
        value arg3 = sp[2];
        print_instr("APPTERM3");
        sp = sp + *pc - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = arg3;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args += 2;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_PUSHACCMANY(struct vm_state *s) {
        /* ORIG: int first = *pc++; */
        int first = *pc;
        pc++;
        /* ORIG: int size = *pc++; */
        int size = *pc;
        pc++;
        int i;
        print_instr("PUSHACCMANY");
        /* ORIG: sp -= size; */
        sp = sp - size;
        sp[size - 1] = accu;
        [[rc::exists("f : Z", "sz : Z", "k : Z")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 2, pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk, a, e, x)} @ vm_state>",
                       "first : {f} @ int<i32>", "size : {sz} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some f}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some sz}",
                          "{0 ≤ f}", "{1 ≤ sz}", "{(Z.to_nat f ≤ length stk)%nat}", "{f + sz ≤ 2 ^ 31}", "{0 ≤ k ≤ sz - 1}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (pushaccmany_stk f sz a stk) 0 (Z.to_nat k))]",
                          "{(length stk + Z.to_nat sz ≤ vl_cap L)%nat}", "[heap_own L h]")]]
        for (i = size - 1; i > 0; --i) sp[i - 1] = sp[first + i];
        accu = sp[first];
}

void step_APPTERM(struct vm_state *s) {
        /* ORIG: int nargs = *pc++; */
        int nargs = *pc;
        pc++;
        int slotsize = *pc;
        value * newsp;
        int i;
        print_instr("APPTERM");
        /* Slide the nargs bottom words of the current frame to the top
           of the frame, and discard the remainder of the frame */
        newsp = sp + slotsize - nargs;
        [[rc::exists("na : Z", "sl : Z", "k : Z", "b : blk", "j : Z", "bl : block", "c : Z")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 1, stk, a, e, x)} @ vm_state>",
                       "nargs : {na} @ int<i32>", "slotsize : {sl} @ int<i32>", "i : {k} @ int<i32>",
                       "newsp : &own<array_ptr<{value_ly}, {vl_stk L}, {Z.of_nat (stack_free L stk) + sl - na}, {vl_cap L}>>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some na}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some sl}",
                          "{0 ≤ na ≤ sl}", "{(Z.to_nat sl ≤ length stk)%nat}", "{-1 ≤ k < na}",
                          "{a = ptr_word b j}", "{0 ≤ j}", "{h !! b = Some bl}",
                          "{bl.(blk_fields) !! Z.to_nat j = Some (WCode c)}", "{0 ≤ x ≤ tagged_max}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (slide_ws stk (Z.to_nat (sl - na)) (Z.to_nat na) (Z.to_nat (k + 1))) 0 0)]",
                          "{(length stk ≤ vl_cap L)%nat}", "[heap_own L h]")]]
        for (i = nargs - 1; i >= 0; i--) newsp[i] = sp[i];
        sp = newsp;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args += nargs - 1;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

void step_RESTART(struct vm_state *s) {
        int num_args = Wosize_val(rocq_env) - 3;
        int i;
        print_instr("RESTART");
        /* ORIG: CHECK_STACK(num_args); */
        rocq_ensure_stack(s, num_args);
        /* ORIG: sp -= num_args; */
        sp = sp - num_args;
        [[rc::exists("L1 : vmlay", "k : Z", "be : blk", "bl : block")]]
        [[rc::inv_vars("s : p @ &own<{(L1, pc0, drop 3 (env_fields h e) ++ stk, a, e, x)} @ vm_state>",
                       "num_args : {Z.of_nat (length (env_fields h e)) - 3} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{e = WPtr be}", "{h !! be = Some bl}", "{(3 ≤ length bl.(blk_fields))%nat}",
                          "{Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31}", "{0 ≤ x ≤ tagged_max}",
                          "{0 ≤ k ≤ Z.of_nat (length bl.(blk_fields)) - 3}",
                          "{vl_prog L1 = vl_prog L}", "{(vl_cap L ≤ vl_cap L1)%nat}", "{vl_atoms L1 = vl_atoms L}",
                          "{vl_code L1 = vl_code L}", "{vl_gdp L1 = vl_gdp L}",
                          "[vl_code L1 ◁ₗ array code_ly (vl_prog L1 `at_type` int i32)]",
                          "[vl_stk L1 ◁ₗ array value_ly (stack_gap_tys L1 (drop 3 (env_fields h e) ++ stk) (Z.to_nat k) (length bl.(blk_fields) - 3 - Z.to_nat k))]",
                          "{(length stk + length bl.(blk_fields) - 3 + 256 ≤ vl_cap L1)%nat}", "{Z.of_nat (vl_cap L1) < stack_max}",
                          "[heap_own L1 h]")]]
        for (i = 0; i < num_args; i++) sp[i] = Field(rocq_env, i + 3);
        rocq_env = Field(rocq_env, 2);
        rocq_extra_args += num_args;
}

void step_PUSHFIELDS(struct vm_state *s) {
        int i;
        /* ORIG: int size = *pc++; */
        int size = *pc;
        pc++;
        print_instr("PUSHFIELDS");
        /* ORIG: sp -= size; */
        sp = sp - size;
        [[rc::exists("n : Z", "k : Z", "b : blk", "bl : block")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 1, take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk, a, e, x)} @ vm_state>",
                       "size : {n} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some n}", "{0 ≤ k ≤ n}",
                          "{a = WPtr b}", "{h !! b = Some bl}", "{(Z.to_nat n ≤ length bl.(blk_fields))%nat}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) (Z.to_nat k) (Z.to_nat n - Z.to_nat k))]",
                          "{(length stk + Z.to_nat n ≤ vl_cap L)%nat}", "[heap_own L h]")]]
        for(i=0;i<size;i++)sp[i] = Field(accu,i);
}

/* ---- The handlers of handler_y ---- */

void step_PUSHGETGLOBAL(struct vm_state *s) {
        print_instr("PUSH");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Fallthrough (GETGLOBAL) */
        print_instr("GETGLOBAL");
        print_int(*pc);
        accu = Field(rocq_global_data, *pc);
        pc++;
}

void step_GETGLOBAL(struct vm_state *s) {
        print_instr("GETGLOBAL");
        print_int(*pc);
        accu = Field(rocq_global_data, *pc);
        pc++;
}

void step_BRANCH(struct vm_state *s) {
        /* unconditional branching */
        print_instr("BRANCH");
        pc += *pc;
        /* pc = (code_t)(pc+*pc); */
}

void step_ENSURESTACKCAPACITY(struct vm_state *s) {
        print_instr("ENSURESTACKCAPACITY");
        /* ORIG: int size = *pc++; */
        int size = *pc;
        pc++;
        /* CHECK_STACK may trigger here a useless allocation because of the
        threshold, but check_stack: often does it anyway, so we prefer to
        factorize the code. */
        /* ORIG: CHECK_STACK(size); */
        rocq_ensure_stack(s, size);
}

void step_PUSHENVACCMANY(struct vm_state *s) {
        /* ORIG: int first = *pc++; */
        int first = *pc;
        pc++;
        /* ORIG: int size = *pc++; */
        int size = *pc;
        pc++;
        int i;
        print_instr("PUSHENVACCMANY");
        first += 2;
        /* ORIG: sp -= size; */
        sp = sp - size;
        [[rc::exists("f : Z", "sz : Z", "k : Z", "be : blk", "j : Z", "bl : block")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 2, penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk, a, e, x)} @ vm_state>",
                       "first : {f + 2} @ int<i32>", "size : {sz} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some f}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some sz}",
                          "{0 ≤ f}", "{1 ≤ sz}", "{f + sz + 2 ≤ 2 ^ 31}", "{1 ≤ k ≤ sz}",
                          "{e = ptr_word be j}", "{0 ≤ j}", "{h !! be = Some bl}",
                          "{(Z.to_nat (j + f + 2 + sz) ≤ length bl.(blk_fields))%nat}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (penv_stk f sz (env_fields h e) a stk) (Z.to_nat k - 1) (Z.to_nat sz - Z.to_nat k + 1))]",
                          "{(length stk + Z.to_nat sz ≤ vl_cap L)%nat}", "[heap_own L h]")]]
        for (i = 1; i < size; ++i) sp[i - 1] = Field(rocq_env, first + i);
        sp[size - 1] = accu;
        accu = Field(rocq_env, first);
}

void rocq_makeswitchblock_save_small(struct vm_state *s, mlsize_t sz) {
        int i;
        /* ORIG: Rocq_alloc_small(accu, sz, Default_tag); */
        accu = rocq_alloc_small(s, sz, Default_tag);
        if (Is_tailrec_switch(*sp)) {
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)} @ vm_state>",
                         "sz : sz @ int<u64>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)]",
                            "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{0 < sz ≤ Max_young_wosize}", "{sz ≠ 0}", "{sz + 5 ≤ 2 ^ 31}",
                            "{collect (c :: e :: (an :: w :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 = WInt 1 ∧ (Z.to_nat sz ≤ length rest)%nat}",
                            "{(k ≤ Z.to_nat sz)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k rest) (Z.to_nat sz - k))]")]]
          for (i = 0; i < sz; i++) Field(accu, i) = sp[i+2];
        }else{
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)} @ vm_state>",
                         "sz : sz @ int<u64>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)]",
                            "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{0 < sz ≤ Max_young_wosize}", "{sz ≠ 0}", "{sz + 5 ≤ 2 ^ 31}",
                            "{collect (c :: e :: (an :: w :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 ≠ WInt 1 ∧ (3 + Z.to_nat sz ≤ length rest)%nat}",
                            "{(k ≤ Z.to_nat sz)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (drop 3 rest)) (Z.to_nat sz - k))]")]]
          for (i = 0; i < sz; i++) Field(accu, i) = sp[i+5];
        }
}

void rocq_makeswitchblock_save_shr(struct vm_state *s, mlsize_t sz) {
        int i;
        accu = caml_alloc_shr(sz, Default_tag);
        if (Is_tailrec_switch(*sp)) {
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)} @ vm_state>",
                         "sz : sz @ int<u64>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)]",
                            "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{Max_young_wosize < sz}", "{sz ≠ 0}", "{sz + 5 ≤ 2 ^ 31}",
                            "{collect (c :: e :: (an :: w :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 = WInt 1 ∧ (Z.to_nat sz ≤ length rest)%nat}",
                            "{(k ≤ Z.to_nat sz)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k rest) (Z.to_nat sz - k))]")]]
          for (i = 0; i < sz; i++) caml_initialize(&Field(accu, i), sp[i+2]);
        }else{
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr b, e, x)} @ vm_state>",
                         "sz : sz @ int<u64>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr b) e x h2)]",
                            "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{Max_young_wosize < sz}", "{sz ≠ 0}", "{sz + 5 ≤ 2 ^ 31}",
                            "{collect (c :: e :: (an :: w :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧ f1 ≠ WInt 1 ∧ (3 + Z.to_nat sz ≤ length rest)%nat}",
                            "{(k ≤ Z.to_nat sz)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) sz Default_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (drop 3 rest)) (Z.to_nat sz - k))]")]]
          for (i = 0; i < sz; i++) caml_initialize(&Field(accu, i), sp[i+5]);
        }
}

void rocq_makeswitchblock_save(struct vm_state *s, mlsize_t sz) {
            if (sz == 0) accu = Atom(0);
            else if (sz <= Max_young_wosize) {
              /* ORIG: Rocq_alloc_small(accu, sz, Default_tag); if (Is_tailrec_switch(*sp)) { for (i = 0; i < sz; i++) Field(accu, i) = sp[i+2]; }else{ for (i = 0; i < sz; i++) Field(accu, i) = sp[i+5]; } */
              rocq_makeswitchblock_save_small(s, sz);
            } else {
              /* ORIG: accu = caml_alloc_shr(sz, Default_tag); if (Is_tailrec_switch(*sp)) { for (i = 0; i < sz; i++) caml_initialize(&Field(accu, i), sp[i+2]); }else{ for (i = 0; i < sz; i++) caml_initialize(&Field(accu, i), sp[i+5]); } */
              rocq_makeswitchblock_save_shr(s, sz);
            }
}

void rocq_makeswitchblock_wrappers(struct vm_state *s, code_t typlbl, code_t swlbl) {
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* Create bytecode wrappers */
        /* ORIG: Rocq_alloc_small(accu, 1, Abstract_tag); */
        accu = rocq_alloc_small(s, 1, Abstract_tag);
        /* ORIG: Code_val(accu) = typlbl; */
        Field(accu, 0) = (value)typlbl;
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
        /* ORIG: Rocq_alloc_small(accu, 1, Abstract_tag); */
        accu = rocq_alloc_small(s, 1, Abstract_tag);
        /* ORIG: Code_val(accu) = swlbl; */
        Field(accu, 0) = (value)swlbl;
}

void rocq_makeswitchblock_accu(struct vm_state *s) {
        value block;
        /* We create the switch zipper */
        /* ORIG: Rocq_alloc_small(block, 5, Default_tag); */
        block = rocq_alloc_small(s, 5, Default_tag);
        Field(block, 0) = sp[0];
        Field(block, 1) = accu;
        Field(block, 2) = sp[2];
        Field(block, 3) = sp[1];
        Field(block, 4) = rocq_env;
        sp += 3;
        accu = block;
        /* We create the atom */
        /* ORIG: Rocq_alloc_small(block, 2, ATOM_SWITCH_TAG); */
        block = rocq_alloc_small(s, 2, ATOM_SWITCH_TAG);
        /* ORIG: Field(block, 0) = *sp++; */
        Field(block, 0) = *sp;
        sp++;
        Field(block, 1) = accu;
        accu = block;
        /* We create the accumulator */
        /* ORIG: Rocq_alloc_small(block, 3, Closure_tag); */
        block = rocq_alloc_small(s, 3, Closure_tag);
        /* ORIG: Code_val(block) = accumulate; */
        Field(block, 0) = (value)accumulate;
        Field(block, 1) = Val_int(2);
        Field(block, 2) = accu;
        accu = block;
}

void rocq_makeswitchblock_default(struct vm_state *s) {
        mlsize_t sz;
        /* ORIG: int i, annot; */
        int annot;
        code_t typlbl,swlbl;
        value block;
        print_instr("MAKESWITCHBLOCK");

        typlbl = (code_t)pc + *pc;
        pc++;
        swlbl = (code_t)pc + *pc;
        pc++;
        /* ORIG: annot = *pc++; */
        annot = *pc;
        pc++;
        /* ORIG: sz = *pc++; */
        sz = *pc;
        pc++;
        /* ORIG: *--sp=Field(rocq_global_data, annot); */
        sp = sp - 1;
        *sp = Field(rocq_global_data, annot);
        /* We save the stack */
        /* ORIG: if (sz == 0) accu = Atom(0); else if (sz <= Max_young_wosize) { ... } else { ... } */
        rocq_makeswitchblock_save(s, sz);
        /* ORIG: *--sp = accu; Rocq_alloc_small(accu, 1, Abstract_tag); ... Code_val(accu) = swlbl; */
        rocq_makeswitchblock_wrappers(s, typlbl, swlbl);
        /* ORIG: Rocq_alloc_small(block, 5, Default_tag); ... Field(block, 2) = accu; accu = block; */
        rocq_makeswitchblock_accu(s);
}

void step_MAKESWITCHBLOCK(struct vm_state *s) {
        print_instr("MAKESWITCHBLOCK");
        /* ORIG: *--sp = accu; */ // Save matched block on stack
        sp = sp - 1;
        *sp = accu;
        accu = Field(accu, 2); // Save atom to accu register
        switch (Tag_val(accu)) {
        case ATOM_COFIX_TAG: // We are forcing a cofix
          /* ORIG: { mlsize_t i, nargs; print_instr("COFIX_TAG"); ... goto check_stack; } */
          rocq_makeswitchblock_force(s);
          break;
        case ATOM_COFIXEVALUATED_TAG:
          /* ORIG: { print_instr("COFIX_EVAL_TAG"); ... Next; } */
          rocq_makeswitchblock_cofixeval(s);
          break;
        default:
          /* ORIG: { mlsize_t sz; int i, annot; code_t typlbl,swlbl; ... accu = block; } */
          rocq_makeswitchblock_default(s);
        }
        /* (Next) */
}

void rocq_makeaccu_small(struct vm_state *s, mlsize_t sz) {
        mlsize_t i;
        /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); */
        accu = rocq_alloc_small(s, sz, Closure_tag);
        Field(accu, 2) = Field(rocq_atom_tbl, *pc);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - 3) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - 3) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{(3 ≤ k ≤ Z.to_nat (x + 4))%nat}", "{0 ≤ x}", "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                              (take (k - 3) stk) (Z.to_nat (x + 4) - k))]")]]
        /* ORIG: for (i = 3; i < sz; ++i) Field(accu, i) = *sp++; */
        for (i = 3; i < sz; ++i) {
          Field(accu, i) = *sp;
          sp++;
        }
}

void rocq_makeaccu_shr(struct vm_state *s, mlsize_t sz) {
        mlsize_t i;
        accu = caml_alloc_shr(sz, Closure_tag);
        caml_initialize(&Field(accu, 2), Field(rocq_atom_tbl, *pc));
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - 3) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - 3) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{(3 ≤ k ≤ Z.to_nat (x + 4))%nat}", "{0 ≤ x}", "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                              (take (k - 3) stk) (Z.to_nat (x + 4) - k))]")]]
        /* ORIG: for (i = 3; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
        for (i = 3; i < sz; ++i) {
          caml_initialize(&Field(accu, i), *sp);
          sp++;
        }
}

void rocq_makeaccu_fill(struct vm_state *s, mlsize_t sz) {
        if (sz <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); Field(accu, 2) = Field(rocq_atom_tbl, *pc); for (i = 3; i < sz; ++i) Field(accu, i) = *sp++; */
          rocq_makeaccu_small(s, sz);
        } else {
          /* ORIG: accu = caml_alloc_shr(sz, Closure_tag); caml_initialize(&Field(accu, 2), Field(rocq_atom_tbl, *pc)); for (i = 3; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
          rocq_makeaccu_shr(s, sz);
        }
}

void step_MAKEACCU(struct vm_state *s) {
        mlsize_t i, sz;
        print_instr("MAKEACCU");
        sz = rocq_extra_args + 4;
        /* ORIG: if (sz <= Max_young_wosize) { ... } else { ... } */
        rocq_makeaccu_fill(s, sz);
        /* ORIG: Code_val(accu) = accumulate; */
        Field(accu, 0) = (value)accumulate;
        Field(accu, 1) = Val_int(2);
        /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
        rocq_pop_frame(s);
}

void rocq_proj_default(struct vm_state *s) {
        value block;
        /* ORIG: int index = *pc++; */
        int index = *pc;
        pc++;
        /* Create atom */
        /* ORIG: Rocq_alloc_small(accu, 2, ATOM_PROJ_TAG); */
        accu = rocq_alloc_small(s, 2, ATOM_PROJ_TAG);
        Field(accu, 0) = Val_int(index);
        /* ORIG: Field(accu, 1) = *sp++; */
        Field(accu, 1) = *sp;
        sp++;
        /* Create accumulator */
        /* ORIG: Rocq_alloc_small(block, 3, Closure_tag); */
        block = rocq_alloc_small(s, 3, Closure_tag);
        /* ORIG: Code_val(block) = accumulate; */
        Field(block, 0) = (value)accumulate;
        Field(block, 1) = Val_int(2);
        Field(block, 2) = accu;
        accu = block;
}

void rocq_proj_accu(struct vm_state *s) {
        /* ORIG: *--sp = accu; */ // Save matched block on stack
        sp = sp - 1;
        *sp = accu;
        accu = Field(accu, 2); // Save atom to accu register
        switch (Tag_val(accu)) {
        case ATOM_COFIX_TAG: // We are forcing a cofix
          /* ORIG: { mlsize_t i, nargs; sp -= 2; ... goto check_stack; } */
          rocq_proj_force(s);
          break;
        case ATOM_COFIXEVALUATED_TAG:
          /* ORIG: { accu = Field(accu, 1); ++sp; goto do_proj; } */
          rocq_proj_cofixeval(s);
          break;
        default:
          /* ORIG: { value block; int index = *pc++; ... accu = block; } */
          rocq_proj_default(s);
        }
}

void step_PROJ(struct vm_state *s) {
        /* ORIG: do_proj: print_instr("PROJ"); */
        print_instr("PROJ");
        /* ORIG: if (Is_accu (accu)) { */
        if (rocq_is_accu(accu)) {
          /* ORIG: *--sp = accu; ... switch (Tag_val(accu)) { ... } */
          rocq_proj_accu(s);
        } else {
          accu = Field(accu, *pc);
          pc++;
        }
        /* (Next) */
}
