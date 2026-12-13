/* Further handlers of rocq_interp.c; see vm_ext.h. The bodies are copied
   from rocq_interp.c; every change keeps the upstream code next to it as an
   ORIG comment and is listed in c/DISCREPANCIES.md. */
#include "vm_ext.h"

//@rc::import RulesExt from VMC.Repr (for proofs only)
//@rc::import ModelExt2 from VMC.Repr (for proofs only)
//@rc::import RulesExt2 from VMC.Repr (for proofs only)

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
        [[rc::exists("f : Z", "sz : Z", "k : Z")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 2, pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk, a, e, x)} @ vm_state>",
                       "first : {f} @ int<i32>", "size : {sz} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some f}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some sz}",
                          "{1 ≤ sz ≤ f + 1}", "{(Z.to_nat f ≤ length stk)%nat}", "{f + sz ≤ 2 ^ 31}", "{1 ≤ k ≤ sz}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (pushaccmany_stk f sz a stk) (Z.to_nat k - 1) (Z.to_nat sz - Z.to_nat k + 1))]",
                          "{(length stk + Z.to_nat sz ≤ vl_cap L)%nat}", "[heap_own L h]")]]
        for (i = 1; i < size; ++i) sp[i - 1] = sp[first + i];
        sp[size - 1] = accu;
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
        [[rc::exists("na : Z", "sl : Z", "k : Z", "b : blk", "tg : Z", "c : Z", "fs : {list word}")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0 + 1, stk, a, e, x)} @ vm_state>",
                       "nargs : {na} @ int<i32>", "slotsize : {sl} @ int<i32>", "i : {k} @ int<i32>",
                       "newsp : &own<array_ptr<{value_ly}, {vl_stk L}, {Z.of_nat (stack_free L stk) + sl - na}, {vl_cap L}>>")]]
        [[rc::constraints("{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some na}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some sl}",
                          "{0 ≤ na ≤ sl}", "{(Z.to_nat sl ≤ length stk)%nat}", "{-1 ≤ k < na}",
                          "{a = WPtr b}", "{h !! b = Some (Block tg (WCode c :: fs))}", "{0 ≤ x ≤ tagged_max}",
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
        /* (the stack capacity is a precondition) */
        /* ORIG: sp -= num_args; */
        sp = sp - num_args;
        [[rc::exists("k : Z", "be : blk", "bl : block")]]
        [[rc::inv_vars("s : p @ &own<{(L, pc0, drop 3 (env_fields h e) ++ stk, a, e, x)} @ vm_state>",
                       "num_args : {Z.of_nat (length (env_fields h e)) - 3} @ int<i32>", "i : {k} @ int<i32>")]]
        [[rc::constraints("{e = WPtr be}", "{h !! be = Some bl}", "{(3 ≤ length bl.(blk_fields))%nat}",
                          "{Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31}", "{0 ≤ x ≤ tagged_max}",
                          "{0 ≤ k ≤ Z.of_nat (length bl.(blk_fields)) - 3}",
                          "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
                          "[vl_stk L ◁ₗ array value_ly (stack_gap_tys L (drop 3 (env_fields h e) ++ stk) (Z.to_nat k) (length bl.(blk_fields) - 3 - Z.to_nat k))]",
                          "{(length stk + length bl.(blk_fields) - 3 ≤ vl_cap L)%nat}", "[heap_own L h]")]]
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
