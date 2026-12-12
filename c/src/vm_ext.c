/* Further handlers of rocq_interp.c; see vm_ext.h. The bodies are copied
   from rocq_interp.c; every change keeps the upstream code next to it as an
   ORIG comment and is listed in c/DISCREPANCIES.md. */
#include "vm_ext.h"

//@rc::import RulesExt from VMC.Repr (for proofs only)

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
