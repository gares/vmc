/* The handlers of the operations on primitive arrays of
   rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1, rocq_interp.c:1990-2079);
   specifications in vm_parray.h. Every rewrite is next to its ORIG comment
   and listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_parray.h"

//@rc::import RulesParray from VMC.Repr (for proofs only)

int rocq_arr_is_accu(value v) {
        return Is_accu(v);
}

/* The call paths of CHECKCAMLCALL2_1 and CHECKCAMLCALL2 (the same statements,
   up to the place of the empty print_int), and of CHECKCAMLCALL3_1, after the
   tests. */
void rocq_ccall2(struct vm_state *s) {
        value arg;
        value f;
        pc++;
        arg = sp[0];
        /* ORIG: Setup_for_caml_call; */
        print_int(*pc);
        /* ORIG: accu = caml_callback2_exn(Field(rocq_global_data, *pc), accu, arg); */
        f = Field(rocq_global_data, *pc);
        accu = rocq_caml_call2_vm(s, f, arg);
        /* ORIG: Restore_after_caml_call; */
        /* ORIG: Handle_potential_exception(accu); */
        sp += 1;
        pc++;
}

void rocq_ccall3(struct vm_state *s) {
        value arg1;
        value arg2;
        value f;
        pc++;
        arg1 = sp[0];
        arg2 = sp[1];
        /* ORIG: Setup_for_caml_call; */
        print_int(*pc);
        /* ORIG: accu = caml_callback3_exn(Field(rocq_global_data, *pc), accu, arg1, arg2); */
        f = Field(rocq_global_data, *pc);
        accu = rocq_caml_call3_vm(s, f, arg1, arg2);
        /* ORIG: Restore_after_caml_call; */
        /* ORIG: Handle_potential_exception(accu); */
        sp += 2;
        pc++;
}

/* The jumps of CHECKCAMLCALL2 and CHECKCAMLCALL3_1, after a test of sp[0]. */
void rocq_ccall_jump2(struct vm_state *s) {
        pc += *pc;
}

void rocq_ccall_jump3(struct vm_state *s) {
        pc += *pc;
}

void step_CHECKCAMLCALL2_1(struct vm_state *s) {
        // arity-2 callback, the last argument can be an accumulator
        print_instr("CHECKCAMLCALL2_1");
        /* ORIG: if (!Is_accu(accu)) { */
        if (!rocq_arr_is_accu(accu)) {
          /* ORIG: pc++; print_int(*pc); arg = sp[0]; Setup_for_caml_call; accu = caml_callback2_exn(Field(rocq_global_data, *pc), accu, arg); Restore_after_caml_call; Handle_potential_exception(accu); sp += 1; pc++; */
          rocq_ccall2(s);
        } else pc += *pc;
}

void step_CHECKCAMLCALL1(struct vm_state *s) {
        // arity-1 callback, no argument can be an accumulator
        value f;
        print_instr("CHECKCAMLCALL1");
        /* ORIG: if (!Is_accu(accu)) { */
        if (!rocq_arr_is_accu(accu)) {
          pc++;
          /* ORIG: Setup_for_caml_call; */
          print_int(*pc);
          /* ORIG: accu = caml_callback_exn(Field(rocq_global_data, *pc), accu); */
          f = Field(rocq_global_data, *pc);
          accu = rocq_caml_call1_vm(s, f);
          /* ORIG: Restore_after_caml_call; */
          /* ORIG: Handle_potential_exception(accu); */
          pc++;
        }
        else pc += *pc;
}

void step_CHECKCAMLCALL2(struct vm_state *s) {
        // arity-2 callback, no argument can be an accumulator
        print_instr("CHECKCAMLCALL2");
        /* ORIG: if (!Is_accu(accu) && !Is_accu(sp[0])) { */
        if (!rocq_arr_is_accu(accu) && !rocq_arr_is_accu(sp[0])) {
          /* ORIG: pc++; arg = sp[0]; Setup_for_caml_call; print_int(*pc); accu = caml_callback2_exn(Field(rocq_global_data, *pc), accu, arg); Restore_after_caml_call; Handle_potential_exception(accu); sp += 1; pc++; */
          rocq_ccall2(s);
        } else {
          /* ORIG: pc += *pc; */
          rocq_ccall_jump2(s);
        }
}

void step_CHECKCAMLCALL3_1(struct vm_state *s) {
        // arity-3 callback, the last argument can be an accumulator
        print_instr("CHECKCAMLCALL3_1");
        /* ORIG: if (!Is_accu(accu) && !Is_accu(sp[0])) { */
        if (!rocq_arr_is_accu(accu) && !rocq_arr_is_accu(sp[0])) {
          /* ORIG: pc++; arg1 = sp[0]; arg2 = sp[1]; Setup_for_caml_call; print_int(*pc); accu = caml_callback3_exn(Field(rocq_global_data, *pc), accu, arg1, arg2); Restore_after_caml_call; Handle_potential_exception(accu); sp += 2; pc++; */
          rocq_ccall3(s);
        } else {
          /* ORIG: pc += *pc; */
          rocq_ccall_jump3(s);
        }
}
