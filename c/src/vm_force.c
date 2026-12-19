/* Forcing a cofixpoint (MAKESWITCHBLOCK and PROJ on an accumulator whose
   atom has tag ATOM_COFIX_TAG or ATOM_COFIXEVALUATED_TAG); see vm_force.h.
   The bodies are copied from rocq_interp.c; every change keeps the
   upstream code next to it as an ORIG comment and is listed in
   c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_ext.h"
#include "vm_force.h"

//@rc::import RulesExt2 from VMC.Repr (for proofs only)
//@rc::import RulesForce from VMC.Repr (for proofs only)
//@rc::import RulesCoStep from VMC.Repr (for proofs only)

void rocq_cofix_push_args(struct vm_state *s, mlsize_t nargs) {
        mlsize_t i;
        /* ORIG: CHECK_STACK(nargs+1); */
        rocq_ensure_stack(s, nargs+1);
        /* ORIG: sp -= nargs; */
        sp = sp - nargs;
        [[rc::exists("L1 : vmlay", "k : Z", "bm : blk", "bl : block")]]
        [[rc::inv_vars("s : p @ &own<{(L1, pc0, drop 3 (env_fields h a) ++ stk, a, e, x)} @ vm_state>",
                       "nargs : {Z.of_nat (length (env_fields h a)) - 3} @ int<u64>", "i : {k} @ int<u64>")]]
        [[rc::constraints("{a = WPtr bm}", "{h !! bm = Some bl}", "{(3 ≤ length bl.(blk_fields))%nat}",
                          "{Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1}",
                          "{0 ≤ k ≤ Z.of_nat (length bl.(blk_fields)) - 3}",
                          "{vl_prog L1 = vl_prog L}", "{(vl_cap L ≤ vl_cap L1)%nat}", "{vl_atoms L1 = vl_atoms L}",
                          "{vl_code L1 = vl_code L}", "{vl_gdp L1 = vl_gdp L}",
                          "[vl_code L1 ◁ₗ array code_ly (vl_prog L1 `at_type` int i32)]",
                          "[vl_stk L1 ◁ₗ array value_ly (stack_gap_tys L1 (drop 3 (env_fields h a) ++ stk) (Z.to_nat k) (length bl.(blk_fields) - 3 - Z.to_nat k))]",
                          "{(length stk + length bl.(blk_fields) - 2 + 256 ≤ vl_cap L1)%nat}", "{Z.of_nat (vl_cap L1) < stack_max}",
                          "[heap_own L1 h]")]]
        for (i = 0; i < nargs; i++) sp[i] = Field(accu, i + 3);
}

/* The return frame of a forced cofixpoint (vm_force.h). */
void rocq_makeswitchblock_frame(struct vm_state *s) {
            /* ORIG: sp-=2; */
            sp = sp - 2;
            pc++;
            // Push the return address
            sp[0] = StoreRA(pc + *pc);
            sp[1] = rocq_env;
            rocq_env = Field(accu,0); // Pointer to suspension
            accu = sp[2]; // Save accumulator to accu register
            sp[2] = Val_long(rocq_extra_args); // Push number of args for return
}

/* The call of the body of a forced cofixpoint (vm_force.h). */
void rocq_makeswitchblock_enter(struct vm_state *s) {
            mlsize_t nargs;
            nargs = Wosize_val(accu) - 3; // Number of args = size of accumulator - 2 (accumulator closure) - 1 (atom)
            // Push arguments to stack
            /* ORIG: CHECK_STACK(nargs+1); sp -= nargs; for (i = 0; i < nargs; i++) sp[i] = Field(accu, i + 3); */
            rocq_cofix_push_args(s, nargs);
            /* ORIG: *--sp = accu; */ // Leftmost argument is the pointer to the suspension
            sp = sp - 1;
            *sp = accu;
            print_lint(nargs);
            rocq_extra_args = nargs;
            /* ORIG: pc = Code_val(rocq_env); */ // Trigger evaluation
            pc = (code_t) Field(rocq_env, 0);
            /* ORIG: goto check_stack; */
            rocq_check_stack(s);
}

void rocq_makeswitchblock_force(struct vm_state *s) {
            mlsize_t i, nargs;
            print_instr("COFIX_TAG");
            /* ORIG: sp-=2; pc++; ... sp[2] = Val_long(rocq_extra_args); */
            rocq_makeswitchblock_frame(s);
            /* ORIG: nargs = Wosize_val(accu) - 3; ... goto check_stack; */
            rocq_makeswitchblock_enter(s);
}

void rocq_makeswitchblock_cofixeval(struct vm_state *s) {
            print_instr("COFIX_EVAL_TAG");
            accu = Field(accu,1);
            pc++;
            pc = pc + *pc;
            sp++;
}

/* The return frame of a forced cofixpoint (vm_force.h). */
void rocq_proj_frame(struct vm_state *s) {
              /* ORIG: sp -= 2; */
              sp = sp - 2;
              // Push the current instruction as the return address
              sp[0] = StoreRA(pc - 1);
              sp[1] = rocq_env;
              rocq_env = Field(accu, 0); // Pointer to suspension
              accu = sp[2]; // Save accumulator to accu register
              sp[2] = Val_long(rocq_extra_args); // Push number of args for return
}

/* The call of the body of a forced cofixpoint (vm_force.h). */
void rocq_proj_enter(struct vm_state *s) {
              mlsize_t nargs;
              nargs = Wosize_val(accu) - 3; // Number of args = size of accumulator - 2 (accumulator closure) - 1 (atom)
              // Push arguments to stack
              /* ORIG: CHECK_STACK(nargs + 1); sp -= nargs; for (i = 0; i < nargs; ++i) sp[i] = Field(accu, i + 3); */
              rocq_cofix_push_args(s, nargs);
              /* ORIG: *--sp = accu; */ // Last argument is the pointer to the suspension
              sp = sp - 1;
              *sp = accu;
              rocq_extra_args = nargs;
              /* ORIG: pc = Code_val(rocq_env); */ // Trigger evaluation
              pc = (code_t) Field(rocq_env, 0);
              /* ORIG: goto check_stack; */
              rocq_check_stack(s);
}

void rocq_proj_force(struct vm_state *s) {
              mlsize_t i, nargs;
              /* ORIG: sp -= 2; ... sp[2] = Val_long(rocq_extra_args); */
              rocq_proj_frame(s);
              /* ORIG: nargs = Wosize_val(accu) - 3; ... goto check_stack; */
              rocq_proj_enter(s);
}

void rocq_proj_cofixeval(struct vm_state *s) {
              accu = Field(accu, 1);
              /* ORIG: ++sp; */
              sp++;
              /* ORIG: goto do_proj; */
              pc = pc - 1;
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
