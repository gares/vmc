/* The handlers of MAKESWITCHBLOCK and PROJ; see vm_force.h. The bodies
   are copied from rocq_interp.c; every change keeps the upstream code next
   to it as an ORIG comment and is listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_ext.h"
#include "vm_force.h"

//@rc::import RulesExt2 from VMC.Repr (for proofs only)
//@rc::import RulesMsb from VMC.Repr (for proofs only)
//@rc::import RulesProj from VMC.Repr (for proofs only)

void step_MAKESWITCHBLOCK(struct vm_state *s) {
        print_instr("MAKESWITCHBLOCK");
        /* ORIG: *--sp = accu; */ // Save matched block on stack
        sp = sp - 1;
        *sp = accu;
        accu = Field(accu, 2); // Save atom to accu register
        switch (Tag_val(accu)) {
        case ATOM_COFIX_TAG: // We are forcing a cofix
        case ATOM_COFIXEVALUATED_TAG:
          /* ORIG: case ATOM_COFIX_TAG: ... case ATOM_COFIXEVALUATED_TAG: { ... Next; } */
          rocq_makeswitchblock_cofix(s);
          break;
        default:
          {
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
        case ATOM_COFIXEVALUATED_TAG:
          /* ORIG: case ATOM_COFIX_TAG: ... goto check_stack; } case ATOM_COFIXEVALUATED_TAG: { ... goto do_proj; } */
          rocq_proj_cofix(s);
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
