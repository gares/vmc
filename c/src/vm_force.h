/* The handlers of MAKESWITCHBLOCK (rocq_interp.c:1278-1374) and PROJ
   (rocq_interp.c:1151-1205) of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1), defined in vm_force.c: step_MAKESWITCHBLOCK and step_PROJ, with
   rocq_proj_accu, the case of PROJ on the atom of an accumulator (the
   default case of PROJ and the parts of the default case of
   MAKESWITCHBLOCK are in vm_ext.c). Their cofixpoint cases (forcing a
   cofixpoint) are outside the verified fragment (rocq_makeswitchblock_cofix
   and rocq_proj_cofix, below). The handlers are here, not in vm_ext.c, so
   that verifying the cofixpoint cases changes only this file and vm_force.c,
   not vm_ext.c. */
#ifndef VM_FORCE_H
#define VM_FORCE_H
#include "vm_state.h"

/* The cofix cases of MAKESWITCHBLOCK (rocq_interp.c:1282-1313), outside
   the verified fragment: RefinedC sees a declaration with
   precondition False (the handler's precondition excludes the cofix
   tags); the C compiler sees the upstream code of the two cases, the
   switch on the tag repeated, CHECK_STACK(n) as rocq_ensure_stack(s, n)
   and goto check_stack as a call to rocq_check_stack(s). */
#if defined(__cerb__)
[[rc::requires("{vm_unreachable}")]]
[[rc::ensures("{False}")]]
void rocq_makeswitchblock_cofix(struct vm_state *s);
#else
static inline void rocq_makeswitchblock_cofix(struct vm_state *s) {
        switch (Tag_val(accu)) {
        case ATOM_COFIX_TAG: // We are forcing a cofix
          {
            mlsize_t i, nargs;
            print_instr("COFIX_TAG");
            sp-=2;
            pc++;
            // Push the return address
            sp[0] = StoreRA(pc + *pc);
            sp[1] = rocq_env;
            rocq_env = Field(accu,0); // Pointer to suspension
            accu = sp[2]; // Save accumulator to accu register
            sp[2] = Val_long(rocq_extra_args); // Push number of args for return
            nargs = Wosize_val(accu) - 3; // Number of args = size of accumulator - 2 (accumulator closure) - 1 (atom)
            // Push arguments to stack
            /* ORIG: CHECK_STACK(nargs+1); */
            rocq_ensure_stack(s, nargs+1);
            sp -= nargs;
            for (i = 0; i < nargs; i++) sp[i] = Field(accu, i + 3);
            *--sp = accu; // Leftmost argument is the pointer to the suspension
            print_lint(nargs);
            rocq_extra_args = nargs;
            pc = Code_val(rocq_env); // Trigger evaluation
            /* ORIG: goto check_stack; */
            rocq_check_stack(s);
            return;
          }
        case ATOM_COFIXEVALUATED_TAG:
          {
            print_instr("COFIX_EVAL_TAG");
            accu = Field(accu,1);
            pc++;
            pc = pc + *pc;
            sp++;
            return;
          }
        }
}
#endif

/* The cofix cases of PROJ (rocq_interp.c:1158-1183), outside the verified
   fragment, as rocq_makeswitchblock_cofix: RefinedC sees a
   declaration with precondition False (the precondition of rocq_proj_accu
   excludes the cofix tags); the C compiler sees the upstream code of the
   two cases, the switch on the tag repeated, CHECK_STACK(n) as
   rocq_ensure_stack(s, n), goto check_stack as a call to
   rocq_check_stack(s), and goto do_proj as pc = pc - 1 followed by the end
   of the handler: the dispatch loop then runs PROJ again (the label
   do_proj starts the handler). */
#if defined(__cerb__)
[[rc::requires("{vm_unreachable}")]]
[[rc::ensures("{False}")]]
void rocq_proj_cofix(struct vm_state *s);
#else
static inline void rocq_proj_cofix(struct vm_state *s) {
          switch (Tag_val(accu)) {
          case ATOM_COFIX_TAG: // We are forcing a cofix
            {
              mlsize_t i, nargs;
              sp -= 2;
              // Push the current instruction as the return address
              sp[0] = StoreRA(pc - 1);
              sp[1] = rocq_env;
              rocq_env = Field(accu, 0); // Pointer to suspension
              accu = sp[2]; // Save accumulator to accu register
              sp[2] = Val_long(rocq_extra_args); // Push number of args for return
              nargs = Wosize_val(accu) - 3; // Number of args = size of accumulator - 2 (accumulator closure) - 1 (atom)
              // Push arguments to stack
              /* ORIG: CHECK_STACK(nargs + 1); */
              rocq_ensure_stack(s, nargs + 1);
              sp -= nargs;
              for (i = 0; i < nargs; ++i) sp[i] = Field(accu, i + 3);
              *--sp = accu; // Last argument is the pointer to the suspension
              rocq_extra_args = nargs;
              pc = Code_val(rocq_env); // Trigger evaluation
              /* ORIG: goto check_stack; */
              rocq_check_stack(s);
              return;
            }
          case ATOM_COFIXEVALUATED_TAG:
            {
              accu = Field(accu, 1);
              ++sp;
              /* ORIG: goto do_proj; */
              pc = pc - 1;
              return;
            }
          }
}
#endif

/* ---- The handlers with cofixpoint cases ----
   step_MAKESWITCHBLOCK and step_PROJ (with rocq_proj_accu, its case on
   the atom of an accumulator) make the case on the tag of the atom and
   call the functions above, or the default case of MAKESWITCHBLOCK
   (inline) and rocq_proj_default (vm_ext.h). The default case of
   MAKESWITCHBLOCK calls the stack saving and the allocations of
   vm_ext.h. */

/* MAKESWITCHBLOCK, default case (the atom of the accumulator is not a
   cofix); its collections are one collection before the L3 step
   (theories/Repr/ModelSwitch.v, makeswitch_step). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,\
                  0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tofs ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧\
                  vl_prog L !! Z.to_nat (pc0 + 2) = Some annot ∧ vl_prog L !! Z.to_nat (pc0 + 3) = Some sz ∧\
                  0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧\
                  0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                  a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧\
                  ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧\
                  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)}",
               "{(6 ≤ stack_free L stk)%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "bc : blk", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0 + 4, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 4) stk (WPtr bc) e x H)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h0) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk a e x h0) (St (pc0 + 4) stk (WPtr bc) e x H)}")]]
void step_MAKESWITCHBLOCK(struct vm_state *s);

/* PROJ on an accumulator (rocq_interp.c:1155-1199: accu pushed, its atom
   read, the case on the tag of the atom), in a function of its own (code
   unchanged; the cofix cases in rocq_proj_cofix, above, the default case
   in rocq_proj_default, vm_ext.c), so that step_PROJ makes only the case
   on Is_accu.
   Its collections are one collection before the L3 step
   (theories/Repr/ModelSwitch.v, proj_step). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n bm fm bat t afs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag}",
               "{(3 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "bc : blk", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0 + 1, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 1) stk (WPtr bc) e x H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h0) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h0) (St (pc0 + 1) stk (WPtr bc) e x H)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by proj_final_tac.")]]
void rocq_proj_accu(struct vm_state *s);

/* PROJ: the case on Is_accu(accu) (rocq_interp.c:1154, here rocq_is_accu
   of vm_state.h); not an accumulator: accu = Field(accu, *pc). The two cases
   of Model.handler_y (hy_proj, hy_proj_accu); proj_pre (ModelY.v) gives
   what each needs. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n b tg fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre h tg fs n}",
               "{(3 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "w : word", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0 + 1, stk, w, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 1) stk w e x H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h0) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h0) (St (pc0 + 1) stk w e x H)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_accu_side.",
              "all: try by vm_proj_side.")]]
void step_PROJ(struct vm_state *s);

#endif
