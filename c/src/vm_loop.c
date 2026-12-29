/* The dispatch loop of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1):
   rocq_interprete_slice, and the tree of functions dispatch_* that selects
   the handler of an opcode (c/DISCREPANCIES.md row 29). It calls the
   handlers of vm_slice.c, vm_ext.c, vm_fix.c, vm_cofix.c, vm_force.c,
   vm_int63.c and vm_parray.c through the specifications of their headers;
   it is the only verified file that depends on every instruction family. It
   is verified against the machine with primitive arrays
   (ModelParrayStep.vm_safe_pa, theories/Repr/LoopParray.v). */
#include "vm_state.h"
#include "vm_slice.h"
#include "vm_ext.h"
#include "vm_fix.h"
#include "vm_cofix.h"
#include "vm_force.h"
#include "vm_int63.h"
#include "vm_parray.h"
#include "rocq_instruct.h"

//@rc::import LoopCofix from VMC.Repr
//@rc::import LoopInt63 from VMC.Repr
//@rc::import ModelParrayStep from VMC.Repr
//@rc::import LoopParray from VMC.Repr

/* The default case of the dispatch loop: caml_failwith with a string
   literal, which RefinedC's front end does not support; the C compiler sees
   the upstream call. It raises an OCaml exception; the case is unreachable
   under the hypothesis of the loop, hence the precondition (False,
   theories/Repr/ModelY.v, discharged in theories/Repr/LoopParray.v). */
#if defined(__cerb__)
[[rc::requires("{vm_unreachable}")]]
[[rc::ensures("{False}")]]
void rocq_bad_opcode(void);
#else
#include <caml/fail.h>
static inline void rocq_bad_opcode(void) {
  caml_failwith("Rocq VM: Fatal error: bad opcode");
}
#endif

/* Dispatch of the opcodes ACC0..ACC7 (numbers up to 7). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{n ≤ 7}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_1(struct vm_state *s, opcode_t op) {
    switch (op) {
      case ACC0: step_ACC0(s); break;
      case ACC1: step_ACC1(s); break;
      case ACC2: step_ACC2(s); break;
      case ACC3: step_ACC3(s); break;
      case ACC4: step_ACC4(s); break;
      case ACC5: step_ACC5(s); break;
      case ACC6: step_ACC6(s); break;
      case ACC7: step_ACC7(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes ACC..PUSHACC6 (numbers up to 15). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{7 < n ∧ n ≤ 15}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_2(struct vm_state *s, opcode_t op) {
    switch (op) {
      case ACC: step_ACC(s); break;
      case PUSH: step_PUSH(s); break;
      case PUSHACC1: step_PUSHACC1(s); break;
      case PUSHACC2: step_PUSHACC2(s); break;
      case PUSHACC3: step_PUSHACC3(s); break;
      case PUSHACC4: step_PUSHACC4(s); break;
      case PUSHACC5: step_PUSHACC5(s); break;
      case PUSHACC6: step_PUSHACC6(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes PUSHACC7..ENVACC3 (numbers up to 23). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{15 < n ∧ n ≤ 23}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_3(struct vm_state *s, opcode_t op) {
    switch (op) {
      case PUSHACC7: step_PUSHACC7(s); break;
      case PUSHACC: step_PUSHACC(s); break;
      case PUSHACCMANY: step_PUSHACCMANY(s); break;
      case POP: step_POP(s); break;
      case ENVACC0: step_ENVACC0(s); break;
      case ENVACC1: step_ENVACC1(s); break;
      case ENVACC2: step_ENVACC2(s); break;
      case ENVACC3: step_ENVACC3(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes ENVACC..APPLY (numbers up to 32). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{23 < n ∧ n ≤ 32}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_4(struct vm_state *s, opcode_t op) {
    switch (op) {
      case ENVACC: step_ENVACC(s); break;
      case PUSHENVACC0: step_PUSHENVACC0(s); break;
      case PUSHENVACC1: step_PUSHENVACC1(s); break;
      case PUSHENVACC2: step_PUSHENVACC2(s); break;
      case PUSHENVACC3: step_PUSHENVACC3(s); break;
      case PUSHENVACC: step_PUSHENVACC(s); break;
      case PUSHENVACCMANY: step_PUSHENVACCMANY(s); break;
      case PUSH_RETADDR: step_PUSH_RETADDR(s); break;
      case APPLY:
        step_APPLY(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes APPLY1..APPTERM3 (numbers up to 40). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{32 < n ∧ n ≤ 40}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_5(struct vm_state *s, opcode_t op) {
    switch (op) {
      case APPLY1:
        step_APPLY1(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPLY2:
        step_APPLY2(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPLY3:
        step_APPLY3(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPLY4:
        step_APPLY4(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPTERM:
        step_APPTERM(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPTERM1:
        step_APPTERM1(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPTERM2:
        step_APPTERM2(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      case APPTERM3:
        step_APPTERM3(s);
        /* (the check_stack block that the handler jumps to) */
        rocq_check_stack(s);
        break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes RETURN..CLOSURECOFIX (numbers up to 47). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{40 < n ∧ n ≤ 47}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_6(struct vm_state *s, opcode_t op) {
    switch (op) {
      case RETURN: step_RETURN(s); break;
      case RESTART: step_RESTART(s); break;
      case GRAB: step_GRAB(s); break;
      case GRABREC: step_GRABREC(s); break;
      case CLOSURE: step_CLOSURE(s); break;
      case CLOSUREREC: step_CLOSUREREC(s); break;
      case CLOSURECOFIX: step_CLOSURECOFIX(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes OFFSETCLOSURE0..MAKEBLOCK3 (numbers up to 59). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{47 < n ∧ n ≤ 59}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 (adopt_heap (adopt_pos prog0 lit0 pc1 n) a2 h2))]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 (adopt_heap (adopt_pos prog0 lit0 pc1 n) a2 h2)) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_6b(struct vm_state *s, opcode_t op) {
    switch (op) {
      case OFFSETCLOSURE0: step_OFFSETCLOSURE0(s); break;
      case OFFSETCLOSURE1: step_OFFSETCLOSURE1(s); break;
      case OFFSETCLOSURE: step_OFFSETCLOSURE(s); break;
      case PUSHOFFSETCLOSURE0: step_PUSHOFFSETCLOSURE0(s); break;
      case PUSHOFFSETCLOSURE1: step_PUSHOFFSETCLOSURE1(s); break;
      case PUSHOFFSETCLOSURE: step_PUSHOFFSETCLOSURE(s); break;
      case GETGLOBAL: step_GETGLOBAL(s); break;
      case PUSHGETGLOBAL: step_PUSHGETGLOBAL(s); break;
      case MAKEBLOCK: step_MAKEBLOCK(s); break;
      case MAKEBLOCK1: step_MAKEBLOCK1(s); break;
      case MAKEBLOCK2: step_MAKEBLOCK2(s); break;
      case MAKEBLOCK3: step_MAKEBLOCK3(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes MAKEBLOCK4..CONST1 (numbers up to 70). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{59 < n ∧ n ≤ 70}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_7(struct vm_state *s, opcode_t op) {
    switch (op) {
      case MAKEBLOCK4: step_MAKEBLOCK4(s); break;
      case SWITCH: step_SWITCH(s); break;
      case PUSHFIELDS: step_PUSHFIELDS(s); break;
      case GETFIELD0: step_GETFIELD0(s); break;
      case GETFIELD1: step_GETFIELD1(s); break;
      case GETFIELD: step_GETFIELD(s); break;
      case SETFIELD: step_SETFIELD(s); break;
      case PROJ: step_PROJ(s); break;
      case ENSURESTACKCAPACITY: step_ENSURESTACKCAPACITY(s); break;
      case CONST0: step_CONST0(s); break;
      case CONST1: step_CONST1(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes CONST2..PUSHCONSTINT (numbers up to 78). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{70 < n ∧ n ≤ 78}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_8(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CONST2: step_CONST2(s); break;
      case CONST3: step_CONST3(s); break;
      case CONSTINT: step_CONSTINT(s); break;
      case PUSHCONST0: step_PUSHCONST0(s); break;
      case PUSHCONST1: step_PUSHCONST1(s); break;
      case PUSHCONST2: step_PUSHCONST2(s); break;
      case PUSHCONST3: step_PUSHCONST3(s); break;
      case PUSHCONSTINT: step_PUSHCONSTINT(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes ACCUMULATE..BRANCH (numbers up to 83). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{78 < n ∧ n ≤ 83}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_9(struct vm_state *s, opcode_t op) {
    switch (op) {
      case ACCUMULATE: step_ACCUMULATE(s); break;
      case MAKESWITCHBLOCK: step_MAKESWITCHBLOCK(s); break;
      case MAKEACCU: step_MAKEACCU(s); break;
      case BRANCH: step_BRANCH(s); break;
      case SUBSTINSTANCE: step_SUBSTINSTANCE(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch to dispatch_1..dispatch_3 (opcode numbers n ≤ 23). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{n ≤ 23}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_a(struct vm_state *s, opcode_t op) {
    if (op <= 7) {
      dispatch_1(s, op);
    } else if (op <= 15) {
      dispatch_2(s, op);
    } else {
      dispatch_3(s, op);
    }
}

/* Dispatch to dispatch_4..dispatch_6 (opcode numbers 23 < n ∧ n ≤ 59). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{23 < n ∧ n ≤ 59}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_b(struct vm_state *s, opcode_t op) {
    if (op <= 32) {
      dispatch_4(s, op);
    } else if (op <= 40) {
      dispatch_5(s, op);
    } else if (op <= 47) {
      dispatch_6(s, op);
    } else {
      dispatch_6b(s, op);
    }
}

/* Dispatch of the operations on primitive integers CHECKADDINT63..CHECKSUBCARRYCINT63
   (numbers up to 89). Their handlers (vm_int63.c) are verified against
   ModelInt63.handler_i. */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{83 < n ∧ n ≤ 89}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_1(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKADDINT63: step_CHECKADDINT63(s); break;
      case CHECKADDCINT63: step_CHECKADDCINT63(s); break;
      case CHECKADDCARRYCINT63: step_CHECKADDCARRYCINT63(s); break;
      case CHECKSUBINT63: step_CHECKSUBINT63(s); break;
      case CHECKSUBCINT63: step_CHECKSUBCINT63(s); break;
      case CHECKSUBCARRYCINT63: step_CHECKSUBCARRYCINT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* CHECKMULINT63..CHECKMODSINT63 (numbers up to 95). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{89 < n ∧ n ≤ 95}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_2(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKMULINT63: step_CHECKMULINT63(s); break;
      case CHECKMULCINT63: step_CHECKMULCINT63(s); break;
      case CHECKDIVINT63: step_CHECKDIVINT63(s); break;
      case CHECKMODINT63: step_CHECKMODINT63(s); break;
      case CHECKDIVSINT63: step_CHECKDIVSINT63(s); break;
      case CHECKMODSINT63: step_CHECKMODSINT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* CHECKDIVEUCLINT63..CHECKLANDINT63 (numbers up to 100). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{95 < n ∧ n ≤ 100}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_3(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKDIVEUCLINT63: step_CHECKDIVEUCLINT63(s); break;
      case CHECKDIV21INT63: step_CHECKDIV21INT63(s); break;
      case CHECKLXORINT63: step_CHECKLXORINT63(s); break;
      case CHECKLORINT63: step_CHECKLORINT63(s); break;
      case CHECKLANDINT63: step_CHECKLANDINT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* CHECKLSLINT63..CHECKADDMULDIVINT63 (numbers up to 104). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{100 < n ∧ n ≤ 104}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_4(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKLSLINT63: step_CHECKLSLINT63(s); break;
      case CHECKLSRINT63: step_CHECKLSRINT63(s); break;
      case CHECKASRINT63: step_CHECKASRINT63(s); break;
      case CHECKADDMULDIVINT63: step_CHECKADDMULDIVINT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* The comparisons CHECKEQINT63..CHECKCOMPARESINT63 (numbers up to 111). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{104 < n ∧ n ≤ 111}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_5(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKEQINT63: step_CHECKEQINT63(s); break;
      case CHECKLTINT63: step_CHECKLTINT63(s); break;
      case CHECKLEINT63: step_CHECKLEINT63(s); break;
      case CHECKLTSINT63: step_CHECKLTSINT63(s); break;
      case CHECKLESINT63: step_CHECKLESINT63(s); break;
      case CHECKCOMPAREINT63: step_CHECKCOMPAREINT63(s); break;
      case CHECKCOMPARESINT63: step_CHECKCOMPARESINT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* CHECKHEAD0INT63 and CHECKTAIL0INT63 (numbers up to 113). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{111 < n ∧ n ≤ 113}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_6(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKHEAD0INT63: step_CHECKHEAD0INT63(s); break;
      case CHECKTAIL0INT63: step_CHECKTAIL0INT63(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* The operations on primitive arrays CHECKCAMLCALL2_1, CHECKCAMLCALL1,
   CHECKCAMLCALL2 and CHECKCAMLCALL3_1 (numbers above 113; CHECKCAMLCALL3
   goes to the default case). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{113 < n ∧ n ≠ Z.of_nat (opcode_number STOP)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_parray(struct vm_state *s, opcode_t op) {
    switch (op) {
      case CHECKCAMLCALL2_1: step_CHECKCAMLCALL2_1(s); break;
      case CHECKCAMLCALL1: step_CHECKCAMLCALL1(s); break;
      case CHECKCAMLCALL2: step_CHECKCAMLCALL2(s); break;
      case CHECKCAMLCALL3_1: step_CHECKCAMLCALL3_1(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch to dispatch_int63_1 and dispatch_int63_2 (numbers up to 95). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{83 < n ∧ n ≤ 95}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_a(struct vm_state *s, opcode_t op) {
    if (op <= 89) {
      dispatch_int63_1(s, op);
    } else {
      dispatch_int63_2(s, op);
    }
}

/* Dispatch to dispatch_int63_3 and dispatch_int63_4 (numbers up to 104). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{95 < n ∧ n ≤ 104}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_b(struct vm_state *s, opcode_t op) {
    if (op <= 100) {
      dispatch_int63_3(s, op);
    } else {
      dispatch_int63_4(s, op);
    }
}

/* Dispatch to dispatch_int63_5, dispatch_int63_6 and dispatch_parray (numbers
   above 104). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{104 < n ∧ n ≠ Z.of_nat (opcode_number STOP)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63_c(struct vm_state *s, opcode_t op) {
    if (op <= 111) {
      dispatch_int63_5(s, op);
    } else if (op <= 113) {
      dispatch_int63_6(s, op);
    } else {
      dispatch_parray(s, op);
    }
}

/* Dispatch to dispatch_int63_a..dispatch_int63_c and dispatch_parray
   (opcode numbers above 83: the operations on primitive integers and the
   calls of the operations on primitive arrays). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{83 < n ∧ n ≠ Z.of_nat (opcode_number STOP)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_int63(struct vm_state *s, opcode_t op) {
    if (op <= 95) {
      dispatch_int63_a(s, op);
    } else if (op <= 104) {
      dispatch_int63_b(s, op);
    } else {
      dispatch_int63_c(s, op);
    }
}

/* Dispatch to dispatch_7..dispatch_9 and dispatch_int63 (opcode numbers 59 < n). */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{59 < n ∧ n ≠ Z.of_nat (opcode_number STOP)}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch_c(struct vm_state *s, opcode_t op) {
    if (op <= 70) {
      dispatch_7(s, op);
    } else if (op <= 78) {
      dispatch_8(s, op);
    } else if (op <= 83) {
      dispatch_9(s, op);
    } else {
      dispatch_int63(s, op);
    }
}

/* Dispatch of the opcodes of loop_ops_pa (theories/Repr/ModelParrayStep.v) other than STOP, by
   ranges of opcode numbers: a tree of calls, with at most four calls per function. */
[[rc::parameters("prog0 : {list Z}", "lit0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{operand prog0 pc1 = Some n}", "{n ≠ Z.of_nat (opcode_number STOP)}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
void dispatch(struct vm_state *s, opcode_t op) {
    if (op <= 23) {
      dispatch_a(s, op);
    } else if (op <= 59) {
      dispatch_b(s, op);
    } else {
      dispatch_c(s, op);
    }
}

/* The dispatch loop of rocq_interprete (rocq_interp.c:329-345, 2088-2096,
   switch dispatch): fetch the opcode at pc, run its handler. The handlers
   outside loop_ops_pa (theories/Repr/ModelParrayStep.v) are not dispatched: their
   opcodes go to the default case, unreachable by vm_safe_pa.

   The parameter lit is ghost: the positions of the bytecode where the
   compiler put a literal array (Machine.clit, the table of the compiler
   model); the C code does not read it. Trusted reading: the caller runs
   the loop on the bytecode of the compiler with that table. At such a
   position, MAKEBLOCK1 0 builds the block of the array from its literal
   (ModelParrayStep.hpa_adopt), by the ghost step ModelParray.parray_adopt.

   Specification: if the loop returns, the state reached from the initial
   one by the L3 steps and collections of the machine with cofixpoints,
   primitive integers and primitive arrays (ModelParrayStep.vm_step_pa) is
   final and the result is its accumulator. The run is also given with its
   ghost capacity (LoopParray.reach_pa). Loop invariant: the struct and the
   memory represent a state sg reached from the initial one, under a layout
   with the same bytecode, whose stack capacity is at least the ghost
   capacity of the run (LoopParray.reach_pa: the initial capacity, raised by
   the stack checks). */
[[rc::parameters("L0 : vmlay", "pc0 : Z", "stk0 : {list word}", "a0 : word", "e0 : word",
                 "x0 : Z", "h0 : {gmap blk block}", "p : loc", "acc0 : Z", "lit : {list Z}")]]
[[rc::args("p @ &own<{(L0, pc0, stk0, a0, e0, x0)} @ vm_state>")]]
[[rc::requires("[vm_mem L0 (St pc0 stk0 a0 e0 x0 h0)]", "[vm_state_ptr p]", "global rocq_sp : uninit<void*>",
               "[vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L0}, {0}, {256}>>",
               "[alloc_global (vl_atoms L0)]", "{0 ≤ (vl_atoms L0).2 ∧ (vl_atoms L0).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, {vl_code L0}, {acc0}, {length (vl_prog L0)}>>",
               "{vm_safe_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)}")]]
[[rc::exists("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word", "x : Z",
             "h : {gmap blk block}", "lsp : loc")]]
[[rc::returns("a @ vmword<L>")]]
[[rc::ensures("own p : {(L, pc1 + 1, stk, a, e, x)} @ vm_state", "[vm_mem L (St pc1 stk a e x h)]",
              "[vm_state_ptr p]", "[vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
              "global rocq_sp : &own<place<lsp>>", "{vl_prog L = vl_prog L0}",
              "{rtc (vm_step_pa (vl_prog L0) lit acc0 (vl_gdp L0)) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h)}",
              "{reach_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)}",
              "{final (vl_prog L0) (St pc1 stk a e x h) a}")]]
[[rc::tactics("all: try by vm_loop_pre_pa.", "all: try by vm_loop_post_pa.")]]
value rocq_interprete_slice(struct vm_state *s) {
  opcode_t curr_instr;
  [[rc::exists("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word", "x : Z",
               "h : {gmap blk block}")]]
  [[rc::inv_vars("s : p @ &own<{(L, pc1, stk, a, e, x)} @ vm_state>",
                 "curr_instr : uninit<{it_layout i32}>")]]
  [[rc::constraints("[vm_mem L (St pc1 stk a e x h)]", "[vm_state_ptr p]", "global rocq_sp : uninit<void*>",
                    "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L0}, {0}, {256}>>",
                    "global accumulate : &shr<array_ptr<{code_ly}, {vl_code L0}, {acc0}, {length (vl_prog L0)}>>",
                    "[vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
                    "{vl_prog L = vl_prog L0}", "{vl_atoms L = vl_atoms L0}",
                    "{vl_gdp L = vl_gdp L0}", "{vl_code L = vl_code L0}",
                    "{reach_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)}")]]
  while (1) {
    /* ORIG: curr_instr = *pc++; */
    curr_instr = *pc;
    pc++;
    /* ORIG: switch(curr_instr) { Instruct(ACC0) {...} ... Instruct(STOP) {...} default: ... } */
    if (curr_instr == STOP) return step_STOP(s);
    dispatch(s, curr_instr);

  }
}
