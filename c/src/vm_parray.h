/* The handlers of the operations on primitive arrays of
   rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1, rocq_interp.c:1990-2079):
   CHECKCAMLCALL1 (default, copy, length), CHECKCAMLCALL2 (get),
   CHECKCAMLCALL2_1 (make) and CHECKCAMLCALL3_1 (set). One function
   step_<OP> each, defined in vm_parray.c; the specifications are here so
   that the dispatch loop (vm_loop.c) and the definitions share them.

   An instruction is [op; ofs; slot]; pc is past op. Each handler tests the
   arguments that cannot be accumulators with Is_accu: if one is an
   accumulator, pc += *pc; otherwise it calls the OCaml closure at the slot of
   the global data (rocq_caml_call{1,2,3}_vm, trusted, vm_state.h), pops the
   stack arguments and moves pc past the slot. The postcondition is a step
   of RulesParraySpec.ccall_step. The preconditions follow the tests: the
   target of the jump when an argument is an accumulator, the closure and
   its arguments when none is (what the step ModelParrayStep.hpa_call
   gives to the loop, theories/Repr/LoopParray.v). CHECKCAMLCALL3 (strings)
   is not verified. */
#ifndef VM_PARRAY_H
#define VM_PARRAY_H
#include "vm_state.h"

//@rc::import RulesParraySpec from VMC.Repr

/* Is_accu(v) of the CHECKCAMLCALL handlers (rocq_interp.c:220-222), in a
   function of its own as rocq_is_accu (vm_state.h), on the words they test
   (RulesParraySpec.arr_tested: an array handle reads tag 0). */
[[rc::parameters("L : vmlay", "h : {gmap blk block}", "w : word")]]
[[rc::args("w @ vmword<L>")]]
[[rc::requires("[heap_own L h]", "{arr_tested h w}")]]
[[rc::returns("{bool_decide (is_accu_word h w = Some true)} @ boolean<i32>")]]
[[rc::ensures("[heap_own L h]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by arr_is_accu_side.")]]
int rocq_arr_is_accu(value v);

/* The call path of CHECKCAMLCALL2_1 and CHECKCAMLCALL2 (resp. of
   CHECKCAMLCALL3_1), after the tests: a step of RulesParraySpec.ccall_call. */
[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: rest) a e x h)]",
               "{∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y]}",
               "{(1 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "w : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0 + 2, rest, w, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) rest w e x h2)]",
              "{ccall_call (vl_prog L) (vl_gdp L) 2 (St pc0 (y :: rest) a e x h) (St (pc0 + 2) rest w e x h2)}")]]
[[rc::tactics("all: try by vm_field_read.", "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_stack_pop_lia.", "all: try by ccall_side.")]]
void rocq_ccall2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "z : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y :: z :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: z :: rest) a e x h)]",
               "{∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z]}",
               "{(1 ≤ stack_free L (y :: z :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "w : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0 + 2, rest, w, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) rest w e x h2)]",
              "{ccall_call (vl_prog L) (vl_gdp L) 3 (St pc0 (y :: z :: rest) a e x h) (St (pc0 + 2) rest w e x h2)}")]]
[[rc::tactics("all: try by vm_field_read.", "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_stack_pop_lia.", "all: try by ccall_side.")]]
void rocq_ccall3(struct vm_state *s);

/* The jump pc += *pc of CHECKCAMLCALL2 (resp. CHECKCAMLCALL3_1) when an
   argument is an accumulator, as step_BRANCH (vm_ext.h) on the stack of the
   handler. */
[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: rest) a e x h)]",
               "{∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some ofs}",
              "own p : {(L, pc0 + ofs, y :: rest, a, e, x)} @ vm_state", "[vm_mem L (St (pc0 + ofs) (y :: rest) a e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_ccall_jump2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "z : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y :: z :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: z :: rest) a e x h)]",
               "{∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some ofs}",
              "own p : {(L, pc0 + ofs, y :: z :: rest, a, e, x)} @ vm_state", "[vm_mem L (St (pc0 + ofs) (y :: z :: rest) a e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_ccall_jump3(struct vm_state *s);

/* One argument (accu), tested: default, copy, length. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{arr_tested h a}",
               "{is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))}",
               "{is_accu_word h a ≠ Some true → ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_words_ok h op [a]}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{ccall_step (vl_prog L) (vl_gdp L) 1 1 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try ccall_refine.", "all: try by vm_field_read.", "all: try by vm_stack_lia.",
              "all: try by vm_normalize_lia.", "all: try by ccall_side.")]]
void step_CHECKCAMLCALL1(struct vm_state *s);

/* Two arguments (accu, sp[0]), both tested: get. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{arr_tested h a}",
               "{∃ y rest, stk = y :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧\
                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧\
                  (is_accu_word h y = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧\
                  (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true →\
                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y])}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{ccall_step (vl_prog L) (vl_gdp L) 2 2 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try ccall_refine.", "all: try by vm_field_read.", "all: try by vm_stack_lia.",
              "all: try by vm_normalize_lia.", "all: try by ccall_side.")]]
void step_CHECKCAMLCALL2(struct vm_state *s);

/* Two arguments (accu, sp[0]), accu tested: make. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{arr_tested h a}",
               "{∃ y rest, stk = y :: rest ∧\
                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧\
                  (is_accu_word h a ≠ Some true →\
                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y])}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{ccall_step (vl_prog L) (vl_gdp L) 2 1 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try ccall_refine.", "all: try by vm_field_read.", "all: try by vm_stack_lia.",
              "all: try by vm_normalize_lia.", "all: try by ccall_side.")]]
void step_CHECKCAMLCALL2_1(struct vm_state *s);

/* Three arguments (accu, sp[0], sp[1]), accu and sp[0] tested: set. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{arr_tested h a}",
               "{∃ y z rest, stk = y :: z :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧\
                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧\
                  (is_accu_word h y = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧\
                  (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true →\
                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧\
                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z])}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "{vl_prog L2 = vl_prog L}", "{vl_cap L2 = vl_cap L}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{ccall_step (vl_prog L) (vl_gdp L) 3 2 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try ccall_refine.", "all: try by vm_field_read.", "all: try by vm_stack_lia.",
              "all: try by vm_normalize_lia.", "all: try by ccall_side.")]]
void step_CHECKCAMLCALL3_1(struct vm_state *s);

#endif /* VM_PARRAY_H */
