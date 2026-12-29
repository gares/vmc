/* The handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1) verified
   first: ACC, ACCn, PUSH, MAKEBLOCK*, APPLY*, GRAB, RETURN, CLOSURE, SWITCH,
   ACCUMULATE and STOP. One function step_<OP> each, defined in vm_slice.c
   with its helpers; the specifications are here so that the dispatch loop
   (vm_loop.c) and the definitions share them.

   Specifications refine the L3 model of theories/Repr/Model.v: a function
   started on a state representing sg ends in a state representing sg2 with
   [handler prog OP sg sg2].

   How to read a postcondition (here and in vm_ext.h, vm_fix.h, vm_cofix.h):
   the last line, [handler ... OP ...] (or [handler_x], [handler_y],
   [handler_z]), says the same as the lines before it. They state the effect
   of the instruction one fact at a time, for the reader; it packs them into
   one step of the model, the form the proof of the dispatch loop uses. So a
   specification can be read without the definition of [handler]. The
   exceptions, because of their many cases, are SWITCH, GRABREC, CLOSUREREC,
   MAKESWITCHBLOCK, PROJ and CLOSURECOFIX: only the last line says what they
   do, see their rules in the model.

   [vl_operand L i] is the word at position i of the bytecode, and [truncn n]
   is n as a natural number, 0 when n is negative (theories/Repr/Types.v). */
#ifndef VM_SLICE_H
#define VM_SLICE_H
#include "vm_state.h"

/* ModelFix: handler_apply_ptr, handler_apply_k_ptr and
   handler_return_extra_ptr (pointers into a block of closures), in the
   proofs of APPLY* and RETURN. */
//@rc::import ModelFix from VMC.Repr

/* accu = sp[0]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(0 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 0%nat = Some w}",
              "{handler (vl_prog L) ACC0 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC0(struct vm_state *s);

/* accu = sp[1]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 1%nat = Some w}",
              "{handler (vl_prog L) ACC1 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC1(struct vm_state *s);

/* accu = sp[2]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 2%nat = Some w}",
              "{handler (vl_prog L) ACC2 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC2(struct vm_state *s);

/* accu = sp[3]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(3 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 3%nat = Some w}",
              "{handler (vl_prog L) ACC3 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC3(struct vm_state *s);

/* accu = sp[4]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(4 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 4%nat = Some w}",
              "{handler (vl_prog L) ACC4 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC4(struct vm_state *s);

/* accu = sp[5]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(5 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 5%nat = Some w}",
              "{handler (vl_prog L) ACC5 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC5(struct vm_state *s);

/* accu = sp[6]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(6 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 6%nat = Some w}",
              "{handler (vl_prog L) ACC6 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC6(struct vm_state *s);

/* accu = sp[7]; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(7 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{stk !! 7%nat = Some w}",
              "{handler (vl_prog L) ACC7 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc_n; [vm_in_opcode_table|vm_lookup_lia].")]]
void step_ACC7(struct vm_state *s);

/* accu = sp[n], where n is the operand at pc; the stack is unchanged. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n < length stk)%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{vl_operand L pc0 = Some n}", "{0 ≤ n}",
              "{stk !! truncn n = Some w}",
              "{handler (vl_prog L) ACC (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_lookup_lia.", "all: try by apply: handler_acc => //; vm_lookup_lia.")]]
void step_ACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, (a :: stk), a, e, x)} @ vm_state",
              "[vm_mem L (St pc0 (a :: stk) a e x h)]",
              "{handler (vl_prog L) PUSH (St pc0 stk a e x h) (St pc0 (a :: stk) a e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: handler_push.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.")]]
void step_PUSH(struct vm_state *s);

/* accu = a new block with the operand at pc as tag, and accu
   as fields. [h2] is the heap after a possible collection. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag, vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{vl_operand L pc0 = Some tag}",
              "{handler (vl_prog L) MAKEBLOCK1 (St pc0 stk a e x h2) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ []); [vm_in_opcode_table|..].")]]
void step_MAKEBLOCK1(struct vm_state *s);

/* accu = a new block with the operand at pc as tag, and accu and the top stack word
   as fields, which are popped. [h2] is the heap after a possible collection. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 1 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{vl_operand L pc0 = Some tag}",
              "{handler (vl_prog L) MAKEBLOCK2 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [_]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [_]); [simpl; lia|vm_popped_index_lia].")]]
void step_MAKEBLOCK2(struct vm_state *s);

/* accu = a new block with the operand at pc as tag, and accu and the two top stack words
   as fields, which are popped. [h2] is the heap after a possible collection. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 w2 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 2 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{vl_operand L pc0 = Some tag}",
              "{handler (vl_prog L) MAKEBLOCK3 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [w1; w2]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [w1; w2]); [simpl; lia|vm_popped_index_lia].")]]
void step_MAKEBLOCK3(struct vm_state *s);

/* accu = a new block with the operand at pc as tag, and accu and the three top stack words
   as fields, which are popped. [h2] is the heap after a possible collection. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 w2 w3 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: w3 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 3 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{vl_operand L pc0 = Some tag}",
              "{handler (vl_prog L) MAKEBLOCK4 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [w1; w2; w3]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [w1; w2; w3]); [simpl; lia|vm_popped_index_lia].")]]
void step_MAKEBLOCK4(struct vm_state *s);

/* ---- Handlers with loops and allocation ---- */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ ws tag, vl_operand L pc0 = Some ws ∧ vl_operand L (pc0 + 1) = Some tag ∧\
                  0 ≤ ws ∧ 0 ≤ tag < 256 ∧ (truncn ws - 1 ≤ length stk)%nat}",
               "{(2 ≤ stack_free L stk)%nat}", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}")]]
[[rc::exists("ws : Z", "tag : Z", "A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "L2 : vmlay", "a2 : word")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_operand L pc0 = Some ws}", "{vl_operand L (pc0 + 1) = Some tag}",
              "{a2 = (if bool_decide (ws = 0) then WAtom tag else WPtr b)}",
              "{L2 = (if bool_decide (ws = 0) then L else vmlay_set_addr L A)}",
              "own p : {(L2, pc0 + 2, drop (truncn ws - 1) stk, a2, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 2) (drop (truncn ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (truncn ws - 1) stk)]> h2))]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}", "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2))}",
              "{handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2)) (St (pc0 + 2) (drop (truncn ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (truncn ws - 1) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by makeblock_side.",
              "all: try by makeblock_step.")]]
void step_MAKEBLOCK(struct vm_state *s);

/* Jump to the code of the closure accu, which becomes the environment; n, the operand at pc,
   is the number of arguments, already on the stack. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b k bl c, vl_operand L pc0 = Some n ∧ 0 < n ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c)}")]]
[[rc::exists("n : Z", "pc2 : Z", "x2 : Z")]]
[[rc::ensures("own p : {(L, pc2, stk, a, a, x2)} @ vm_state",
              "[vm_mem L (St pc2 stk a a x2 h)]",
              "{vl_operand L pc0 = Some n}",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{x2 = n - 1}",
              "{handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk a a x2 h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by apply: handler_apply_ptr.")]]
void step_APPLY(struct vm_state *s);

/* Jump to the code of the closure accu, which becomes the environment, with 1 argument:
   the return frame (pc, environment, extra arguments) is pushed below it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk, a, a, 0)} @ vm_state",
              "[vm_mem L (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_bounds_lia.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_] [_; _; _; _]); [simpl; lia|simpl; lia|vm_popped_index_lia].")]]
void step_APPLY1(struct vm_state *s);

/* Jump to the code of the closure accu, which becomes the environment, with 2 arguments:
   the return frame (pc, environment, extra arguments) is pushed below them. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk, a, a, 1)} @ vm_state",
              "[vm_mem L (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_bounds_lia.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _] [_; _; _; _; _]); [simpl; lia|simpl; lia|vm_popped_index_lia].")]]
void step_APPLY2(struct vm_state *s);

/* Jump to the code of the closure accu, which becomes the environment, with 3 arguments:
   the return frame (pc, environment, extra arguments) is pushed below them. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk, a, a, 2)} @ vm_state",
              "[vm_mem L (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_bounds_lia.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _; _]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _; _] [_; _; _; _; _; _]); [simpl; lia|simpl; lia|vm_popped_index_lia].")]]
void step_APPLY3(struct vm_state *s);

/* Jump to the code of the closure accu, which becomes the environment, with 4 arguments:
   the return frame (pc, environment, extra arguments) is pushed below them. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk, a, a, 3)} @ vm_state",
              "[vm_mem L (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_bounds_lia.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _; _; _]); [vm_in_opcode_table|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _; _; _] [_; _; _; _; _; _; _]); [simpl; lia|simpl; lia|vm_popped_index_lia].")]]
void step_APPLY4(struct vm_state *s);

/* Pop n words, n the operand at pc. With extra arguments left, call the closure accu on them;
   otherwise pop the return frame and go back to it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n ≤ length stk)%nat ∧\
                  (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c)) ∧\
                  (x ≤ 0 → ∃ c e' x' rest, drop (truncn n) stk = WRet c :: e' :: WInt x' :: rest)}")]]
[[rc::exists("n : Z", "pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some n}",
              "own p : {(L, pc2, drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk, a, e2, x2)} @ vm_state",
              "[vm_mem L (St pc2 (drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)]",
              "{0 < x → closure_code (St pc0 stk a e x h) a = Some pc2 ∧ e2 = a ∧ x2 = x - 1}",
              "{x ≤ 0 → ∃ rest, drop (truncn n) stk = WRet pc2 :: e2 :: WInt x2 :: rest}",
              "{handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 (drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)}")]]
[[rc::tactics("all: try by vm_return_registers.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_refine_context; apply: handler_return_extra_ptr; first [eassumption | lia].", "all: try by vm_pointer_bound_lia.",
              "all: try by vm_refine_context; rw -drop_drop; match goal with H : drop _ _ = _ |- _ => rw H end;\
                 apply: handler_return; first [eassumption | lia].",
              "all: try by vm_stack_pop_lia.")]]
void step_RETURN(struct vm_state *s);

/* The closure of a partial application in GRAB (rocq_interp.c:752-760,
   c/DISCREPANCIES.md row 140), in a function of its own
   (code unchanged), so that the rest of the handler is verified once rather
   than once per branch: the block of the closure, with its fields 2 (the
   environment) and 3.. (the num_args arguments, from the stack) written;
   fields 0 and 1 are written by the caller. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{1 + x} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ x ≤ tagged_max}",
               "{(truncn (1 + x) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                     e @ vmword (vmlay_set_addr L A)] (take (truncn (1 + x)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_block_fill_next.",
              "all: try by vm_block_fill_start.", "all: try by vm_block_filled.")]]
void rocq_grab_closure(struct vm_state *s, mlsize_t num_args);

/* With enough arguments (req, the operand at pc), go on. Otherwise accu = a closure that holds
   the arguments, and the return frame below them is popped. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ req, 2 ≤ pc0 ∧ vl_operand L pc0 = Some req ∧ 0 ≤ x ≤ tagged_max ∧\
                  (x < req → 0 ≤ x ∧\
                     ∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest)}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("req : Z", "L2 : vmlay", "pc2 : Z", "e2 : word", "x2 : Z", "b : blk",
             "h1 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_operand L pc0 = Some req}",
              "own p : {(L2, pc2, if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk, if bool_decide (x < req) then WPtr b else a, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 (if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2\
                  (if bool_decide (x < req) then\
                     <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h1 else h1))]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}", "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)}",
              "{req ≤ x → pc2 = (pc0 + 1)%Z ∧ e2 = e ∧ x2 = x - req}",
              "{x < req → ∃ rest, drop (truncn (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: rest}",
              "{handler (vl_prog L) GRAB (St pc0 stk a e x h1)\
                  (St pc2 (if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2\
                     (if bool_decide (x < req) then\
                        <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h1 else h1))}")]]
[[rc::tactics("all: try by vm_return_registers.",
              "all: try by vm_stack_lia.", "all: try by vm_return_frame_precondition.", "all: try by vm_normalize_lia.", "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.",
              "all: try by vm_location_equal_lia.", "all: try by vm_block_fill_done.", "all: try by vm_collection_step.",
              "all: try by vm_compare_to_inequalities; vm_refine_context; apply: handler_grab_partial'; try eassumption; lia.",
              "all: try by vm_compare_to_inequalities; vm_refine_context; apply: handler_grab_partial_S; try eassumption; lia.",
              "all: try by apply: h_grab_enough; [apply: operand_lookup; [lia|eassumption] | vm_normalize_lia].")]]
void step_GRAB(struct vm_state *s);

/* The closure of CLOSURE (rocq_interp.c:852-864, c/DISCREPANCIES.md
   row 141), in a function of its own (code unchanged),
   so that the rest of the handler is verified once rather than once per
   branch: the block of the closure, with its fields 2.. (the nvars free
   variables, from the stack) written; fields 0 and 1 are written by the
   caller. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nv : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "nv @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ nv}", "{2 + nv < 2 ^ 31}",
               "{(truncn nv ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take (truncn nv) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_block_fill_next.",
              "all: try by vm_block_fill_start.", "all: try by vm_block_filled.")]]
void rocq_closure_alloc(struct vm_state *s, int nvars);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ nv ofs, vl_operand L pc0 = Some nv ∧\
                  vl_operand L (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv < 2 ^ 31 ∧\
                  0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                  (truncn nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("nv : Z", "ofs : Z", "A : {gmap blk loc}", "b : blk", "h1 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_operand L pc0 = Some nv}", "{vl_operand L (pc0 + 1) = Some ofs}",
              "own p : {(vmlay_set_addr L A, pc0 + 2, drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk), WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))]",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)}",
              "{handler (vl_prog L) CLOSURE (St pc0 stk a e x h1) (St (pc0 + 2) (drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.",
              "all: try by vm_location_equal_lia.", "all: try by closure_block_filled.", "all: try by closure_collection_step.",
              "all: try by closure_step.", "all: try by closure_side.")]]
void step_CLOSURE(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ sizes, vl_operand L pc0 = Some sizes ∧ 0 ≤ sizes ∧\
                  switch_pre (vl_prog L) pc0 sizes a h}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, stk, a, e, x)} @ vm_state",
              "[vm_mem L (St pc2 stk a e x h)]", "{vl_prog L = vl_prog L}", "{(vl_cap L ≤ vl_cap L)%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h)}",
              "{handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk a e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: rtc_refl.", "all: try by switch_side.",
              "all: try by switch_step.")]]
void step_SWITCH(struct vm_state *s);

/* The two branches of the closure of ACCUMULATE (rocq_interp.c:1258-1269:
   the fields of the environment, then the arguments, popped from the
   stack), each in a function of its own (code unchanged), so that the rest
   of the handler is verified once rather than once per branch, and each
   branch separately. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<u64>",
           "{Z.of_nat n + x + 1} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{n = length (env_fields h e)}",
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv}", "{0 ≤ x}",
               "{(truncn (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}",
               "{Z.of_nat (length (env_fields h e)) + x + 1 ≤ Max_young_wosize}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_normalize.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.")]]
void rocq_accumulate_small(struct vm_state *s, mlsize_t size, mlsize_t sz);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<u64>",
           "{Z.of_nat n + x + 1} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{n = length (env_fields h e)}",
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv}", "{0 ≤ x}",
               "{(truncn (x + 1) ≤ length stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_normalize.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.")]]
void rocq_accumulate_shr(struct vm_state *s, mlsize_t size, mlsize_t sz);

/* The closure of ACCUMULATE (rocq_interp.c:1257-1269), in a function of its
   own (code unchanged; each branch in a function of its own, above), so
   that the rest of the handler is verified once. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<u64>",
           "{Z.of_nat n + x + 1} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{n = length (env_fields h e)}",
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv}", "{0 ≤ x}",
               "{(truncn (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_accumulate_fill(struct vm_state *s, mlsize_t size, mlsize_t sz);

/* accu = a copy of the accumulator in the environment, with the x + 1 arguments added; then pop
   them and the return frame, and go back to it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ be benv c e' x' rest, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv ∧ 0 ≤ x ∧\
                  drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "pc2 : Z", "e2 : word", "x2 : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc2, drop (truncn (x + 1) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (env_fields h e ++ take (truncn (x + 1)) stk)]> h2))]",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{∃ rest, drop (truncn (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest}",
              "{handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h2)\
                  (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2\
                     (<[b := Block Closure_tag (env_fields h e ++ take (truncn (x + 1)) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_return_registers.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by accumulate_step.", "all: try by vm_block_filled_fields.")]]
void step_ACCUMULATE(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "global rocq_sp : uninit<void*>")]]
[[rc::exists("lsp : loc")]]
[[rc::returns("a @ vmword<L>")]]
[[rc::ensures("own p : {(L, pc0, stk, a, e, x)} @ vm_state", "[vm_mem L (St pc0 stk a e x h)]",
              "global rocq_sp : &own<place<lsp>>")]]
value step_STOP(struct vm_state *s);

#endif /* VM_SLICE_H */
