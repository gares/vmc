/* The fixpoint handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1):
   CLOSUREREC, GRABREC, OFFSETCLOSURE0/1/n and PUSHOFFSETCLOSURE0/1/n. One
   function step_<OP> each, defined in vm_fix.c; the specifications are
   here so that the dispatch loop (vm_loop.c) and the definitions share
   them.

   Specifications refine Model.handler_y (theories/Repr/Model.v); the pure
   precondition of each follows from handler_y and Model.c_ok
   (theories/Repr/ModelFix.v, lemmas pre_<OP>). A pointer to a function of a
   block of mutually recursive closures is the word ptr_word b k (field k of
   block b); the C computes it with pointer arithmetic on (value * ).
   See vm_slice.h for how to read a postcondition. */
#ifndef VM_FIX_H
#define VM_FIX_H
#include "vm_state.h"

//@rc::import ModelFix from VMC.Repr
//@rc::import RulesFix from VMC.Repr

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, e, e, x)} @ vm_state", "[vm_mem L (St pc0 stk e e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE0 (St pc0 stk a e x h) (St pc0 stk e e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by (try move=> ?); apply: hy_offsetclosure0.")]]
void step_OFFSETCLOSURE0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, e, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) e e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE0 (St pc0 stk a e x h) (St pc0 (a :: stk) e e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by (try move=> ?); apply: hy_pushoffsetclosure0.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHOFFSETCLOSURE0(struct vm_state *s);

/* accu = the environment pointer moved back by one function (3 fields) of its block. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by (do 2 eexists; split; [reflexivity|f_equal; lia]).",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: hy_offsetclosure1; [done|eassumption|eassumption|lia|lia].")]]
void step_OFFSETCLOSURE1(struct vm_state *s);

/* Push accu, then accu = the environment pointer moved back by one function (3 fields) of its block. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by (do 2 eexists; split; [reflexivity|f_equal; lia]).",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: hy_pushoffsetclosure1; [done|eassumption|eassumption|lia|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHOFFSETCLOSURE1(struct vm_state *s);

/* accu = the environment pointer moved back by n functions (3 fields each) of its block,
   where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, vl_operand L pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧\
                  e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧\
                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by (do 2 eexists; split; [reflexivity|f_equal; lia]).",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by offsetclosure_step.")]]
void step_OFFSETCLOSURE(struct vm_state *s);

/* Push accu, then accu = the environment pointer moved back by n functions (3 fields each) of its block,
   where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, vl_operand L pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧\
                  e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧\
                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by (do 2 eexists; split; [reflexivity|f_equal; lia]).",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by offsetclosure_step.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHOFFSETCLOSURE(struct vm_state *s);

/* GRABREC's partial application (rocq_interp.c:781-798), in a function of
   its own (code unchanged): the closure [pc - 3 | 2 | env | arg1 ..
   arg(1+extra)] of the preceding RESTART (the allocation and copy as GRAB's,
   rocq_grab_closure in vm_slice.c), then the return. pc0 is the pc after
   the operand. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ x ≤ tagged_max}",
               "{3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))}",
               "{∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("[vm_state_ptr p]",
              "own p : {(vmlay_set_addr L A, pc2, drop (truncn (1 + x) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (1 + x) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (WCode (pc0 - 3) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h2))]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}",
              "{drop (truncn (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (truncn (1 + x) + 3) stk}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_return_frame_precondition.", "all: try by vm_normalize_lia.", "all: try by vm_block_fill_next.",
              "all: try by vm_block_fill_start.", "all: try by vm_block_filled.", "all: try by vm_block_fill_done.",
              "all: try by vm_location_equal_lia.", "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.", "all: try by vm_return_frame_lia.")]]
void rocq_grabrec_partial(struct vm_state *s);

/* GRABREC's closure of the fixpoint applied to its rec_pos first arguments
   (rocq_interp.c:804-814), in a function of its own (code unchanged): the
   block, its field 2 (env) and its fields 3.. (the rec_pos arguments,
   popped), then fields 0 and 1. pc0 is the pc after the operand (the next
   RESTART). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{Z.of_nat n + 3 < 2 ^ 31}",
               "{(n ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop n stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop n stk) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode pc0 :: WInt 2 :: e :: take n stk)]> h2))]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_normalize.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.",
              "all: try by vm_block_fill_start.", "all: try by vm_block_fill_done.", "all: try by accumulate_block_filled_lia.")]]
void rocq_grabrec_closure(struct vm_state *s, int rec_pos);

/* GRABREC's atom (rocq_interp.c:816-819), in a function of its own (code
   unchanged, with its own local block): [ATOM_FIX_TAG | top of the stack
   (popped) | accu]. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{∃ w1 stk', stk = w1 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop 1 stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop 1 stk) (WPtr b) e x\
                  (<[b := Block Atom_fix_tag (take 1 stk ++ [a])]> h2))]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by split.",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [_]); [simpl; lia|vm_popped_index_lia].")]]
void rocq_grabrec_atom(struct vm_state *s);

/* GRABREC's accumulator (rocq_interp.c:823-842), in a function of its own
   (code unchanged, with its own locals i and block): the block, its field 2
   (accu, the atom) and its fields 3.. (the sz - 3 remaining arguments,
   popped), fields 0 (accumulate) and 1, accu, then the return. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{3 ≤ sz}", "{(truncn (sz - 3) ≤ length stk)%nat}",
               "{∃ c e' x' rest, drop (truncn (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("[vm_state_ptr p]",
              "own p : {(vmlay_set_addr L A, pc2, drop (truncn (sz - 3) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (sz - 3) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: a :: take (truncn (sz - 3)) stk)]> h2))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}",
              "{drop (truncn (sz - 3)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (truncn (sz - 3) + 3) stk}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_return_frame_precondition.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_shifted.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.",
              "all: try by vm_block_fill_start.", "all: try by vm_block_fill_start_from_field3.", "all: try by vm_block_fill_done.", "all: try by accumulate_block_filled_lia.",
              "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.", "all: try by vm_return_frame_lia.")]]
void rocq_grabrec_accu(struct vm_state *s, mlsize_t sz);

/* GRABREC's first case (rocq_interp.c:776-777), in a function of its own
   (code unchanged): skip the next RESTART and point rocq_env at the last
   function of its block. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{0 ≤ pc0}", "{pc0 + 1 ≤ Z.of_nat (length (vl_prog L))}",
               "{∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧\
                  bl.(blk_fields) !! truncn (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧\
                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields))}")]]
[[rc::exists("e2 : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, a, e2, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk a e2 x h)]",
              "{∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧\
                  bl.(blk_fields) !! truncn (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧\
                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields)) ∧ e2 = ptr_word be (k + info - 2)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by grabrec_precondition.",
              "all: try by grabrec_env_postcondition.")]]
void rocq_grabrec_env(struct vm_state *s);

/* GRABREC's third case (rocq_interp.c:800-842), in a function of its own
   (code unchanged): the closure of the fixpoint applied to its rec_pos first
   arguments, the atom, the accumulator, the return. pc0 is the pc after the
   operand. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "rp : Z", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "rp @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{1 ≤ pc0}", "{vl_operand L (pc0 - 1) = Some rp}", "{0 ≤ rp ≤ x}", "{rp + 3 < 2 ^ 31}",
               "{0 ≤ x ≤ tagged_max}", "{∃ w, stk !! truncn rp = Some w ∧ is_accu_word h w = Some true}",
               "{∃ c e' x' stk3, drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: stk3}",
               "{(2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{∃ h1, rtc (gc_step_full (vl_gdp L)) (St (pc0 - 1) stk a e x h) (St (pc0 - 1) stk a e x h1) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St (pc0 - 1) stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by grabrec_side.")]]
void rocq_grabrec_accumulator(struct vm_state *s, int rec_pos);

/* GRABREC: the three cases of Model.handler_y. The first allocation's
   collection is before the handler (as for GRAB); the next ones are inside
   the handler (hy_grabrec_accu). acc is the code of accumulate. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ rp, 2 ≤ pc0 ∧ pc0 + 2 ≤ Z.of_nat (length (vl_prog L)) ∧ vl_operand L pc0 = Some rp ∧\
                  rp + 3 < 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max ∧ grabrec_pre h stk e x rp}",
               "{(2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by grabrec_side.")]]
void step_GRABREC(struct vm_state *s);

/* CLOSUREREC's type vector (rocq_interp.c:881-888), in a function of its
   own (code unchanged): the Abstract_tag block of the code pointers
   pc + pc[i] of the type labels (pc0 is the pc at the first label). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "ps : loc", "nf : Z")]]
[[rc::args("ps @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "nf @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr ps]", "{0 < nf}", "{0 ≤ pc0}",
               "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "bt : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr ps]", "own ps : {(vmlay_set_addr L A, pc0, stk, WPtr bt, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bt) e x\
                  (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2))]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! bt = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void rocq_closurerec_types(struct vm_state *s, int nfuncs);

/* CLOSUREREC's block (rocq_interp.c:891-897), in a function of its own
   (code unchanged): allocation, last field (the type vector, popped). */
[[rc::parameters("L : vmlay", "pc0 : Z", "w : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "ps : loc", "nf : Z", "nv : Z")]]
[[rc::args("ps @ &own<{(L, pc0, w :: stk, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 (w :: stk) a e x h)]", "[vm_state_ptr ps]", "{0 < nf}", "{0 ≤ nv}",
               "{nf * 3 + nv < 2 ^ 31}", "{(2 ≤ stack_free L (w :: stk))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "bc : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr ps]", "own ps : {(vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)]",
              "{collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! bc = None}", "{bc ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly\
                  (crec_tys (vmlay_set_addr L A) (lbls_at (vl_prog L) pc0 (truncn nf)) 0 stk 0 (truncn nv) w)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void rocq_closurerec_alloc(struct vm_state *s, int nfuncs, int nvars);

/* CLOSUREREC's functions (rocq_interp.c:899-905), in a function of its own
   (code unchanged; c/DISCREPANCIES.md row 189): the fields of the nfuncs
   functions of the block, p pointing to field 0; returns p, pointing to
   the first free variable (nvars, the number of free variables, gives the
   length of the block to the specification). Its own function, so that the rest of
   rocq_closurerec_block is verified once rather than once per iteration
   path. */
[[rc::parameters("L : vmlay", "A : {gmap blk loc}", "bc : blk", "h2 : {gmap blk block}", "pc0 : Z", "w : word",
                 "stk : {list word}", "e : word", "x : Z", "ps : loc", "nf : Z", "nv : Z", "o : Z")]]
[[rc::args("ps @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>",
           "{addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o} @ &own<array_ptr<{value_ly}, {addr_of (vmlay_set_addr L A) bc}, o, {truncn (nf * 3 + nv)}>>")]]
[[rc::requires("[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)]",
               "[addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)\
                   (lbls_at (vl_prog L) pc0 (truncn nf)) 0 stk 0 (truncn nv) w)]",
               "{o = 0}", "{0 < nf}", "{0 ≤ nv}", "{nf * 3 + nv < 2 ^ 31}",
               "{0 ≤ pc0}", "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}",
               "[block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag]")]]
[[rc::returns("{addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1)} @ &own<array_ptr<{value_ly}, {addr_of (vmlay_set_addr L A) bc}, {3 * nf - 1}, {truncn (nf * 3 + nv)}>>")]]
[[rc::ensures("own ps : {(vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)]",
              "[block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)\
                  (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk 0 (truncn nv) w)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
value *rocq_closurerec_funs(struct vm_state *s, int nfuncs, int nvars, value *p);

/* CLOSUREREC's free variables (rocq_interp.c:906-910), in a function of
   its own (code unchanged; c/DISCREPANCIES.md row 188): the copy of the
   nvars free variables (popped) into the fields after the functions, p
   pointing to the first one. Its own function, so that the rest of
   rocq_closurerec_block is verified once rather than once per loop. */
[[rc::parameters("L : vmlay", "A : {gmap blk loc}", "bc : blk", "h2 : {gmap blk block}", "pc0 : Z", "w : word",
                 "stk : {list word}", "e : word", "x : Z", "ps : loc", "o : Z", "n : nat", "nf : Z", "nv : Z")]]
[[rc::args("ps @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)} @ vm_state>",
           "{addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o} @ &own<array_ptr<{value_ly}, {addr_of (vmlay_set_addr L A) bc}, o, n>>",
           "nf @ int<i32>", "nv @ int<i32>")]]
[[rc::requires("{o = 3 * nf - 1}", "{n = truncn (nf * 3 + nv)}",
               "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)]", "{0 < nf}", "{0 ≤ nv}",
               "{nf * 3 + nv < 2 ^ 31}", "{(truncn nv ≤ length stk)%nat}",
               "[addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)\
                   (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk 0 (truncn nv) w)]")]]
[[rc::ensures("own ps : {(vmlay_set_addr L A, pc0, drop (truncn nv) stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn nv) stk) (WPtr bc) e x h2)]",
              "[addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)\
                  (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk (truncn nv) (truncn nv) w)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void rocq_closurerec_fvs(struct vm_state *s, value *p, int nfuncs, int nvars);

/* CLOSUREREC's block of closures (rocq_interp.c:891-912), in a function of
   its own (code unchanged): the block (rocq_closurerec_alloc), the fields
   of the functions, the free variables (popped), pc past the body labels
   (pc0 is the pc at the first one), accu the function [start]. */
[[rc::parameters("L : vmlay", "pc0 : Z", "w : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "ps : loc", "nf : Z", "nv : Z", "st : Z")]]
[[rc::args("ps @ &own<{(L, pc0, w :: stk, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>", "st @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 (w :: stk) a e x h)]", "[vm_state_ptr ps]", "{0 < nf}", "{0 ≤ nv}",
               "{0 ≤ st < nf}", "{nf * 3 + nv < 2 ^ 31}", "{(truncn nv ≤ length stk)%nat}", "{0 ≤ pc0}",
               "{(truncn (pc0 + nf) ≤ length (vl_prog L))%nat}",
               "{∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))}",
               "{(2 ≤ stack_free L (w :: stk))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "bc : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr ps]",
              "own ps : {(vmlay_set_addr L A, pc0 + nf, drop (truncn nv) stk, ptr_word bc (st * 3), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + nf) (drop (truncn nv) stk) (ptr_word bc (st * 3)) e x\
                  (<[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) pc0 (truncn nf)) ++\
                     take (truncn nv) stk ++ [w])]> h2))]",
              "{collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! bc = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void rocq_closurerec_block(struct vm_state *s, int nfuncs, int nvars, int start);

/* CLOSUREREC after the push of accu (rocq_interp.c:881-912: the type
   vector, its push, the block of closures), in a function of its own (code
   unchanged; c/DISCREPANCIES.md row 190), so that the handler, which
   pushes accu or not, verifies these two calls once. pc0 is the pc at the
   first type label. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "nf : Z", "nv : Z", "st : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "nf @ int<i32>", "nv @ int<i32>", "st @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{0 ≤ pc0}", "{0 < nf}", "{0 ≤ nv}",
               "{0 ≤ st < nf}", "{nf * 3 + nv < 2 ^ 31}", "{(truncn (pc0 + 2 * nf) ≤ length (vl_prog L))%nat}",
               "{(truncn nv ≤ length stk)%nat}",
               "{∀ j, (j < truncn nf)%nat →\
                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧\
                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "bt : blk", "A2 : {gmap blk loc}", "bc : blk",
             "h3 : {gmap blk block}", "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]",
              "own p : {(vmlay_set_addr (vmlay_set_addr L A) A2, pc0 + nf + nf, drop (truncn nv) stk, ptr_word bc (st * 3), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr (vmlay_set_addr L A) A2) (St (pc0 + nf + nf) (drop (truncn nv) stk) (ptr_word bc (st * 3)) e x H)]",
              "{H = <[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) (pc0 + nf) (truncn nf)) ++\
                     take (truncn nv) stk ++ [WPtr bt])]> h3}",
              "{∃ h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧\
                  collect (WPtr bt :: e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))\
                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2) h3}",
              "{h3 !! bc = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by makeswitchblock_collect_side.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void rocq_closurerec_rest(struct vm_state *s, int nfuncs, int nvars, int start);

/* CLOSUREREC (rocq_interp.c:872-914): Model.hy_closurerec. The first
   allocation's collection is before the handler, the second one inside
   it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ nf nv st, vl_operand L pc0 = Some nf ∧ vl_operand L (pc0 + 1) = Some nv ∧\
                  vl_operand L (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf * 3 + nv < 2 ^ 31 ∧\
                  (truncn (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧\
                  (truncn nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧\
                  ∀ j, (j < truncn nf)%nat →\
                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧\
                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e x h2)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧\
                  ∀ acc, handler_y (vl_prog L) acc (vl_gdp L) CLOSUREREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e x h2)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by closurerec_side.")]]
void step_CLOSUREREC(struct vm_state *s);

#endif /* VM_FIX_H */
