/* Further handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1),
   needed by compiled terms: ENVACC*, PUSHENVACC*, POP, PUSHFIELDS,
   GETFIELD*, CONST*, PUSHCONST*, CONSTINT, PUSHCONSTINT, APPTERM*,
   PUSH_RETADDR, RESTART, PUSHACC*. One function step_<OP> each, defined in
   vm_ext.c; the specifications are here so that the dispatch loop
   (vm_loop.c) and the definitions share them.

   Specifications refine Model.handler_x (theories/Repr/Model.v); the pure
   precondition of each follows from handler_x and Model.c_ok
   (theories/Repr/ModelExt.v and, for APPTERM, PUSHFIELDS, RESTART and
   PUSHACCMANY, theories/Repr/ModelExt2.v, lemmas pre_<OP>). See
   vm_slice.h for how to read a postcondition. [env_fields h w] (theories/Repr/ModelSlice.v)
   is the list of the fields of the block the word w points to, from w on. */
#ifndef VM_EXT_H
#define VM_EXT_H
#include "vm_state.h"

//@rc::import ModelExt from VMC.Repr
//@rc::import ModelY from VMC.Repr
//@rc::import ModelFix from VMC.Repr

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 0, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 0) e x h)]",
              "{handler_x (vl_prog L) CONST0 (St pc0 stk a e x h) (St pc0 stk (WInt 0) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in_opcode_table.")]]
void step_CONST0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 1, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 1) e x h)]",
              "{handler_x (vl_prog L) CONST1 (St pc0 stk a e x h) (St pc0 stk (WInt 1) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in_opcode_table.")]]
void step_CONST1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 2, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 2) e x h)]",
              "{handler_x (vl_prog L) CONST2 (St pc0 stk a e x h) (St pc0 stk (WInt 2) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in_opcode_table.")]]
void step_CONST2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 3, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 3) e x h)]",
              "{handler_x (vl_prog L) CONST3 (St pc0 stk a e x h) (St pc0 stk (WInt 3) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in_opcode_table.")]]
void step_CONST3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 0, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 0) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST0 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 0) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: hx_pushconst_n; vm_in_opcode_table.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHCONST0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 1, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 1) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST1 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 1) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: hx_pushconst_n; vm_in_opcode_table.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHCONST1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 2, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 2) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST2 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 2) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: hx_pushconst_n; vm_in_opcode_table.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHCONST2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 3, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 3) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST3 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 3) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by apply: hx_pushconst_n; vm_in_opcode_table.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHCONST3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some n}",
              "own p : {(L, pc0 + 1, stk, WInt n, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (stk) (WInt n) e x h)]",
              "{handler_x (vl_prog L) CONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (stk) (WInt n) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by apply: hx_constint_lookup.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_CONSTINT(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some n}",
              "own p : {(L, pc0 + 1, a :: stk, WInt n, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) (WInt n) e x h)]",
              "{handler_x (vl_prog L) PUSHCONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) (WInt n) e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by apply: hx_pushconstint_lookup.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHCONSTINT(struct vm_state *s);

/* accu = field 2 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 2 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{env_fields h e !! 2%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_ENVACC0(struct vm_state *s);

/* Push accu, then accu = field 2 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 2 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{env_fields h e !! 2%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHENVACC0(struct vm_state *s);

/* accu = field 3 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 3 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{env_fields h e !! 3%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_ENVACC1(struct vm_state *s);

/* Push accu, then accu = field 3 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 3 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{env_fields h e !! 3%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHENVACC1(struct vm_state *s);

/* accu = field 4 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 4 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{env_fields h e !! 4%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_ENVACC2(struct vm_state *s);

/* Push accu, then accu = field 4 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 4 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{env_fields h e !! 4%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHENVACC2(struct vm_state *s);

/* accu = field 5 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 5 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{env_fields h e !! 5%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_ENVACC3(struct vm_state *s);

/* Push accu, then accu = field 5 of the environment. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 5 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{env_fields h e !! 5%nat = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in_opcode_table|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHENVACC3(struct vm_state *s);

/* accu = field 2 + n of the environment, where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (stk) w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{0 ≤ n}",
              "{env_fields h e !! truncn (2 + n) = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_envacc_ptr; [lia|eassumption|lia|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_ENVACC(struct vm_state *s);

/* Push accu, then accu = field 2 + n of the environment, where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{0 ≤ n}",
              "{env_fields h e !! truncn (2 + n) = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_ptr; [lia|eassumption|lia|done|done|eassumption|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHENVACC(struct vm_state *s);

/* accu = field 0 of the block accu points to. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (0 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{env_fields h a !! 0%nat = Some w}",
              "{handler_x (vl_prog L) GETFIELD0 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by apply: hx_getfield_n; [vm_in_opcode_table|done|eassumption|eassumption|vm_lookup_lia].")]]
void step_GETFIELD0(struct vm_state *s);

/* accu = field 1 of the block accu points to. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (1 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{env_fields h a !! 1%nat = Some w}",
              "{handler_x (vl_prog L) GETFIELD1 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by apply: hx_getfield_n; [vm_in_opcode_table|done|eassumption|eassumption|vm_lookup_lia].")]]
void step_GETFIELD1(struct vm_state *s);

/* accu = field n of the block accu points to, where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{0 ≤ n}",
              "{env_fields h a !! truncn n = Some w}",
              "{handler_x (vl_prog L) GETFIELD (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by apply: hx_getfield; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup_lia].")]]
void step_GETFIELD(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n ≤ length stk)%nat}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some n}",
              "own p : {(L, pc0 + 1, drop (truncn n) stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (drop (truncn n) stk) a e x h)]",
              "{handler_x (vl_prog L) POP (St pc0 stk a e x h) (St (pc0 + 1) (drop (truncn n) stk) a e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_stack_pop_lia.",
              "all: try by apply: hx_pop; [apply: operand_lookup|..]; first [eassumption|done|lia].")]]
void step_POP(struct vm_state *s);

/* Push accu, then accu = sp[1]: the word at position 0 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 0%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC1(struct vm_state *s);

/* Push accu, then accu = sp[2]: the word at position 1 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 1%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC2(struct vm_state *s);

/* Push accu, then accu = sp[3]: the word at position 2 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(3 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 2%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC3(struct vm_state *s);

/* Push accu, then accu = sp[4]: the word at position 3 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(4 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 3%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC4 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC4(struct vm_state *s);

/* Push accu, then accu = sp[5]: the word at position 4 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(5 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 4%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC5 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC5(struct vm_state *s);

/* Push accu, then accu = sp[6]: the word at position 5 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(6 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 5%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC6 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC6(struct vm_state *s);

/* Push accu, then accu = sp[7]: the word at position 6 of the stack before the push. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(7 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{stk !! 6%nat = Some w}",
              "{handler_x (vl_prog L) PUSHACC7 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_lia.",
              "all: try by apply: hx_pushacc_n; [vm_in_opcode_table|simpl; vm_lookup_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC7(struct vm_state *s);

/* Push accu, then accu = sp[n], where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 1 ≤ n ∧ (truncn n ≤ length stk)%nat}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{vl_operand L pc0 = Some n}", "{0 ≤ n}",
              "{(a :: stk) !! truncn n = Some w}",
              "{handler_x (vl_prog L) PUSHACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by vm_lookup_cons_lia.",
              "all: try by apply: hx_pushacc; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup_cons_lia].", "all: try by vm_lookup_total_lia.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ ofs, vl_operand L pc0 = Some ofs ∧\
                  0 ≤ pc0 + ofs ≤ length (vl_prog L) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some ofs}",
              "own p : {(L, pc0 + 1, WRet (pc0 + ofs) :: e :: WInt x :: stk, a, e, 0)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)]",
              "{handler_x (vl_prog L) PUSH_RETADDR (St pc0 stk a e x h) (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by apply: hx_push_retaddr; apply: operand_lookup.",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [] [_; _; _]); [simpl; lia|simpl; lia|vm_popped_index_lia].")]]
void step_PUSH_RETADDR(struct vm_state *s);

/* Tail call: jump to the code of the closure accu, which becomes the environment. Of the slot
   top stack words, only the 1 first, the argument, is kept. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 rest b k bl c, vl_operand L pc0 = Some slot ∧\
                  stk = w1 :: rest ∧ (1 ≤ truncn slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some slot}",
              "own p : {(L, pc2, take 1 stk ++ drop (truncn slot) stk, a, a, x + 0)} @ vm_state",
              "[vm_mem L (St pc2 (take 1 stk ++ drop (truncn slot) stk) a a (x + 0) h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler_x (vl_prog L) APPTERM1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ drop (truncn slot) stk) a a (x + 0) h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_lookup_total_lia.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 1%nat); [vm_in_opcode_table|..]; first [eassumption|simpl in *; lia].",
              "all: try by appterm_stack_le_lia 1%nat.")]]
void step_APPTERM1(struct vm_state *s);

/* Tail call: jump to the code of the closure accu, which becomes the environment. Of the slot
   top stack words, only the 2 first, the arguments, are kept. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 w2 rest b k bl c, vl_operand L pc0 = Some slot ∧\
                  stk = w1 :: w2 :: rest ∧ (2 ≤ truncn slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some slot}",
              "own p : {(L, pc2, take 2 stk ++ drop (truncn slot) stk, a, a, x + 1)} @ vm_state",
              "[vm_mem L (St pc2 (take 2 stk ++ drop (truncn slot) stk) a a (x + 1) h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler_x (vl_prog L) APPTERM2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ drop (truncn slot) stk) a a (x + 1) h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_lookup_total_lia.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 2%nat); [vm_in_opcode_table|..]; first [eassumption|simpl in *; lia].",
              "all: try by appterm_stack_le_lia 2%nat.")]]
void step_APPTERM2(struct vm_state *s);

/* Tail call: jump to the code of the closure accu, which becomes the environment. Of the slot
   top stack words, only the 3 first, the arguments, are kept. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 w2 w3 rest b k bl c, vl_operand L pc0 = Some slot ∧\
                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ truncn slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some slot}",
              "own p : {(L, pc2, take 3 stk ++ drop (truncn slot) stk, a, a, x + 2)} @ vm_state",
              "[vm_mem L (St pc2 (take 3 stk ++ drop (truncn slot) stk) a a (x + 2) h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler_x (vl_prog L) APPTERM3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ drop (truncn slot) stk) a a (x + 2) h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_lookup_total_lia.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 3%nat); [vm_in_opcode_table|..]; first [eassumption|simpl in *; lia].",
              "all: try by appterm_stack_le_lia 3%nat.")]]
void step_APPTERM3(struct vm_state *s);

/* Push accu and size - 1 more stack words ([pushaccmany_stk], Model.v), then accu = sp[first],
   where first and size are the two operands at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ first size, vl_operand L pc0 = Some first ∧\
                  vl_operand L (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧\
                  (truncn first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31}",
               "{(length (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 2, pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) w e x h)]",
              "{pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk !! truncn (vl_prog L !!! truncn pc0) = Some w}",
              "{handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) w e x h)}")]]
[[rc::tactics("all: try by (vm_gap_total_lookups_rewrite; apply: lookup_total_eq_Some; vm_gap_lia).",
              "all: try by vm_gap_side.")]]
void step_PUSHACCMANY(struct vm_state *s);

/* Tail call: jump to the code of the closure accu, which becomes the environment. Of the slot
   top stack words, only the nargs first, the arguments, are kept. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ nargs slot b k bl c, vl_operand L pc0 = Some nargs ∧\
                  vl_operand L (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (truncn slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("nargs : Z", "slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some nargs}", "{vl_operand L (pc0 + 1) = Some slot}",
              "own p : {(L, pc2, take (truncn nargs) stk ++ drop (truncn slot) stk, a, a, x + nargs - 1)} @ vm_state",
              "[vm_mem L (St pc2 (take (truncn nargs) stk ++ drop (truncn slot) stk) a a (x + nargs - 1) h)]",
              "{closure_code (St pc0 stk a e x h) a = Some pc2}",
              "{handler_x (vl_prog L) APPTERM (St pc0 stk a e x h) (St pc2 (take (truncn nargs) stk ++ drop (truncn slot) stk) a a (x + nargs - 1) h)}")]]
[[rc::tactics("all: try by vm_closure_code.",
              "all: try by vm_gap_side.")]]
void step_APPTERM(struct vm_state *s);

/* Push the arguments saved in the environment by GRAB (its fields from 3 on) and restore the
   environment saved with them (its field 2). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧\
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("L2 : vmlay", "e2 : word", "x2 : Z")]]
[[rc::ensures("own p : {(L2, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length (drop 3 (env_fields h e) ++ stk) + 256 ≤ vl_cap L2)%nat}",
              "{env_fields h e !! 2%nat = Some e2}",
              "{x2 = (x + (Z.of_nat (length (env_fields h e)) - 3))%Z}",
              "{handler_x (vl_prog L) RESTART (St pc0 stk a e x h) (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)}")]]
[[rc::tactics("all: try by (vm_gap_total_lookups_rewrite; vm_field_read).", "all: try by (vm_env_fields_rewrite; vm_gap_lia).",
              "all: try by vm_gap_side.")]]
void step_RESTART(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n ≤ length bl.(blk_fields))%nat}",
               "{(length (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::ensures("own p : {(L, pc0 + 1, take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) a e x h)]",
              "{handler_x (vl_prog L) PUSHFIELDS (St pc0 stk a e x h) (St (pc0 + 1) (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) a e x h)}")]]
[[rc::tactics("all: try by vm_gap_side.")]]
void step_PUSHFIELDS(struct vm_state *s);

/* ---- The handlers of handler_y (theories/Repr/Model.v); preconditions
   from theories/Repr/ModelY.v. Their postconditions hold for every value
   acc of the code accumulate, which only MAKESWITCHBLOCK and MAKEACCU
   read. ---- */

/* accu = field n of the global data, where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{0 ≤ n}",
              "{env_fields h (ir_gdata (vl_gdp L)) !! truncn n = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) GETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_getglobal; first [eassumption|done|lia|vm_lookup_lia].")]]
void step_GETGLOBAL(struct vm_state *s);

/* accu = the instance at field n of the global data (n the operand at pc),
   with its universe variables substituted by the levels of accu
   (rocq_subst_instance_vm, trusted, vm_state.h). [h1] is the heap after a
   possible collection in the callback. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl wu, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wu ∧\
                  ∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧\
                    wsubst_levels h li lu = Some lr}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "w : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0 + 1, stk, w, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk w e x h2)]",
              "{∃ h1, gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧\
                 handler_u (vl_prog L) (vl_gdp L) SUBSTINSTANCE (St pc0 stk a e x h1) (St (pc0 + 1) stk w e x h2)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by eapply handler_u_of_call; eassumption.")]]
void step_SUBSTINSTANCE(struct vm_state *s);

/* Push accu, then accu = field n of the global data, where n is the operand at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z", "w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{vl_operand L pc0 = Some n}",
              "{0 ≤ n}",
              "{env_fields h (ir_gdata (vl_gdp L)) !! truncn n = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHGETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_field_read.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_pushgetglobal; first [eassumption|done|lia|vm_lookup_lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vm_stack_push_lia.")]]
void step_PUSHGETGLOBAL(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_operand L pc0 = Some ofs}",
              "own p : {(L, pc0 + ofs, stk, a, e, x)} @ vm_state", "[vm_mem L (St (pc0 + ofs) stk a e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) BRANCH (St pc0 stk a e x h) (St (pc0 + ofs) stk a e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_branch; first [eassumption|done|lia].")]]
void step_BRANCH(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n}")]]
[[rc::exists("L2 : vmlay", "sz : Z")]]
[[rc::ensures("own p : {(L2, pc0 + 1, stk, a, e, x)} @ vm_state", "[vm_mem L2 (St (pc0 + 1) stk a e x h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{vl_operand L pc0 = Some sz}", "{(length stk + truncn sz + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENSURESTACKCAPACITY (St pc0 stk a e x h) (St (pc0 + 1) stk a e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.",
              "all: try by (try move=> ?); apply: handler_ensurestackcapacity; first [eassumption|done|lia].")]]
void step_ENSURESTACKCAPACITY(struct vm_state *s);

/* Push accu and size - 1 fields of the environment ([penv_stk], ModelY.v), then accu = field
   2 + first of the environment, where first and size are the two operands at pc. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ first size be k bl, vl_operand L pc0 = Some first ∧\
                  vl_operand L (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + first + 2 + size) ≤ length bl.(blk_fields))%nat}",
               "{(length stk + truncn (vl_prog L !!! truncn (pc0 + 1)) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 2, penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 2) (penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk) w e x h)]",
              "{env_fields h e !! truncn (2 + vl_prog L !!! truncn pc0) = Some w}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk) w e x h)}")]]
[[rc::tactics("all: try by (vm_gap_total_lookups_rewrite; vm_field_read).",
              "all: try by pushenvaccmany_side.")]]
void step_PUSHENVACCMANY(struct vm_state *s);

/* ---- MAKESWITCHBLOCK (rocq_interp.c:1278-1374): the parts of its default
   case; the handler step_MAKESWITCHBLOCK and the default case
   rocq_makeswitchblock_default, which call them, are in vm_force.h ---- */

/* The two allocating branches of the stack saving of MAKESWITCHBLOCK
   (rocq_interp.c:1331-1344, below), each in a function of its own (code
   unchanged), so that each is verified separately: the saved block, with
   its fields copied from the stack, not yet in the heap. */
[[rc::parameters("L : vmlay", "pc0 : Z", "an : word", "w : word", "rest : {list word}", "c : word",
                 "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, an :: w :: rest, c, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 (an :: w :: rest) c e x h)]", "[vm_state_ptr p]",
               "{0 < sz ≤ Max_young_wosize}", "{sz + 5 ≤ 2 ^ 31}",
               "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat}",
               "{(2 ≤ stack_free L (an :: w :: rest))%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::exists("A : {gmap blk loc}", "bs : blk", "h1 : {gmap blk block}", "saved : {list word}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1}", "{h1 !! bs = None}", "{bs ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag]",
              "[addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))]",
              "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by makeblock_side.",
              "all: try by save_stack_side.")]]
void rocq_makeswitchblock_save_small(struct vm_state *s, mlsize_t sz);

[[rc::parameters("L : vmlay", "pc0 : Z", "an : word", "w : word", "rest : {list word}", "c : word",
                 "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, an :: w :: rest, c, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 (an :: w :: rest) c e x h)]", "[vm_state_ptr p]",
               "{Max_young_wosize < sz}", "{sz + 5 ≤ 2 ^ 31}",
               "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::exists("A : {gmap blk loc}", "bs : blk", "h1 : {gmap blk block}", "saved : {list word}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1}", "{h1 !! bs = None}", "{bs ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag]",
              "[addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))]",
              "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by makeblock_side.",
              "all: try by save_stack_side.")]]
void rocq_makeswitchblock_save_shr(struct vm_state *s, mlsize_t sz);

/* The stack-saving part of MAKESWITCHBLOCK (rocq_interp.c:1329-1345, the
   if-else after "We save the stack"), in a function of its own (code
   unchanged; its two allocating branches in functions of their own,
   above), so that the rest of the handler is verified once. The stack
   is [annot; matched accumulator; stk...]; the saved words are
   take sz (drop (saved_ofs f1) stk). The result word, the layout and the
   heap are first given by a case on sz = 0 (as in step_MAKEBLOCK), so that
   the automation instantiates them; the field list [saved] is determined
   by the copy loops (RulesSave.v). */
[[rc::parameters("L : vmlay", "pc0 : Z", "an : word", "w : word", "rest : {list word}", "c : word",
                 "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, an :: w :: rest, c, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 (an :: w :: rest) c e x h)]", "[vm_state_ptr p]",
               "{sz + 5 ≤ 2 ^ 31}",
               "{0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat}",
               "{(2 ≤ stack_free L (an :: w :: rest))%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}")]]
[[rc::exists("L2 : vmlay", "sv : word", "H1 : {gmap blk block}", "saved : {list word}",
              "A : {gmap blk loc}", "bs : blk", "h1 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]",
              "{sv = if bool_decide (sz = 0) then WAtom 0 else WPtr bs}",
              "{L2 = if bool_decide (sz = 0) then L else vmlay_set_addr L A}",
              "{H1 = if bool_decide (sz = 0) then h else <[bs := Block Default_tag saved]> h1}",
              "own p : {(L2, pc0, an :: w :: rest, sv, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 (an :: w :: rest) sv e x H1)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{sz = 0 → sv = WAtom 0 ∧ H1 = h}",
              "{0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest) ∧\
                  ∃ bs h1, sv = WPtr bs ∧ collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! bs = None ∧\
                    H1 = <[bs := Block Default_tag saved]> h1}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by makeblock_side.",
              "all: try by save_stack_side.")]]
void rocq_makeswitchblock_save(struct vm_state *s, mlsize_t sz);

/* The bytecode wrappers of MAKESWITCHBLOCK (rocq_interp.c:1346-1352: the
   saved stack pushed, the wrappers of typlbl and swlbl allocated, the first
   one pushed), in a function of its own (code unchanged), so that the
   handler is verified in parts (rocq_makeswitchblock_save and
   rocq_makeswitchblock_accu are the others). Each allocation's collection
   is stated as in theories/Repr/ModelSwitch.v (makeswitch_step). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "sv : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "ct : Z", "cs : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, sv, e, x)} @ vm_state>",
           "&own<array_ptr<{code_ly}, {vl_code L}, ct, {length (vl_prog L)}>>",
           "&own<array_ptr<{code_ly}, {vl_code L}, cs, {length (vl_prog L)}>>")]]
[[rc::requires("[vm_mem L (St pc0 stk sv e x h)]", "[vm_state_ptr p]",
               "{0 ≤ ct ≤ Z.of_nat (length (vl_prog L))}", "{0 ≤ cs ≤ Z.of_nat (length (vl_prog L))}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "bt : blk", "bw : blk", "h3 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0, WPtr bt :: sv :: stk, WPtr bw, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 (WPtr bt :: sv :: stk) (WPtr bw) e x (<[bw := Block Abstract_tag [WCode cs]]> h3))]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h2, collect (sv :: e :: sv :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧\
                  collect (WPtr bt :: e :: WPtr bt :: sv :: stk ++ ir_list (vl_gdp L)) (<[bt := Block Abstract_tag [WCode ct]]> h2) h3}",
              "{h3 !! bw = None}")]]
void rocq_makeswitchblock_wrappers(struct vm_state *s, code_t typlbl, code_t swlbl);

/* The zipper, the atom and the accumulator of MAKESWITCHBLOCK
   (rocq_interp.c:1353-1372), in a function of its own (code unchanged), as
   rocq_makeswitchblock_wrappers. The stack is [wrapper of typlbl; saved
   stack; annotation; matched accumulator; stk...], accu the wrapper of
   swlbl. */
[[rc::parameters("L : vmlay", "pc0 : Z", "t : word", "sv : word", "an : word", "w : word",
                 "stk : {list word}", "aw : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc",
                 "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, t :: sv :: an :: w :: stk, aw, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (t :: sv :: an :: w :: stk) aw e x h)]", "[vm_state_ptr p]",
               "{(2 ≤ stack_free L (t :: sv :: an :: w :: stk))%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "ba : blk", "bc : blk", "h6 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 stk (WPtr bc) e x (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h6))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h4 bz h5, collect (aw :: e :: t :: sv :: an :: w :: stk ++ ir_list (vl_gdp L)) h h4 ∧ h4 !! bz = None ∧\
                  collect (WPtr bz :: e :: w :: stk ++ ir_list (vl_gdp L)) (<[bz := Block Default_tag [t; aw; an; sv; e]]> h4) h5 ∧\
                  h5 !! ba = None ∧\
                  collect (WPtr ba :: e :: stk ++ ir_list (vl_gdp L)) (<[ba := Block Atom_switch_tag [w; WPtr bz]]> h5) h6}",
              "{h6 !! bc = None}")]]
void rocq_makeswitchblock_accu(struct vm_state *s);

/* ---- MAKEACCU (rocq_interp.c:1380-1402) ---- */

/* The two branches of MAKEACCU (rocq_interp.c:1384-1394: the allocation,
   the atom Field(rocq_atom_tbl, *pc) in field 2, then the arguments,
   popped from the stack), each in a function of its own (code unchanged),
   as for ACCUMULATE: the block, with fields 0 and 1 not yet written, not
   yet in the heap. Field 2 is read after the allocation, from the block of
   the atom table that its collection keeps (a CAMLparam root). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{x + 4} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(truncn (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}", "{x + 4 ≤ Max_young_wosize}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_shifted.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.",
              "all: try by makeaccu_side.", "all: try by vm_block_fill_done.", "all: try by accumulate_block_filled_lia.")]]
void rocq_makeaccu_small(struct vm_state *s, mlsize_t sz);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{x + 4} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(truncn (x + 1) ≤ length stk)%nat}", "{Max_young_wosize < x + 4}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by vm_block_fill_next_shifted.", "all: try by vm_block_filled.", "all: try by accumulate_pop_stack_lia.",
              "all: try by makeaccu_side.", "all: try by vm_block_fill_done.", "all: try by accumulate_block_filled_lia.")]]
void rocq_makeaccu_shr(struct vm_state *s, mlsize_t sz);

/* The if-else of MAKEACCU (rocq_interp.c:1384-1394), in a function of its
   own (code unchanged; each branch in a function of its own, above), so
   that the rest of the handler is verified once. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{x + 4} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(truncn (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (truncn (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by makeaccu_precondition.", "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_makeaccu_fill(struct vm_state *s, mlsize_t sz);

/* MAKEACCU: the accumulator [accumulate | Val_int(2) | atom | arguments],
   then the return. The allocation's collection is one collection before
   the L3 step (Model.hy_makeaccu), as for ACCUMULATE. */
/* accu = a new accumulator of the atom given by the operand at pc ([makeaccu_atom], ModelY.v)
   applied to the x + 1 arguments; then pop them and the return frame, and go back to it. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl c e' x' rest, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat ∧\
                  0 ≤ x ≤ tagged_max ∧ drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "pc2 : Z", "e2 : word", "x2 : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc2, drop (truncn (x + 1) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (truncn (x + 1)) stk)]> h2))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{∃ rest, drop (truncn (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest}",
              "{handler_y (vl_prog L) acc (vl_gdp L) MAKEACCU (St pc0 stk a e x h2)\
                  (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2\
                     (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (truncn (x + 1)) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_return_registers.",
              "all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by accumulate_side.",
              "all: try by makeaccu_side.", "all: try by vm_block_filled_fields.", "all: try by vm_block_fill_done.",
              "all: try by accumulate_block_filled_lia.", "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.", "all: try by vm_return_frame_lia.")]]
void step_MAKEACCU(struct vm_state *s);

/* ---- PROJ (rocq_interp.c:1151-1205): its default case; the handler
   step_PROJ and rocq_proj_accu, which calls it, are in vm_force.h ---- */

/* The default case of PROJ on an accumulator (rocq_interp.c:1184-1198: the
   atom [ATOM_PROJ_TAG | Val_int(index) | matched accumulator] and the
   accumulator [accumulate | Val_int(2) | atom]), in a function of its own
   (code unchanged), as rocq_makeswitchblock_accu. The stack is [matched
   accumulator; stk...], accu its atom. Each allocation's collection is
   stated as in theories/Repr/ModelSwitch.v (proj_step). */
[[rc::parameters("L : vmlay", "pc0 : Z", "w : word", "stk : {list word}", "aw : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, w :: stk, aw, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (w :: stk) aw e x h)]", "[vm_state_ptr p]",
               "{0 ≤ pc0}", "{vl_operand L pc0 = Some n}", "{0 ≤ n}",
               "{(2 ≤ stack_free L (w :: stk))%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "ba : blk", "bc : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc0 + 1, stk, WPtr bc, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 1) stk (WPtr bc) e x (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h2))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{∃ h1, collect (aw :: e :: w :: stk ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! ba = None ∧\
                  collect (WPtr ba :: e :: stk ++ ir_list (vl_gdp L)) (<[ba := Block Atom_proj_tag [WInt n; w]]> h1) h2}",
              "{h2 !! bc = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.")]]
void rocq_proj_default(struct vm_state *s);

#endif /* VM_EXT_H */
