/* Further handlers of rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1),
   needed by compiled terms: ENVACC*, PUSHENVACC*, POP, PUSHFIELDS,
   GETFIELD*, CONST*, PUSHCONST*, CONSTINT, PUSHCONSTINT, APPTERM*,
   PUSH_RETADDR, RESTART, PUSHACC*. One function step_<OP> each, defined in
   vm_ext.c; the specifications are here so that the dispatch loop
   (vm_slice.c) and the definitions share them.

   Specifications refine Model.handler_x (theories/Repr/Model.v); the pure
   precondition of each follows from handler_x and Model.c_ok
   (theories/Repr/ModelExt.v and, for APPTERM, PUSHFIELDS, RESTART and
   PUSHACCMANY, theories/Repr/ModelExt2.v, lemmas pre_<OP>). */
#ifndef VM_EXT_H
#define VM_EXT_H
#include "vm_state.h"

//@rc::import ModelExt from VMC.Repr
//@rc::import ModelY from VMC.Repr
//@rc::import ModelFix from VMC.Repr
//@rc::import ModelCofix from VMC.Repr

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 0, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 0) e x h)]",
              "{handler_x (vl_prog L) CONST0 (St pc0 stk a e x h) (St pc0 stk (WInt 0) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in.")]]
void step_CONST0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 1, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 1) e x h)]",
              "{handler_x (vl_prog L) CONST1 (St pc0 stk a e x h) (St pc0 stk (WInt 1) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in.")]]
void step_CONST1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 2, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 2) e x h)]",
              "{handler_x (vl_prog L) CONST2 (St pc0 stk a e x h) (St pc0 stk (WInt 2) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in.")]]
void step_CONST2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::ensures("own p : {(L, pc0, stk, WInt 3, e, x)} @ vm_state", "[vm_mem L (St pc0 stk (WInt 3) e x h)]",
              "{handler_x (vl_prog L) CONST3 (St pc0 stk a e x h) (St pc0 stk (WInt 3) e x h)}")]]
[[rc::tactics("all: try by apply: hx_const_n; vm_in.")]]
void step_CONST3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 0, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 0) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST0 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 0) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: hx_pushconst_n; vm_in.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHCONST0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 1, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 1) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST1 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 1) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: hx_pushconst_n; vm_in.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHCONST1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 2, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 2) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST2 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 2) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: hx_pushconst_n; vm_in.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHCONST2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, WInt 3, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) (WInt 3) e x h)]",
              "{handler_x (vl_prog L) PUSHCONST3 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 3) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: hx_pushconst_n; vm_in.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHCONST3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc0 + 1, stk, WInt n, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (stk) (WInt n) e x h)]",
              "{handler_x (vl_prog L) CONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (stk) (WInt n) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by apply: hx_constint_lookup.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_CONSTINT(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc0 + 1, a :: stk, WInt n, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) (WInt n) e x h)]",
              "{handler_x (vl_prog L) PUSHCONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) (WInt n) e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by apply: hx_pushconstint_lookup.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHCONSTINT(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 2 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 2 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 3 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 3 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 4 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 4 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 5 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_envacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 5 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_n_ptr; [vm_in|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_envacc_ptr; [lia|eassumption|lia|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushenvacc_ptr; [lia|eassumption|lia|done|done|eassumption|eassumption|lia].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (0 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler_x (vl_prog L) GETFIELD0 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_getfield_n; [vm_in|done|eassumption|vm_lookup].")]]
void step_GETFIELD0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (1 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler_x (vl_prog L) GETFIELD1 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_getfield_n; [vm_in|done|eassumption|vm_lookup].")]]
void step_GETFIELD1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{handler_x (vl_prog L) GETFIELD (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_getfield; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup].")]]
void step_GETFIELD(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat}")]]
[[rc::exists("n : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc0 + 1, drop (Z.to_nat n) stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)]",
              "{handler_x (vl_prog L) POP (St pc0 stk a e x h) (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by vm_ret_stack.",
              "all: try by apply: hx_pop; [apply: operand_lookup|..]; first [eassumption|done|lia].")]]
void step_POP(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(3 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(4 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC4 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC4(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(5 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC5 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC5(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(6 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC6 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC6(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(7 ≤ length stk)%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC7 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc_n; [vm_in|simpl; vm_lookup].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC7(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 1 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushacc; [apply: operand_lookup|..]; first [eassumption|done|lia|vmx_lookup_cons].", "all: try by vmx_lookup_total.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ofs ∧\
                  0 ≤ pc0 + ofs ≤ length (vl_prog L) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some ofs}",
              "own p : {(L, pc0 + 1, WRet (pc0 + ofs) :: e :: WInt x :: stk, a, e, 0)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)]",
              "{handler_x (vl_prog L) PUSH_RETADDR (St pc0 stk a e x h) (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_push_retaddr; apply: operand_lookup.",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [] [_; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].")]]
void step_PUSH_RETADDR(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: rest ∧ (1 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some slot}",
              "own p : {(L, pc2, take 1 stk ++ drop (Z.to_nat slot) stk, a, a, x + 0)} @ vm_state",
              "[vm_mem L (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)]",
              "{handler_x (vl_prog L) APPTERM1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by vmx_lookup_total.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 1%nat); [vm_in|..]; first [eassumption|simpl in *; lia].",
              "all: try by vmx_appterm_stack 1%nat.")]]
void step_APPTERM1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 w2 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: w2 :: rest ∧ (2 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some slot}",
              "own p : {(L, pc2, take 2 stk ++ drop (Z.to_nat slot) stk, a, a, x + 1)} @ vm_state",
              "[vm_mem L (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)]",
              "{handler_x (vl_prog L) APPTERM2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by vmx_lookup_total.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 2%nat); [vm_in|..]; first [eassumption|simpl in *; lia].",
              "all: try by vmx_appterm_stack 2%nat.")]]
void step_APPTERM2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ slot w1 w2 w3 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some slot}",
              "own p : {(L, pc2, take 3 stk ++ drop (Z.to_nat slot) stk, a, a, x + 2)} @ vm_state",
              "[vm_mem L (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)]",
              "{handler_x (vl_prog L) APPTERM3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.", "all: try by vmx_lookup_total.",
              "all: try by apply: (hx_appterm_k_lookup _ _ 3%nat); [vm_in|..]; first [eassumption|simpl in *; lia].",
              "all: try by vmx_appterm_stack 3%nat.")]]
void step_APPTERM3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ first size, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some first ∧\
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧\
                  (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31}",
               "{(length (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 2, pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) w e x h)}")]]
[[rc::tactics("all: try by vg_solve.")]]
void step_PUSHACCMANY(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ nargs slot b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nargs ∧\
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("nargs : Z", "slot : Z", "pc2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some nargs}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some slot}",
              "own p : {(L, pc2, take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk, a, a, x + nargs - 1)} @ vm_state",
              "[vm_mem L (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)]",
              "{handler_x (vl_prog L) APPTERM (St pc0 stk a e x h) (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)}")]]
[[rc::tactics("all: try by vg_solve.")]]
void step_APPTERM(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧\
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max}")]]
[[rc::exists("L2 : vmlay", "e2 : word", "x2 : Z")]]
[[rc::ensures("own p : {(L2, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length (drop 3 (env_fields h e) ++ stk) + 256 ≤ vl_cap L2)%nat}",
              "{handler_x (vl_prog L) RESTART (St pc0 stk a e x h) (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)}")]]
[[rc::tactics("all: try by vg_solve.")]]
void step_RESTART(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n ≤ length bl.(blk_fields))%nat}",
               "{(length (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::ensures("own p : {(L, pc0 + 1, take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk, a, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)]",
              "{handler_x (vl_prog L) PUSHFIELDS (St pc0 stk a e x h) (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)}")]]
[[rc::tactics("all: try by vg_solve.")]]
void step_PUSHFIELDS(struct vm_state *s);

/* ---- The handlers of handler_y (theories/Repr/Model.v); preconditions
   from theories/Repr/ModelY.v. Their postconditions hold for every value
   acc of the code accumulate, which only MAKESWITCHBLOCK and MAKEACCU
   read. ---- */

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) GETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_getglobal; first [eassumption|done|lia|vm_lookup].")]]
void step_GETGLOBAL(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHGETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_pushgetglobal; first [eassumption|done|lia|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHGETGLOBAL(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))}")]]
[[rc::exists("ofs : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some ofs}",
              "own p : {(L, pc0 + ofs, stk, a, e, x)} @ vm_state", "[vm_mem L (St (pc0 + ofs) stk a e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) BRANCH (St pc0 stk a e x h) (St (pc0 + ofs) stk a e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_branch; first [eassumption|done|lia].")]]
void step_BRANCH(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n}")]]
[[rc::exists("L2 : vmlay", "sz : Z")]]
[[rc::ensures("own p : {(L2, pc0 + 1, stk, a, e, x)} @ vm_state", "[vm_mem L2 (St (pc0 + 1) stk a e x h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{vl_prog L !! Z.to_nat pc0 = Some sz}", "{(length stk + Z.to_nat sz + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENSURESTACKCAPACITY (St pc0 stk a e x h) (St (pc0 + 1) stk a e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by (try move=> ?); apply: handler_ensurestackcapacity; first [eassumption|done|lia].")]]
void step_ENSURESTACKCAPACITY(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ first size be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some first ∧\
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧\
                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat}",
               "{(length stk + Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 2, penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 2) (penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk) w e x h)]",
              "{∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk) w e x h)}")]]
[[rc::tactics("all: try by pe_solve.")]]
void step_PUSHENVACCMANY(struct vm_state *s);

/* The two allocating branches of the stack saving of MAKESWITCHBLOCK
   (rocq_interp.c:1331-1344, below), each in a function of its own (code
   unchanged), so that each is verified separately: the saved block, with
   its fields copied from the stack, not yet in the heap. */
[[rc::parameters("L : vmlay", "pc0 : Z", "an : word", "w : word", "rest : {list word}", "c : word",
                 "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, an :: w :: rest, c, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 (an :: w :: rest) c e x h)]", "[vm_state_ptr p]",
               "{0 < sz ≤ Max_young_wosize}", "{sz + 5 ≤ 2 ^ 31}",
               "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat}",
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
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_mb_side.",
              "all: try by vm_sv_side.")]]
void rocq_makeswitchblock_save_small(struct vm_state *s, mlsize_t sz);

[[rc::parameters("L : vmlay", "pc0 : Z", "an : word", "w : word", "rest : {list word}", "c : word",
                 "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "sz : Z")]]
[[rc::args("p @ &own<{(L, pc0, an :: w :: rest, c, e, x)} @ vm_state>", "sz @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 (an :: w :: rest) c e x h)]", "[vm_state_ptr p]",
               "{Max_young_wosize < sz}", "{sz + 5 ≤ 2 ^ 31}",
               "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::exists("A : {gmap blk loc}", "bs : blk", "h1 : {gmap blk block}", "saved : {list word}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1}", "{h1 !! bs = None}", "{bs ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag]",
              "[addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))]",
              "{∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_mb_side.",
              "all: try by vm_sv_side.")]]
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
               "{0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat}",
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
                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest) ∧\
                  ∃ bs h1, sv = WPtr bs ∧ collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! bs = None ∧\
                    H1 = <[bs := Block Default_tag saved]> h1}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_mb_side.",
              "all: try by vm_sv_side.")]]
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

/* MAKESWITCHBLOCK, default case (rocq_interp.c:1314-1373: the atom of
   the accumulator is not a cofix), in a function of its own (code
   unchanged), from the state after the push of accu and the read of its
   atom (in step_MAKESWITCHBLOCK): accu is the atom aw, the matched
   accumulator am on top of the stack. Its collections are one collection
   before the L3 step (theories/Repr/ModelSwitch.v, makeswitch_step). */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "aw : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, aw, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) aw e x h)]", "[vm_state_ptr p]",
               "{∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,\
                  0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tofs ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧\
                  vl_prog L !! Z.to_nat (pc0 + 2) = Some annot ∧ vl_prog L !! Z.to_nat (pc0 + 3) = Some sz ∧\
                  0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧\
                  0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                  am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧ aw = WPtr bat ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧\
                  ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧\
                  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)}",
               "{(5 ≤ stack_free L (am :: stk))%nat}",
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
              "{∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk am e x h) (St pc0 stk am e x h0) ∧\
                  handler_y (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h0) (St (pc0 + 4) stk (WPtr bc) e x H)}")]]
void rocq_makeswitchblock_default(struct vm_state *s);

/* MAKESWITCHBLOCK (rocq_interp.c:1278-1374): accu pushed, its atom read,
   the case on the tag t of the atom: forcing a cofixpoint
   (rocq_makeswitchblock_force, vm_force.c), an evaluated cofixpoint
   (rocq_makeswitchblock_cofixeval) or the default case. What each case
   needs is stated under its tag. The step is a co_run
   (theories/Repr/ModelCofix.v): the default case collects before its L3
   step (theories/Repr/ModelSwitch.v, makeswitch_step), forcing a
   cofixpoint after it (the check of APPLY), with a stack that has grown
   and at least 256 free words. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ bm tm fm bat t afs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧\
                  (t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →\
                     ∃ tofs sofs annot sz bg gbl an,\
                     0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tofs ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧\
                     vl_prog L !! Z.to_nat (pc0 + 2) = Some annot ∧ vl_prog L !! Z.to_nat (pc0 + 3) = Some sz ∧\
                     0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧\
                     0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                     ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧\
                     (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                        (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)) ∧\
                  (t = Atom_cofix_tag →\
                     ∃ sofs f bf k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧\
                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ tm = Closure_tag ∧ bm ≠ bat ∧\
                     afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧\
                     bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧\
                     0 ≤ x ≤ tagged_max) ∧\
                  (t = Atom_cofixevaluated_tag →\
                     ∃ sofs r, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧\
                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ afs !! 1%nat = Some r)}",
               "{(6 ≤ stack_free L stk)%nat}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{co_run (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_co_side.")]]
void step_MAKESWITCHBLOCK(struct vm_state *s);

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
               "{∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(Z.to_nat (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}", "{x + 4 ≤ Max_young_wosize}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_blk_step3.", "all: try by vm_blk_full.", "all: try by vm_acc_drop.",
              "all: try by vm_ma_side.", "all: try by vm_blk_exit.", "all: try by vm_acc_exit.")]]
void rocq_makeaccu_small(struct vm_state *s, mlsize_t sz);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{x + 4} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(Z.to_nat (x + 1) ≤ length stk)%nat}", "{Max_young_wosize < x + 4}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_blk_step3.", "all: try by vm_blk_full.", "all: try by vm_acc_drop.",
              "all: try by vm_ma_side.", "all: try by vm_blk_exit.", "all: try by vm_acc_exit.")]]
void rocq_makeaccu_shr(struct vm_state *s, mlsize_t sz);

/* The if-else of MAKEACCU (rocq_interp.c:1384-1394), in a function of its
   own (code unchanged; each branch in a function of its own, above), so
   that the rest of the handler is verified once. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{x + 4} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat}",
               "{0 ≤ x}", "{(Z.to_nat (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]\
                  (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.")]]
void rocq_makeaccu_fill(struct vm_state *s, mlsize_t sz);

/* MAKEACCU: the accumulator [accumulate | Val_int(2) | atom | arguments],
   then the return. The allocation's collection is one collection before
   the L3 step (Model.hy_makeaccu), as for ACCUMULATE. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n ba abl c e' x' rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat ∧\
                  0 ≤ x ≤ tagged_max ∧ drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}",
               "{n0 = length (vl_prog L)}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "pc2 : Z", "e2 : word", "x2 : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc2, drop (Z.to_nat (x + 1) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (Z.to_nat (x + 1)) stk)]> h2))]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler_y (vl_prog L) acc (vl_gdp L) MAKEACCU (St pc0 stk a e x h2)\
                  (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2\
                     (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (Z.to_nat (x + 1)) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_ma_side.", "all: try by vm_blk_full_at.", "all: try by vm_blk_exit.",
              "all: try by vm_acc_exit.", "all: try by vm_compares; vm_ret_stack.", "all: try by vm_ret_eq.")]]
void step_MAKEACCU(struct vm_state *s);

/* ---- PROJ (rocq_interp.c:1151-1205) ---- */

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
               "{0 ≤ pc0}", "{vl_prog L !! Z.to_nat pc0 = Some n}", "{0 ≤ n}",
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
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.")]]
void rocq_proj_default(struct vm_state *s);

/* PROJ on an accumulator (rocq_interp.c:1155-1199: accu pushed, its atom
   read, the case on the tag of the atom), in a function of its own (code
   unchanged; the cofix cases in rocq_proj_force and rocq_proj_cofixeval,
   vm_force.c, the default case in rocq_proj_default), so that step_PROJ
   makes only the case on Is_accu. A co_run, as step_MAKESWITCHBLOCK. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n bm fm, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  a = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧ proj_pre_co h bm Closure_tag fm n pc0 x}",
               "{(3 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_co_side.")]]
void rocq_proj_accu(struct vm_state *s);

/* PROJ: the case on Is_accu(accu) (rocq_interp.c:1154, here rocq_is_accu
   of vm_fix.c); not an accumulator: accu = Field(accu, *pc). The cases of
   Model.handler_y (hy_proj, hy_proj_accu) and of ModelCofix.handler_z
   (hz_proj_cofix, hz_proj_cofixeval); proj_pre_co (ModelCofix.v) gives
   what each needs. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n b tg fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre_co h b tg fs n pc0 x}",
               "{(3 ≤ stack_free L stk)%nat}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>", "{c0 = vl_code L}", "{n0 = length (vl_prog L)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc}, n0>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_accu_side.",
              "all: try by vm_proj_co_side.")]]
void step_PROJ(struct vm_state *s);

#endif /* VM_EXT_H */
