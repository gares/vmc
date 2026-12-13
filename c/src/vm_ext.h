/* Further handlers of rocq/kernel/byterun/rocq_interp.c (Rocq V9.3.0),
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
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (2 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{handler_x (vl_prog L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_envacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (2 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushenvacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{handler_x (vl_prog L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_envacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushenvacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (4 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{handler_x (vl_prog L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_envacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (4 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushenvacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC2(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (5 < length bl.(blk_fields))%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (stk) w e x h)]",
              "{handler_x (vl_prog L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_envacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (5 < length bl.(blk_fields))%nat}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushenvacc_n; [vm_in|done|eassumption|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_PUSHENVACC3(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  e = WPtr be ∧ h !! be = Some bl ∧ (Z.to_nat (2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (stk) w e x h)]",
              "{handler_x (vl_prog L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_envacc; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup].",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.", "all: try by vmx_stack_push.")]]
void step_ENVACC(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n be bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧\
                  e = WPtr be ∧ h !! be = Some bl ∧ (Z.to_nat (2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31}", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 1, a :: stk, w, e, x)} @ vm_state", "[vm_mem L (St (pc0 + 1) (a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by apply: hx_pushenvacc; [apply: operand_lookup|..]; first [eassumption|done|lia|vm_lookup].",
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
               "{∃ slot w1 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: rest ∧ (1 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}")]]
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
               "{∃ slot w1 w2 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: w2 :: rest ∧ (2 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}")]]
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
               "{∃ slot w1 w2 w3 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧\
                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ Z.to_nat slot ≤ length stk)%nat ∧\
                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}")]]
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
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 1 ≤ size ≤ first + 1 ∧\
                  (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31}",
               "{(length (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0 + 2, take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 2) (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) w e x h)]",
              "{handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) w e x h)}")]]
[[rc::tactics("all: try by vg_solve.")]]
void step_PUSHACCMANY(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ nargs slot b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nargs ∧\
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧\
                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}")]]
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
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max}",
               "{(length (drop 3 (env_fields h e) ++ stk) + 3 ≤ vl_cap L)%nat}")]]
[[rc::exists("e2 : word", "x2 : Z")]]
[[rc::ensures("own p : {(L, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)} @ vm_state",
              "[vm_mem L (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)]",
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

#endif /* VM_EXT_H */
