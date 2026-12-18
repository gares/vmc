/* Verification-friendly slice of rocq/kernel/byterun/rocq_interp.c (Rocq
   9.3.1): the handlers of ACC, ACCn, PUSH, MAKEBLOCK*, APPLY*, GRAB, RETURN,
   CLOSURE, SWITCH, ACCUMULATE and STOP, one function step_<OP> each.

   The bodies are copied from rocq_interp.c. The machine registers, which are
   locals of rocq_interprete upstream, are the fields of struct vm_state; the
   register macros below make the copied bodies refer to them unchanged.
   Every other change keeps the upstream code next to it as an ORIG comment
   and is listed in c/DISCREPANCIES.md.

   Specifications refine the L3 model of theories/Repr/Model.v: a function
   started on a state representing sg ends in a state representing sg2 with
   [handler prog OP sg sg2]. */
#include "vm_state.h"
#include "vm_ext.h"
#include "vm_fix.h"
#include "vm_cofix.h"
#include "rocq_instruct.h"

//@rc::import LoopCofix from VMC.Repr


[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(0 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC0 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC0(struct vm_state *s) {
        print_instr("ACC0");
        accu = sp[0];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC1 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC1(struct vm_state *s) {
        print_instr("ACC1");
        accu = sp[1];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC2 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC2(struct vm_state *s) {
        print_instr("ACC2");
        accu = sp[2];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(3 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC3 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC3(struct vm_state *s) {
        print_instr("ACC3");
        accu = sp[3];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(4 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC4 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC4(struct vm_state *s) {
        print_instr("ACC4");
        accu = sp[4];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(5 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC5 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC5(struct vm_state *s) {
        print_instr("ACC5");
        accu = sp[5];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(6 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC6 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC6(struct vm_state *s) {
        print_instr("ACC6");
        accu = sp[6];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(7 < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, pc0, stk, w, e, x)} @ vm_state", "[vm_mem L (St pc0 stk w e x h)]",
              "{handler (vl_prog L) ACC7 (St pc0 stk a e x h) (St pc0 stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc_n; [vm_in|vm_lookup].")]]
void step_ACC7(struct vm_state *s) {
        print_instr("ACC7");
        accu = sp[7];
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n < length stk)%nat}")]]
[[rc::exists("w : word")]]
[[rc::ensures("own p : {(L, (pc0 + 1), stk, w, e, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) stk w e x h)]",
              "{handler (vl_prog L) ACC (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc => //; vm_lookup.")]]
void step_ACC(struct vm_state *s) {
        print_instr("ACC");
        /* ORIG: accu = sp[*pc++]; */
        accu = sp[*pc];
        pc++;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::ensures("own p : {(L, pc0, (a :: stk), a, e, x)} @ vm_state",
              "[vm_mem L (St pc0 (a :: stk) a e x h)]",
              "{handler (vl_prog L) PUSH (St pc0 stk a e x h) (St pc0 (a :: stk) a e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_push.",
              "all: try by apply: subequiv_stack_le; apply: stack_tys_push; lia.")]]
void step_PUSH(struct vm_state *s) {
        print_instr("PUSH");
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler (vl_prog L) MAKEBLOCK1 (St pc0 stk a e x h2) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ []); [vm_in|..].")]]
void step_MAKEBLOCK1(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK1, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 1, tag); */
        block = rocq_alloc_small(s, 1, tag);
        Field(block, 0) = accu;
        accu = block;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 1 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler (vl_prog L) MAKEBLOCK2 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [_]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [_]); [simpl; lia|vm_pop_ix].")]]
void step_MAKEBLOCK2(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK2, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 2, tag); */
        block = rocq_alloc_small(s, 2, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        sp += 1;
        accu = block;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 w2 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 2 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler (vl_prog L) MAKEBLOCK3 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [w1; w2]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [w1; w2]); [simpl; lia|vm_pop_ix].")]]
void step_MAKEBLOCK3(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK3, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 3, tag); */
        block = rocq_alloc_small(s, 3, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        Field(block, 2) = sp[1];
        sp += 2;
        accu = block;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ tag w1 w2 w3 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: w3 :: stk'}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "tag : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, (pc0 + 1), drop 3 stk, (WPtr b), e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))]",
              "{gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler (vl_prog L) MAKEBLOCK4 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by split.",
              "all: try by apply: (handler_makeblock_n _ _ [w1; w2; w3]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_pop _ [w1; w2; w3]); [simpl; lia|vm_pop_ix].")]]
void step_MAKEBLOCK4(struct vm_state *s) {
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        value block;
        print_instr("MAKEBLOCK4, tag=");
        print_int(tag);
        /* ORIG: Rocq_alloc_small(block, 4, tag); */
        block = rocq_alloc_small(s, 4, tag);
        Field(block, 0) = accu;
        Field(block, 1) = sp[0];
        Field(block, 2) = sp[1];
        Field(block, 3) = sp[2];
        sp += 3;
        accu = block;
}


/* ---- Handlers with loops and allocation ---- */

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ ws tag, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ws ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some tag ∧\
                  0 ≤ ws ∧ 0 ≤ tag < 256 ∧ (Z.to_nat ws - 1 ≤ length stk)%nat}",
               "{(2 ≤ stack_free L stk)%nat}", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}")]]
[[rc::exists("ws : Z", "tag : Z", "A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "L2 : vmlay", "a2 : word")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_prog L !! Z.to_nat pc0 = Some ws}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some tag}",
              "{a2 = (if bool_decide (ws = 0) then WAtom tag else WPtr b)}",
              "{L2 = (if bool_decide (ws = 0) then L else vmlay_set_addr L A)}",
              "own p : {(L2, pc0 + 2, drop (Z.to_nat ws - 1) stk, a2, e, x)} @ vm_state",
              "[vm_mem L2 (St (pc0 + 2) (drop (Z.to_nat ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h2))]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}", "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2))}",
              "{handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2)) (St (pc0 + 2) (drop (Z.to_nat ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_mb_side.",
              "all: try by vm_mb_handler.")]]
void step_MAKEBLOCK(struct vm_state *s) {
        /* ORIG: mlsize_t wosize = *pc++; */
        mlsize_t wosize = *pc;
        pc++;
        /* ORIG: tag_t tag = *pc++; */
        tag_t tag = *pc;
        pc++;
        mlsize_t i;
        value block;
        print_instr("MAKEBLOCK, tag=");
        if (wosize == 0) {
          accu = Atom(tag);
        } else if (wosize <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(block, wosize, tag); */
          block = rocq_alloc_small(s, wosize, tag);
          Field(block, 0) = accu;
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat", "ws : Z", "tag : Z")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)} @ vm_state>",
                         "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>",
                         "wosize : ws @ int<u64>", "tag : tag @ int<u32>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{vl_prog L !! Z.to_nat pc0 = Some ws}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some tag}",
                            "{0 < ws ≤ Max_young_wosize}", "{ws ≠ 0}", "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(1 ≤ k ≤ Z.to_nat ws)%nat}", "{(Z.to_nat ws - 1 ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) ws tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k))]")]]
          /* ORIG: for (i = 1; i < wosize; i++) Field(block, i) = *sp++; */
          for (i = 1; i < wosize; i++) { Field(block, i) = *sp; sp++; }
          accu = block;
        } else {
          block = caml_alloc_shr(wosize, tag);
          caml_initialize(&Field(block, 0), accu);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat", "ws : Z", "tag : Z")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0 + 2, drop (k - 1) stk, a, e, x)} @ vm_state>",
                         "block : {WPtr b} @ vmword<{vmlay_set_addr L A}>",
                         "wosize : ws @ int<u64>", "tag : tag @ int<u32>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (k - 1) stk) a e x h2)]", "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
                            "{vl_prog L !! Z.to_nat pc0 = Some ws}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some tag}",
                            "{Max_young_wosize < ws}", "{ws ≠ 0}", "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(1 ≤ k ≤ Z.to_nat ws)%nat}", "{(Z.to_nat ws - 1 ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) ws tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                                [a @ vmword (vmlay_set_addr L A)]%I (take (k - 1) stk) (Z.to_nat ws - k))]")]]
          /* ORIG: for (i = 1; i < wosize; i++) caml_initialize(&Field(block, i), *sp++); */
          for (i = 1; i < wosize; i++) { caml_initialize(&Field(block, i), *sp); sp++; }
          accu = block;
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 < n ∧\
                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c)}")]]
[[rc::exists("pc2 : Z", "x2 : Z")]]
[[rc::ensures("own p : {(L, pc2, stk, a, a, x2)} @ vm_state",
              "[vm_mem L (St pc2 stk a a x2 h)]",
              "{handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk a a x2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_apply_ptr.")]]
void step_APPLY(struct vm_state *s) {
        print_instr("APPLY");
        rocq_extra_args = *pc - 1;
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk, a, a, 0)} @ vm_state",
              "[vm_mem L (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)]",
              "{handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_] [_; _; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].")]]
void step_APPLY1(struct vm_state *s) {
        value arg1;
      apply1:
        print_instr("APPLY1");
        arg1 = sp[0];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = StoreRA(pc);
        sp[2] = rocq_env;
        sp[3] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 0;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk, a, a, 1)} @ vm_state",
              "[vm_mem L (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)]",
              "{handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _] [_; _; _; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].")]]
void step_APPLY2(struct vm_state *s) {
        value arg1;
        value arg2;
      apply2:
        print_instr("APPLY2");
        arg1 = sp[0];
        arg2 = sp[1];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = StoreRA(pc);
        sp[3] = rocq_env;
        sp[4] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 1;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk, a, a, 2)} @ vm_state",
              "[vm_mem L (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)]",
              "{handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _; _]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _; _] [_; _; _; _; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].")]]
void step_APPLY3(struct vm_state *s) {
        value arg1;
        value arg2;
        value arg3;
      apply3:
        print_instr("APPLY3");
        arg1 = sp[0];
        arg2 = sp[1];
        arg3 = sp[2];
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = arg3;
        sp[3] = StoreRA(pc);
        sp[4] = rocq_env;
        sp[5] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 2;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧\
                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk, a, a, 3)} @ vm_state",
              "[vm_mem L (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)]",
              "{handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k_ptr _ _ [_; _; _; _]); [vm_in|..].",
              "all: try by apply: subequiv_stack_le; apply: (stack_tys_change _ [_; _; _; _] [_; _; _; _; _; _; _]); [simpl; lia|simpl; lia|vm_pop_ix].")]]
void step_APPLY4(struct vm_state *s) {
        value arg1 = sp[0];
        value arg2 = sp[1];
        value arg3 = sp[2];
        value arg4 = sp[3];
        print_instr("APPLY4");
        /* ORIG: sp -= 3; */
        sp = sp - 3;
        sp[0] = arg1;
        sp[1] = arg2;
        sp[2] = arg3;
        sp[3] = arg4;
        sp[4] = StoreRA(pc);
        sp[5] = rocq_env;
        sp[6] = Val_long(rocq_extra_args);
        /* ORIG: pc = Code_val(accu); */
        pc = (code_t) Field(accu, 0);
        rocq_env = accu;
        rocq_extra_args = 3;
        /* ORIG: goto check_stack; */
        /* (done by the dispatch loop after this function returns) */
}

/* The return frame pop (vm_state.h, c/DISCREPANCIES.md row 187): the
   code of the handlers, unchanged. */
void rocq_pop_frame(struct vm_state *s) {
        pc = LoadRA(sp[0]);
        rocq_env = sp[1];
        rocq_extra_args = Long_val(sp[2]);
        sp += 3;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧\
                  (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c)) ∧\
                  (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest)}")]]
[[rc::exists("n : Z", "pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc2, drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk, a, e2, x2)} @ vm_state",
              "[vm_mem L (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)]",
              "{handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by vm_refine_all; apply: handler_return_extra_ptr; first [eassumption | lia].", "all: try by vm_ptr_bound.",
              "all: try by vm_refine_all; rw -drop_drop; match goal with H : drop _ _ = _ |- _ => rw H end;\
                 apply: handler_return; first [eassumption | lia].",
              "all: try by vm_ret_stack.")]]
void step_RETURN(struct vm_state *s) {
        print_instr("RETURN");
        print_int(*pc);
        /* ORIG: sp += *pc++; */
        sp += *pc;
        pc++;
        print_instr("stack=");
        print_lint(sp[0]);
        print_lint(sp[1]);
        print_lint(sp[2]);
        if (rocq_extra_args > 0) {
          print_instr("extra args > 0");
          print_lint(rocq_extra_args);
          rocq_extra_args--;
          /* ORIG: pc = Code_val(accu); */
          pc = (code_t) Field(accu, 0);
          rocq_env = accu;
        } else {
          print_instr("extra args = 0");
          /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
          rocq_pop_frame(s);
        }
}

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
               "{(Z.to_nat (1 + x) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                     e @ vmword (vmlay_set_addr L A)] (take (Z.to_nat (1 + x)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_blk_step.",
              "all: try by vm_blk_entry.", "all: try by vm_blk_full.")]]
void rocq_grab_closure(struct vm_state *s, mlsize_t num_args) {
          mlsize_t i;
          if (num_args + 3 <= Max_young_wosize) {
            /* ORIG: Rocq_alloc_small(accu, num_args + 3, Closure_tag); */
            accu = rocq_alloc_small(s, num_args + 3, Closure_tag);
            Field(accu, 2) = rocq_env;
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>",
                           "i : {Z.of_nat k} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}",
                              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{(k ≤ Z.to_nat (1 + x))%nat}", "{(Z.to_nat (1 + x) ≤ length stk)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k))]")]]
            for (i = 0; i < num_args; i++) Field(accu, i + 3) = sp[i];
          } else {
            accu = caml_alloc_shr(num_args + 3, Closure_tag);
            caml_initialize(&Field(accu, 2), rocq_env);
            [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
            [[rc::inv_vars("s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>",
                           "i : {Z.of_nat k} @ int<u64>")]]
            [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]", "{0 ≤ x ≤ tagged_max}",
                              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                              "{(k ≤ Z.to_nat (1 + x))%nat}", "{(Z.to_nat (1 + x) ≤ length stk)%nat}",
                              "[block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag]",
                              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;\
                                     e @ vmword (vmlay_set_addr L A)] (take k stk) (Z.to_nat (1 + x) - k))]")]]
            for (i = 0; i < num_args; i++) caml_initialize(&Field(accu, i + 3), sp[i]);
          }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ req, 2 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some req ∧ 0 ≤ x ≤ tagged_max ∧\
                  (x < req → 0 ≤ x ∧\
                     ∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest)}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("req : Z", "L2 : vmlay", "pc2 : Z", "e2 : word", "x2 : Z", "b : blk",
             "h1 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_prog L !! Z.to_nat pc0 = Some req}",
              "own p : {(L2, pc2, if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk, if bool_decide (x < req) then WPtr b else a, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 (if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2\
                  (if bool_decide (x < req) then\
                     <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h1 else h1))]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}", "{vl_gdp L2 = vl_gdp L}", "{vl_code L2 = vl_code L}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)}",
              "{handler (vl_prog L) GRAB (St pc0 stk a e x h1)\
                  (St pc2 (if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2\
                     (if bool_decide (x < req) then\
                        <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h1 else h1))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_frame_pre.", "all: try by vm_side2.", "all: try by vm_compares; vm_ret_stack.",
              "all: try by vm_loc_eq.", "all: try by vm_blk_exit.", "all: try by vm_gc.",
              "all: try by vm_compares; vm_refine_all; apply: handler_grab_partial'; try eassumption; lia.",
              "all: try by vm_compares; vm_refine_all; apply: handler_grab_partial_S; try eassumption; lia.",
              "all: try by apply: h_grab_enough; [apply: operand_lookup; [lia|eassumption] | vm_side2].")]]
void step_GRAB(struct vm_state *s) {
        /* ORIG: int required = *pc++; */
        int required = *pc;
        pc++;
        print_instr("GRAB");
        /*      printf("GRAB %d\n",required); */
        if (rocq_extra_args >= required) {
          rocq_extra_args -= required;
        } else {
          mlsize_t num_args, i;
          num_args = 1 + rocq_extra_args; /* arg1 + extra args */
          /* ORIG: if (num_args + 3 <= Max_young_wosize) { ... } else { ... } */
          rocq_grab_closure(s, num_args);
          Field(accu, 1) = Val_int(2);
          /* ORIG: Code_val(accu) = pc - 3; */ /* Point to the preceding RESTART instr. */
          Field(accu, 0) = (value)(pc - 3);
          sp += num_args;
          /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
          rocq_pop_frame(s);
        }
}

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
               "{(Z.to_nat nv ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take (Z.to_nat nv) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_blk_step.",
              "all: try by vm_blk_entry.", "all: try by vm_blk_full.")]]
void rocq_closure_alloc(struct vm_state *s, int nvars) {
        int i;
        if (2 + nvars <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, 2 + nvars, Closure_tag); */
          accu = rocq_alloc_small(s, 2 + nvars, Closure_tag);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                            "{0 ≤ nv}", "{2 + nv < 2 ^ 31}",
                            "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(k ≤ Z.to_nat nv)%nat}", "{(Z.to_nat nv ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k))]")]]
          for (i = 0; i < nvars; i++) {
            print_lint(sp[i]);
            Field(accu, i + 2) = sp[i];
          }
        } else {
          accu = caml_alloc_shr(2 + nvars, Closure_tag);
          [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
          [[rc::inv_vars("i : {Z.of_nat k} @ int<i32>",
                         "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
          [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                            "{0 ≤ nv}", "{2 + nv < 2 ^ 31}",
                            "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                            "{(k ≤ Z.to_nat nv)%nat}", "{(Z.to_nat nv ≤ length stk)%nat}",
                            "[block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag]",
                            "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly\
                                (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take k stk) (Z.to_nat nv - k))]")]]
          for (i = 0; i < nvars; i++) {
            print_lint(sp[i]);
            caml_initialize(&Field(accu, i + 2), sp[i]);
          }
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ nv ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nv ∧\
                  vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv < 2 ^ 31 ∧\
                  0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                  (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("nv : Z", "ofs : Z", "A : {gmap blk loc}", "b : blk", "h1 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "{vl_prog L !! Z.to_nat pc0 = Some nv}", "{vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs}",
              "own p : {(vmlay_set_addr L A, pc0 + 2, drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk), WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))]",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)}",
              "{handler (vl_prog L) CLOSURE (St pc0 stk a e x h1) (St (pc0 + 2) (drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x\
                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_compares; vm_ret_stack.",
              "all: try by vm_loc_eq.", "all: try by vm_closure_exit.", "all: try by vm_gc_closure2.",
              "all: try by vm_closure_handler3.", "all: try by vm_closure_side.")]]
void step_CLOSURE(struct vm_state *s) {
        /* ORIG: int nvars = *pc++; */
        int nvars = *pc;
        pc++;
        int i;
        print_instr("CLOSURE");
        print_int(nvars);
        /* ORIG: if (nvars > 0) *--sp = accu; */
        if (nvars > 0) { sp = sp - 1; *sp = accu; }
        /* ORIG: if (2 + nvars <= Max_young_wosize) { ... } else { ... } */
        rocq_closure_alloc(s, nvars);
        Field(accu, 1) = Val_int(2);
        /* ORIG: Code_val(accu) = pc + *pc; */
        Field(accu, 0) = (value)(pc + *pc);
        pc++;
        sp += nvars;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ sizes, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some sizes ∧ 0 ≤ sizes ∧\
                  switch_pre (vl_prog L) pc0 sizes a h}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, stk, a, e, x)} @ vm_state",
              "[vm_mem L (St pc2 stk a e x h)]", "{vl_prog L = vl_prog L}", "{(vl_cap L ≤ vl_cap L)%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h)}",
              "{handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk a e x h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: rtc_refl.", "all: try by vm_switch_side.",
              "all: try by vm_switch_handler.")]]
void step_SWITCH(struct vm_state *s) {
        /* ORIG: uint32_t sizes = *pc++; */
        uint32_t sizes = *pc;
        pc++;
        print_instr("SWITCH");
        if (Is_block(accu)) {
          long index = Tag_val(accu);
          if (index == Closure_tag) index = 0;
          print_instr("block");
          print_lint(index);
          pc += pc[(sizes >> 8) + index];
        } else {
          /* ORIG: long index = Long_val(accu); */
          long index_int = Long_val(accu);
          print_instr("constant");
          /* ORIG: print_lint(index); */
          print_lint(index_int);
          /* ORIG: pc += pc[index]; */
          pc += pc[index_int];
        }
}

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
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv}", "{0 ≤ x}",
               "{(Z.to_nat (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}",
               "{Z.of_nat (length (env_fields h e)) + x + 1 ≤ Max_young_wosize}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_blk_step2.", "all: try by vm_blk_full.", "all: try by vm_acc_drop.")]]
void rocq_accumulate_small(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        mlsize_t i;
        /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); */
        accu = rocq_alloc_small(s, sz, Closure_tag);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}", "{(k ≤ length (env_fields h e))%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))\
                              (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        for (i = 0; i < size; ++i)
          Field(accu, i) = Field(rocq_env, i);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}",
                          "{(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat}",
                          "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I\
                              (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        /* ORIG: for (i = size; i < sz; ++i) Field(accu, i) = *sp++; */
        for (i = size; i < sz; ++i) {
          Field(accu, i) = *sp;
          sp++;
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<u64>",
           "{Z.of_nat n + x + 1} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{n = length (env_fields h e)}",
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv}", "{0 ≤ x}",
               "{(Z.to_nat (x + 1) ≤ length stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_blk_step2.", "all: try by vm_blk_full.", "all: try by vm_acc_drop.")]]
void rocq_accumulate_shr(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        mlsize_t i;
        accu = caml_alloc_shr(sz, Closure_tag);
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}", "{(k ≤ length (env_fields h e))%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A) [] (take k (env_fields h e))\
                              (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        for (i = 0; i < size; ++i)
          caml_initialize(&Field(accu, i), Field(rocq_env, i));
        [[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}", "k : nat")]]
        [[rc::inv_vars("i : {Z.of_nat k} @ int<u64>",
                       "s : p @ &own<{(vmlay_set_addr L A, pc0, drop (k - length (env_fields h e)) stk, WPtr b, e, x)} @ vm_state>")]]
        [[rc::constraints("[vm_state_ptr p]", "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (k - length (env_fields h e)) stk) (WPtr b) e x h2)]",
                          "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
                          "{h2 !! wptr_blk e = h !! wptr_blk e}",
                          "{(length (env_fields h e) ≤ k ≤ length (env_fields h e) + Z.to_nat (x + 1))%nat}",
                          "{(Z.to_nat (x + 1) ≤ length stk)%nat}",
                          "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
                          "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                              (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I\
                              (take (k - length (env_fields h e)) stk) (length (env_fields h e) + Z.to_nat (x + 1) - k))]")]]
        /* ORIG: for (i = size; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
        for (i = size; i < sz; ++i) {
          caml_initialize(&Field(accu, i), *sp);
          sp++;
        }
}

/* The closure of ACCUMULATE (rocq_interp.c:1257-1269), in a function of its
   own (code unchanged; each branch in a function of its own, above), so
   that the rest of the handler is verified once. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "{Z.of_nat n} @ int<u64>",
           "{Z.of_nat n + x + 1} @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]", "{n = length (env_fields h e)}",
               "{∃ be benv, e = WPtr be ∧ h !! be = Some benv}", "{0 ≤ x}",
               "{(Z.to_nat (x + 1) ≤ length stk)%nat}", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "{h2 !! wptr_blk e = h !! wptr_blk e}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)\
                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)]")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.")]]
void rocq_accumulate_fill(struct vm_state *s, mlsize_t size, mlsize_t sz) {
        if (sz <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); for (i = 0; i < size; ++i) Field(accu, i) = Field(rocq_env, i); for (i = size; i < sz; ++i) Field(accu, i) = *sp++; */
          rocq_accumulate_small(s, size, sz);
        } else {
          /* ORIG: accu = caml_alloc_shr(sz, Closure_tag); for (i = 0; i < size; ++i) caml_initialize(&Field(accu, i), Field(rocq_env, i)); for (i = size; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
          rocq_accumulate_shr(s, size, sz);
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ be benv c e' x' rest, e = WPtr be ∧ h !! be = Some benv ∧ 0 ≤ x ∧\
                  drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "pc2 : Z", "e2 : word", "x2 : Z", "h2 : {gmap blk block}")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc2, drop (Z.to_nat (x + 1) + 3) stk, WPtr b, e2, x2)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2\
                  (<[b := Block Closure_tag (env_fields h e ++ take (Z.to_nat (x + 1)) stk)]> h2))]",
              "{vl_prog (vmlay_set_addr L A) = vl_prog L}", "{(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat}",
              "{rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
              "{handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h2)\
                  (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2\
                     (<[b := Block Closure_tag (env_fields h e ++ take (Z.to_nat (x + 1)) stk)]> h2))}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side2.", "all: try by vm_acc_side.",
              "all: try by vm_acc_handler.", "all: try by vm_blk_full_at.")]]
void step_ACCUMULATE(struct vm_state *s) {
        mlsize_t i, size, sz;
        print_instr("ACCUMULATE");
        size = Wosize_val(rocq_env);
        sz = size + rocq_extra_args + 1;
        /* ORIG: if (sz <= Max_young_wosize) { ... } else { ... } */
        rocq_accumulate_fill(s, size, sz);
        /* ORIG: pc = LoadRA(sp[0]); rocq_env = sp[1]; rocq_extra_args = Long_val(sp[2]); sp += 3; */
        rocq_pop_frame(s);
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "global rocq_sp : uninit<void*>")]]
[[rc::exists("lsp : loc")]]
[[rc::returns("a @ vmword<L>")]]
[[rc::ensures("own p : {(L, pc0, stk, a, e, x)} @ vm_state", "[vm_mem L (St pc0 stk a e x h)]",
              "global rocq_sp : &own<place<lsp>>")]]
value step_STOP(struct vm_state *s) {
        print_instr("STOP");
        rocq_sp = sp;
        /* ORIG: CAMLreturn(accu); */
        return accu;
}

/* The default case of the dispatch loop: caml_failwith with a string
   literal, which RefinedC's front end does not support; the C compiler sees
   the upstream call. It raises an OCaml exception; the case is unreachable
   under the hypothesis of the loop, hence the precondition (False,
   theories/Repr/LoopCofix.v). */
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{n ≤ 7}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{7 < n ∧ n ≤ 15}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{15 < n ∧ n ≤ 23}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{23 < n ∧ n ≤ 32}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{32 < n ∧ n ≤ 40}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{40 < n ∧ n ≤ 47}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{47 < n ∧ n ≤ 59}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{59 < n ∧ n ≤ 70}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{70 < n ∧ n ≤ 78}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{78 < n ∧ n ≤ 83}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
void dispatch_9(struct vm_state *s, opcode_t op) {
    switch (op) {
      case ACCUMULATE: step_ACCUMULATE(s); break;
      case MAKESWITCHBLOCK: step_MAKESWITCHBLOCK(s); break;
      case MAKEACCU: step_MAKEACCU(s); break;
      case BRANCH: step_BRANCH(s); break;
      default:
        /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
        rocq_bad_opcode();
    }
}

/* Dispatch to dispatch_1..dispatch_3 (opcode numbers n ≤ 23). */
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{n ≤ 23}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{23 < n ∧ n ≤ 59}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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

/* Dispatch to dispatch_7..dispatch_9 (opcode numbers 59 < n). */
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{59 < n ∧ n ≠ Z.of_nat (opcode_number STOP)}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
void dispatch_c(struct vm_state *s, opcode_t op) {
    if (op <= 70) {
      dispatch_7(s, op);
    } else if (op <= 78) {
      dispatch_8(s, op);
    } else if (op <= 83) {
      dispatch_9(s, op);
    } else {
      /* ORIG: caml_failwith("Rocq VM: Fatal error: bad opcode"); */
      rocq_bad_opcode();
    }
}

/* Dispatch of the opcodes of loop_ops_co (theories/Repr/LoopCofix.v) other than STOP, by
   ranges of opcode numbers: a tree of calls, with at most three calls per function. */
[[rc::parameters("prog0 : {list Z}", "acc0 : Z", "gdp0 : iroots", "cap0 : nat", "s0 : state", "L : vmlay", "pc1 : Z", "stk : {list word}",
                 "a : word", "e : word", "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc1 + 1, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_mem L (St (pc1 + 1) stk a e x h)]", "[vm_state_ptr p]",
               "{vm_safe_co prog0 acc0 gdp0 cap0 s0}", "{vl_prog L = prog0}", "{vl_gdp L = gdp0}", 
               "{reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)}",
               "{prog0 !! Z.to_nat pc1 = Some n}", "{n ≠ Z.of_nat (opcode_number STOP)}",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
               "[alloc_global (vl_atoms L)]", "{0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>", "{c0 = vl_code L}", "{n0 = length prog0}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]",
              "[vm_run prog0 acc0 gdp0 cap0 s0]", "[vm_state_ptr p]", "{vl_prog L2 = prog0}", "{vl_gdp L2 = gdp0}", "{vl_code L2 = vl_code L}",
              "{vl_atoms L2 = vl_atoms L}",
              "{reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)}",
              "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L}, {0}, {256}>>",
              "global accumulate : &shr<array_ptr<{code_ly}, c0, {acc0}, n0>>")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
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
   outside loop_ops_co (theories/Repr/LoopCofix.v) are not dispatched: their
   opcodes go to the default case, unreachable by vm_safe_co.

   Specification: if the loop returns, the state reached from the initial
   one by the L3 steps and collections of the machine with cofixpoints
   (ModelCofix.vm_step_co) is final and the
   result is its accumulator. The run is also given with its ghost
   capacity (LoopCofix.reach): from a state of vm_safe_full, it is a run
   of the full machine (LoopCofix.reach_full). Loop invariant: the struct and the memory
   represent a state sg reached from the initial one, under a layout with the
   same bytecode, whose stack capacity is at least the ghost capacity of the
   run (LoopCofix.reach: the initial capacity, raised by the stack checks). */
[[rc::parameters("L0 : vmlay", "pc0 : Z", "stk0 : {list word}", "a0 : word", "e0 : word",
                 "x0 : Z", "h0 : {gmap blk block}", "p : loc", "acc0 : Z")]]
[[rc::args("p @ &own<{(L0, pc0, stk0, a0, e0, x0)} @ vm_state>")]]
[[rc::requires("[vm_mem L0 (St pc0 stk0 a0 e0 x0 h0)]", "[vm_state_ptr p]", "global rocq_sp : uninit<void*>",
               "[vm_run (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
               "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L0}, {0}, {256}>>",
               "[alloc_global (vl_atoms L0)]", "{0 ≤ (vl_atoms L0).2 ∧ (vl_atoms L0).2 + 8 * 257 ≤ max_int i64}",
               "global accumulate : &shr<array_ptr<{code_ly}, {vl_code L0}, {acc0}, {length (vl_prog L0)}>>",
               "{vm_safe_co (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)}")]]
[[rc::exists("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word", "x : Z",
             "h : {gmap blk block}", "lsp : loc")]]
[[rc::returns("a @ vmword<L>")]]
[[rc::ensures("own p : {(L, pc1 + 1, stk, a, e, x)} @ vm_state", "[vm_mem L (St pc1 stk a e x h)]",
              "[vm_state_ptr p]", "[vm_run (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
              "global rocq_sp : &own<place<lsp>>", "{vl_prog L = vl_prog L0}",
              "{rtc (vm_step_co (vl_prog L0) acc0 (vl_gdp L0)) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h)}",
              "{reach (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)}",
              "{final (vl_prog L0) (St pc1 stk a e x h) a}")]]
[[rc::tactics("all: try by vm_loop_pre.", "all: try by vm_loop_post.")]]
value rocq_interprete_slice(struct vm_state *s) {
  opcode_t curr_instr;
  [[rc::exists("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word", "x : Z",
               "h : {gmap blk block}")]]
  [[rc::inv_vars("s : p @ &own<{(L, pc1, stk, a, e, x)} @ vm_state>",
                 "curr_instr : uninit<{it_layout i32}>")]]
  [[rc::constraints("[vm_mem L (St pc1 stk a e x h)]", "[vm_state_ptr p]", "global rocq_sp : uninit<void*>",
                    "global caml_atom_table : &shr<array_ptr<{value_ly}, {vl_atoms L0}, {0}, {256}>>",
                    "global accumulate : &shr<array_ptr<{code_ly}, {vl_code L0}, {acc0}, {length (vl_prog L0)}>>",
                    "[vm_run (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)]",
                    "{vl_prog L = vl_prog L0}", "{vl_atoms L = vl_atoms L0}",
                    "{vl_gdp L = vl_gdp L0}", "{vl_code L = vl_code L0}",
                    "{reach (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)}")]]
  while (1) {
    /* ORIG: curr_instr = *pc++; */
    curr_instr = *pc;
    pc++;
    /* ORIG: switch(curr_instr) { Instruct(ACC0) {...} ... Instruct(STOP) {...} default: ... } */
    if (curr_instr == STOP) return step_STOP(s);
    dispatch(s, curr_instr);

  }
}
