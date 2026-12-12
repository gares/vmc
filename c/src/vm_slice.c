/* Verification-friendly slice of rocq/kernel/byterun/rocq_interp.c (Rocq
   V9.3.0): the handlers of ACC, ACCn, PUSH, MAKEBLOCK*, APPLY*, GRAB, RETURN,
   CLOSURE, SWITCH, ACCUMULATE and STOP, one function step_<OP> each.

   The bodies are copied from rocq_interp.c. The machine registers, which are
   locals of rocq_interprete upstream, are the fields of struct vm_state; the
   register macros below make the copied bodies refer to them unchanged.
   Every other change keeps the upstream code next to it as an ORIG comment
   and is listed in c/DISCREPANCIES.md.

   Specifications refine the L3 model of theories/Repr/Model.v: a function
   started on a state representing sg ends in a state representing sg2 with
   [handler prog OP sg sg2]. */
#include "vm_runtime.h"

/* rocq_interp.c:91-99 (_ROCQ_DEBUG_ undefined) */
#define print_instr(s)
#define print_int(i)
#define print_lint(i)

/* The machine registers of rocq_interprete (rocq_interp.c:293-303). */
struct [[rc::refined_by("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                        "x : Z")]]
       [[rc::constraints("{(length stk ≤ vl_cap L)%nat}", "{code_wf L}")]]
vm_state {
  [[rc::field("a @ vmword<L>")]]
  value accu;
  [[rc::field("e @ vmword<L>")]]
  value env;
  [[rc::field("x @ int<i64>")]]
  long extra_args;
  [[rc::field("&own<array_ptr<{code_ly}, {vl_code L}, pc0, {length (vl_prog L)}>>")]]
  code_t pc;
  [[rc::field("&own<stkptr<L, stk>>")]]
  value *sp;
};

#define pc (s->pc)
#define sp (s->sp)
#define accu (s->accu)
#define rocq_env (s->env)
#define rocq_extra_args (s->extra_args)

/* Trusted specification of the allocation in the minor heap, replacing the
   macro Rocq_alloc_small(result, wosize, tag) (rocq_interp.c:118-129):
   Setup_for_gc (accu and env pushed on the VM stack, rocq_sp = sp),
   Alloc_small (which may run a minor collection), Restore_after_gc.

   Non-moving model with a GC-agnostic interface: the registers, the stack
   and the heap are restated under a new address map A, about which the
   caller learns nothing else; the heap h2 is what the collector keeps of h
   (Model.collect: the blocks reachable from a set containing the roots). A value held in a C local across the call is
   therefore unusable afterwards (vmword<L> and vmword<L'> are unrelated):
   this is the rooting discipline. The new block is uninitialised; its
   header is set. The two stack words used by Setup_for_gc must be free. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "t : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "n @ int<u64>", "t @ int<u32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{0 < n ≤ Max_young_wosize}", "{0 ≤ t < 256}",
               "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::returns("{WPtr b} @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)]",
              "{collect (a :: e :: stk) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) n t]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))]")]]
value rocq_alloc_small(struct vm_state *s, mlsize_t wosize, tag_t tag);

/* rocq_interp.c:261-262 */
#define StoreRA(p) ((value)(p) + 1)
/* ORIG: #define LoadRA(p) ((code_t)((value)(p) - 1)) */
#define LoadRA(p) ((code_t) copy_alloc_id((value)(p) - 1, pc))

/* Trusted specification of caml_alloc_shr (major heap; never triggers a GC,
   rocq_interp.c:130-135): same interface as rocq_alloc_small, without the
   stack words of Setup_for_gc. The block's fields must be initialised with
   caml_initialize before the next allocation. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : Z", "t : Z")]]
[[rc::args("n @ int<u64>", "t @ int<u32>")]]
[[rc::requires("own p : {(L, pc0, stk, a, e, x)} @ vm_state",
               "[vm_mem L (St pc0 stk a e x h)]", "{0 < n}", "{0 ≤ t < 256}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::returns("{WPtr b} @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)]",
              "{collect (a :: e :: stk) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) n t]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))]")]]
value caml_alloc_shr(mlsize_t wosize, tag_t tag);

/* Trusted specification of caml_initialize: first write of a field of a
   block allocated with caml_alloc_shr. */
[[rc::parameters("L : vmlay", "l : loc", "w : word")]]
[[rc::args("l @ &own<uninit<{value_ly}>>", "w @ vmword<L>")]]
[[rc::ensures("own l : w @ vmword<L>")]]
void caml_initialize(value *fp, value val);

/* The check_stack block of rocq_interprete (rocq_interp.c:589-627, OCaml
   4.14 branch): CHECK_STACK(0), which may reallocate the VM stack, then
   caml_process_pending_actions_exn between Setup_for_gc/Restore_after_gc.
   Trusted: the logical state is unchanged up to a collection, its layout
   (stack and block addresses) may change; the stack does not shrink. An OCaml exception raised by a signal handler
   (Handle_potential_exception) is not modelled. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::exists("L2 : vmlay", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 stk a e x h2)]", "{collect (a :: e :: stk) h h2}",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}")]]
void rocq_check_stack(struct vm_state *s);

/* rocq_memory.h:40 */
extern value * rocq_sp;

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
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_acc.")]]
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
              "{gc_step (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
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
              "{gc_step (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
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
              "{gc_step (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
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
              "{gc_step (St pc0 stk a e x h) (St pc0 stk a e x h2)}",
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


/* ---- Handlers with trusted specifications ([[rc::trust_me]]) ---- */

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e, x)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e x h2)]", "{vl_prog L2 = vl_prog L}",
              "{handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)}")]]
[[rc::trust_me]]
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
          /* ORIG: for (i = 1; i < wosize; i++) Field(block, i) = *sp++; */
          for (i = 1; i < wosize; i++) { Field(block, i) = *sp; sp++; }
          accu = block;
        } else {
          block = caml_alloc_shr(wosize, tag);
          caml_initialize(&Field(block, 0), accu);
          /* ORIG: for (i = 1; i < wosize; i++) caml_initialize(&Field(block, i), *sp++); */
          for (i = 1; i < wosize; i++) { caml_initialize(&Field(block, i), *sp); sp++; }
          accu = block;
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 < n ∧\
                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs))}")]]
[[rc::exists("pc2 : Z", "x2 : Z")]]
[[rc::ensures("own p : {(L, pc2, stk, a, a, x2)} @ vm_state",
              "[vm_mem L (St pc2 stk a a x2 h)]",
              "{handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk a a x2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by apply: handler_apply.")]]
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
               "{∃ w1 stk' b tg c fs, stk = w1 :: stk' ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk, a, a, 0)} @ vm_state",
              "[vm_mem L (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)]",
              "{handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k _ _ [_]); [vm_in|..].",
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
               "{∃ w1 w2 stk' b tg c fs, stk = w1 :: w2 :: stk' ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk, a, a, 1)} @ vm_state",
              "[vm_mem L (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)]",
              "{handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k _ _ [_; _]); [vm_in|..].",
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
               "{∃ w1 w2 w3 stk' b tg c fs, stk = w1 :: w2 :: w3 :: stk' ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk, a, a, 2)} @ vm_state",
              "[vm_mem L (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)]",
              "{handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k _ _ [_; _; _]); [vm_in|..].",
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
               "{∃ w1 w2 w3 w4 stk' b tg c fs, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = WPtr b ∧\
                  h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max}",
               "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("pc2 : Z")]]
[[rc::ensures("own p : {(L, pc2, take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk, a, a, 3)} @ vm_state",
              "[vm_mem L (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)]",
              "{handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_arith.",
              "all: try by apply: (handler_apply_k _ _ [_; _; _; _]); [vm_in|..].",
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

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧\
                  (0 < x → ∃ b tg c fs, a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs))) ∧\
                  (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest)}")]]
[[rc::exists("n : Z", "pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("{vl_prog L !! Z.to_nat pc0 = Some n}",
              "own p : {(L, pc2, drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk, a, e2, x2)} @ vm_state",
              "[vm_mem L (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)]",
              "{handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)}")]]
[[rc::tactics("all: try by vm_solve.", "all: try by vm_side.",
              "all: try by vm_refine_all; apply: handler_return_extra; first [eassumption | lia].",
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
          pc = LoadRA(sp[0]);
          rocq_env = sp[1];
          rocq_extra_args = Long_val(sp[2]);
          sp += 3;
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]", "{vl_prog L2 = vl_prog L}",
              "{handler (vl_prog L) GRAB (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::trust_me]]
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
          /* ORIG: Rocq_alloc_small(accu, num_args + 3, Closure_tag); */
          accu = rocq_alloc_small(s, num_args + 3, Closure_tag);
          Field(accu, 1) = Val_int(2);
          Field(accu, 2) = rocq_env;
          for (i = 0; i < num_args; i++) Field(accu, i + 3) = sp[i];
          Code_val(accu) = pc - 3; /* Point to the preceding RESTART instr. */
          sp += num_args;
          pc = LoadRA(sp[0]);
          rocq_env = sp[1];
          rocq_extra_args = Long_val(sp[2]);
          sp += 3;
        }
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(3 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]", "{vl_prog L2 = vl_prog L}",
              "{handler (vl_prog L) CLOSURE (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::trust_me]]
void step_CLOSURE(struct vm_state *s) {
        /* ORIG: int nvars = *pc++; */
        int nvars = *pc;
        pc++;
        int i;
        print_instr("CLOSURE");
        print_int(nvars);
        /* ORIG: if (nvars > 0) *--sp = accu; */
        if (nvars > 0) { sp = sp - 1; *sp = accu; }
        /* ORIG: Rocq_alloc_small(accu, 2 + nvars, Closure_tag); */
        accu = rocq_alloc_small(s, 2 + nvars, Closure_tag);
        Field(accu, 1) = Val_int(2);
        Code_val(accu) = pc + *pc;
        pc++;
        for (i = 0; i < nvars; i++) {
          print_lint(sp[i]);
          Field(accu, i + 2) = sp[i];
        }
        sp += nvars;
}

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]", "{vl_prog L2 = vl_prog L}",
              "{handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::trust_me]]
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

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{(2 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state",
              "[vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)]", "{vl_prog L2 = vl_prog L}",
              "{handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)}")]]
[[rc::trust_me]]
void step_ACCUMULATE(struct vm_state *s) {
        mlsize_t i, size, sz;
        print_instr("ACCUMULATE");
        size = Wosize_val(rocq_env);
        sz = size + rocq_extra_args + 1;
        if (sz <= Max_young_wosize) {
          /* ORIG: Rocq_alloc_small(accu, sz, Closure_tag); */
          accu = rocq_alloc_small(s, sz, Closure_tag);
          for (i = 0; i < size; ++i)
            Field(accu, i) = Field(rocq_env, i);
          /* ORIG: for (i = size; i < sz; ++i) Field(accu, i) = *sp++; */
          for (i = size; i < sz; ++i) {
            Field(accu, i) = *sp;
            sp++;
          }
        } else {
          accu = caml_alloc_shr(sz, Closure_tag);
          for (i = 0; i < size; ++i)
            caml_initialize(&Field(accu, i), Field(rocq_env, i));
          /* ORIG: for (i = size; i < sz; ++i) caml_initialize(&Field(accu, i), *sp++); */
          for (i = size; i < sz; ++i) {
            caml_initialize(&Field(accu, i), *sp);
            sp++;
          }
        }
        pc = LoadRA(sp[0]);
        rocq_env = sp[1];
        rocq_extra_args = Long_val(sp[2]);
        sp += 3;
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
