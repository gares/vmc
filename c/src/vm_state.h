/* The machine state of the verified interpreter (c/src/vm_*.c):
   the registers of rocq_interprete as a struct, the register macros, and
   the OCaml runtime functions used by the handlers with their trusted
   specifications. Shared by the C files so that they agree on them. */
#ifndef VM_STATE_H
#define VM_STATE_H
#include "vm_runtime.h"
//@rc::import ModelSlice from VMC.Repr
//@rc::import StatePtr from VMC.Repr
//@rc::import RulesSlice from VMC.Repr (for proofs only)
//@rc::import ModelClosure from VMC.Repr
/* ModelFix: grabrec_arg, in the specification of rocq_is_accu. */
//@rc::import ModelFix from VMC.Repr
//@rc::import ModelInst from VMC.Repr
//@rc::import ArrOps from VMC.Spec
//@rc::import ModelParray from VMC.Repr
//@rc::import RulesClosure from VMC.Repr (for proofs only)
//@rc::import RulesStack from VMC.Repr (for proofs only)
//@rc::import RulesFix from VMC.Repr (for proofs only)

/* rocq_interp.c:91-99 (_ROCQ_DEBUG_ undefined) */
#define print_instr(s)
#define print_int(i)
#define print_lint(i)

/* The machine registers of rocq_interprete (rocq_interp.c:293-303), and
   its arguments rocq_global_data and rocq_atom_tbl (rocq_interp.c:288), GC
   roots (CAMLparam2, rocq_interp.c:291): their words are ir_gdata (vl_gdp L)
   and ir_atoms (vl_gdp L), fixed for a run. */
struct [[rc::refined_by("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                        "x : Z")]]
       [[rc::constraints("{code_wf L}", "{vm_aligned L}")]]
vm_state {
  [[rc::field("a @ vmword<L>")]]
  value accu;
  [[rc::field("e @ vmword<L>")]]
  value env;
  [[rc::field("{ir_gdata (vl_gdp L)} @ vmword<L>")]]
  value global_data;
  [[rc::field("{ir_atoms (vl_gdp L)} @ vmword<L>")]]
  value atom_tbl;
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
#define rocq_global_data (s->global_data)
#define rocq_atom_tbl (s->atom_tbl)

/* Trusted specification of the allocation in the minor heap, replacing the
   macro Rocq_alloc_small(result, wosize, tag) (rocq_interp.c:118-129):
   Setup_for_gc (accu and env pushed on the VM stack, rocq_sp = sp),
   Alloc_small (which may run a minor collection), Restore_after_gc.

   Non-moving model with a GC-agnostic interface: the registers, the stack
   and the heap are restated under a new address map A, about which the
   caller learns nothing else; the heap h2 is what the collector keeps of h
   (Model.collect: the blocks reachable from a set containing the roots:
   accu, env, the VM stack and rocq_global_data and rocq_atom_tbl, the
   CAMLparam roots, as in Model.gc_step_full). The new layout is aligned (vm_aligned, a constraint
   of the struct): OCaml's blocks are word-aligned. A value held in a C local across the call is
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
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) n t]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (truncn n))]")]]
value rocq_alloc_small(struct vm_state *s, mlsize_t wosize, tag_t tag);

/* Trusted specification of the body of SUBSTINSTANCE around its OCaml
   call (rocq_interp.c:1408-1411): Setup_for_caml_call (env pushed on the VM
   stack, rocq_sp = sp), rocq_subst_instance(accu, tosubst) (rocq_interp.c:
   275-283: caml_callback2_exn of the OCaml UVars.subst_instance_instance,
   uVars.ml:246-250), Restore_after_caml_call, Handle_potential_exception.

   Trusted: the OCaml function reads the instances accu and tosubst
   (Repr/ModelInst.v: inst_words; no qualities) and the data field of the
   levels of tosubst (wsubst_levels: Level.var_index); it may allocate and
   run collections, whose roots are those of Model.gc_step_full (its two
   arguments are accu, a root, and a field of rocq_global_data; env is on
   the VM stack), as for rocq_alloc_small (same rooting discipline: the
   layout changes to vmlay_set_addr L A); it returns tosubst itself when no
   level changes (Array.Smart.map, physical equality of the level words),
   otherwise a fresh pair block [quality array of tosubst; fresh level
   array] (subst_result); it changes no existing block and does not
   re-enter the VM. A variable index out of range raises Invalid_argument:
   the VM does not return (rocq_sp = rocq_stack_high; caml_raise); the
   precondition that the substitution is defined (wsubst_levels = Some lr)
   excludes that case. One stack word must be free for env. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "wu : word")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "wu @ vmword<L>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧\
                  wsubst_levels h li lu = Some lr}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "h1 : {gmap blk block}", "w : word", "h2 : {gmap blk block}")]]
[[rc::returns("w @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h1}",
              "{subst_result h h1 a wu w h2}")]]
value rocq_subst_instance_vm(struct vm_state *s, value tosubst);

/* Trusted specifications of the bodies of CHECKCAMLCALL1, CHECKCAMLCALL2,
   CHECKCAMLCALL2_1 and CHECKCAMLCALL3_1 around their OCaml calls
   (rocq_interp.c:1997-2001, 2013-2017, 2031-2035, 2071-2075):
   Setup_for_caml_call (env pushed on the VM stack, rocq_sp = sp),
   caml_callback_exn(f, accu), caml_callback2_exn(f, accu, arg), resp.
   caml_callback3_exn(f, accu, arg1, arg2), Restore_after_caml_call,
   Handle_potential_exception.

   f is the OCaml closure of an operation on primitive arrays
   (ModelParray.ocaml_prim_word: Vmsymtable.eval_caml_prim, a function of
   Parray), read from rocq_global_data before the call; the arguments are
   accu and the stack words sp[0], sp[1], all GC roots.
   Trusted: the function reads its arguments as ModelParray.arr_words_ok
   describes them; it may allocate and run collections, whose roots are those
   of Model.gc_step_full, as for rocq_subst_instance_vm (same rooting
   discipline: the layout changes to vmlay_set_addr L A); it returns
   ModelParray.arr_call_result: a fresh array handle (make, copy, set in
   range), an element, the default or the length (get, default, length), or
   its argument (set out of range); it changes no existing block and does
   not re-enter the VM. An OCaml exception (Out_of_memory, a signal handler's)
   means that the VM does not return (rocq_sp = rocq_stack_high; caml_raise),
   which this partial specification does not describe. One stack word must
   be free for env. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "wf : word")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "wf @ vmword<L>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_words_ok h op [a]}",
               "{(1 ≤ stack_free L stk)%nat}")]]
[[rc::exists("A : {gmap blk loc}", "h1 : {gmap blk block}", "w : word", "h2 : {gmap blk block}")]]
[[rc::returns("w @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h1}",
              "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_call_result op h1 [a] w h2}")]]
value rocq_caml_call1_vm(struct vm_state *s, value f);

[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "wf : word")]]
[[rc::args("p @ &own<{(L, pc0, y :: rest, a, e, x)} @ vm_state>", "wf @ vmword<L>", "y @ vmword<L>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: rest) a e x h)]",
               "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y]}",
               "{(1 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "h1 : {gmap blk block}", "w : word", "h2 : {gmap blk block}")]]
[[rc::returns("w @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, y :: rest, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (y :: rest) a e x h2)]",
              "{collect (a :: e :: (y :: rest) ++ ir_list (vl_gdp L)) h h1}",
              "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_call_result op h1 [a; y] w h2}")]]
value rocq_caml_call2_vm(struct vm_state *s, value f, value arg);

[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "z : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "wf : word")]]
[[rc::args("p @ &own<{(L, pc0, y :: z :: rest, a, e, x)} @ vm_state>", "wf @ vmword<L>", "y @ vmword<L>",
           "z @ vmword<L>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: z :: rest) a e x h)]",
               "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z]}",
               "{(1 ≤ stack_free L (y :: z :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "h1 : {gmap blk block}", "w : word", "h2 : {gmap blk block}")]]
[[rc::returns("w @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc0, y :: z :: rest, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 (y :: z :: rest) a e x h2)]",
              "{collect (a :: e :: (y :: z :: rest) ++ ir_list (vl_gdp L)) h h1}",
              "{∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_call_result op h1 [a; y; z] w h2}")]]
value rocq_caml_call3_vm(struct vm_state *s, value f, value arg1, value arg2);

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
[[rc::requires("[vm_state_ptr p]", "own p : {(L, pc0, stk, a, e, x)} @ vm_state",
               "[vm_mem L (St pc0 stk a e x h)]", "{0 < n}", "{0 ≤ t < 256}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::returns("{WPtr b} @ vmword<{vmlay_set_addr L A}>")]]
[[rc::ensures("[vm_state_ptr p]", "own p : {(vmlay_set_addr L A, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)]",
              "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}", "{b ∈ dom A}",
              "[block_hdr (addr_of (vmlay_set_addr L A) b) n t]",
              "[addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (truncn n))]")]]
value caml_alloc_shr(mlsize_t wosize, tag_t tag);

/* Trusted specification of caml_initialize: first write of a field of a
   block allocated with caml_alloc_shr. */
[[rc::parameters("L : vmlay", "l : loc", "w : word")]]
[[rc::args("l @ &own<uninit<{value_ly}>>", "w @ vmword<L>")]]
[[rc::ensures("own l : w @ vmword<L>")]]
void caml_initialize(value *fp, value val);

/* Trusted specification of caml_modify (rocq_interp.c:966 and 1145, the
   writes of CLOSURECOFIX and SETFIELD): the write of a field of a block of
   the heap, whatever it held. A plain assignment *fp = val: the
   generational collector is not modelled (theories/Repr/ModelCofix.v).
   In OCaml 4.14 (memory.c) caml_modify stores val and, for a field of the
   major heap, darkens the old value during marking and records the field
   in the remembered set if val is young; it allocates nothing in the OCaml
   heap and runs no collection (a full remembered set only requests a minor
   collection, which runs at a later allocation or signal check, both
   modelled as collections), so the layout is unchanged. */
[[rc::parameters("L : vmlay", "l : loc", "w : word")]]
[[rc::args("l @ &own<uninit<{value_ly}>>", "w @ vmword<L>")]]
[[rc::ensures("own l : w @ vmword<L>")]]
void caml_modify(value *fp, value val);

/* The check_stack block of rocq_interprete (rocq_interp.c:611-643, OCaml
   4.14 branch): CHECK_STACK(0), which may reallocate the VM stack, then
   caml_process_pending_actions_exn between Setup_for_gc/Restore_after_gc.
   Trusted: the logical state is unchanged up to a collection (whose roots
   include rocq_global_data and rocq_atom_tbl), its layout (stack and block addresses) may
   change; the bytecode does not move. CHECK_STACK(0) leaves at least
   Rocq_stack_threshold / sizeof(value) = 256 words free below sp, and the
   stack does not shrink (as for rocq_ensure_stack below).
   An OCaml exception raised by a signal handler
   (Handle_potential_exception) is not modelled. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]")]]
[[rc::exists("L2 : vmlay", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 stk a e x h2)]", "{collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2}",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk + 256 ≤ vl_cap L2)%nat}")]]
void rocq_check_stack(struct vm_state *s);

/* CHECK_STACK(size) (rocq_interp.c:103-109) of ENSURESTACKCAPACITY
   (rocq_interp.c:651) and RESTART (rocq_interp.c:735): if fewer than size
   words (plus the threshold, 256 words) are free below sp, the VM stack is
   reallocated (realloc_rocq_stack: a new array, the words copied, rocq_sp
   and sp moved), which allocates nothing on the OCaml heap. Afterwards at
   least size + 256 words are free. The logical state, heap included, is
   unchanged; the layout (stack address and capacity) may change, the stack
   does not shrink. Trusted, as an interface: the handlers do not own the
   stack globals (rocq_stack_low, rocq_stack_high, rocq_stack_threshold,
   rocq_sp) that CHECK_STACK and realloc_rocq_stack (rocq_memory.c:110-137)
   use; the trusted part is that these globals describe the stack array of
   the layout L (vl_stk L = rocq_stack_low, vl_cap L = rocq_stack_high -
   rocq_stack_low, rocq_stack_threshold = rocq_stack_low + 256), that
   rocq_stat_alloc returns a fresh array (or raises Out_of_memory: no
   return), that memmove copies the used words to the top of the new array,
   and that the collector scans [rocq_sp, rocq_stack_high) of the current
   array. The capacity claim is checked on a model of the C code of
   CHECK_STACK and realloc_rocq_stack (theories/Repr/StackRealloc.v,
   check_stack_cap_spec). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "n @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{0 ≤ n}")]]
[[rc::exists("L2 : vmlay")]]
[[rc::ensures("own p : {(L2, pc0, stk, a, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 stk a e x h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk + truncn n + 256 ≤ vl_cap L2)%nat}")]]
void rocq_ensure_stack(struct vm_state *s, int size);

/* rocq_memory.h:40 */
extern value * rocq_sp;

/* rocq_fix_code.h:22: the code of the accumulators */
extern code_t accumulate;

/* rocq_values.h:19-31 */
#define Default_tag 0
#define ATOM_PROJ_TAG 3
#define ATOM_FIX_TAG 4
#define ATOM_SWITCH_TAG 5
#define ATOM_COFIX_TAG 6
#define ATOM_COFIXEVALUATED_TAG 7
#define Is_tailrec_switch(v) (Field(v,1) == Val_true)

/* rocq_interp.c:220-222 */
/* We should also check "Code_val(v) == accumulate" to be sure,
   but Is_accu is only used in places where closures cannot occur. */
#define Is_accu(v) (Is_block(v) && Tag_val(v) == Closure_tag)

/* Is_accu(v) of GRABREC and PROJ (rocq_interp.c:220-222), in a function of
   its own (the macro unchanged; defined in vm_fix.c), so that the case on
   the word v is made once: the recursive argument of GRABREC, and the
   accumulator of PROJ, are a tagged integer or a block of the heap
   (grabrec_arg, theories/Repr/ModelFix.v). */
[[rc::parameters("L : vmlay", "h : {gmap blk block}", "w : word")]]
[[rc::args("w @ vmword<L>")]]
[[rc::requires("[heap_own L h]", "{grabrec_arg h w}")]]
[[rc::returns("{bool_decide (is_accu_word h w = Some true)} @ boolean<i32>")]]
[[rc::ensures("[heap_own L h]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by is_accu_side.")]]
int rocq_is_accu(value v);

/* The return of RETURN, GRAB, GRABREC (both cases), ACCUMULATE and MAKEACCU
   (rocq_interp.c:723-726, 764-767, 795-798, 837-840, 1271-1274, 1397-1400),
   in a function of its own (code unchanged; defined in vm_slice.c,
   c/DISCREPANCIES.md row 187): pop the return frame [return address | env |
   extra args] into pc, rocq_env and rocq_extra_args. One function, so that
   RefinedC cases on the sign of the extra args (Long_val) once, here, rather
   than once per branch in the proof of each handler's postcondition. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
               "[vl_stk L ◁ₗ array value_ly (stack_tys L stk)]", "{(length stk ≤ vl_cap L)%nat}",
               "{∃ c e' x' rest, stk = WRet c :: e' :: WInt x' :: rest}")]]
[[rc::exists("pc2 : Z", "e2 : word", "x2 : Z")]]
[[rc::ensures("own p : {(L, pc2, drop 3 stk, a, e2, x2)} @ vm_state",
              "[vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)]",
              "[vl_stk L ◁ₗ array value_ly (stack_tys L (drop 3 stk))]",
              "{stk = WRet pc2 :: e2 :: WInt x2 :: drop 3 stk}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by vm_compare_to_inequalities; vm_stack_pop_lia.")]]
void rocq_pop_frame(struct vm_state *s);

#endif /* VM_STATE_H */
