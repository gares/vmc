/* Forcing a cofixpoint: the cofixpoint cases of MAKESWITCHBLOCK
   (rocq_interp.c:1282-1313) and PROJ (rocq_interp.c:1157-1183) of
   rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1), in functions defined in
   vm_force.c, and the handlers step_MAKESWITCHBLOCK and step_PROJ that
   call them, with the default case of MAKESWITCHBLOCK (at the end of this
   file; the default case of PROJ and the parts of the default case of
   MAKESWITCHBLOCK are in vm_ext.c). Specifications of the cofixpoint cases refine
   ModelCofix.handler_z (theories/Repr/ModelCofix.v):
   hz_makeswitchblock_cofix, hz_makeswitchblock_cofixeval, hz_proj_cofix,
   hz_proj_cofixeval. The handlers are here, not in vm_ext.c, so that only
   the proofs of this file depend on the cofixpoint model. */
#ifndef VM_FORCE_H
#define VM_FORCE_H
#include "vm_state.h"

//@rc::import ModelCofix from VMC.Repr

/* The arguments of the forced accumulator accu pushed
   (rocq_interp.c:1293-1297 and 1167-1170): CHECK_STACK(nargs + 1), then
   the nargs = Wosize_val(accu) - 3 fields of accu from 3. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "n : Z")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>", "n @ int<u64>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ bm bl, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧\
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ n = Z.of_nat (length bl.(blk_fields)) - 3}")]]
[[rc::exists("L2 : vmlay")]]
[[rc::ensures("own p : {(L2, pc0, cofix_args h a stk, a, e, x)} @ vm_state",
              "[vm_mem L2 (St pc0 (cofix_args h a stk) a e x h)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length (cofix_args h a stk) + 1 + 256 ≤ vl_cap L2)%nat}", "{truncn n = (length (env_fields h a) - 3)%nat}")]]
[[rc::tactics("all: try by vm_gap_side.", "all: try by force_cofix_side.")]]
void rocq_cofix_push_args(struct vm_state *s, mlsize_t nargs);

/* The return frame of a forced cofixpoint (rocq_interp.c:1284-1292 and
   1160-1166): sp[0] = StoreRA(pc + *pc) after pc++ (MAKESWITCHBLOCK:
   swlbl) or StoreRA(pc - 1) (PROJ: the PROJ instruction), sp[1] = env,
   sp[2] (the matched accumulator am, saved there) = Val_long(extra);
   accu = am, env = Field(atom, 0), the closure of the body. A function of
   its own: the frame words are integers, which the stack array holds as
   words only at the end of a function. */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ sofs ba fa f, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧\
                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max}",
               "{(2 ≤ stack_free L (am :: stk))%nat}")]]
[[rc::exists("sofs : Z", "f : word")]]
[[rc::ensures("{vl_operand L (pc0 + 1) = Some sofs}", "{f = cofix_body h a}",
              "own p : {(L, pc0 + 1, WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk, am, f, x)} @ vm_state",
              "[vm_mem L (St (pc0 + 1) (WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk) am f x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_makeswitchblock_frame(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ ba fa f, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧\
                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max}",
               "{(2 ≤ stack_free L (am :: stk))%nat}")]]
[[rc::exists("f : word")]]
[[rc::ensures("{f = cofix_body h a}",
              "own p : {(L, pc0, WRet (pc0 - 1) :: e :: WInt x :: stk, am, f, x)} @ vm_state",
              "[vm_mem L (St pc0 (WRet (pc0 - 1) :: e :: WInt x :: stk) am f x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_proj_frame(struct vm_state *s);

/* The call of the body of a forced cofixpoint (rocq_interp.c:1293-1302 and
   1167-1174): the arguments of the accumulator accu and accu pushed
   (rocq_cofix_push_args), extra = nargs, pc = Code_val(env), then the stack
   check of APPLY (goto check_stack), a collection. The two functions are
   the same code but for print_lint (MAKESWITCHBLOCK). */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧\
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧\
                  h !! bf = Some bc ∧ ordinary_block bc ∧ bc.(blk_fields) !! truncn k = Some (WCode c)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)} @ vm_state",
              "[vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat}",
              "{closure_code (St pc0 stk a e x h) e = Some pc2}",
              "{collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_makeswitchblock_enter(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧\
                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧\
                  h !! bf = Some bc ∧ ordinary_block bc ∧ bc.(blk_fields) !! truncn k = Some (WCode c)}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)} @ vm_state",
              "[vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat}",
              "{closure_code (St pc0 stk a e x h) e = Some pc2}",
              "{collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_proj_enter(struct vm_state *s);

/* MAKESWITCHBLOCK, forcing a cofixpoint (rocq_interp.c:1282-1303,
   hz_makeswitchblock_cofix), from the state after the push of accu and
   the read of its atom (in step_MAKESWITCHBLOCK): accu is the atom, the
   matched accumulator am on top of the stack, pc at typlbl. Ends with the
   stack check of APPLY (goto check_stack), a collection. */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ sofs bm fm ba fa f bf k bl c, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧\
                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧\
                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧\
                  bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧\
                  0 ≤ x ≤ tagged_max}",
               "{(2 ≤ stack_free L (am :: stk))%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "e2 : word", "x2 : Z", "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, am, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 am e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)}",
              "{collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_makeswitchblock_force(struct vm_state *s);

/* MAKESWITCHBLOCK on an evaluated cofixpoint (rocq_interp.c:1304-1312,
   hz_makeswitchblock_cofixeval), from the same state: accu becomes the
   value of the cofixpoint, the match is retried at swlbl. */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ sofs bm tm fm ba fa r, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧\
                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧\
                  fa !! 1%nat = Some r}")]]
[[rc::exists("pc2 : Z", "r : word")]]
[[rc::ensures("own p : {(L, pc2, stk, r, e, x)} @ vm_state", "[vm_mem L (St pc2 stk r e x h)]",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk r e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_makeswitchblock_cofixeval(struct vm_state *s);

/* PROJ, forcing a cofixpoint (rocq_interp.c:1157-1175, hz_proj_cofix),
   from the state after the push of accu and the read of its atom (in
   rocq_proj_accu): as rocq_makeswitchblock_force, with the PROJ
   instruction (pc - 1) as return address. */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ bm fm ba fa f bf k bl c, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧\
                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧\
                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧\
                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧\
                  bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧\
                  0 ≤ x ≤ tagged_max}",
               "{(2 ≤ stack_free L (am :: stk))%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "e2 : word", "x2 : Z", "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, am, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 am e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)}",
              "{collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_proj_force(struct vm_state *s);

/* PROJ on an evaluated cofixpoint (rocq_interp.c:1176-1181,
   hz_proj_cofixeval), from the same state: accu becomes the value of the
   cofixpoint and PROJ runs again (goto do_proj, here pc back to the
   opcode, c/DISCREPANCIES.md row 185). */
[[rc::parameters("L : vmlay", "pc0 : Z", "am : word", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, am :: stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (am :: stk) a e x h)]",
               "{∃ bm fm ba fa r, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧\
                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧\
                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧\
                  fa !! 1%nat = Some r}")]]
[[rc::exists("r : word")]]
[[rc::ensures("own p : {(L, pc0 - 1, stk, r, e, x)} @ vm_state", "[vm_mem L (St (pc0 - 1) stk r e x h)]",
              "{∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St (pc0 - 1) stk r e x h)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_side.")]]
void rocq_proj_cofixeval(struct vm_state *s);

/* ---- The handlers with cofixpoint cases ----
   step_MAKESWITCHBLOCK and step_PROJ (with rocq_proj_accu, its case on
   the atom of an accumulator) make the case on the tag of the atom and
   call the functions above, or the default cases
   rocq_makeswitchblock_default (below) and rocq_proj_default (vm_ext.h).
   Their postcondition is a co_run (theories/Repr/ModelCofix.v). The
   default case of MAKESWITCHBLOCK is here too: its proof uses the
   automation of the case split (theories/Repr/RulesCoStep.v); it calls
   the stack saving and the allocations of vm_ext.h. */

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
                  vl_operand L pc0 = Some tofs ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                  vl_operand L (pc0 + 2) = Some annot ∧ vl_operand L (pc0 + 3) = Some sz ∧\
                  0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧\
                  0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                  am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧ fm !! 2%nat = Some (WPtr bat) ∧ aw = WPtr bat ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧\
                  ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ gbl.(blk_fields) !! truncn annot = Some an ∧\
                  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                     (saved_ofs f1 + truncn sz ≤ length stk)%nat)}",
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
   (rocq_makeswitchblock_force, above), an evaluated cofixpoint
   (rocq_makeswitchblock_cofixeval) or the default case
   (rocq_makeswitchblock_default, above). What each case
   needs is stated under its tag. The step is a co_run
   (theories/Repr/ModelCofix.v): the default case collects before its L3
   step (theories/Repr/ModelSwitch.v, makeswitch_step), forcing a
   cofixpoint after it (the check of APPLY), with a stack that has grown
   and at least 256 free words. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ bm tm fm bat t afs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧ fm !! 2%nat = Some (WPtr bat) ∧\
                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧\
                  (t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →\
                     ∃ tofs sofs annot sz bg gbl an,\
                     vl_operand L pc0 = Some tofs ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                     vl_operand L (pc0 + 2) = Some annot ∧ vl_operand L (pc0 + 3) = Some sz ∧\
                     0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧\
                     0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧\
                     ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ gbl.(blk_fields) !! truncn annot = Some an ∧\
                     (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧\
                        (saved_ofs f1 + truncn sz ≤ length stk)%nat)) ∧\
                  (t = Atom_cofix_tag →\
                     ∃ sofs f bf k bl c, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ tm = Closure_tag ∧ bm ≠ bat ∧\
                     afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧\
                     bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧\
                     0 ≤ x ≤ tagged_max) ∧\
                  (t = Atom_cofixevaluated_tag →\
                     ∃ sofs r, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧\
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
[[rc::tactics("all: try by force_cofix_tag_case_side.")]]
void step_MAKESWITCHBLOCK(struct vm_state *s);

/* PROJ on an accumulator (rocq_interp.c:1155-1199: accu pushed, its atom
   read, the case on the tag of the atom), in a function of its own (code
   unchanged; the cofix cases in rocq_proj_force and rocq_proj_cofixeval,
   above, the default case in rocq_proj_default, vm_ext.c), so that step_PROJ
   makes only the case on Is_accu. A co_run, as step_MAKESWITCHBLOCK. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n bm fm, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧\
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
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by force_cofix_tag_case_side.")]]
void rocq_proj_accu(struct vm_state *s);

/* PROJ: the case on Is_accu(accu) (rocq_interp.c:1154, here rocq_is_accu
   of vm_state.h); not an accumulator: accu = Field(accu, *pc). The cases of
   Model.handler_y (hy_proj, hy_proj_accu) and of ModelCofix.handler_z
   (hz_proj_cofix, hz_proj_cofixeval); proj_pre_co (ModelCofix.v) gives
   what each needs. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "acc : Z", "c0 : loc", "n0 : nat")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "[vm_state_ptr p]",
               "{∃ n b tg fs, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧\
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
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by is_accu_side.",
              "all: try by proj_cofix_side.")]]
void step_PROJ(struct vm_state *s);

#endif
