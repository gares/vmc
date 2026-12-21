/* The handlers of the operations on primitive integers of
   rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1, 64-bit native
   arithmetic of rocq_uint63_native.h): CHECK<OP>INT63 for the twenty
   operations add, sub, mul, div, mod, divs, mods, lxor, lor, land, lsl,
   lsr, asr, eq, lt, le, lts, les, compare, compares, and the ten others
   (carries, pairs, one or three arguments; below). One function
   step_<OP> each, defined in vm_int63.c with its helper functions; the
   specifications are here so that the dispatch loop (vm_loop.c) and the
   definitions share them.

   Each handler runs CheckInt2() (rocq_interp.c:224-234): on two immediates
   it computes (ModelInt63.hi_int), otherwise it calls the constant of the
   operation as APPLY2 does (ModelInt63.hi_apply), through
   rocq_prim_apply2. The handlers require that neither accu nor sp[0] is a
   return address: the C test Is_long (RulesInt63Spec.c_long) holds for
   them, the model's ModelInt63.is_long does not. */
#ifndef VM_INT63_H
#define VM_INT63_H
#include "vm_state.h"
#include "vm_slice.h"

//@rc::import PrimOps from VMC.Spec
//@rc::import ModelInt63 from VMC.Repr
//@rc::import RulesInt63Spec from VMC.Repr
//@rc::import RulesInt63GSpec from VMC.Repr

/* (uint64_t)v for a value v (two's complement): w64 v. */
[[rc::parameters("z : Z")]]
[[rc::args("z @ int<i64>")]]
[[rc::returns("{w64 z} @ int<u64>")]]
[[rc::ensures("{min_int i64 ≤ z ≤ max_int i64}")]]
[[rc::tactics("all: try by int63_conv_side.")]]
uint64_t rocq_u64_of_value(value v);

/* (value)u for a 64-bit pattern u (two's complement): s64 u. */
[[rc::parameters("u : Z")]]
[[rc::args("u @ int<u64>")]]
[[rc::returns("{s64 u} @ int<i64>")]]
[[rc::tactics("all: try by int63_conv_side.")]]
value rocq_value_of_u64(uint64_t u);

/* The fallback of CheckInt2() (rocq_interp.c:224-231): push accu, load the
   constant of the operation (Field(rocq_global_data, *pc++)), then the code
   at apply2 (step_APPLY2) and the check_stack block it jumps to. */
[[rc::parameters("L : vmlay", "pc0 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y :: rest) a e x h)]", "{apply2_pre (vl_prog L) (vl_gdp L) pc0 h x}",
               "{(4 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk2 + 256 ≤ vl_cap L2)%nat}", "{length stk2 = (length rest + 5)%nat}",
              "{∃ σ', prim_apply2 (vl_prog L) (vl_gdp L) (St pc0 (y :: rest) a e x h) σ' ∧\
                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_apply_side.")]]
void rocq_prim_apply2(struct vm_state *s);

/* rocq_int63_<op>: the part of the handler of <op> after CheckInt2()
   (accu and sp[0] immediates, pc past the operand): the result in accu,
   sp[0] popped (ModelInt63.int63_exec of the operation).
   step_CHECK<OP>INT63: a step of ModelInt63.handler_i, then the
   collections of the stack check of APPLY2 in the fallback
   (RulesInt63Spec.i_run). */

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63add (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63add (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_add(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKADDINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKADDINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63sub (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63sub (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_sub(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKSUBINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKSUBINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63mul (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63mul (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_mul(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMULINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKMULINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63mod (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63mod (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_mod(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMODINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKMODINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63mods (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63mods (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_mods(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMODSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKMODSINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lxor (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lxor (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lxor(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLXORINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLXORINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lor (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lor (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lor(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLORINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLORINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63land (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63land (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_land(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLANDINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLANDINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lsl (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lsl (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lsl(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLSLINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLSLINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lsr (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lsr (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lsr(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLSRINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLSRINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63asr (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63asr (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_asr(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKASRINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKASRINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lt (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lt (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lt(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLTINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLTINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63le (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63le (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_le(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLEINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLEINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63lts (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63lts (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_lts(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLTSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLTSINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63les (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63les (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_les(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLESINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKLESINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63compares (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63compares (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_compares(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKCOMPARESINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKCOMPARESINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63eq (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63eq (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_eq(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKEQINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKEQINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63compare (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63compare (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_compare(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKCOMPAREINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKCOMPAREINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63div (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63div (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_div(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKDIVINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKDIVINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (int63_exec Int63divs (word_int a) (word_int y)), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (int63_exec Int63divs (word_int a) (word_int y))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_body_side.")]]
void rocq_int63_divs(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKDIVSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63_step_side.")]]
void step_CHECKDIVSINT63(struct vm_state *s);

/* The ten other operations: addc, addcarryc, subc, subcarryc, mulc,
   diveucl, div21, addmuldiv, head0, tail0 (ModelInt63.int63_word_g,
   handler_i: hi_int_g, hi_alloc_g, hi_apply_g). The functions of
   rocq_uint63_native.h compute the immediates of the result
   (RulesInt63GSpec.g_imm, g_f0, g_f1 of ModelInt63.int63_exec_g); the
   handlers allocate the block of a carry or a pair (rocq_alloc_carry,
   rocq_alloc_pair_mulc, rocq_alloc_pair_sp: AllocCarry, AllocPair);
   step_CHECK<OP>INT63 is a step of handler_i between collections
   (RulesInt63GSpec.i_run_g). */

/* uint63_addmuldiv(p, x, y) (rocq_uint63_native.h:76-83). */
[[rc::parameters("np : Z", "nx : Z", "ny : Z")]]
[[rc::args("{2 * np + 1} @ int<i64>", "{2 * nx + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>")]]
[[rc::returns("{2 * g_imm (int63_exec_g Int63addMulDiv [np; nx; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
value uint63_addmuldiv(value p, value x, value y);

/* One step of uint63_head0, uint63_tail0 (ModelInt63.head0_step,
   tail0_step), with the bounds of the count. The new word and count are
   existentials, so that the terms do not grow from one step to the next
   in the callers. */
[[rc::parameters("x : Z", "r : Z", "mask : Z", "k : Z", "lx : loc")]]
[[rc::args("lx @ &own<x @ int<u64>>", "r @ int<i32>", "mask @ int<u64>", "k @ int<i32>")]]
[[rc::requires("{0 ≤ k ≤ 32}", "{0 ≤ r}", "{r + k ≤ 64}")]]
[[rc::exists("x2 : Z", "r2 : Z")]]
[[rc::returns("r2 @ int<i32>")]]
[[rc::ensures("own lx : x2 @ int<u64>", "{head0_step mask k (x, r) = (x2, r2)}", "{r ≤ r2 ≤ r + k}")]]
[[rc::tactics("all: try by int63g_step0.")]]
int rocq_head0_step(uint64_t *x, int r, uint64_t mask, int k);

[[rc::parameters("x : Z", "r : Z", "mask : Z", "k : Z", "lx : loc")]]
[[rc::args("lx @ &own<x @ int<i64>>", "r @ int<i32>", "mask @ int<i64>", "k @ int<i32>")]]
[[rc::requires("{0 ≤ x}", "{0 ≤ k ≤ 32}", "{0 ≤ r}", "{r + k ≤ 64}")]]
[[rc::exists("x2 : Z", "r2 : Z")]]
[[rc::returns("r2 @ int<i32>")]]
[[rc::ensures("own lx : x2 @ int<i64>", "{tail0_step mask k (x, r) = (x2, r2)}", "{0 ≤ x2}",
              "{r ≤ r2 ≤ r + k}")]]
[[rc::tactics("all: try by int63g_step0.")]]
int rocq_tail0_step(value *x, int r, value mask, int k);

/* uint63_head0(x) (rocq_uint63_native.h:85-95), on the pattern of an
   immediate. */
[[rc::parameters("n : Z")]]
[[rc::args("{w64 (2 * n + 1)} @ int<u64>")]]
[[rc::returns("{2 * g_imm (int63_exec_g Int63head0 [n]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
value uint63_head0(uint64_t x);

/* uint63_tail0(x) (rocq_uint63_native.h:97-108). */
[[rc::parameters("n : Z")]]
[[rc::args("{2 * n + 1} @ int<i64>")]]
[[rc::returns("{2 * g_imm (int63_exec_g Int63tail0 [n]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
value uint63_tail0(value x);

/* The carry of uint63_mulc: lr += l; if (lr < l) { hr++; } */
[[rc::parameters("lr : Z", "hr : Z", "l : Z", "plr : loc", "phr : loc")]]
[[rc::args("plr @ &own<lr @ int<u64>>", "phr @ &own<hr @ int<u64>>", "l @ int<u64>")]]
[[rc::ensures("own plr : {mulc_carry_lr lr l} @ int<u64>", "own phr : {mulc_carry_hr lr hr l} @ int<u64>")]]
[[rc::tactics("all: try by int63g_helper.")]]
void rocq_mulc_carry(uint64_t *lr, uint64_t *hr, uint64_t l);

/* One iteration of the loop of uint63_div21_aux (ModelInt63.div21_loop). */
[[rc::parameters("nh : Z", "nl : Z", "q : Z", "y : Z", "pnh : loc", "pnl : loc", "pq : loc")]]
[[rc::args("pnh @ &own<nh @ int<u64>>", "pnl @ &own<nl @ int<u64>>", "pq @ &own<q @ int<u64>>", "y @ int<u64>")]]
[[rc::ensures("own pnh : {d21_nh y nh nl} @ int<u64>", "own pnl : {d21_nl nl} @ int<u64>",
              "own pq : {d21_q y nh nl q} @ int<u64>")]]
[[rc::tactics("all: try by int63g_helper.")]]
void rocq_div21_step(uint64_t *nh, uint64_t *nl, uint64_t *q, uint64_t y);

/* uint63_mulc(x, y, h) (rocq_uint63_native.h:110-133): the low half,
   and the high half in *h. */
[[rc::parameters("nx : Z", "ny : Z", "lh : loc")]]
[[rc::args("{2 * nx + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>", "lh @ &own<uninit<{value_ly}>>")]]
[[rc::returns("{2 * g_f1 (int63_exec_g Int63mulc [nx; ny]) + 1} @ int<i64>")]]
[[rc::ensures("own lh : {2 * g_f0 (int63_exec_g Int63mulc [nx; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
value uint63_mulc(value x, value y, value* h);

/* uint63_div21_aux(xh, xl, y, ql) (rocq_uint63_native.h:144-162), when
   xh < y (unsigned): the remainder, and the quotient in *ql. */
[[rc::parameters("nxh : Z", "nxl : Z", "ny : Z", "lq : loc")]]
[[rc::args("{2 * nxh + 1} @ int<i64>", "{2 * nxl + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>",
           "lq @ &own<uninit<{value_ly}>>")]]
[[rc::requires("{w64 (2 * nxh + 1) < w64 (2 * ny + 1)}")]]
[[rc::returns("{2 * g_f1 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1} @ int<i64>")]]
[[rc::ensures("own lq : {2 * g_f0 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
static value uint63_div21_aux(value xh, value xl, value y, value* ql);

/* uint63_div21(xh, xl, y, ql) (rocq_uint63_native.h:163-170). */
[[rc::parameters("nxh : Z", "nxl : Z", "ny : Z", "lq : loc")]]
[[rc::args("{2 * nxh + 1} @ int<i64>", "{2 * nxl + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>",
           "lq @ &own<uninit<{value_ly}>>")]]
[[rc::returns("{2 * g_f1 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1} @ int<i64>")]]
[[rc::ensures("own lq : {2 * g_f0 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_arith.")]]
value uint63_div21(value xh, value xl, value y, value* ql);

/* The fallbacks of CheckInt1() and CheckInt3(), as rocq_prim_apply2. */
[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]", "{apply2_pre (vl_prog L) (vl_gdp L) pc0 h x}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk2 + 256 ≤ vl_cap L2)%nat}", "{length stk2 = (length stk + 4)%nat}",
              "{∃ σ', prim_apply1 (vl_prog L) (vl_gdp L) (St pc0 stk a e x h) σ' ∧\
                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_apply_side.")]]
void rocq_prim_apply1(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "y1 : word", "y2 : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, y1 :: y2 :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 (y1 :: y2 :: rest) a e x h)]", "{apply2_pre (vl_prog L) (vl_gdp L) pc0 h x}",
               "{(4 ≤ stack_free L (y1 :: y2 :: rest))%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk2 + 256 ≤ vl_cap L2)%nat}", "{length stk2 = (length rest + 6)%nat}",
              "{∃ σ', prim_apply3 (vl_prog L) (vl_gdp L) (St pc0 (y1 :: y2 :: rest) a e x h) σ' ∧\
                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_apply_side.")]]
void rocq_prim_apply3(struct vm_state *s);

/* AllocCarry(c); Field(accu, 0) = *sp++; */
[[rc::parameters("L : vmlay", "pc1 : Z", "w : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc", "c : Z")]]
[[rc::args("p @ &own<{(L, pc1, w :: rest, a, e, x)} @ vm_state>", "c @ int<i32>")]]
[[rc::requires("[vm_mem L (St pc1 (w :: rest) a e x h)]", "{(2 ≤ stack_free L (w :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc1, rest, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block (if bool_decide (c ≠ 0) then 2 else 1) [w]]> h2))]",
              "{collect (a :: e :: (w :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by int63g_alloc_side.")]]
void rocq_alloc_carry(struct vm_state *s, int c);

/* AllocPair(); Field(accu, 1) = *sp++; Field(accu, 0) = *sp++; */
[[rc::parameters("L : vmlay", "pc1 : Z", "w1 : word", "w2 : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, w1 :: w2 :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (w1 :: w2 :: rest) a e x h)]", "{(2 ≤ stack_free L (w1 :: w2 :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc1, rest, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block 1 [w2; w1]]> h2))]",
              "{collect (a :: e :: (w1 :: w2 :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by int63g_alloc_side.")]]
void rocq_alloc_pair_mulc(struct vm_state *s);

/* AllocPair(); Field(accu, 0) = sp[1]; Field(accu, 1) = sp[0]; sp += 2; */
[[rc::parameters("L : vmlay", "pc1 : Z", "w1 : word", "w2 : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, w1 :: w2 :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (w1 :: w2 :: rest) a e x h)]", "{(2 ≤ stack_free L (w1 :: w2 :: rest))%nat}")]]
[[rc::exists("A : {gmap blk loc}", "b : blk", "h2 : {gmap blk block}")]]
[[rc::ensures("own p : {(vmlay_set_addr L A, pc1, rest, WPtr b, e, x)} @ vm_state",
              "[vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block 1 [w2; w1]]> h2))]",
              "{collect (a :: e :: (w1 :: w2 :: rest) ++ ir_list (vl_gdp L)) h h2}", "{h2 !! b = None}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by int63g_alloc_side.")]]
void rocq_alloc_pair_sp(struct vm_state *s);

/* Uint63_add(accu, *sp); Uint63_lt(c, accu, *sp); Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::returns("{bool_to_Z (g_tag (int63_exec_g Int63addc [word_int a; word_int y]) =? 2)} @ int<i32>")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f0 (int63_exec_g Int63addc [word_int a; word_int y])) :: rest, y, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63addc [word_int a; word_int y])) :: rest) y e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
int rocq_int63_addc(struct vm_state *s);

/* Uint63_addcarry(accu, *sp); Uint63_leq(c, accu, *sp); Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::returns("{bool_to_Z (g_tag (int63_exec_g Int63addCarryC [word_int a; word_int y]) =? 2)} @ int<i32>")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f0 (int63_exec_g Int63addCarryC [word_int a; word_int y])) :: rest, y, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63addCarryC [word_int a; word_int y])) :: rest) y e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
int rocq_int63_addcarryc(struct vm_state *s);

/* Uint63_lt(c, accu, *sp); Uint63_sub(accu, *sp); Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::returns("{bool_to_Z (g_tag (int63_exec_g Int63subc [word_int a; word_int y]) =? 2)} @ int<i32>")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f0 (int63_exec_g Int63subc [word_int a; word_int y])) :: rest, y, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63subc [word_int a; word_int y])) :: rest) y e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
int rocq_int63_subc(struct vm_state *s);

/* Uint63_leq(c,accu,*sp); Uint63_subcarry(accu,*sp); Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::returns("{bool_to_Z (g_tag (int63_exec_g Int63subCarryC [word_int a; word_int y]) =? 2)} @ int<i32>")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f0 (int63_exec_g Int63subCarryC [word_int a; word_int y])) :: rest, y, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63subCarryC [word_int a; word_int y])) :: rest) y e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
int rocq_int63_subcarryc(struct vm_state *s);

/* Uint63_mulc(accu, *sp, sp); *--sp = accu; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}",
               "{(1 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63mulc [word_int a; word_int y])) :: rest, WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])), e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63mulc [word_int a; word_int y])) :: rest) (WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y]))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_mulc(struct vm_state *s);

/* Uint63_div(x, y) and Uint63_mod(x, y) of CHECKDIVEUCLINT63 as
   functions (y not zero): the quotient and the remainder of the pair. */
[[rc::parameters("nx : Z", "ny : Z")]]
[[rc::args("{2 * nx + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>")]]
[[rc::requires("{w64 (2 * ny + 1) ≠ 1}")]]
[[rc::returns("{2 * g_f0 (int63_exec_g Int63diveucl [nx; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_divmod.")]]
value rocq_uint63_div(value x, value y);

[[rc::parameters("nx : Z", "ny : Z")]]
[[rc::args("{2 * nx + 1} @ int<i64>", "{2 * ny + 1} @ int<i64>")]]
[[rc::requires("{w64 (2 * ny + 1) ≠ 1}")]]
[[rc::returns("{2 * g_f1 (int63_exec_g Int63diveucl [nx; ny]) + 1} @ int<i64>")]]
[[rc::tactics("all: try by int63g_divmod.")]]
value rocq_uint63_mod(value x, value y);

/* The case of CHECKDIVEUCLINT63 when *sp is not zero: *--sp = accu;
   Uint63_div(sp[0],sp[1]); Swap_accu_sp; Uint63_mod(accu,sp[1]);
   sp[1] = sp[0]; Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}",
               "{w64 (2 * word_int y + 1) ≠ 1}", "{(1 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest, WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])), e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest) (WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y]))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_diveucl_c(struct vm_state *s);

/* int b; Uint63_eq0(b, *sp); (the test of CHECKDIVEUCLINT63) */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}")]]
[[rc::returns("{bool_to_Z (bool_decide (w64 (2 * word_int y + 1) = 1))} @ int<i32>")]]
[[rc::ensures("own p : {(L, pc1, y :: rest, a, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (y :: rest) a e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
int rocq_int63_diveucl_test(struct vm_state *s);

/* The division by zero: sp = sp - 1; *sp = accu; (the fields of the pair
   on the stack). */
[[rc::parameters("L : vmlay", "pc1 : Z", "y : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y :: rest) a e x h)]", "{∃ na nb, a = WInt na ∧ y = WInt nb ∧\
                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64}",
               "{w64 (2 * word_int y + 1) = 1}", "{(1 ≤ stack_free L (y :: rest))%nat}")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest, a, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest) a e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_diveucl_0(struct vm_state *s);

/* Uint63_div21(accu, sp[0], sp[1], &(sp[1])); Swap_accu_sp; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y1 : word", "y2 : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y1 :: y2 :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y1 :: y2 :: rest) a e x h)]", "{∃ na n1 n2, a = WInt na ∧ y1 = WInt n1 ∧ y2 = WInt n2 ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧\
                  min_int i64 ≤ 2 * n1 + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * n2 + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, WInt (g_f1 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: WInt (g_f0 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: rest, y1, e, x)} @ vm_state",
              "[vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: WInt (g_f0 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: rest) y1 e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_div21(struct vm_state *s);

/* Uint63_addmuldiv(accu,sp[0],sp[1]); sp += 2; */
[[rc::parameters("L : vmlay", "pc1 : Z", "y1 : word", "y2 : word", "rest : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, y1 :: y2 :: rest, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 (y1 :: y2 :: rest) a e x h)]", "{∃ na n1 n2, a = WInt na ∧ y1 = WInt n1 ∧ y2 = WInt n2 ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧\
                  min_int i64 ≤ 2 * n1 + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * n2 + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, rest, WInt (g_imm (int63_exec_g Int63addMulDiv [word_int a; word_int y1; word_int y2])), e, x)} @ vm_state",
              "[vm_mem L (St pc1 rest (WInt (g_imm (int63_exec_g Int63addMulDiv [word_int a; word_int y1; word_int y2]))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_addmuldiv(struct vm_state *s);

/* Uint63_head0(accu); */
[[rc::parameters("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 stk a e x h)]", "{∃ na, a = WInt na ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, stk, WInt (g_imm (int63_exec_g Int63head0 [word_int a])), e, x)} @ vm_state",
              "[vm_mem L (St pc1 stk (WInt (g_imm (int63_exec_g Int63head0 [word_int a]))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_head0(struct vm_state *s);

/* Uint63_tail0(accu); */
[[rc::parameters("L : vmlay", "pc1 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc1, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc1 stk a e x h)]", "{∃ na, a = WInt na ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64}")]]
[[rc::ensures("own p : {(L, pc1, stk, WInt (g_imm (int63_exec_g Int63tail0 [word_int a])), e, x)} @ vm_state",
              "[vm_mem L (St pc1 stk (WInt (g_imm (int63_exec_g Int63tail0 [word_int a]))) e x h)]")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_body_side.")]]
void rocq_int63_tail0(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKADDCINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDCARRYCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKADDCARRYCINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKSUBCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKSUBCINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKSUBCARRYCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKSUBCARRYCINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKMULCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKMULCINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKDIVEUCLINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKDIVEUCLINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y1 y2 rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y1 :: y2 :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y1 ≠ WRet c) ∧ (∀ c, y2 ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y1 ∧ is_long y2) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKDIV21INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKDIV21INT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n y1 y2 rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y1 :: y2 :: rest ∧\
                  (∀ c, a ≠ WRet c) ∧ (∀ c, y1 ≠ WRet c) ∧ (∀ c, y2 ≠ WRet c) ∧\
                  (¬ (is_long a ∧ is_long y1 ∧ is_long y2) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDMULDIVINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKADDMULDIVINT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ (∀ c, a ≠ WRet c) ∧\
                  (¬ is_long a → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKHEAD0INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKHEAD0INT63(struct vm_state *s);

[[rc::parameters("L : vmlay", "pc0 : Z", "stk : {list word}", "a : word", "e : word",
                 "x : Z", "h : {gmap blk block}", "p : loc")]]
[[rc::args("p @ &own<{(L, pc0, stk, a, e, x)} @ vm_state>")]]
[[rc::requires("[vm_mem L (St pc0 stk a e x h)]",
               "{∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ (∀ c, a ≠ WRet c) ∧\
                  (¬ is_long a → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)}",
               "{(4 ≤ stack_free L stk)%nat}")]]
[[rc::exists("L2 : vmlay", "pc2 : Z", "stk2 : {list word}", "a2 : word", "e2 : word", "x2 : Z",
             "H : {gmap blk block}")]]
[[rc::ensures("own p : {(L2, pc2, stk2, a2, e2, x2)} @ vm_state", "[vm_mem L2 (St pc2 stk2 a2 e2 x2 H)]",
              "{vl_prog L2 = vl_prog L}", "{(vl_cap L ≤ vl_cap L2)%nat}", "{vl_atoms L2 = vl_atoms L}",
              "{vl_code L2 = vl_code L}", "{vl_gdp L2 = vl_gdp L}",
              "{(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat}",
              "{∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKTAIL0INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)}")]]
[[rc::tactics("all: try by vm_stack_lia.", "all: try by vm_normalize_lia.", "all: try by int63g_step_side.")]]
void step_CHECKTAIL0INT63(struct vm_state *s);

#endif /* VM_INT63_H */
