/* The handlers of the operations on primitive integers of
   rocq/kernel/byterun/rocq_interp.c (Rocq 9.3.1, rocq_interp.c:1423-1750)
   with the macros of rocq_uint63_native.h (64-bit native arithmetic) and
   rocq_values.h; specifications in vm_int63.h. Every rewrite is next to
   its ORIG comment and listed in c/DISCREPANCIES.md. */
#include "vm_state.h"
#include "vm_slice.h"
#include "vm_int63.h"

//@rc::import RulesInt63 from VMC.Repr (for proofs only)
//@rc::import RulesInt63G from VMC.Repr (for proofs only)

/* rocq_values.h:37-41 */
#define rocq_true Val_int(0)
#define rocq_false Val_int(1)
#define rocq_Eq Val_int(0)
#define rocq_Lt Val_int(1)
#define rocq_Gt Val_int(2)

/* The conversions between value and uint64_t of the macros below. C
   converts a negative signed integer to an unsigned type modulo 2^64, and
   an unsigned integer above the signed range to a signed type in an
   implementation-defined way (two's complement in GCC and Clang); Caesium
   leaves both undefined. These two functions compute the same conversions
   on the 63 low bits and the sign bit. */
uint64_t rocq_u64_of_value(value v) {
  if (v >= 0) return (uint64_t)v;
  return (uint64_t)(v & 0x7FFFFFFFFFFFFFFF) + 0x8000000000000000;
}

value rocq_value_of_u64(uint64_t u) {
  if (u <= 0x7FFFFFFFFFFFFFFF) return (value)u;
  return (value)(u & 0x7FFFFFFFFFFFFFFF) - 0x7FFFFFFFFFFFFFFF - 1;
}

/* rocq_uint63_native.h:10-15, 21-73. The conversions (uint64_t) and
   (value) of an integer that the target type does not represent go through
   rocq_u64_of_value and rocq_value_of_u64, the right shifts of a negative
   int64_t (implementation-defined in C, arithmetic in GCC and Clang,
   undefined in Caesium) through Asr64, and Val_long of an integer that is
   not a tagged integer's through Val_long_u64 / Val_long_s64; the macros of
   several statements are blocks instead of do-while(0). */
#define Is_uint63(v) (Is_long(v))

/* ORIG: #define uint63_of_value(val) ((uint64_t)(val) >> 1) */
#define uint63_of_value(val) (rocq_u64_of_value(val) >> 1)
/* ORIG: #define int63_of_value(val) ((int64_t)(val) >> 1) */
#define int63_of_value(val) Long_val((int64_t)(val))

/* The arithmetic shift of the int64_t v by n bits, as Long_val
   (vm_runtime.h). */
#define Asr64(v, n) ((v) >= 0 ? (v) >> (n) : ~(~(v) >> (n)))
/* Val_long(x) (caml/mlvalues.h:75: ((intnat) (((uintnat)(x) << 1)) + 1)) on
   an unsigned x, resp. on a signed x. */
#define Val_long_u64(x) (rocq_value_of_u64((uintnat)(x) << 1) + 1)
#define Val_long_s64(x) (rocq_value_of_u64(rocq_u64_of_value(x) << 1) + 1)

#define uint63_zero() ((value) 1) /* 2*0 + 1 */

#define uint63_eq(x,y) ((x) == (y))
#define Uint63_eq(r,x,y) ((r) = uint63_eq(x,y))
/* ORIG: #define Uint63_eq0(r,x) ((r) = ((x) == (uint64_t)1)) */
#define Uint63_eq0(r,x) ((r) = (rocq_u64_of_value(x) == (uint64_t)1))
/* ORIG: #define Uint63_eqm1(r,x) ((r) = ((x) == (uint64_t)(int64_t)(-1))) */
#define Uint63_eqm1(r,x) ((r) = (rocq_u64_of_value(x) == rocq_u64_of_value((int64_t)(-1))))
/* ORIG: #define uint63_lt(x,y) ((uint64_t) (x) < (uint64_t) (y)) */
#define uint63_lt(x,y) (rocq_u64_of_value(x) < rocq_u64_of_value(y))
#define Uint63_lt(r,x,y) ((r) = uint63_lt(x,y))
/* ORIG: #define uint63_leq(x,y) ((uint64_t) (x) <= (uint64_t) (y)) */
#define uint63_leq(x,y) (rocq_u64_of_value(x) <= rocq_u64_of_value(y))
#define Uint63_leq(r,x,y) ((r) = uint63_leq(x,y))
#define uint63_lts(x,y) ((int64_t) (x) < (int64_t) (y))
#define Uint63_lts(r,x,y) ((r) = uint63_lts(x,y))
#define uint63_les(x,y) ((int64_t) (x) <= (int64_t) (y))
#define Uint63_les(r,x,y) ((r) = uint63_les(x,y))

/* ORIG: #define Uint63_neg(x) (accu = (value)(2 - (uint64_t) x)) */
#define Uint63_neg(x) (accu = rocq_value_of_u64(2 - rocq_u64_of_value(x)))
/* ORIG: #define Uint63_add(x,y) (accu = (value)((uint64_t) (x) + (uint64_t) (y) - 1)) */
#define Uint63_add(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) + rocq_u64_of_value(y) - 1))
/* ORIG: #define Uint63_sub(x,y) (accu = (value)((uint64_t) (x) - (uint64_t) (y) + 1)) */
#define Uint63_sub(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) - rocq_u64_of_value(y) + 1))
/* ORIG: #define Uint63_mul(x,y) (accu = Val_long(uint63_of_value(x) * uint63_of_value(y))) */
#define Uint63_mul(x,y) (accu = Val_long_u64(uint63_of_value(x) * uint63_of_value(y)))
/* ORIG: #define Uint63_div(x,y) (accu = Val_long(uint63_of_value(x) / uint63_of_value(y))) */
#define Uint63_div(x,y) (accu = Val_long_u64(uint63_of_value(x) / uint63_of_value(y)))
/* ORIG: #define Uint63_mod(x,y) (accu = Val_long(uint63_of_value(x) % uint63_of_value(y))) */
#define Uint63_mod(x,y) (accu = Val_long_u64(uint63_of_value(x) % uint63_of_value(y)))
/* ORIG: #define Uint63_divs(x,y) (accu = Val_long(int63_of_value(x) / int63_of_value(y))) */
#define Uint63_divs(x,y) (accu = Val_long_s64(int63_of_value(x) / int63_of_value(y)))
/* ORIG: #define Uint63_mods(x,y) (accu = Val_long(int63_of_value(x) % int63_of_value(y))) */
#define Uint63_mods(x,y) (accu = Val_long_s64(int63_of_value(x) % int63_of_value(y)))

/* ORIG: #define Uint63_lxor(x,y) (accu = (value)(((uint64_t)(x) ^ (uint64_t)(y)) | 1)) */
#define Uint63_lxor(x,y) (accu = rocq_value_of_u64((rocq_u64_of_value(x) ^ rocq_u64_of_value(y)) | 1))
/* ORIG: #define Uint63_lor(x,y) (accu = (value)((uint64_t)(x) | (uint64_t)(y))) */
#define Uint63_lor(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) | rocq_u64_of_value(y)))
/* ORIG: #define Uint63_land(x,y) (accu = (value)((uint64_t)(x) & (uint64_t)(y))) */
#define Uint63_land(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) & rocq_u64_of_value(y)))

/* ORIG: #define Uint63_lsl(x,y) do{ ... value uint63_lsl_y__ = (y); ... if (uint63_lsl_y__ < (uint64_t) 127) ... accu = (value)((((uint64_t)(x)-1) << uint63_of_value(uint63_lsl_y__)) | 1); ... else ... accu = uint63_zero(); ... }while(0) */
#define Uint63_lsl(x,y) { \
  value uint63_lsl_y__ = (y); \
  if (rocq_u64_of_value(uint63_lsl_y__) < (uint64_t) 127) \
    accu = rocq_value_of_u64(((rocq_u64_of_value(x)-1) << uint63_of_value(uint63_lsl_y__)) | 1); \
  else \
    accu = uint63_zero(); \
  }
/* ORIG: #define Uint63_lsr(x,y) do{ ... value uint63_lsl_y__ = (y); ... if (uint63_lsl_y__ < (uint64_t) 127) ... accu = (value)(((uint64_t)(x) >> uint63_of_value(uint63_lsl_y__)) | 1); ... else ... accu = uint63_zero(); ... }while(0) */
#define Uint63_lsr(x,y) { \
  value uint63_lsl_y__ = (y); \
  if (rocq_u64_of_value(uint63_lsl_y__) < (uint64_t) 127) \
    accu = rocq_value_of_u64((rocq_u64_of_value(x) >> uint63_of_value(uint63_lsl_y__)) | 1); \
  else \
    accu = uint63_zero(); \
  }
/* ORIG: #define Uint63_asr(x,y) do{ ... value uint63_asr_x__ = (x); ... value uint63_asr_y__ = (y); ... if (uint63_asr_y__ < (uint64_t) 127) ... accu = (value)(((int64_t)(x) >> uint63_of_value(uint63_asr_y__)) | 1); ... else if ((int64_t)uint63_asr_x__ >= 0 || (int64_t)uint63_asr_y__ < 0) ... accu = uint63_zero(); ... else ... accu = (value)(int64_t)(-1); ... }while(0) */
#define Uint63_asr(x,y) { \
    value uint63_asr_x__ = (x); \
    value uint63_asr_y__ = (y); \
    if (rocq_u64_of_value(uint63_asr_y__) < (uint64_t) 127) \
      accu = (value)(Asr64((int64_t)(x), uint63_of_value(uint63_asr_y__)) | 1); \
    else if ((int64_t)uint63_asr_x__ >= 0 || (int64_t)uint63_asr_y__ < 0) \
      accu = uint63_zero(); \
    else \
      accu = (value)(int64_t)(-1); \
  }

/* CheckPrimArgs and CheckInt2 (rocq_interp.c:224-234): the fallback is the
   function rocq_prim_apply2, after which the handler ends; the macro is
   used as a statement, without do-while(0). */
/* ORIG: #define CheckPrimArgs(cond, apply_lbl) do{ ... if (cond) pc++; ... else{ ... *--sp=accu; ... accu = Field(rocq_global_data, *pc++); ... goto apply_lbl; ... } ... }while(0) */
#define CheckPrimArgs(cond, apply_fn) if (cond) pc++; else { apply_fn(s); return; }
/* ORIG: #define CheckInt2() CheckPrimArgs(Is_uint63(accu) && Is_uint63(sp[0]), apply2) */
#define CheckInt2() CheckPrimArgs(Is_uint63(accu) && Is_uint63(sp[0]), rocq_prim_apply2)

void rocq_prim_apply2(struct vm_state *s) {
      /* ORIG: *--sp=accu; */
      sp = sp - 1;
      *sp = accu;
      /* ORIG: accu = Field(rocq_global_data, *pc++); */
      accu = Field(rocq_global_data, *pc);
      pc++;
      /* ORIG: goto apply_lbl; */
      step_APPLY2(s);
      /* (the check_stack block that apply2 jumps to) */
      rocq_check_stack(s);
}

/* The handlers (rocq_interp.c:1423-1750): CheckInt2(), then the rest of
   the handler in the function rocq_int63_<op>. */

void rocq_int63_add(struct vm_state *s) {
        /* Adds the integer in the accumulator with
           the one ontop of the stack (which is poped)*/
        /* ORIG: Uint63_add(accu, *sp++); */
        Uint63_add(accu, *sp);
        sp++;
}

void step_CHECKADDINT63(struct vm_state *s) {
        print_instr("CHECKADDINT63");
        CheckInt2();
        /* ORIG: Uint63_add(accu, *sp++); Next; */
        rocq_int63_add(s);
}

void rocq_int63_sub(struct vm_state *s) {
        /* returns the subtraction */
        /* ORIG: Uint63_sub(accu, *sp++); */
        Uint63_sub(accu, *sp);
        sp++;
}

void step_CHECKSUBINT63(struct vm_state *s) {
        print_instr("CHECKSUBINT63");
        CheckInt2();
        /* ORIG: Uint63_sub(accu, *sp++); Next; */
        rocq_int63_sub(s);
}

void rocq_int63_mul(struct vm_state *s) {
        /* returns the multiplication */
        /* ORIG: Uint63_mul(accu,*sp++); */
        Uint63_mul(accu,*sp);
        sp++;
}

void step_CHECKMULINT63(struct vm_state *s) {
        print_instr("MULINT63");
        CheckInt2();
        /* ORIG: Uint63_mul(accu,*sp++); Next; */
        rocq_int63_mul(s);
}

void rocq_int63_div(struct vm_state *s) {
        /* spiwack: a priori no need of the NON_STANDARD_DIV_MOD flag
                    since it probably only concerns negative number.
                    needs to be checked at this point */
        int b;
        Uint63_eq0(b, *sp);
        if (b) {
          /* ORIG: accu = *sp++; */
          accu = *sp;
          sp++;
        }
        else {
          /* ORIG: Uint63_div(accu, *sp++); */
          Uint63_div(accu, *sp);
          sp++;
        }
}

void step_CHECKDIVINT63(struct vm_state *s) {
        print_instr("CHEKDIVINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq0(b, *sp); if (b) { accu = *sp++; } else { Uint63_div(accu, *sp++); } Next; */
        rocq_int63_div(s);
}

void rocq_int63_mod(struct vm_state *s) {
        int b;
        Uint63_eq0(b, *sp);
        if (b) {
          sp++;
        }
        else {
          /* ORIG: Uint63_mod(accu,*sp++); */
          Uint63_mod(accu,*sp);
          sp++;
        }
}

void step_CHECKMODINT63(struct vm_state *s) {
        print_instr("CHEKMODINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq0(b, *sp); if (b) { sp++; } else { Uint63_mod(accu,*sp++); } Next; */
        rocq_int63_mod(s);
}

void rocq_int63_divs(struct vm_state *s) {
        int b;
        Uint63_eq0(b, *sp);
        if (b) {
          /* ORIG: accu = *sp++; */
          accu = *sp;
          sp++;
        }
        else {
          Uint63_eqm1(b, *sp);
          if (b) {
            Uint63_neg(accu);
            sp++;
          }
          else {
            /* ORIG: Uint63_divs(accu, *sp++); */
            Uint63_divs(accu, *sp);
            sp++;
          }
        }
}

void step_CHECKDIVSINT63(struct vm_state *s) {
        print_instr("CHEKDIVSINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq0(b, *sp); if (b) { accu = *sp++; } else { Uint63_eqm1(b, *sp); if (b) { Uint63_neg(accu); sp++; } else { Uint63_divs(accu, *sp++); } } Next; */
        rocq_int63_divs(s);
}

void rocq_int63_mods(struct vm_state *s) {
        int b;
        Uint63_eq0(b, *sp);
        if (b) {
          sp++;
        }
        else {
          /* ORIG: Uint63_mods(accu,*sp++); */
          Uint63_mods(accu,*sp);
          sp++;
        }
}

void step_CHECKMODSINT63(struct vm_state *s) {
        print_instr("CHEKMODSINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq0(b, *sp); if (b) { sp++; } else { Uint63_mods(accu,*sp++); } Next; */
        rocq_int63_mods(s);
}

void rocq_int63_lxor(struct vm_state *s) {
        /* ORIG: Uint63_lxor(accu,*sp++); */
        Uint63_lxor(accu,*sp);
        sp++;
}

void step_CHECKLXORINT63(struct vm_state *s) {
        print_instr("CHECKLXORINT63");
        CheckInt2();
        /* ORIG: Uint63_lxor(accu,*sp++); Next; */
        rocq_int63_lxor(s);
}

void rocq_int63_lor(struct vm_state *s) {
        /* ORIG: Uint63_lor(accu,*sp++); */
        Uint63_lor(accu,*sp);
        sp++;
}

void step_CHECKLORINT63(struct vm_state *s) {
        print_instr("CHECKLORINT63");
        CheckInt2();
        /* ORIG: Uint63_lor(accu,*sp++); Next; */
        rocq_int63_lor(s);
}

void rocq_int63_land(struct vm_state *s) {
        /* ORIG: Uint63_land(accu,*sp++); */
        Uint63_land(accu,*sp);
        sp++;
}

void step_CHECKLANDINT63(struct vm_state *s) {
        print_instr("CHECKLANDINT63");
        CheckInt2();
        /* ORIG: Uint63_land(accu,*sp++); Next; */
        rocq_int63_land(s);
}

void rocq_int63_lsl(struct vm_state *s) {
        /* ORIG: Uint63_lsl(accu,*sp++); */
        Uint63_lsl(accu,*sp);
        sp++;
}

void step_CHECKLSLINT63(struct vm_state *s) {
        print_instr("CHECKLSLINT63");
        CheckInt2();
        /* ORIG: Uint63_lsl(accu,*sp++); Next; */
        rocq_int63_lsl(s);
}

void rocq_int63_lsr(struct vm_state *s) {
        /* ORIG: Uint63_lsr(accu,*sp++); */
        Uint63_lsr(accu,*sp);
        sp++;
}

void step_CHECKLSRINT63(struct vm_state *s) {
        print_instr("CHECKLSRINT63");
        CheckInt2();
        /* ORIG: Uint63_lsr(accu,*sp++); Next; */
        rocq_int63_lsr(s);
}

void rocq_int63_asr(struct vm_state *s) {
        /* ORIG: Uint63_asr(accu,*sp++); */
        Uint63_asr(accu,*sp);
        sp++;
}

void step_CHECKASRINT63(struct vm_state *s) {
        print_instr("CHECKASRINT63");
        CheckInt2();
        /* ORIG: Uint63_asr(accu,*sp++); Next; */
        rocq_int63_asr(s);
}

void rocq_int63_eq(struct vm_state *s) {
        int b;
        /* ORIG: Uint63_eq(b, accu, *sp++); */
        Uint63_eq(b, accu, *sp);
        sp++;
        accu = b ? rocq_true : rocq_false;
}

void step_CHECKEQINT63(struct vm_state *s) {
        print_instr("CHECKEQINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq(b, accu, *sp++); accu = b ? rocq_true : rocq_false; Next; */
        rocq_int63_eq(s);
}

void rocq_int63_lt(struct vm_state *s) {
        int b;
        /* ORIG: Uint63_lt(b, accu, *sp++); */
        Uint63_lt(b, accu, *sp);
        sp++;
        accu = b ? rocq_true : rocq_false;
}

void step_CHECKLTINT63(struct vm_state *s) {
        print_instr("CHECKLTINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_lt(b, accu, *sp++); accu = b ? rocq_true : rocq_false; Next; */
        rocq_int63_lt(s);
}

void rocq_int63_le(struct vm_state *s) {
        int b;
        /* ORIG: Uint63_leq(b, accu, *sp++); */
        Uint63_leq(b, accu, *sp);
        sp++;
        accu = b ? rocq_true : rocq_false;
}

void step_CHECKLEINT63(struct vm_state *s) {
        print_instr("CHECKLEINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_leq(b, accu, *sp++); accu = b ? rocq_true : rocq_false; Next; */
        rocq_int63_le(s);
}

void rocq_int63_lts(struct vm_state *s) {
        int b;
        /* ORIG: Uint63_lts(b, accu, *sp++); */
        Uint63_lts(b, accu, *sp);
        sp++;
        accu = b ? rocq_true : rocq_false;
}

void step_CHECKLTSINT63(struct vm_state *s) {
        print_instr("CHECKLTSINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_lts(b, accu, *sp++); accu = b ? rocq_true : rocq_false; Next; */
        rocq_int63_lts(s);
}

void rocq_int63_les(struct vm_state *s) {
        int b;
        /* ORIG: Uint63_les(b, accu, *sp++); */
        Uint63_les(b, accu, *sp);
        sp++;
        accu = b ? rocq_true : rocq_false;
}

void step_CHECKLESINT63(struct vm_state *s) {
        print_instr("CHECKLESINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_les(b, accu, *sp++); accu = b ? rocq_true : rocq_false; Next; */
        rocq_int63_les(s);
}

void rocq_int63_compare(struct vm_state *s) {
        int b;
        Uint63_eq(b, accu, *sp);
        if (b) {
          accu = rocq_Eq;
          sp++;
        }
        else {
          /* ORIG: Uint63_lt(b, accu, *sp++); */
          Uint63_lt(b, accu, *sp);
          sp++;
          accu = b ? rocq_Lt : rocq_Gt;
        }
}

void step_CHECKCOMPAREINT63(struct vm_state *s) {
        print_instr("CHECKCOMPAREINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq(b, accu, *sp); if (b) { accu = rocq_Eq; sp++; } else { Uint63_lt(b, accu, *sp++); accu = b ? rocq_Lt : rocq_Gt; } Next; */
        rocq_int63_compare(s);
}

void rocq_int63_compares(struct vm_state *s) {
        int b;
        Uint63_eq(b, accu, *sp);
        if (b) {
          accu = rocq_Eq;
          sp++;
        }
        else {
          /* ORIG: Uint63_lts(b, accu, *sp++); */
          Uint63_lts(b, accu, *sp);
          sp++;
          accu = b ? rocq_Lt : rocq_Gt;
        }
}

void step_CHECKCOMPARESINT63(struct vm_state *s) {
        print_instr("CHECKCOMPARESINT63");
        CheckInt2();
        /* ORIG: int b; Uint63_eq(b, accu, *sp); if (b) { accu = rocq_Eq; sp++; } else { Uint63_lts(b, accu, *sp++); accu = b ? rocq_Lt : rocq_Gt; } Next; */
        rocq_int63_compares(s);
}

/* The ten other operations: addc, addcarryc, subc, subcarryc, mulc,
   diveucl, div21, addmuldiv, head0, tail0 (rocq_interp.c:1432-1500,
   1543-1620, 1662-1668, 1751-1763), with the functions of
   rocq_uint63_native.h they call. */

/* rocq_values.h:34-36 */
#define rocq_tag_C1 2
#define rocq_tag_C0 1
#define rocq_tag_pair 1

/* rocq_interp.c:240-241 */
/* ORIG: #define AllocCarry(cond) Rocq_alloc_small(accu, 1, (cond)? rocq_tag_C1 : rocq_tag_C0) */
#define AllocCarry(cond) accu = rocq_alloc_small(s, 1, (cond)? rocq_tag_C1 : rocq_tag_C0)
/* ORIG: #define AllocPair() Rocq_alloc_small(accu, 2, rocq_tag_pair) */
#define AllocPair() accu = rocq_alloc_small(s, 2, rocq_tag_pair)

/* rocq_interp.c:252-256 */
/* ORIG: #define Swap_accu_sp do{ ... value swap_accu_sp_tmp__ = accu; ... accu = *sp; ... *sp = swap_accu_sp_tmp__; ... }while(0) */
#define Swap_accu_sp { \
    value swap_accu_sp_tmp__ = accu; \
    accu = *sp; \
    *sp = swap_accu_sp_tmp__; \
  }

/* rocq_uint63_native.h:38, 40 */
/* ORIG: #define Uint63_addcarry(x,y) (accu = (value)((uint64_t) (x) + (uint64_t) (y) + 1)) */
#define Uint63_addcarry(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) + rocq_u64_of_value(y) + 1))
/* ORIG: #define Uint63_subcarry(x,y) (accu = (value)((uint64_t) (x) - (uint64_t) (y) - 1)) */
#define Uint63_subcarry(x,y) (accu = rocq_value_of_u64(rocq_u64_of_value(x) - rocq_u64_of_value(y) - 1))

/* rocq_uint63_native.h:76-83 */
value uint63_addmuldiv(value p, value x, value y) {
  uint64_t shiftby = uint63_of_value(p);
  if (shiftby >= 64) return uint63_zero();
  /* ORIG: uint64_t r = ((uint64_t)x - 1) << shiftby; */
  uint64_t r = (rocq_u64_of_value(x) - 1) << shiftby;
  /* ORIG: r |= ((uint64_t)y >> (63-shiftby)) | 1; */
  r = r | ((rocq_u64_of_value(y) >> (63-shiftby)) | 1);
  /* ORIG: return (value)r; */
  return rocq_value_of_u64(r);
}
#define Uint63_addmuldiv(p, x, y) (accu = uint63_addmuldiv(p, x, y))

/* One step of uint63_head0 (rocq_uint63_native.h:91-96):
   if (!(x & mask)) { x <<= k; r += k; }, on *x; returns r. */
int rocq_head0_step(uint64_t *x, int r, uint64_t mask, int k) {
  if (!(*x & mask)) { *x = *x << k; r = r + k; }
  return r;
}

/* rocq_uint63_native.h:89-98 */
value uint63_head0(uint64_t x) {
  int r = 0;
  /* ORIG: if (!(x & 0xFFFFFFFF00000000)) { x <<= 32; r += 32; } */
  r = rocq_head0_step(&x, r, 0xFFFFFFFF00000000, 32);
  /* ORIG: if (!(x & 0xFFFF000000000000)) { x <<= 16; r += 16; } */
  r = rocq_head0_step(&x, r, 0xFFFF000000000000, 16);
  /* ORIG: if (!(x & 0xFF00000000000000)) { x <<= 8;  r += 8; } */
  r = rocq_head0_step(&x, r, 0xFF00000000000000, 8);
  /* ORIG: if (!(x & 0xF000000000000000)) { x <<= 4;  r += 4; } */
  r = rocq_head0_step(&x, r, 0xF000000000000000, 4);
  /* ORIG: if (!(x & 0xC000000000000000)) { x <<= 2;  r += 2; } */
  r = rocq_head0_step(&x, r, 0xC000000000000000, 2);
  /* ORIG: if (!(x & 0x8000000000000000)) { x <<=1;   r += 1; } */
  r = rocq_head0_step(&x, r, 0x8000000000000000, 1);
  return Val_int(r);
}
/* ORIG: #define Uint63_head0(x) (accu = uint63_head0(x)) */
#define Uint63_head0(x) (accu = uint63_head0(rocq_u64_of_value(x)))

/* One step of uint63_tail0 (rocq_uint63_native.h:104-109):
   if (!(x & mask)) { x >>= k; r += k; }, on *x; returns r. */
int rocq_tail0_step(value *x, int r, value mask, int k) {
  if (!(*x & mask)) { *x = *x >> k; r = r + k; }
  return r;
}

/* rocq_uint63_native.h:101-111 */
value uint63_tail0(value x) {
  int r = 0;
  /* ORIG: x = (uint64_t)x >> 1; */
  x = rocq_u64_of_value(x) >> 1;
  /* ORIG: if (!(x & 0xFFFFFFFF)) { x >>= 32; r += 32; } */
  r = rocq_tail0_step(&x, r, 0xFFFFFFFF, 32);
  /* ORIG: if (!(x & 0x0000FFFF)) { x >>= 16; r += 16; } */
  r = rocq_tail0_step(&x, r, 0x0000FFFF, 16);
  /* ORIG: if (!(x & 0x000000FF)) { x >>= 8;  r += 8; } */
  r = rocq_tail0_step(&x, r, 0x000000FF, 8);
  /* ORIG: if (!(x & 0x0000000F)) { x >>= 4;  r += 4; } */
  r = rocq_tail0_step(&x, r, 0x0000000F, 4);
  /* ORIG: if (!(x & 0x00000003)) { x >>= 2;  r += 2; } */
  r = rocq_tail0_step(&x, r, 0x00000003, 2);
  /* ORIG: if (!(x & 0x00000001)) { x >>=1;   r += 1; } */
  r = rocq_tail0_step(&x, r, 0x00000001, 1);
  return Val_int(r);
}
#define Uint63_tail0(x) (accu = uint63_tail0(x))

/* rocq_uint63_native.h:110-133 */
/* The carry of uint63_mulc (rocq_uint63_native.h:127-128, 130-131):
   lr += l; if (lr < l) { hr++; }, on *lr and *hr. */
void rocq_mulc_carry(uint64_t *lr, uint64_t *hr, uint64_t l) {
  *lr = *lr + l;
  if (*lr < l) { *hr = *hr + 1; }
}

value uint63_mulc(value x, value y, value* h) {
  /* ORIG: x = (uint64_t)x >> 1; */
  x = rocq_u64_of_value(x) >> 1;
  /* ORIG: y = (uint64_t)y >> 1; */
  y = rocq_u64_of_value(y) >> 1;
  uint64_t lx = x & 0xFFFFFFFF;
  uint64_t ly = y & 0xFFFFFFFF;
  uint64_t hx = x >> 32;
  uint64_t hy = y >> 32;
  uint64_t hr = hx * hy;
  uint64_t lr = lx * ly;
  /* ORIG: lx *= hy; */
  lx = lx * hy;
  /* ORIG: ly *= hx; */
  ly = ly * hx;
  /* ORIG: hr += (lx >> 32) + (ly >> 32); */
  hr = hr + ((lx >> 32) + (ly >> 32));
  /* ORIG: lx <<= 32; */
  lx = lx << 32;
  /* ORIG: lr += lx; if (lr < lx) { hr++; } */
  rocq_mulc_carry(&lr, &hr, lx);
  /* ORIG: ly <<= 32; */
  ly = ly << 32;
  /* ORIG: lr += ly; if (lr < ly) { hr++; } */
  rocq_mulc_carry(&lr, &hr, ly);
  hr = (hr << 1) | (lr >> 63);
  /* ORIG: *h = Val_int(hr); */
  *h = Val_long_u64(hr);
  /* ORIG: return Val_int(lr); */
  return Val_long_u64(lr);
}
#define Uint63_mulc(x, y, h) (accu = uint63_mulc(x, y, h))

/* rocq_uint63_native.h:144-171 */
/* precondition: xh < y */
/* outputs r and sets ql to q s.t. x = q * y + r, r < y */
/* One iteration of the loop of uint63_div21_aux (rocq_uint63_native.h:152-155),
   on *nh, *nl and *q. */
void rocq_div21_step(uint64_t *nh, uint64_t *nl, uint64_t *q, uint64_t y) {
  *nl = *nl << 1;
  *nh = (*nh << 1) | (*nl >> 63);
  *q = *q << 1;
  if (*nh >= y) { *q = *q | 1; *nh = *nh - y; }
}

static value uint63_div21_aux(value xh, value xl, value y, value* ql) {
  uint64_t nh = uint63_of_value(xh);
  uint64_t nl = uint63_of_value(xl);
  y = uint63_of_value(y);
  uint64_t q = 0;
  [[rc::exists("i0 : Z", "nh1 : Z", "nl1 : Z", "q1 : Z")]]
  [[rc::inv_vars("i : i0 @ int<i32>", "nh : nh1 @ int<u64>", "nl : nl1 @ int<u64>",
                 "q : q1 @ int<u64>", "y : {uint63_of_value (2 * ny + 1)} @ int<i64>")]]
  [[rc::constraints("{0 ≤ i0 ≤ 63}",
                    "{div21_loop (Z.to_nat (63 - i0)) (uint63_of_value (2 * ny + 1)) nh1 nl1 q1 = \
                        div21_loop 63 (uint63_of_value (2 * ny + 1)) (uint63_of_value (2 * nxh + 1)) (uint63_of_value (2 * nxl + 1)) 0}")]]
  for (int i = 0; i < 63; ++i) {
    // invariants: 0 <= nh < y, nl = (xl*2^i) % 2^64,
    // (q*y + nh) * 2^(63-i) + (xl % 2^(63-i)) = (xh%y) * 2^63 + xl
    /* ORIG: nl <<= 1; nh = (nh << 1) | (nl >> 63); q <<= 1; if (nh >= y) { q |= 1; nh -= y; } */
    rocq_div21_step(&nh, &nl, &q, y);
  }
  /* ORIG: *ql = Val_int(q); */
  *ql = Val_long_u64(q);
  /* ORIG: return Val_int(nh); */
  return Val_long_u64(nh);
}
value uint63_div21(value xh, value xl, value y, value* ql) {
  if (uint63_leq(y, xh)) {
    *ql = Val_int(0);
    return Val_int(0);
  } else {
    return uint63_div21_aux(xh, xl, y, ql);
  }
}
#define Uint63_div21(xh, xl, y, q) (accu = uint63_div21(xh, xl, y, q))

/* CheckInt1 and CheckInt3 (rocq_interp.c:233-236), as CheckInt2 above:
   the fallbacks are rocq_prim_apply1 and rocq_prim_apply3. */
/* ORIG: #define CheckInt1() CheckPrimArgs(Is_uint63(accu), apply1) */
#define CheckInt1() CheckPrimArgs(Is_uint63(accu), rocq_prim_apply1)
/* ORIG: #define CheckInt3() CheckPrimArgs(Is_uint63(accu) && Is_uint63(sp[0]) ... && Is_uint63(sp[1]), apply3) */
#define CheckInt3() CheckPrimArgs(Is_uint63(accu) && Is_uint63(sp[0]) \
                                                  && Is_uint63(sp[1]), rocq_prim_apply3)

void rocq_prim_apply1(struct vm_state *s) {
      /* ORIG: *--sp=accu; */
      sp = sp - 1;
      *sp = accu;
      /* ORIG: accu = Field(rocq_global_data, *pc++); */
      accu = Field(rocq_global_data, *pc);
      pc++;
      /* ORIG: goto apply_lbl; */
      step_APPLY1(s);
      /* (the check_stack block that apply1 jumps to) */
      rocq_check_stack(s);
}

void rocq_prim_apply3(struct vm_state *s) {
      /* ORIG: *--sp=accu; */
      sp = sp - 1;
      *sp = accu;
      /* ORIG: accu = Field(rocq_global_data, *pc++); */
      accu = Field(rocq_global_data, *pc);
      pc++;
      /* ORIG: goto apply_lbl; */
      step_APPLY3(s);
      /* (the check_stack block that apply3 jumps to) */
      rocq_check_stack(s);
}

/* The allocation of the result: AllocCarry(c) and the field from the
   stack; AllocPair() and the fields from the stack. */
void rocq_alloc_carry(struct vm_state *s, int c) {
        AllocCarry(c);
        /* ORIG: Field(accu, 0) = *sp++; */
        Field(accu, 0) = *sp;
        sp++;
}

void rocq_alloc_pair_mulc(struct vm_state *s) {
        AllocPair();
        /* ORIG: Field(accu, 1) = *sp++; */
        Field(accu, 1) = *sp;
        sp++;
        /* ORIG: Field(accu, 0) = *sp++; */
        Field(accu, 0) = *sp;
        sp++;
}

void rocq_alloc_pair_sp(struct vm_state *s) {
        AllocPair();
        Field(accu, 0) = sp[1];
        Field(accu, 1) = sp[0];
        sp += 2;
}

int rocq_int63_addc(struct vm_state *s) {
        /* returns the sum with a carry */
        int c;
        Uint63_add(accu, *sp);
        Uint63_lt(c, accu, *sp);
        Swap_accu_sp;
        return c;
}

void step_CHECKADDCINT63(struct vm_state *s) {
        print_instr("CHECKADDCINT63");
        CheckInt2();
        /* ORIG: int c; Uint63_add(accu, *sp); Uint63_lt(c, accu, *sp); Swap_accu_sp; AllocCarry(c); Field(accu, 0) = *sp++; Next; */
        int c;
        c = rocq_int63_addc(s);
        rocq_alloc_carry(s, c);
}

int rocq_int63_addcarryc(struct vm_state *s) {
        /* returns the sum plus one with a carry */
        int c;
        Uint63_addcarry(accu, *sp);
        Uint63_leq(c, accu, *sp);
        Swap_accu_sp;
        return c;
}

void step_CHECKADDCARRYCINT63(struct vm_state *s) {
        print_instr("ADDCARRYCINT63");
        CheckInt2();
        /* ORIG: int c; Uint63_addcarry(accu, *sp); Uint63_leq(c, accu, *sp); Swap_accu_sp; AllocCarry(c); Field(accu, 0) = *sp++; Next; */
        int c;
        c = rocq_int63_addcarryc(s);
        rocq_alloc_carry(s, c);
}

int rocq_int63_subc(struct vm_state *s) {
        /* returns the subtraction with a carry */
        int c;
        Uint63_lt(c, accu, *sp);
        Uint63_sub(accu, *sp);
        Swap_accu_sp;
        return c;
}

void step_CHECKSUBCINT63(struct vm_state *s) {
        print_instr("SUBCINT63");
        CheckInt2();
        /* ORIG: int c; Uint63_lt(c, accu, *sp); Uint63_sub(accu, *sp); Swap_accu_sp; AllocCarry(c); Field(accu, 0) = *sp++; Next; */
        int c;
        c = rocq_int63_subc(s);
        rocq_alloc_carry(s, c);
}

int rocq_int63_subcarryc(struct vm_state *s) {
        /* returns the subtraction minus one with a carry */
        int c;
        Uint63_leq(c,accu,*sp);
        Uint63_subcarry(accu,*sp);
        Swap_accu_sp;
        return c;
}

void step_CHECKSUBCARRYCINT63(struct vm_state *s) {
        print_instr("SUBCARRYCINT63");
        CheckInt2();
        /* ORIG: int c; Uint63_leq(c,accu,*sp); Uint63_subcarry(accu,*sp); Swap_accu_sp; AllocCarry(c); Field(accu, 0) = *sp++; Next; */
        int c;
        c = rocq_int63_subcarryc(s);
        rocq_alloc_carry(s, c);
}

void rocq_int63_mulc(struct vm_state *s) {
        /* ORIG: Uint63_mulc(accu, *sp, sp); */
        value h;
        Uint63_mulc(accu, *sp, &h);
        *sp = h;
        /* ORIG: *--sp = accu; */
        sp = sp - 1;
        *sp = accu;
}

void step_CHECKMULCINT63(struct vm_state *s) {
        /*returns the multiplication on a pair */
        print_instr("MULCINT63");
        CheckInt2();
        /* ORIG: Uint63_mulc(accu, *sp, sp); *--sp = accu; AllocPair(); Field(accu, 1) = *sp++; Field(accu, 0) = *sp++; Next; */
        rocq_int63_mulc(s);
        rocq_alloc_pair_mulc(s);
}

/* The values of Uint63_div(x, y) and Uint63_mod(x, y) (rocq_uint63_native.h,
   above), for rocq_int63_diveucl_c. */
value rocq_uint63_div(value x, value y) {
  return Val_long_u64(uint63_of_value(x) / uint63_of_value(y));
}

value rocq_uint63_mod(value x, value y) {
  return Val_long_u64(uint63_of_value(x) % uint63_of_value(y));
}

void rocq_int63_diveucl_c(struct vm_state *s) {
          /* ORIG: *--sp = accu; */
          sp = sp - 1;
          *sp = accu;
          /* ORIG: Uint63_div(sp[0],sp[1]); */
          accu = rocq_uint63_div(sp[0], sp[1]);
          Swap_accu_sp;
          /* ORIG: Uint63_mod(accu,sp[1]); */
          accu = rocq_uint63_mod(accu, sp[1]);
          sp[1] = sp[0];
          /* ORIG: Swap_accu_sp; */
          { value swap_accu_sp_tmp2__ = accu; accu = *sp; *sp = swap_accu_sp_tmp2__; }
}

int rocq_int63_diveucl_test(struct vm_state *s) {
          int b;
          Uint63_eq0(b, *sp);
          return b;
}

/* The division by zero: the pair (*sp, accu) from the stack. */
void rocq_int63_diveucl_0(struct vm_state *s) {
          /* ORIG: Rocq_alloc_small(block, 2, rocq_tag_pair); Field(block, 0) = *sp++; Field(block, 1) = accu; accu = block; */
          sp = sp - 1;
          *sp = accu;
}

void step_CHECKDIVEUCLINT63(struct vm_state *s) {
        print_instr("DIVEUCLINT63");
        CheckInt2();
        /* spiwack: a priori no need of the NON_STANDARD_DIV_MOD flag
                    since it probably only concerns negative number.
                    needs to be checked at this point */
        /* ORIG: int b; Uint63_eq0(b, *sp); */
        int b;
        b = rocq_int63_diveucl_test(s);
        if (b) {
          /* ORIG: value block; Rocq_alloc_small(block, 2, rocq_tag_pair); Field(block, 0) = *sp++; Field(block, 1) = accu; accu = block; */
          rocq_int63_diveucl_0(s);
        }
        else {
          /* ORIG: *--sp = accu; Uint63_div(sp[0],sp[1]); Swap_accu_sp; Uint63_mod(accu,sp[1]); sp[1] = sp[0]; Swap_accu_sp; */
          rocq_int63_diveucl_c(s);
        }
        /* The allocation of both branches (that of the division is
           AllocPair(); Field(accu, 0) = sp[1]; Field(accu, 1) = sp[0]; sp += 2;). */
        rocq_alloc_pair_sp(s);
}

void rocq_int63_div21(struct vm_state *s) {
        /* ORIG: Uint63_div21(accu, sp[0], sp[1], &(sp[1])); */
        value ql;
        Uint63_div21(accu, sp[0], sp[1], &ql);
        sp[1] = ql;
        Swap_accu_sp;
}

void step_CHECKDIV21INT63(struct vm_state *s) {
        print_instr("DIV21INT63");
        CheckInt3();
        /* ORIG: Uint63_div21(accu, sp[0], sp[1], &(sp[1])); Swap_accu_sp; AllocPair(); Field(accu, 0) = sp[1]; Field(accu, 1) = sp[0]; sp += 2; Next; */
        rocq_int63_div21(s);
        rocq_alloc_pair_sp(s);
}

void rocq_int63_addmuldiv(struct vm_state *s) {
        Uint63_addmuldiv(accu,sp[0],sp[1]);
        sp += 2;
}

void step_CHECKADDMULDIVINT63(struct vm_state *s) {
        print_instr("CHECKADDMULDIVINT63");
        CheckInt3();
        /* ORIG: Uint63_addmuldiv(accu,sp[0],sp[1]); sp += 2; Next; */
        rocq_int63_addmuldiv(s);
}

void rocq_int63_head0(struct vm_state *s) {
        Uint63_head0(accu);
}

void step_CHECKHEAD0INT63(struct vm_state *s) {
        print_instr("CHECKHEAD0INT63");
        CheckInt1();
        /* ORIG: Uint63_head0(accu); Next; */
        rocq_int63_head0(s);
}

void rocq_int63_tail0(struct vm_state *s) {
        Uint63_tail0(accu);
}

void step_CHECKTAIL0INT63(struct vm_state *s) {
        print_instr("CHECKTAIL0INT63");
        CheckInt1();
        /* ORIG: Uint63_tail0(accu); Next; */
        rocq_int63_tail0(s);
}
