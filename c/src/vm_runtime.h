/* Minimal model of the OCaml runtime definitions used by the verified slice
   of the Rocq VM (c/src/vm_*.c).

   RefinedC preprocesses with -nostdinc, so the headers of OCaml (caml/...h) are not
   available: the definitions below are copied from OCaml 4.14.2 (the
   compiler of this opam switch), 64-bit, little endian, no naked pointers
   checker, no profinfo. Every difference from those headers is listed in
   c/DISCREPANCIES.md, category `runtime-model`. */
#ifndef VM_RUNTIME_H
#define VM_RUNTIME_H

#include <stddef.h>
#include <stdint.h>
#include <refinedc.h>

//@rc::import Opcodes from VMC.Machine
//@rc::import Model from VMC.Repr
//@rc::import Types from VMC.Repr
//@rc::import Rules from VMC.Repr (for proofs only)

/* caml/config.h (SIZEOF_PTR == SIZEOF_LONG == 8) */
typedef long intnat;
typedef unsigned long uintnat;

/* caml/mlvalues.h */
typedef intnat value;
typedef uintnat header_t;
typedef uintnat mlsize_t;
typedef unsigned int tag_t;             /* Actually, an unsigned char */
typedef int32_t opcode_t;
typedef opcode_t * code_t;

#define Is_long(x)   (((x) & 1) != 0)
#define Is_block(x)  (((x) & 1) == 0)

#define Val_long(x)     ((intnat) (((uintnat)(x) << 1)) + 1)
/* ORIG: #define Long_val(x)     ((x) >> 1) */
#define Long_val(x)     ((x) >= 0 ? (x) >> 1 : ~(~(x) >> 1))
#define Val_int(x) Val_long(x)
#define Int_val(x) ((int) Long_val(x))

#define Hd_val(val) (((header_t *) (val)) [-1])        /* Also an l-value. */
#define Wosize_hd(hd) ((mlsize_t) ((hd) >> 10))
#define Wosize_val(val) (Wosize_hd (Hd_val (val)))
/* ORIG: #define Tag_val(val) (((unsigned char *) (val)) [-sizeof(value)]) */
#define Tag_val(val) (((unsigned char *) (val)) [-(intnat) sizeof(value)])
#define Field(x, i) (((value *)(x)) [i])           /* Also an l-value. */
#define Code_val(val) (((code_t *) (val)) [0])     /* Also an l-value. */

#define Closure_tag 247
#define Infix_tag 249
#define Abstract_tag 251

#define Val_true Val_int(1)

#define Val_hp(hp) ((value) (((header_t *) (hp)) + 1))
/* ORIG: CAMLextern header_t *caml_atom_table; */
extern header_t *caml_atom_table;
#define Atom(tag) (Val_hp (&(caml_atom_table [(tag)])))

/* caml/config.h */
#define Max_young_wosize 256

/* caml/gc.h */
#define Make_header(wosize, tag, color)                                       \
      (/*CAMLassert ((wosize) <= Max_wosize),*/                               \
       ((header_t) (((header_t) (wosize) << 10)                               \
                    + (color)                                                 \
                    + (tag_t) (tag)))                                         \
      )

#endif /* VM_RUNTIME_H */
