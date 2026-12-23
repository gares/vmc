/* The tag of a block, for tools/vmconv/vmcheap.ml: Tag_val, without the
   check of OCaml 4.14's Obj.tag (caml_obj_tag) that the pointer is in the
   OCaml heap (a lookup in the page table, half of the time of Rocq's own
   conversion test). vmcheap.ml calls it only on blocks of the heap or on
   the static atoms of Rocq, whose header is a valid OCaml header. */
#define CAML_NAME_SPACE
#include <caml/mlvalues.h>

intnat vmcheap_tag(value v) { return Tag_val(v); }
value vmcheap_tag_byte(value v) { return Val_int(Tag_val(v)); }
