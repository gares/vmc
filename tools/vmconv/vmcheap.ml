(* The representation of the model's words and blocks
   ([VMC.Repr.Model.word] and [block]) in the Rocq build of tools/vmconv:
   tools/extraction/Extract.v extracts both types to [Obj.t], with the
   constructors and match functions of this file. The checker then reads
   the live heap with no copy of a block and no word per field:

   - A word is the OCaml value itself whenever it is one: [WInt n] is the
     immediate [n], [WPtr o] the block [o] (never an [Infix_tag] pointer),
     [WAtom t] the static atom of tag [t] (a block of size 0). [WCode c],
     [WRet c] and [WInfix (o, k)] are boxes [| marker; kind; a; b |]:
     [marker] is a block that only this file holds, so no block of the heap
     has it as its first field. A raw code pointer is never held as an
     OCaml value: the garbage collector must not see it.
   - A block is the heap block itself. Taking it apart ([match_block])
     reads its tag and lists its fields as words, as conv3diff.ml reads
     them (the checker reads the blocks of plain tags field by field
     instead, with [block_field]): the fields of a closure before its environment are code
     pointers ([WCode], every third field) and info words or [Infix]
     headers ([WInt]); the field of a bytecode wrapper ([Abstract_tag])
     is a code pointer; the fields of other unscanned blocks (strings,
     floats) are not read by the checker and are [WInt 0].

   These functions are trusted, as the other mappings of the extraction. *)

(* The tag of a block (vmcheap_stubs.c): [Obj.tag] without its check that
   the pointer is in the OCaml heap. Called only on blocks of the heap or
   on Rocq's static atoms. *)
external tag : Obj.t -> (int [@untagged]) = "vmcheap_tag_byte" "vmcheap_tag" [@@noalloc]

let marker : Obj.t = Obj.repr (ref "vmcheap")

let box kind a b =
  let x = Obj.new_block 0 4 in
  Obj.set_field x 0 marker; Obj.set_field x 1 (Obj.repr kind);
  Obj.set_field x 2 a; Obj.set_field x 3 b; x

let is_box (w : Obj.t) = Obj.is_block w && Obj.size w = 4 && Obj.field w 0 == marker && tag w = 0
[@@inline always]

(* Words *)

let wint (n : int) : Obj.t = Obj.repr n
let wptr (o : Obj.t) : Obj.t = o
let watom (t : int) : Obj.t = Obj.new_block t 0   (* the static Atom(t) *)
let wcode (c : int) : Obj.t = box 0 (Obj.repr c) (Obj.repr 0)
let wret (c : int) : Obj.t = box 1 (Obj.repr c) (Obj.repr 0)
let winfix ((o : Obj.t), (k : int)) : Obj.t = box 2 o (Obj.repr k)

let match_word fint fptr fatom fcode fret finfix (w : Obj.t) =
  if Obj.is_int w then fint (Obj.obj w : int)
  else if Obj.size w = 0 then fatom (tag w)
  else if is_box w then
    match (Obj.obj (Obj.field w 1) : int) with
    | 0 -> fcode (Obj.obj (Obj.field w 2) : int)
    | 1 -> fret (Obj.obj (Obj.field w 2) : int)
    | _ -> finfix (Obj.field w 2) (Obj.obj (Obj.field w 3) : int)
  else fptr w
[@@inline always]

(* The word of a value of the heap: itself, but for an inner pointer. *)
let word_of_obj (o : Obj.t) : Obj.t =
  if Obj.is_block o && Obj.size o > 0 && tag o = Obj.infix_tag then
    let off = Obj.size o in
    winfix (Obj.add_offset o (Int32.of_int (- off * 8)), off)
  else o
[@@inline always]

(* A code address as a model code index: OCaml's opcode_t is int32_t. *)
let code_index (addr : nativeint) : int =
  if Nativeint.rem addr 4n <> 0n then failwith "vmcheap: misaligned code pointer";
  Nativeint.to_int (Nativeint.div addr 4n)

let int_word (r : nativeint) : Obj.t = Obj.repr (Nativeint.to_int (Nativeint.shift_right r 1))

(* Blocks *)

let rec values_from (o : Obj.t) i acc =
  if i < 0 then acc else values_from o (i - 1) (word_of_obj (Obj.field o i) :: acc)

let rec closure_from (o : Obj.t) startenv i acc =
  if i < 0 then acc
  else
    let w =
      if i >= startenv then word_of_obj (Obj.field o i)
      else if i mod 3 = 0 then wcode (code_index (Obj.raw_field o i))
      else int_word (Obj.raw_field o i) in
    closure_from o startenv (i - 1) (w :: acc)

let rec raw_from (o : Obj.t) i acc =
  if i < 0 then acc
  else
    let r = Obj.raw_field o i in
    raw_from o (i - 1) ((if Nativeint.logand r 1n = 0n then wcode (code_index r) else int_word r) :: acc)

let rec zeros n acc = if n <= 0 then acc else zeros (n - 1) (Obj.repr 0 :: acc)

let fields tag (o : Obj.t) : Obj.t list =
  let size = Obj.size o in
  if tag = Obj.closure_tag then begin
    let info = Obj.raw_field o 1 in
    let startenv =
      Nativeint.to_int (Nativeint.shift_right_logical (Nativeint.shift_left info 8) 9) in
    closure_from o startenv (size - 1) []
  end
  else if tag = Obj.abstract_tag then raw_from o (size - 1) []
  else if tag >= Obj.no_scan_tag then zeros size []
  else values_from o (size - 1) []

(* The tag, the number of fields and the field [i] of a block
   ([ConvL3Check.block_tag], [block_size], [block_field]), read in place:
   the same as [match_block] lists them, with [WInt 0] past the end. *)
let block_tag (o : Obj.t) : int = tag o
let block_size (o : Obj.t) : int = Obj.size o
let block_field (o : Obj.t) (i : int) : Obj.t =
  if i < 0 || i >= Obj.size o then Obj.repr 0
  else
    let t = tag o in
    if t = Obj.closure_tag || t = Obj.abstract_tag || t >= Obj.no_scan_tag
    then List.nth (fields t o) i
    else word_of_obj (Obj.field o i)

(* The checker never builds a block: it reads the ones of the heap. *)
let mk_block (_ : int) (_ : Obj.t list) : Obj.t = failwith "vmcheap: the checker builds a block"

let match_block f (o : Obj.t) = let t = tag o in f t (fields t o)
[@@inline always]
