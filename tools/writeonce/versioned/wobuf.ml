(* Write-once arrays (theories/Util/WriteOnceArray.v) on a mutable array.

   All the versions of an array share the cells. A version is the cells and
   its own length; the cells below it never change, so every version stays
   readable. [used] counts the cells written by any version: a [push] on a
   version that is not the longest one would write a cell again, so it copies
   the cells first. This implements the specification for every use. *)

(* Only pointers and immediates are stored. The type is not [Obj.t], so that
   OCaml knows that the array is not an array of unboxed floats. *)
type cell = Nil | Cell of cell

type store = { cells : cell array; mutable used : int; default : cell }
type 'a t = { store : store; length : int }

(* [opaque_identity]: if flambda sees that [x] is a float, it refuses to
   store it in an array of [cell]. *)
let to_cell (x : 'a) : cell = Obj.magic (Sys.opaque_identity x)

(* On 64 bits an [Uint63.t] is an OCaml [int]. *)
let int_of (n : Uint63.t) : int = Obj.magic n

let max_length = int_of Parray.max_length

let make n (d : 'a) : 'a t =
  let n = if Uint63.le n Parray.max_length then int_of n else max_length in
  { store = { cells = Array.make n Nil; used = 0; default = to_cell d }; length = 0 }

let default (b : 'a t) : 'a = Obj.magic b.store.default
let capacity b = Uint63.of_int (Array.length b.store.cells)
let length b = Uint63.of_int b.length

let fork b =
  let s = b.store in
  let cells = Array.make (Array.length s.cells) Nil in
  Array.blit s.cells 0 cells 0 b.length;
  { s with cells; used = b.length }

let push (b : 'a t) (x : 'a) : 'a t =
  let n = b.length in
  if n < Array.length b.store.cells then begin
    let s = if n = b.store.used then b.store else fork b in
    Array.unsafe_set s.cells n (to_cell x);
    s.used <- n + 1;
    { store = s; length = n + 1 }
  end else b

(* No test: the extracted code calls it with a proof that [i < length b]. *)
let get (b : 'a t) i : 'a = Obj.magic (Array.unsafe_get b.store.cells (int_of i))

(* [Array.sub] is the copy; [unsafe_of_obj] does not copy again. *)
let to_array (b : 'a t) : 'a Parray.t =
  Parray.unsafe_of_obj (Obj.repr (Array.sub b.store.cells 0 b.length)) (default b)
