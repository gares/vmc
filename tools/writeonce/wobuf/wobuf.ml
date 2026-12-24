(* The arrays of the write-once monad (module Cells of
   theories/Util/WriteOnceArray.v) as mutable arrays. [push] changes its
   argument and returns it. This is correct because the only user is the monad
   [Writer], whose type is abstract: a program cannot keep an old version. *)

(* Only pointers and immediates are stored. The type is not [Obj.t], so that
   OCaml knows that the array is not an array of unboxed floats. *)
type cell = Nil | Cell of cell

type 'a t = { cells : cell array; mutable written : int; default : 'a }

(* [opaque_identity]: if flambda sees that [x] is a float, it refuses to
   store it in an array of [cell]. *)
let to_cell (x : 'a) : cell = Obj.magic (Sys.opaque_identity x)

(* On 64 bits an [Uint63.t] is an OCaml [int]. *)
let int_of (n : Uint63.t) : int = Obj.magic n

let make n (d : 'a) : 'a t =
  let n = if Uint63.le n Parray.max_length then n else Parray.max_length in
  { cells = Array.make (int_of n) Nil; written = 0; default = d }

let push (b : 'a t) (x : 'a) : 'a t =
  let n = b.written in
  if n < Array.length b.cells then begin
    Array.unsafe_set b.cells n (to_cell x);
    b.written <- n + 1
  end;
  b

(* The array is returned too, so that the extracted code cannot do a later
   [push] before the reading. *)
let length (b : 'a t) = (Uint63.of_int b.written, b)

let read (b : 'a t) i : 'a option * 'a t =
  let o =
    if Uint63.lt i (Uint63.of_int b.written)
    then Some (Obj.magic (Array.unsafe_get b.cells (int_of i))) else None in
  (o, b)

(* [Array.sub] is the copy; [unsafe_of_obj] does not copy again. *)
let to_array (b : 'a t) : 'a Parray.t =
  Parray.unsafe_of_obj (Obj.repr (Array.sub b.cells 0 b.written)) b.default
