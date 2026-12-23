(* Write-once arrays (theories/Util/WriteOnceArray.v) on a mutable array, for
   linear uses only: [push] changes its argument and returns it. After
   [push b x], [b] must not be used again: its length has changed. Nothing
   checks this, so it is one more thing to trust about the program that is
   extracted. [versioned/wobuf.ml] has no such restriction. *)

(* See versioned/wobuf.ml. *)
type cell = Nil | Cell of cell

type 'a t = { cells : cell array; mutable length : int; default : 'a }

(* [opaque_identity]: if flambda sees that [x] is a float, it refuses to
   store it in an array of [cell]. *)
let to_cell (x : 'a) : cell = Obj.magic (Sys.opaque_identity x)

let int_of (n : Uint63.t) : int = Obj.magic n

let max_length = int_of Parray.max_length

let make n (d : 'a) : 'a t =
  let n = if Uint63.le n Parray.max_length then int_of n else max_length in
  { cells = Array.make n Nil; length = 0; default = d }

let default b = b.default
let capacity b = Uint63.of_int (Array.length b.cells)
let length b = Uint63.of_int b.length

let push (b : 'a t) (x : 'a) : 'a t =
  let n = b.length in
  if n < Array.length b.cells then begin
    Array.unsafe_set b.cells n (to_cell x);
    b.length <- n + 1
  end;
  b

let get (b : 'a t) i : 'a = Obj.magic (Array.unsafe_get b.cells (int_of i))

let to_array (b : 'a t) : 'a Parray.t =
  Parray.unsafe_of_obj (Obj.repr (Array.sub b.cells 0 b.length)) b.default
