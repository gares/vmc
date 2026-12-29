(* Adapted copy of rocq/kernel/parray.ml, restricted to the six operations
   the VM calls (make, get, default, set, copy, length) and to [reroot].
   Adaptations (each one listed in ../REPORT.md):
   A1. [UArray] (an [Obj.t array] with [Obj.magic]) is replaced by
       [Array] with bounds-checked [get]/[set].
   A2. [Uint63] is replaced by OCaml [int] restricted to [0, 2^63), with
       [le]/[lt] the integer comparisons and [of_int]/[length_to_int] the
       identity.
   The code of each function is otherwise unchanged. *)

let max_array_length32 = 4194303

let max_length = max_array_length32

let length_to_int i = i

let trunc_size n =
  if 0 <= n && n < max_array_length32 then
    length_to_int n
  else max_array_length32

type 'a t = ('a kind) ref
and 'a kind =
  | Array of 'a array * 'a
  | Updated of int * 'a * 'a t

let rec rerootk t k =
  match !t with
  | Array (a, _) -> k a
  | Updated (i, v, p) ->
      let k' a =
        let v' = Array.get a i in
        Array.set a i v;
        t := !p;
        p := Updated (i, v', t);
        k a in
      rerootk p k'

let reroot t = rerootk t (fun a -> a)

let length_int p =
  Array.length (reroot p)

let length p = length_int p

let get p n =
  let t = reroot p in
  let l = Array.length t in
  if 0 <= n && n < l then
    Array.get t (length_to_int n)
  else
    match !p with
    | Array (_, def) -> def
    | Updated (_, _, _) -> assert false

let set p n e =
  let a = reroot p in
  let l = Array.length a in
  if 0 <= n && n < l then begin
    let i = length_to_int n in
    let v' = Array.get a i in
    Array.set a i e;
    let t = ref !p in
    p := Updated (i, v', t);
    t
  end else p

let default p =
  let _ = reroot p in
  match !p with
  | Array (_,def) -> def
  | Updated (_, _, _) -> assert false

let make_int n def =
  ref (Array (Array.make n def, def))

let make n def = make_int (trunc_size n) def

let copy p =
  let _ = reroot p in
  match !p with
  | Array (t, def) -> ref (Array (Array.copy t, def))
  | Updated (_, _, _) -> assert false
