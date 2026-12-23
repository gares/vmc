(* Compares the mutable arrays with the extracted proved implementation, on
   random sequences of operations. [versioned] is tested on trees of
   versions (pushes on old versions included), [linear] on linear uses. *)

module V = Wo_versioned.Wobuf
module L = Wo_linear.Wobuf
module P = Wo_pure.WriteOnce

let i = Uint63.of_int
let fail fmt = Printf.ksprintf failwith fmt

type 'b ops = {
  length : 'b -> Uint63.t; capacity : 'b -> Uint63.t; default : 'b -> int;
  get : 'b -> Uint63.t -> int; to_array : 'b -> int Parray.t }

let v = { length = V.length; capacity = V.capacity; default = V.default; get = V.get; to_array = V.to_array }
let l = { length = L.length; capacity = L.capacity; default = L.default; get = L.get; to_array = L.to_array }

let same what o (p : int P.t) b =
  let eq name x y = if x <> y then fail "%s: %s differs" what name in
  eq "length" (P.length p) (o.length b);
  eq "capacity" (P.capacity p) (o.capacity b);
  eq "default" (P.default p) (o.default b);
  let n = snd (Uint63.to_int2 (P.length p)) in
  for k = 0 to n - 1 do eq "get" (P.get p (i k)) (o.get b (i k)) done;
  eq "to_array" (Parray.to_array (P.to_array p)) (Parray.to_array (o.to_array b))

let () =
  Random.init 42;
  let forks = ref 0 and full = ref 0 in
  for _ = 1 to 3000 do
    let cap = Random.int 12 in
    (* versions.(k): the k-th version made, in both implementations *)
    let versions = ref [| (P.make (i cap) (-1), V.make (i cap) (-1)) |] in
    for _ = 1 to 25 do
      let n = Array.length !versions in
      let k = if Random.bool () then n - 1 else Random.int n in
      let x = Random.int 1000 in
      let p, b = !versions.(k) in
      if k < n - 1 then incr forks;
      if P.length p = P.capacity p then incr full;
      versions := Array.append !versions [| (P.push p x, V.push b x) |]
    done;
    (* after all the pushes: no version was damaged by the others *)
    Array.iter (fun (p, b) -> same "versioned" v p b) !versions;
    let p = ref (P.make (i cap) (-1)) and b = ref (L.make (i cap) (-1)) in
    for _ = 1 to Random.int 20 do
      let x = Random.int 1000 in
      p := P.push !p x; b := L.push !b x; same "linear" l !p !b
    done
  done;
  (* sizes over the maximum, and floats (never stored unboxed) *)
  let huge = Uint63.sub (i 0) (i 1) in
  assert (P.capacity (P.make huge 0) = V.capacity (V.make huge 0));
  assert (P.capacity (P.make huge 0) = L.capacity (L.make huge 0));
  let f = V.push (V.push (V.make (i 3) 0.5) 1.5) 2.5 in
  assert (V.get f (i 1) = 2.5 && Parray.get (V.to_array f) (i 0) = 1.5 && Parray.get (V.to_array f) (i 2) = 0.5);
  let f = L.push (L.push (L.make (i 3) 0.5) 1.5) 2.5 in
  assert (L.get f (i 1) = 2.5 && Parray.get (L.to_array f) (i 0) = 1.5 && Parray.get (L.to_array f) (i 2) = 0.5);
  Printf.printf "same results (%d pushes on old versions, %d on full arrays)\n" !forks !full
