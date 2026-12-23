(* Microbenchmark of the write-once arrays: ns and allocated words per
   element, median of RUNS batches of at least 25 ms. *)

module P = Wo_pure
module V = Wo_versioned.Wo_mut
module L = Wo_linear.Wo_mut

let runs = 7
let batch = 0.025
let i = Uint63.of_int
let keep x = ignore (Sys.opaque_identity x)

let time reps f =
  let t = Unix.gettimeofday () in
  for _ = 1 to reps do keep (f ()) done;
  Unix.gettimeofday () -. t

let measure n f =
  Gc.full_major ();
  let rec calibrate reps =
    let t = time reps f in
    if t >= batch then reps else calibrate (max (reps + 1) (min (reps * 10) (int_of_float (float reps *. 1.3 *. batch /. t))))
  in
  let reps = calibrate 1 in
  let a = Gc.allocated_bytes () in
  let ts = Array.init runs (fun _ -> time reps f) in
  let a = Gc.allocated_bytes () -. a in
  Array.sort compare ts;
  let per t = t /. float reps /. float n *. 1e9 in
  (per ts.(runs / 2), per ts.(0), per ts.(runs - 1), a /. 8. /. float (reps * runs) /. float n)

let table title n rows =
  Printf.printf "\n### %s, n = %d\n\n| | ns/element (min-max) | words/element |\n|---|---|---|\n" title n;
  List.iter (fun (name, f) ->
    let m, lo, hi, a = measure n f in
    Printf.printf "| %s | %.2f (%.2f-%.2f) | %.1f |\n%!" name m lo hi a) rows

(* By hand: a loop on an int array, then a copy. *)
let by_hand n =
  let a = Array.make n 0 in
  for k = 0 to n - 1 do Array.unsafe_set a k k done;
  Array.sub a 0 n

let () =
  let sizes = [ 100; 10_000; 1_000_000 ] in
  List.iter (fun n ->
    let s = i n in
    table "Write integers, then to_array" n [
      "list, reversed", (fun () -> Obj.repr (P.ints_list n));
      "list, reversed, copied to an array", (fun () -> Obj.repr (Array.of_list (P.ints_list n)));
      "PArray.set, no copy", (fun () -> Obj.repr (P.ints_pa n s));
      "WriteOnce, proved (persistent)", (fun () -> Obj.repr (P.ints_wo n s));
      "WriteOnce, versioned", (fun () -> Obj.repr (V.ints_wo n s));
      "WriteOnce, linear", (fun () -> Obj.repr (L.ints_wo n s));
      "WriteOnce, versioned, room for 2n", (fun () -> Obj.repr (V.ints_wo n (i (2 * n))));
      "WriteOnce, linear, room for 2n", (fun () -> Obj.repr (L.ints_wo n (i (2 * n))));
      "OCaml loop by hand, copied", (fun () -> Obj.repr (by_hand n)) ]) sizes;
  List.iter (fun n ->
    let s = i n in
    table "Write allocated elements, then to_array" n [
      "list, reversed", (fun () -> Obj.repr (P.boxed_list n));
      "list, reversed, copied to an array", (fun () -> Obj.repr (Array.of_list (P.boxed_list n)));
      "PArray.set, no copy", (fun () -> Obj.repr (P.boxed_pa n s));
      "WriteOnce, proved (persistent)", (fun () -> Obj.repr (P.boxed_wo n s));
      "WriteOnce, versioned", (fun () -> Obj.repr (V.boxed_wo n s));
      "WriteOnce, linear", (fun () -> Obj.repr (L.boxed_wo n s)) ]) sizes;
  let n = 10_000 in
  let s = i n and z = i 0 in
  let p = P.fill_wo n z (P.WriteOnce.make s z) and pa = P.ints_pa n s in
  let v = V.fill_wo n z (Wo_versioned.Wobuf.make s z) in
  let l = L.fill_wo n z (Wo_linear.Wobuf.make s z) in
  table "Read all the cells" n [
    "PArray.get", (fun () -> Obj.repr (P.sum_pa n z pa z));
    "WriteOnce, proved (persistent)", (fun () -> Obj.repr (P.sum_wo n z p z));
    "WriteOnce, versioned", (fun () -> Obj.repr (V.sum_wo n z v z));
    "WriteOnce, linear", (fun () -> Obj.repr (L.sum_wo n z l z)) ]
