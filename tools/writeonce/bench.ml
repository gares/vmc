(* Microbenchmark of the write-once arrays: ns and allocated words per
   element, median of RUNS batches of at least 25 ms. *)

module P = Wo_pure
module M = Wo_mut
module N = Wo_noinline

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
  let o = Obj.repr in
  List.iter (fun n ->
    let s = i n in
    table "Write integers" n [
      "list, reversed", (fun () -> o (P.ints_list n));
      "`PArray.set`, no copy", (fun () -> o (P.ints_pa n s));
      "monad, persistent array", (fun () -> o (P.ints_wo n s));
      "monad, mutable array, not inlined", (fun () -> o (N.ints_wo n s));
      "monad, mutable array, inlined", (fun () -> o (M.ints_wo n s));
      "the same, room for 2n", (fun () -> o (M.ints_wo n (i (2 * n))));
      "OCaml loop by hand, copied", (fun () -> o (by_hand n)) ]) sizes;
  List.iter (fun n ->
    let s = i n in
    table "Write allocated elements" n [
      "list, reversed", (fun () -> o (P.boxed_list n));
      "`PArray.set`, no copy", (fun () -> o (P.boxed_pa n s));
      "monad, persistent array", (fun () -> o (P.boxed_wo n s));
      "monad, mutable array, not inlined", (fun () -> o (N.boxed_wo n s));
      "monad, mutable array, inlined", (fun () -> o (M.boxed_wo n s)) ]) sizes;
  let n = 10_000 in
  let s = i n in
  table "Ask for the length before each write" n [
    "monad, persistent array", (fun () -> o (P.pos_wo n s));
    "monad, mutable array, not inlined", (fun () -> o (N.pos_wo n s));
    "monad, mutable array, inlined", (fun () -> o (M.pos_wo n s)) ];
  table "Write integers, then read them all" n [
    "monad, persistent array", (fun () -> o (P.fill_sum n s));
    "monad, mutable array, not inlined", (fun () -> o (N.fill_sum n s));
    "monad, mutable array, inlined", (fun () -> o (M.fill_sum n s)) ]
