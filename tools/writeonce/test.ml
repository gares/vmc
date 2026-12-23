(* Compares the two extractions on mutable arrays with the extraction on the
   array of the proofs, on random programs of the monad. *)

let i = Uint63.of_int

let () =
  Random.init 42;
  let pushes_full = ref 0 and unwritten = ref 0 in
  for _ = 1 to 20000 do
    let cap = Random.int 12 in
    let ops = List.init (Random.int 30) (fun _ ->
      match Random.int 4 with
      | 0 | 1 -> `Push (Random.int 1000) | 2 -> `Length | _ -> `Read (Random.int 14 - 1)) in
    let obs (r, a) = (r, Parray.to_array a) in
    let p = obs (Wo_pure.run_ops (i cap) (i 7) (List.map (function
      | `Push x -> Wo_pure.Push (i x) | `Length -> Wo_pure.Length | `Read k -> Wo_pure.Read (i k)) ops)) in
    let m = obs (Wo_mut.run_ops (i cap) (i 7) (List.map (function
      | `Push x -> Wo_mut.Push (i x) | `Length -> Wo_mut.Length | `Read k -> Wo_mut.Read (i k)) ops)) in
    let n = obs (Wo_noinline.run_ops (i cap) (i 7) (List.map (function
      | `Push x -> Wo_noinline.Push (i x) | `Length -> Wo_noinline.Length | `Read k -> Wo_noinline.Read (i k)) ops)) in
    if p <> m then failwith "wo_mut differs";
    if p <> n then failwith "wo_noinline differs";
    if List.length (List.filter (function `Push _ -> true | _ -> false) ops) > cap then incr pushes_full;
    if List.mem None (fst p) then incr unwritten
  done;
  (* the readings are done where the program does them *)
  let expected = ((i 0, None), (i 1, Some (i 5))) in
  assert (fst (Wo_pure.order (i 3) (i 5)) = expected);
  assert (fst (Wo_mut.order (i 3) (i 5)) = expected);
  assert (fst (Wo_noinline.order (i 3) (i 5)) = expected);
  (* the programs of the benchmark *)
  List.iter (fun n ->
    let s = i n in
    let a = Parray.to_array in
    let ints = a (Wo_pure.ints_pa n s) and boxed = a (Wo_pure.boxed_pa n s) in
    assert (a (Wo_pure.ints_wo n s) = ints && a (Wo_mut.ints_wo n s) = ints && a (Wo_noinline.ints_wo n s) = ints);
    assert (a (Wo_pure.pos_wo n s) = ints && a (Wo_mut.pos_wo n s) = ints && a (Wo_noinline.pos_wo n s) = ints);
    assert (a (Wo_pure.boxed_wo n s) = boxed && a (Wo_mut.boxed_wo n s) = boxed && a (Wo_noinline.boxed_wo n s) = boxed);
    let sum = i (n * (n - 1) / 2) in
    assert (Wo_pure.fill_sum n s = sum && Wo_mut.fill_sum n s = sum && Wo_noinline.fill_sum n s = sum))
    [ 0; 1; 100; 10_000 ];
  (* a size over the maximum; floats are never stored unboxed *)
  let huge = Uint63.sub (i 0) (i 1) in
  assert (Wo_mut.ints_wo 5 huge |> Parray.to_array = (Wo_pure.ints_wo 5 huge |> Parray.to_array));
  let f = Wobuf.(to_array (push (push (make (i 3) 0.5) 1.5) 2.5)) in
  assert (Parray.get f (i 0) = 1.5 && Parray.get f (i 1) = 2.5 && Parray.get f (i 2) = 0.5);
  Printf.printf "same results (20000 programs: %d write to a full array, %d read a cell that is not written)\n"
    !pushes_full !unwritten
