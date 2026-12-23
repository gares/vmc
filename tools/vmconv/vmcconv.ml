(* The glue between Rocq's VM conversion test ([Vconv.vm_conv_gen]) and
   the word-level conversion checker of VMC ([ConvL3Check.cv],
   theories/Test/ConvL3Check.v), extracted to [Vmc_conv]. Copied into
   Rocq's kernel/ by scripts/vmbuild.sh (variant vmc).

   [cv] is proved sound ([cv_sound]): when it answers [VConv], the two
   words are related by [conv3], the model of vconv.ml on memory words
   of the main theorem. It is generic in what depends on the runtime; this
   file gives it the running Rocq, as the differential test does
   (tools/difftest/conv3/plugin/conv3diff.ml, without its cross-check of
   the readers):
   - [look]: a block of the live OCaml heap, read with [Obj], as model
     words ([WInt], [WPtr], [WAtom], [WInfix], and [WCode] for the code
     pointers of closures and bytecode wrappers);
   - [code c]: the 32-bit code word at address [4 c] ([rocq_int_tcode]);
     the build has no threaded code, so it is the opcode number;
   - the decoders of the payloads of atoms: [RelKey n], monomorphic
     constants, monomorphic inductive types and sorts, compared as
     [Vconv] compares them;
   - the re-entries into the interpreter: [Vmvalues.val_of_rel], a block
     allocation, a [MAKEACCU n] fragment, and one run of
     [Vmsymtable.vm_interp] after vm.ml's set-up of the stack, on the
     code, stack, environment and frame that the checker read.

   [VMC_CONV] chooses the test at run time:
   - [model] (the default): the checker; when it stops ([VStuck]: a value
     outside the model, such as a float, an evar, a section variable or
     a universe-polymorphic constant or inductive type), Rocq's test;
   - [check]: both, and an anomaly if they give different answers;
   - [stock]: Rocq's test only.
   With [VMC_CONV_STATS] set to a file name, each Rocq process appends one
   line to it at exit: the number of tests, the answers of the checker,
   the reasons it stopped, and the CPU time and allocated memory of each
   test. *)

module M = Vmc_conv

(* ------------------------------------------------------------------------ *)
(* The live heap as a model heap

   The extraction names a block by the OCaml block itself ([blk] is
   [Obj.t], tools/extraction/Extract.v), and a word is an OCaml value
   (vmcheap.ml): [WPtr o] is the block [o], and [WInfix (o, k)] a box
   holding the start [o] of a block of mutually recursive closures and the
   offset [k] of the function, never the inner pointer.
   The collector sees these values like any other, so nothing is kept
   alive longer than in [Vconv]. [look] reads a block each time the
   checker asks: the only write to an existing block, the memoisation of a
   forced cofixpoint, changes nothing the checker reads. Two words are
   equal ([weqb], used by [current_cofix_c]) when they are the same
   integer, the same block, or the same function of the same block:
   OCaml's physical equality, as in vconv.ml's [current_cofix]. *)

exception Glue of string

let code_index = Vmcheap.code_index

(* Words are OCaml values (vmcheap.ml): an immediate, a block of the heap
   and a static atom are their own words; [view] tells the kinds apart
   where the glue needs it (not on the path of the readers). *)
type view = Int of int | Ptr of Obj.t | Atom of int | Code of int | Ret of int | Infix of Obj.t * int
let view (w : Obj.t) : view =
  Vmcheap.match_word (fun n -> Int n) (fun o -> Ptr o) (fun t -> Atom t)
    (fun c -> Code c) (fun c -> Ret c) (fun o k -> Infix (o, k)) w

let word_of_obj = Vmcheap.word_of_obj

let obj_of_word (w : Obj.t) : Obj.t =
  if not (Vmcheap.is_box w) then w
  else match view w with
    | Infix (o, k) -> Obj.add_offset o (Int32.of_int (8 * k))
    | _ -> raise (Glue "a code word is not a value")

(* A block is the heap block itself (vmcheap.ml): no copy. *)
let look () (o : Obj.t) : Obj.t option = Some o

let weqb (w1 : Obj.t) (w2 : Obj.t) : bool =
  w1 == w2 ||
  (Obj.is_block w1 && Obj.is_block w2 && Vmcheap.is_box w1 && Vmcheap.is_box w2 &&
   match view w1, view w2 with
   | Code a, Code b | Ret a, Ret b -> a = b
   | Infix (a, k), Infix (b, l) -> a == b && k = l
   | _ -> false)

external int_tcode : Obj.t -> int -> int = "rocq_int_tcode"
let code_ptr = Obj.new_block Obj.abstract_tag 1
let code (c : int) : int option =
  Obj.set_raw_field code_ptr 0 (Nativeint.mul 4n (Nativeint.of_int c));
  Some (int_tcode code_ptr 0)

(* ------------------------------------------------------------------------ *)
(* The decoders of the payloads of atoms *)

(* OCaml's [id_key] (vmvalues.ml), read by its tag: [ConstKey] 0 and
   [VarKey] 1 hold a block, [RelKey] 2 and [EvarKey] 3 an immediate. *)
let dec_key (p : Obj.t) : Vmvalues.id_key option =
  match view p with
  | Ptr o ->
    if Obj.size o <> 1 then None
    else (match Obj.tag o with
        | 0 | 1 when Obj.is_block (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
        | 2 | 3 when Obj.is_int (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
        | _ -> None)
  | _ -> None

let dec_rel () (p : Obj.t) : int option =
  match dec_key p with
  | Some (Vmvalues.RelKey n) -> Some n
  | _ -> None

let dec_const env () (p : Obj.t) : Names.Constant.t option =
  match dec_key p with
  | Some (Vmvalues.ConstKey c) ->
    if UVars.AbstractContext.is_constant (Environ.constant_context env c) then Some c else None
  | _ -> None

(* A universe-polymorphic inductive type is outside the model: its
   instance is the first argument, which [Vconv] compares with the
   universe constraints. *)
let dec_ind env (p : Obj.t) : Names.inductive option =
  match view p with
  | Ptr o ->
    if Obj.tag o = 0 && Obj.size o = 2 && Obj.is_int (Obj.field o 1) then
      let (mi, _) as ind = (Obj.obj o : Names.inductive) in
      let mib = Environ.lookup_mind mi env in
      if UVars.AbstractContext.is_constant (Declareops.inductive_polymorphic_context mib)
      then Some ind else None
    else None
  | _ -> None

let dec_sort (p : Obj.t) : Sorts.t option =
  match view p with Ptr o -> Some (Obj.obj o : Sorts.t) | _ -> None

(* ------------------------------------------------------------------------ *)
(* The re-entries into the interpreter *)

let oracle f = try f () with Glue _ | Not_found | Invalid_argument _ | Failure _ -> None

let result (v : Vmvalues.values) : Obj.t = word_of_obj (Obj.repr v)

external push_ra : Vmvalues.tcode -> unit = "rocq_push_ra"
external push_vstack : Vmvalues.vstack -> int -> unit = "rocq_push_vstack"
external mk_popstop_code : int -> Vmvalues.tcode = "rocq_pushpop"

let popstop_tbl : (int, Vmvalues.tcode) Hashtbl.t = Hashtbl.create 16
let popstop_code n =
  match Hashtbl.find_opt popstop_tbl n with
  | Some c -> c
  | None -> let c = mk_popstop_code n in Hashtbl.replace popstop_tbl n c; c
let stop = popstop_code 0

let tcode_of_index (c : int) : Vmvalues.tcode =
  let b = Obj.new_block Obj.abstract_tag 1 in
  Obj.set_raw_field b 0 (Nativeint.mul 4n (Nativeint.of_int c));
  Obj.obj b

let value (w : Obj.t) : Vmvalues.values = Obj.obj (obj_of_word w)
let vstack (ws : Obj.t list) : Vmvalues.vstack = Array.of_list (List.map value ws)

let fresh () k m =
  oracle (fun () -> Some ((), List.init m (fun i -> result (Vmvalues.val_of_rel (k + i)))))

type field = Raw of nativeint | Val of Obj.t

(* A closure's code pointers are written raw, as [rocq_set_bytecode_field]
   does; its info word (field 1) first, so that the collector never scans
   a code pointer. *)
let alloc () t ws =
  oracle (fun () ->
      if t = Obj.closure_tag then begin
        let fs = List.map (fun w -> match view w with
            | Code c -> Raw (Nativeint.mul 4n (Nativeint.of_int c))
            | Int n -> Val (Obj.repr n)
            | _ -> Val (obj_of_word w)) ws in
        let n = List.length fs in
        if n < 2 then None
        else begin
          let b = Obj.new_block Obj.closure_tag n in
          (match List.nth fs 1 with Val v when Obj.is_int v -> Obj.set_field b 1 v
                                  | _ -> raise (Glue "a closure without an info word"));
          List.iteri (fun i f -> match f with
              | Raw r -> Obj.set_raw_field b i r
              | Val v -> Obj.set_field b i v) fs;
          Some ((), word_of_obj b)
        end
      end else begin
        let vs = List.map obj_of_word ws in
        let b = Obj.new_block t (List.length vs) in
        List.iteri (fun i v -> Obj.set_field b i v) vs;
        Some ((), word_of_obj b)
      end)

let apply () c vf args =
  oracle (fun () ->
      let n = List.length args in
      if n = 0 then None
      else begin
        let tc = tcode_of_index c and args = vstack args and f = value vf in
        push_ra stop;
        push_vstack args 0;
        Some ((), result (Vmsymtable.vm_interp tc f (Obj.magic f : Vmvalues.vm_env) (n - 1)))
      end)

let tysw () (sw : M.vswitch3) =
  oracle (fun () ->
      let tc = tcode_of_index sw.M.s3_type_code and stk = vstack sw.M.s3_stk in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word sw.M.s3_env) in
      push_vstack stk 0;
      Some ((), result (Vmsymtable.vm_interp tc Vmvalues.crazy_val env 0)))

(* The stack size to reserve is the annotation's [max_stack_size]: a
   resource, not a value, so the model does not read it. *)
let branch () (sw : M.vswitch3) tailcall arg =
  oracle (fun () ->
      let c = tcode_of_index sw.M.s3_code and stk = vstack sw.M.s3_stk in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word sw.M.s3_env) in
      let mss = (Obj.obj (Obj.field (obj_of_word sw.M.s3_annot) 2) : int) in
      let a = value arg in
      if tailcall then (push_ra stop; push_vstack stk mss)
      else (push_vstack stk mss; push_ra (popstop_code (Array.length stk)));
      Some ((), result (Vmsymtable.vm_interp c a env 0)))

let fixtype () tc et =
  oracle (fun () ->
      let c = tcode_of_index tc in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word et) in
      Some ((), result (Vmsymtable.vm_interp c Vmvalues.crazy_val env 0)))

let accu_tbl : (int, Vmvalues.tcode) Hashtbl.t = Hashtbl.create 16
let makeaccu n =
  oracle (fun () ->
      if n >= Array.length (Vmvalues.get_atom_rel ()) then None
      else begin
        let c = match Hashtbl.find_opt accu_tbl n with
          | Some c -> c
          | None -> let c = Vmvalues.mkAccuCode n in Hashtbl.replace accu_tbl n c; c in
        Some (code_index (Obj.raw_field (Obj.repr c) 0))
      end)

let accumulate_index = lazy (code_index (Obj.raw_field (Obj.repr (Vmvalues.val_of_rel 0)) 0))

let ops () = { M.so_code = code; M.so_accumulate = Lazy.force accumulate_index;
               M.so_fresh = fresh; M.so_alloc = alloc; M.so_apply = apply;
               M.so_type = tysw; M.so_branch = branch; M.so_fixtype = fixtype;
               M.so_makeaccu = makeaccu }

(* ------------------------------------------------------------------------ *)
(* The test *)

type 'err answer = Conv of 'err | NotConv | Stuck of string

let string_of_stuck = function
  | M.SFuel -> "fuel" | M.SRead _ -> "read" | M.SArity -> "arity" | M.SEta -> "eta"
  | M.SDec -> "atom" | M.SSwitch _ -> "switch" | M.SFix _ -> "fix" | M.SCofix _ -> "cofix"
  | M.SOracle -> "reentry"

let fuel = max_int / 2

(* The checker on two values at level [k], with the universe state [st]:
   [Conv st'], [NotConv], or [Stuck why]. Two sorts are compared as
   [Vconv] compares them, threading the state; an error of the universe
   comparison ([Error (Some e)]) is raised with [fail], as [Vconv] does. *)
let model_conv env pb k v1 v2 (st, check) (fail : 'err -> 'r) =
  let state = ref st in
  let univ_err = ref None in
  let sort_convb mpb s1 s2 =
    let pb' = match mpb with M.Conv -> Conversion.CONV | M.Cumul -> Conversion.CUMUL in
    match fst (Conversion.sort_cmp_universes pb' s1 s2 (!state, check)) with
    | Result.Ok s -> state := s; true
    | Result.Error None -> false
    | Result.Error (Some e) -> (if !univ_err = None then univ_err := Some e); false in
  let ops = ops () in
  let mpb = match pb with Conversion.CONV -> M.Conv | Conversion.CUMUL -> M.Cumul in
  let r =
    try
      let w1 = result v1 and w2 = result v2 in
      M.cv look dec_rel (dec_const env) (Environ.QConstant.equal env) (dec_ind env)
        (Environ.QInd.equal env) dec_sort sort_convb ops ops weqb fuel mpb k () w1 () w2
    with Glue _ | Failure _ -> M.VStuck M.SOracle in
  match r with
  | M.VConv -> Conv !state
  | M.VNot -> (match !univ_err with Some e -> fail e | None -> NotConv)
  | M.VStuck s -> Stuck (string_of_stuck s)

(* ------------------------------------------------------------------------ *)
(* Modes and statistics *)

type mode = Model | Check | Stock
let mode =
  match Sys.getenv_opt "VMC_CONV" with
  | None | Some "" | Some "model" -> Model
  | Some "check" -> Check
  | Some "stock" -> Stock
  | Some s -> failwith ("VMC_CONV=" ^ s ^ ": model, check or stock expected")

let n_tests = ref 0
let n_conv = ref 0
let n_not = ref 0
let stuck : (string, int) Hashtbl.t = Hashtbl.create 8
let t_model = ref 0. and t_rocq = ref 0.
let a_model = ref 0. and a_rocq = ref 0.
let t_max_model = ref 0. and t_max_rocq = ref 0.

let measure t a tmax f =
  let t0 = Sys.time () and a0 = Gc.allocated_bytes () in
  let finish () =
    let dt = Sys.time () -. t0 in
    t := !t +. dt; a := !a +. (Gc.allocated_bytes () -. a0);
    if dt > !tmax then tmax := dt in
  match f () with
  | r -> finish (); r
  | exception e -> finish (); raise e

let () =
  match Sys.getenv_opt "VMC_CONV_STATS" with
  | None | Some "" -> ()
  | Some file ->
    at_exit (fun () ->
        if !n_tests > 0 then begin
          let oc = open_out_gen [Open_append; Open_creat] 0o644 file in
          let st = String.concat " " (List.sort compare
              (Hashtbl.fold (fun k n l -> Printf.sprintf "stuck_%s=%d" k n :: l) stuck [])) in
          Printf.fprintf oc
            "tests=%d conv=%d not=%d %s model_time=%.6f model_alloc=%.0f model_max=%.6f rocq_time=%.6f rocq_alloc=%.0f rocq_max=%.6f\n"
            !n_tests !n_conv !n_not st !t_model !a_model !t_max_model !t_rocq !a_rocq !t_max_rocq;
          close_out oc
        end)

(* With [VMC_CONV_MEMPROF] set, the allocations of the checker are
   sampled ([Gc.Memprof]) and counted by the function that made them and
   its caller; the counts (in words) are printed on stderr at exit. A tool
   to find what to make cheaper, not a measure: sampling slows the run. *)
let memprof = match Sys.getenv_opt "VMC_CONV_MEMPROF" with None | Some "" -> false | _ -> true
let mp_rate = 1e-4
let mp_counts : (string, int) Hashtbl.t = Hashtbl.create 64
let frame_name bt i =
  match Printexc.backtrace_slots bt with
  | None -> "?"
  | Some slots ->
    if i >= Array.length slots then "-" else
      match Printexc.Slot.location slots.(i), Printexc.Slot.name slots.(i) with
      | _, Some n -> n
      | Some l, None -> Printf.sprintf "%s:%d" l.Printexc.filename l.Printexc.line_number
      | None, None -> "?"
let mp_track (info : Gc.Memprof.allocation) =
  let key = frame_name info.Gc.Memprof.callstack 0 ^ " <- " ^ frame_name info.Gc.Memprof.callstack 1 in
  Hashtbl.replace mp_counts key
    (info.Gc.Memprof.n_samples + Option.default 0 (Hashtbl.find_opt mp_counts key));
  None
let with_memprof f =
  if not memprof then f () else begin
    Gc.Memprof.start ~sampling_rate:mp_rate ~callstack_size:2
      { Gc.Memprof.null_tracker with alloc_minor = mp_track; alloc_major = mp_track };
    match f () with
    | r -> Gc.Memprof.stop (); r
    | exception e -> Gc.Memprof.stop (); raise e
  end
let () =
  if memprof then at_exit (fun () ->
      let l = List.sort (fun (_, a) (_, b) -> compare b a)
          (Hashtbl.fold (fun k n l -> (k, n) :: l) mp_counts []) in
      let total = List.fold_left (fun t (_, n) -> t + n) 0 l in
      Printf.eprintf "VMC_CONV_MEMPROF: %.0f words sampled in all\n" (float total /. mp_rate);
      List.iteri (fun i (k, n) -> if i < 25 then
                     Printf.eprintf "  %5.1f%%  %s\n" (100. *. float n /. float (max total 1)) k) l)

(* With [VMC_CONV_PROF] set, the CPU time of each test is sampled: every
   millisecond of CPU time a signal records the OCaml call stack, and the
   samples are counted by the function on top of the stack ("self") and by
   every function on the stack ("total"), separately for the checker and for
   Rocq's own test. The counts are printed on stderr at exit. Time spent in C
   (the bytecode interpreter, the garbage collector) is counted when the
   signal is handled, at the next OCaml function or loop. *)
let prof = match Sys.getenv_opt "VMC_CONV_PROF" with None | Some "" -> false | _ -> true
let prof_phase = ref ""
let prof_self : (string, int) Hashtbl.t = Hashtbl.create 64
let prof_total : (string, int) Hashtbl.t = Hashtbl.create 64
let prof_bump tbl k = Hashtbl.replace tbl k (1 + Option.default 0 (Hashtbl.find_opt tbl k))
let prof_sample _ =
  if !prof_phase <> "" then begin
    let bt = Printexc.get_callstack 200 in
    match Printexc.backtrace_slots bt with
    | None -> prof_bump prof_self (!prof_phase ^ " ?")
    | Some slots ->
      (* slot 0 is this handler *)
      let seen = Hashtbl.create 16 in
      Array.iteri (fun i s ->
          if i > 0 then begin
            let n = match Printexc.Slot.name s with Some n -> n | None -> "?" in
            if i = 1 then prof_bump prof_self (!prof_phase ^ " " ^ n);
            if not (Hashtbl.mem seen n) then begin
              Hashtbl.add seen n (); prof_bump prof_total (!prof_phase ^ " " ^ n) end
          end) slots;
      prof_bump prof_total (!prof_phase ^ " (all)")
  end
let with_prof phase f =
  if not prof then f () else begin
    prof_phase := phase;
    match f () with
    | r -> prof_phase := ""; r
    | exception e -> prof_phase := ""; raise e
  end
let () =
  if prof then begin
    Sys.set_signal Sys.sigprof (Sys.Signal_handle prof_sample);
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = 0.001; it_value = 0.001 });
    at_exit (fun () ->
        let dump title tbl =
          let l = List.sort (fun (_, a) (_, b) -> compare b a)
              (Hashtbl.fold (fun k n l -> (k, n) :: l) tbl []) in
          Printf.eprintf "VMC_CONV_PROF %s (samples of 1 ms):\n" title;
          List.iteri (fun i (k, n) -> if i < 40 then Printf.eprintf "  %6d  %s\n" n k) l in
        dump "self" prof_self; dump "total" prof_total)
  end

(* [run env pb k v1 v2 st fail rocq]: the test that [VMC_CONV] chooses;
   [rocq ()] is [Vconv]'s, with the same state: it returns the new state
   or raises. [result_of_rocq] runs it and tells its answer, for [check]. *)
let run env pb k v1 v2 st fail (rocq : unit -> 'a) (not_conv : unit -> 'a) (conv : 'st -> 'a) : 'a =
  match mode with
  | Stock -> rocq ()
  | Model ->
    incr n_tests;
    (match measure t_model a_model t_max_model (fun () -> with_memprof (fun () -> model_conv env pb k v1 v2 st fail)) with
     | Conv s -> incr n_conv; conv s
     | NotConv -> incr n_not; not_conv ()
     | Stuck why ->
       Hashtbl.replace stuck why (1 + Option.default 0 (Hashtbl.find_opt stuck why));
       measure t_rocq a_rocq t_max_rocq rocq)
  | Check ->
    incr n_tests;
    let m = measure t_model a_model t_max_model (fun () ->
        with_prof "checker" (fun () ->
            try `A (model_conv env pb k v1 v2 st fail) with e -> `E e)) in
    let r = measure t_rocq a_rocq t_max_rocq (fun () ->
        with_prof "rocq" (fun () -> try `A (rocq ()) with e -> `E e)) in
    let model_says = match m with
      | `A (Conv _) -> incr n_conv; "convertible"
      | `A NotConv -> incr n_not; "not convertible"
      | `A (Stuck why) ->
        Hashtbl.replace stuck why (1 + Option.default 0 (Hashtbl.find_opt stuck why)); "stuck"
      | `E _ -> "an exception" in
    (match m, r with
     | `A (Stuck _), _ -> ()
     | `A (Conv _), `A _ -> ()
     | (`A NotConv | `E _), `E _ -> ()
     | _ ->
       let rocq_says = match r with `A _ -> "convertible" | `E _ -> "not convertible (or an error)" in
       CErrors.anomaly Pp.(str "VMC_CONV=check: the extracted conversion test says "
                           ++ str model_says ++ str ", Rocq's says " ++ str rocq_says ++ str "."));
    (match r with `A x -> x | `E e -> raise e)
