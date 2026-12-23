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

   A block met by the checker gets an identity, and the table [objs] keeps
   the OCaml value: it is a GC root, so the value stays alive and is
   updated when the collector moves it. A block is read each time the
   checker looks it up (no cache: the only write to an existing block,
   the memoisation of a forced cofixpoint, changes nothing the checker
   reads). A closure has one identity: [current_cofix_c] compares the
   closure of a cofixpoint with the closures of its block as words, where
   vconv.ml uses physical equality; the closures met are kept by the
   address of their code, which is outside the OCaml heap and does not
   move. *)

let objs : Obj.t array ref = ref (Array.make 1024 (Obj.repr 0))
let nobjs = ref 0
let atoms : (int, Obj.t) Hashtbl.t = Hashtbl.create 16
let closure_ids : (nativeint, int list) Hashtbl.t = Hashtbl.create 64

let reset_heap () =
  if Array.length !objs > 1024 then objs := Array.make 1024 (Obj.repr 0)
  else Array.fill !objs 0 (Array.length !objs) (Obj.repr 0);
  nobjs := 0; Hashtbl.reset closure_ids

let register_new (o : Obj.t) : int =
  if !nobjs + 1 >= Array.length !objs then begin
    let a = Array.make (2 * Array.length !objs) (Obj.repr 0) in
    Array.blit !objs 0 a 0 (Array.length !objs); objs := a
  end;
  incr nobjs; (!objs).(!nobjs) <- o; !nobjs

let register (o : Obj.t) : int =
  if Obj.tag o = Obj.closure_tag then
    let key = Obj.raw_field o 0 in
    let ids = Option.default [] (Hashtbl.find_opt closure_ids key) in
    match List.find_opt (fun i -> (!objs).(i) == o) ids with
    | Some i -> i
    | None -> let i = register_new o in Hashtbl.replace closure_ids key (i :: ids); i
  else register_new o

exception Glue of string

let obj_of_blk (b : int) : Obj.t =
  if b < 1 || b > !nobjs then raise (Glue "unknown block") else (!objs).(b)

(* A code address as a model code index: OCaml's opcode_t is int32_t. *)
let code_index (addr : nativeint) : int =
  if Nativeint.rem addr 4n <> 0n then raise (Glue "misaligned code pointer");
  Nativeint.to_int (Nativeint.div addr 4n)

let word_of_obj (o : Obj.t) : M.word =
  if Obj.is_int o then M.WInt (Obj.obj o : int)
  else if Obj.size o = 0 then begin
    Hashtbl.replace atoms (Obj.tag o) o; M.WAtom (Obj.tag o)
  end
  else if Obj.tag o = Obj.infix_tag then
    let off = Obj.size o in
    M.WInfix (register (Obj.add_offset o (Int32.of_int (- off * 8))), off)
  else M.WPtr (register o)

let obj_of_word (w : M.word) : Obj.t =
  match w with
  | M.WInt n -> Obj.repr n
  | M.WPtr b -> obj_of_blk b
  | M.WInfix (b, k) -> Obj.add_offset (obj_of_blk b) (Int32.of_int (8 * k))
  | M.WAtom t -> Hashtbl.find atoms t
  | M.WCode _ | M.WRet _ -> raise (Glue "a code word is not a value")

let int_word (r : nativeint) : M.word = M.WInt (Nativeint.to_int (Nativeint.shift_right r 1))

(* The fields of a block as model words; see conv3diff.ml. *)
let block_of_obj (o : Obj.t) : M.block =
  let tag = Obj.tag o and size = Obj.size o in
  let fields =
    if tag = Obj.closure_tag then begin
      let info = Obj.raw_field o 1 in
      let startenv =
        Nativeint.to_int (Nativeint.shift_right_logical (Nativeint.shift_left info 8) 9) in
      List.init size (fun i ->
          if i < startenv && i mod 3 = 0 then M.WCode (code_index (Obj.raw_field o i))
          else if i < startenv then int_word (Obj.raw_field o i)
          else word_of_obj (Obj.field o i))
    end
    else if tag = Obj.abstract_tag then
      List.init size (fun i ->
          let r = Obj.raw_field o i in
          if Nativeint.logand r 1n = 0n then M.WCode (code_index r) else int_word r)
    else if tag >= Obj.no_scan_tag then List.init size (fun _ -> M.WInt 0)
    else List.init size (fun i -> word_of_obj (Obj.field o i)) in
  { M.blk_tag = tag; M.blk_fields = fields }

let look () (b : int) : M.block option =
  if b < 1 || b > !nobjs then None else Some (block_of_obj (!objs).(b))

external int_tcode : Obj.t -> int -> int = "rocq_int_tcode"
let code_ptr = Obj.new_block Obj.abstract_tag 1
let code (c : int) : int option =
  Obj.set_raw_field code_ptr 0 (Nativeint.mul 4n (Nativeint.of_int c));
  Some (int_tcode code_ptr 0)

(* ------------------------------------------------------------------------ *)
(* The decoders of the payloads of atoms *)

(* OCaml's [id_key] (vmvalues.ml), read by its tag: [ConstKey] 0 and
   [VarKey] 1 hold a block, [RelKey] 2 and [EvarKey] 3 an immediate. *)
let dec_key (p : M.word) : Vmvalues.id_key option =
  match p with
  | M.WPtr _ ->
    let o = obj_of_word p in
    if Obj.size o <> 1 then None
    else (match Obj.tag o with
        | 0 | 1 when Obj.is_block (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
        | 2 | 3 when Obj.is_int (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
        | _ -> None)
  | _ -> None

let dec_rel () (p : M.word) : int option =
  match dec_key p with
  | Some (Vmvalues.RelKey n) -> Some n
  | _ -> None

let dec_const env () (p : M.word) : Names.Constant.t option =
  match dec_key p with
  | Some (Vmvalues.ConstKey c) ->
    if UVars.AbstractContext.is_constant (Environ.constant_context env c) then Some c else None
  | _ -> None

(* A universe-polymorphic inductive type is outside the model: its
   instance is the first argument, which [Vconv] compares with the
   universe constraints. *)
let dec_ind env (p : M.word) : Names.inductive option =
  match p with
  | M.WPtr _ ->
    let o = obj_of_word p in
    if Obj.tag o = 0 && Obj.size o = 2 && Obj.is_int (Obj.field o 1) then
      let (mi, _) as ind = (Obj.obj o : Names.inductive) in
      let mib = Environ.lookup_mind mi env in
      if UVars.AbstractContext.is_constant (Declareops.inductive_polymorphic_context mib)
      then Some ind else None
    else None
  | _ -> None

let dec_sort (p : M.word) : Sorts.t option =
  match p with M.WPtr _ -> Some (Obj.obj (obj_of_word p) : Sorts.t) | _ -> None

(* ------------------------------------------------------------------------ *)
(* The re-entries into the interpreter *)

let oracle f = try f () with Glue _ | Not_found | Invalid_argument _ | Failure _ -> None

let result (v : Vmvalues.values) : M.word = word_of_obj (Obj.repr v)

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

let value (w : M.word) : Vmvalues.values = Obj.obj (obj_of_word w)
let vstack (ws : M.word list) : Vmvalues.vstack = Array.of_list (List.map value ws)

let fresh () k m =
  oracle (fun () -> Some ((), List.init m (fun i -> result (Vmvalues.val_of_rel (k + i)))))

type field = Raw of nativeint | Val of Obj.t

(* A closure's code pointers are written raw, as [rocq_set_bytecode_field]
   does; its info word (field 1) first, so that the collector never scans
   a code pointer. *)
let alloc () t ws =
  oracle (fun () ->
      if t = Obj.closure_tag then begin
        let fs = List.map (function
            | M.WCode c -> Raw (Nativeint.mul 4n (Nativeint.of_int c))
            | M.WInt n -> Val (Obj.repr n)
            | w -> Val (obj_of_word w)) ws in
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
  reset_heap ();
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
        (Environ.QInd.equal env) dec_sort sort_convb ops ops fuel mpb k () w1 () w2
    with Glue _ -> M.VStuck M.SOracle in
  reset_heap ();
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

(* [run env pb k v1 v2 st fail rocq]: the test that [VMC_CONV] chooses;
   [rocq ()] is [Vconv]'s, with the same state: it returns the new state
   or raises. [result_of_rocq] runs it and tells its answer, for [check]. *)
let run env pb k v1 v2 st fail (rocq : unit -> 'a) (not_conv : unit -> 'a) (conv : 'st -> 'a) : 'a =
  match mode with
  | Stock -> rocq ()
  | Model ->
    incr n_tests;
    (match measure t_model a_model t_max_model (fun () -> model_conv env pb k v1 v2 st fail) with
     | Conv s -> incr n_conv; conv s
     | NotConv -> incr n_not; not_conv ()
     | Stuck why ->
       Hashtbl.replace stuck why (1 + Option.default 0 (Hashtbl.find_opt stuck why));
       measure t_rocq a_rocq t_max_rocq rocq)
  | Check ->
    incr n_tests;
    let m = measure t_model a_model t_max_model (fun () ->
        try `A (model_conv env pb k v1 v2 st fail) with e -> `E e) in
    let r = measure t_rocq a_rocq t_max_rocq (fun () -> try `A (rocq ()) with e -> `E e) in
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
