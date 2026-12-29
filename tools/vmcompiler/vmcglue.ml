(* The bytecode compiler of Rocq replaced by the extracted compiler model of
   VMC (theories/Compile/, extracted to Vmc_compiler by Extract.v).

   [compile env lam stock] compiles the lambda term [lam] (Rocq's
   [Vmlambda.lambda_of_constr], after [Genlambda.optimize]) with the model:
   the term is translated to the model's IR (theories/Lambda/Syntax.v),
   compiled by [Bytegen.compile] and laid out by [WriteEmit.to_memory_wo]
   ([Emit.to_memory] in one pass over the instructions, with
   back-patching, the words written in order in an array and a hashed
   relocation table), or by [FastEmit.to_memory_one], which builds a list of
   the words, if VMC_EMITTER is [list]; the
   words and relocations are then given to Rocq's [Vmemitcodes.of_words],
   which builds the same data as [Vmemitcodes.to_memory]. The translation
   is the one of the differential tests (tools/difftest/plugin/vmcdiff.ml).

   [stock ()] is Rocq's own compiler. The environment variable
   VMC_COMPILER chooses what runs:
   - [model] (the default): the model; Rocq's compiler for the terms
     outside the model's IR (floats and strings, cumulative
     inductive types, sort qualities, evars, section variables);
   - [strict]: the model only; a term outside its IR is an error;
   - [check]: both; any difference between the two results is an error;
   - [stock]: Rocq's compiler only.
   With VMC_COMPILER_STATS set to a file, the process appends to it at exit
   how many terms each compiler compiled, and why the model did not compile
   the others; in check mode also the CPU time and the allocated bytes of
   each compiler on the terms both compile, and its peak heap. *)

module M = Vmc_compiler

exception Outside of string

type mode = Model | Strict | Check | Stock

let mode = lazy (
  match Sys.getenv_opt "VMC_COMPILER" with
  | None | Some ("" | "model") -> Model
  | Some "strict" -> Strict
  | Some "check" -> Check
  | Some "stock" -> Stock
  | Some m -> failwith ("VMC_COMPILER: unknown mode " ^ m ^ " (model, strict, check or stock)"))

(* the words of the code in an array ([WriteEmit.to_memory_wo]) or in a list
   ([FastEmit.to_memory_one]): the same words *)
let array_emitter = lazy (
  match Sys.getenv_opt "VMC_EMITTER" with
  | None | Some ("" | "array") -> true
  | Some "list" -> false
  | Some m -> failwith ("VMC_EMITTER: unknown emitter " ^ m ^ " (array or list)"))

(* ------------------------------------------------------------------------ *)
(* Statistics *)

let n_model = ref 0
let n_stock = ref 0
(* in check mode, on the terms that both compile: CPU seconds and
   allocated bytes of each compiler, and the term on which the model took
   longest (its time, Rocq's time) *)
let t_model = ref 0. and t_stock = ref 0.
let a_model = ref 0. and a_stock = ref 0.
let worst = ref (0., 0.)
(* the part of [t_model] spent in the extracted code itself (Bytegen.compile
   and FastEmit.to_memory_one), the rest being the glue *)
let t_core = ref 0.
(* [t_core] split: Bytegen.compile, FastEmit.to_memory_one, the conversion
   of the words and slots *)
let t_bytegen = ref 0. and t_tomem = ref 0. and t_slots = ref 0.

(* With VMC_COMPILER_PROFILE set (and VMC_COMPILER_STATS), the CPU time and
   the allocated bytes of each phase of the extracted compiler:
   Bytegen.compile, then the two emitters (FastEmit.to_memory_one and
   WriteEmit.to_memory_wo) run again, only to be measured.
   Appended to the stats line as "profile NAME TIME BYTES ...". *)
let profiling = Sys.getenv_opt "VMC_COMPILER_PROFILE" <> None
let prof : (string, (float * float) ref) Hashtbl.t = Hashtbl.create 7
let prof_order = ["bytegen"; "list"; "array"]
let measure name f =
  if not profiling then f () else begin
    let a0 = Gc.allocated_bytes () and t0 = Sys.time () in
    let r = f () in
    let t1 = Sys.time () and a1 = Gc.allocated_bytes () in
    (match Hashtbl.find_opt prof name with
     | Some c -> let (t, a) = !c in c := (t +. (t1 -. t0), a +. (a1 -. a0))
     | None -> Hashtbl.add prof name (ref (t1 -. t0, a1 -. a0)));
    r
  end
let outside : (string, int ref) Hashtbl.t = Hashtbl.create 17

(* one line per process, appended to the file $VMC_COMPILER_STATS:
   "model N", "stock N", then "outside N REASON" for each reason *)
let () =
  match Sys.getenv_opt "VMC_COMPILER_STATS" with
  | None | Some "" -> ()
  | Some file ->
    at_exit (fun () ->
        if !n_model + !n_stock > 0 then begin
          let oc = open_out_gen [Open_append; Open_creat; Open_wronly] 0o644 file in
          let top = (Gc.quick_stat ()).Gc.top_heap_words * (Sys.word_size / 8) in
          Printf.fprintf oc "model %d\tstock %d\ttime %.6f %.6f\tcore %.6f\tsplit %.6f %.6f %.6f\talloc %.0f %.0f\tworst %.6f %.6f\ttop_heap %d%s\n"
            !n_model !n_stock !t_model !t_stock !t_core !t_bytegen !t_tomem !t_slots !a_model !a_stock (fst !worst) (snd !worst) top
            (Hashtbl.fold (fun r n acc -> Printf.sprintf "%s\toutside %d %s" acc !n r) outside "");
          if profiling then
            Printf.fprintf oc "profile%s\n"
              (String.concat "" (List.map (fun n ->
                   match Hashtbl.find_opt prof n with
                   | Some c -> Printf.sprintf " %s %.6f %.0f" n (fst !c) (snd !c)
                   | None -> "") prof_order));
          close_out oc
        end)

(* ------------------------------------------------------------------------ *)
(* Numbers *)

(* The conversions of numbers, for the extraction in use: [nat] and [Z] as
   inductive types (vmcnum_nat.ml) or as OCaml's [int] (vmcnum_int.ml) *)
let nat_of_int = Vmcnum.nat_of_int
let int_of_nat = Vmcnum.int_of_nat
let int_of_z = Vmcnum.int_of_z

(* ------------------------------------------------------------------------ *)
(* Rocq's lambda terms -> the model's IR *)

let anon : M.aname = { M.binder_name = M.NAnon; M.binder_relevance = M.Relevant }

(* The inductive types, sorts, constants and structured values of one
   compilation, numbered by order of appearance: the model only compares
   them for equality (the sharing of relocations); the glue maps the
   numbers back to Rocq's objects in the relocations. Equality is the one
   of Rocq's relocation table ([Vmemitcodes.eq_reloc_info]: user names). *)
type ctx = {
  env : Environ.env;
  mutable inds : Names.inductive list;
  mutable sorts : (Sorts.t * M.Sort.t) list;
  mutable levels : (M.Level.t * Univ.Level.t) list;
  mutable insts : (M.Level.t list * UVars.Instance.t) list;
  mutable consts : Names.Constant.t list;
  mutable vals : (M.sconst * Vmvalues.structured_values) list;
  mutable blobs : (M.sconst list * Vmvalues.structured_values) list;
    (* the elements of the constant array literals, and their blob *)
}

let index eq ctx_get ctx_set x =
  let rec find k = function
    | [] -> ctx_set (ctx_get () @ [x]); k
    | y :: l -> if eq x y then k else find (k + 1) l in
  find 0 (ctx_get ())

let ind_index ctx ind =
  index Names.Ind.UserOrd.equal (fun () -> ctx.inds) (fun l -> ctx.inds <- l) ind

let model_ind ctx ind : M.inductive =
  { M.inductive_mind = (M.MPfile [], M.String.EmptyString);
    M.inductive_ind = nat_of_int (ind_index ctx ind) }

let rtbl_of ctx ind =
  let mib = Environ.lookup_mind (fst ind) ctx.env in
  mib.Declarations.mind_packets.(snd ind).Declarations.mind_reloc_tbl

(* MetaRocq's byte strings: [Byte.byte] is extracted as a variant with 256
   constant constructors, in order, i.e. the immediates 0..255. *)
let bytestring (s : string) : M.String.t =
  let rec go i = if i >= String.length s then M.String.EmptyString
    else M.String.String ((Obj.magic (Char.code s.[i]) : M.byte), go (i + 1)) in
  go 0

let rec string_of_bytestring = function
  | M.String.EmptyString -> ""
  | M.String.String (b, s) -> String.make 1 (Char.chr (Obj.magic b : int)) ^ string_of_bytestring s

let model_const ctx c : M.kername =
  let k = index Names.Constant.UserOrd.equal (fun () -> ctx.consts) (fun l -> ctx.consts <- l) c in
  (M.MPfile [], bytestring (string_of_int k))

(* Sorts as MetaRocq quotes them: [Set] is [Type] of the level [lzero], a
   universe is the set of its level expressions (a sorted list, kept
   canonical with [LevelExprSet.Raw.add]); named levels by their name,
   universe variables by their index. *)
let model_level ctx (l : Univ.Level.t) : M.Level.t =
  let ml =
    if Univ.Level.is_set l then M.Level.Coq_lzero
    else match Univ.Level.var_index l with
      | Some n -> M.Level.Coq_lvar (nat_of_int n)
      | None -> M.Level.Coq_level (bytestring (Univ.Level.to_string l)) in
  (* the model compares levels by their quoting *)
  (match List.assoc_opt ml ctx.levels with
   | Some l' when not (Univ.Level.equal l l') -> raise (Outside "levels with the same model level")
   | Some _ -> ()
   | None -> ctx.levels <- ctx.levels @ [ml, l]);
  ml

let model_universe ctx (u : Univ.Universe.t) : M.Universe.t =
  List.fold_left (fun acc (l, k) -> M.LevelExprSet.Raw.add (model_level ctx l, nat_of_int k) acc)
    [] (Univ.Universe.repr u)

(* The levels of an instance (the model has no sort qualities), and the
   instance kept for the way back of [Const_univ_instance]. *)
let model_instance ctx (u : UVars.Instance.t) : M.Level.t list =
  let qs, us = UVars.Instance.to_array u in
  if qs <> [||] then raise (Outside "universe instance with sort qualities");
  let mu = List.map (model_level ctx) (Array.to_list us) in
  if mu <> [] && not (List.mem_assoc mu ctx.insts) then ctx.insts <- ctx.insts @ [mu, u];
  mu

let model_sort ctx (s : Sorts.t) : M.Sort.t =
  let ms = match s with
    | Sorts.SProp -> M.Sort.Coq_sSProp
    | Sorts.Prop -> M.Sort.Coq_sProp
    | Sorts.Set -> M.Sort.Coq_sType (model_universe ctx Univ.Universe.type0)
    | Sorts.Type u -> M.Sort.Coq_sType (model_universe ctx u)
    | Sorts.GSort _ | Sorts.VSort _ -> raise (Outside "sort with a quality variable") in
  (* two Rocq sorts with the same model sort would share a relocation *)
  (match List.find_opt (fun (_, ms') -> ms' = ms) ctx.sorts with
   | Some (s', _) when not (Sorts.equal s s') -> raise (Outside "sorts with the same model sort")
   | Some _ -> ()
   | None -> ctx.sorts <- ctx.sorts @ [s, ms]);
  ms

(* The structured constant of a pre-built block ([Vmlambda.as_value]), with
   logical tags (Syntax.v's [sconst]): a constructor with tag [t >= 245] is
   a block of tag 245 whose field 0 is [t - 245] (as [Vmbytegen.nest_block]),
   un-nested here. *)
let max_small_tag = 1 lsl 16

let rec sconst_of (v : Obj.t) : M.sconst =
  if Obj.is_int v then
    (* an immediate field: a constant constructor ([Lint tag]) or a
       primitive integer ([Luint i], whose value [Vmvalues.val_of_uint i]
       is the immediate [i]), which the value does not distinguish: read
       as a tag when small, as an integer otherwise (unary [nat]s of large
       integers would not fit in memory), as the differential tests do
       (tools/difftest/plugin/vmcdiff.ml). Either way it is the same
       machine word, and the relocation maps back to the original value
       ([ctx.vals]). *)
    let n : int = Obj.obj v in
    if 0 <= n && n < max_small_tag then M.SCint (nat_of_int n)
    else M.SCuint (Uint63.of_int n)
  else if Obj.tag v < Obj.no_scan_tag then
    let fields = List.init (Obj.size v) (fun i -> Obj.field v i) in
    let tag, args =
      match Obj.tag v, fields with
      | t, f0 :: args when t = Obj.last_non_constant_constructor_tag && Obj.is_int f0 ->
        t + (Obj.obj f0 : int), args
      | t, _ when t = Obj.last_non_constant_constructor_tag -> raise (Outside "ill-formed nested block")
      | t, args -> t, args in
    M.SCblock (nat_of_int tag, List.map sconst_of args)
  else raise (Outside "value of a primitive type")

let model_val ctx v =
  let c = sconst_of (Obj.repr v) in
  (match List.assoc_opt c ctx.vals with
   | Some v' when not (Vmvalues.eq_structured_constant (Const_val v) (Const_val v')) ->
     raise (Outside "values with the same model value")
   | Some _ -> ()
   | None -> ctx.vals <- ctx.vals @ [c, v]);
  c

(* The operations of the model ([PrimOps.prim_op]): the 30 operations on
   primitive integers of [CPrimitives.t]. *)
let model_prim_op (op : CPrimitives.t) : M.prim_op =
  match op with
  | CPrimitives.Int63add -> M.Int63add | Int63sub -> M.Int63sub | Int63mul -> M.Int63mul
  | Int63div -> M.Int63div | Int63mod -> M.Int63mod
  | Int63divs -> M.Int63divs | Int63mods -> M.Int63mods
  | Int63lxor -> M.Int63lxor | Int63lor -> M.Int63lor | Int63land -> M.Int63land
  | Int63lsl -> M.Int63lsl | Int63lsr -> M.Int63lsr | Int63asr -> M.Int63asr
  | Int63eq -> M.Int63eq | Int63lt -> M.Int63lt | Int63le -> M.Int63le
  | Int63lts -> M.Int63lts | Int63les -> M.Int63les
  | Int63compare -> M.Int63compare | Int63compares -> M.Int63compares
  | Int63addc -> M.Int63addc | Int63subc -> M.Int63subc
  | Int63addCarryC -> M.Int63addCarryC | Int63subCarryC -> M.Int63subCarryC
  | Int63mulc -> M.Int63mulc | Int63diveucl -> M.Int63diveucl | Int63div21 -> M.Int63div21
  | Int63head0 -> M.Int63head0 | Int63tail0 -> M.Int63tail0 | Int63addMulDiv -> M.Int63addMulDiv
  | _ -> raise (Outside "primitive operation on floats or strings")

(* The operations on arrays ([ArrOps.arr_op]) and their OCaml functions. *)
let model_arr_op (op : CPrimitives.t) : M.arr_op option =
  match op with
  | CPrimitives.Arraymake -> Some M.Arraymake | Arrayget -> Some M.Arrayget
  | Arraydefault -> Some M.Arraydefault | Arrayset -> Some M.Arrayset
  | Arraycopy -> Some M.Arraycopy | Arraylength -> Some M.Arraylength
  | _ -> None

let caml_prim_of (op : M.arr_op) : Vmbytecodes.caml_prim =
  match op with
  | M.Arraymake -> Vmbytecodes.CAML_Arraymake | M.Arrayget -> CAML_Arrayget
  | M.Arraydefault -> CAML_Arraydefault | M.Arrayset -> CAML_Arrayset
  | M.Arraycopy -> CAML_Arraycopy | M.Arraylength -> CAML_Arraylength

let rec to_model ctx (l : Vmlambda.lambda) : M.lambda =
  let tm = to_model ctx in
  let tms a = List.map tm (Array.to_list a) in
  match Genlambda.node l with
  | Genlambda.Lrel (_, n) -> M.Lrel (nat_of_int (n - 1))
  | Genlambda.Llam (ids, body) -> M.Llam (List.map (fun _ -> anon) (Array.to_list ids), tm body)
  | Genlambda.Lapp (f, args) -> M.Lapp (tm f, tms args)
  | Genlambda.Lint tag -> M.Lint (nat_of_int tag)
  | Genlambda.Lmakeblock (_, tag, args) -> M.Lmakeblock (nat_of_int tag, tms args)
  | Genlambda.Lval v -> M.Lval (model_val ctx (Vmlambda.get_lval v))
  | Genlambda.Lcase ((ci, rtbl, _), typ, a, brs) ->
    let ind = ci.Constr.ci_ind in
    if rtbl <> rtbl_of ctx ind then raise (Outside "case with a foreign relocation table");
    let ci' = { M.ci_ind = model_ind ctx ind; M.ci_npar = nat_of_int ci.Constr.ci_npar;
                M.ci_relevance = M.Relevant } in
    let pt = tm typ in
    let brs' = {
      M.constant_branches = tms brs.Genlambda.constant_branches;
      M.nonconstant_branches =
        List.map (fun (ids, b) -> List.map (fun _ -> anon) (Array.to_list ids), tm b)
          (Array.to_list brs.Genlambda.nonconstant_branches) } in
    M.Lcase (ci', pt, tm a, brs')
  | Genlambda.Lsort s -> M.Lsort (model_sort ctx s)
  | Genlambda.Lind (ind, u) ->
    (* the theorems are about environments without cumulative inductive
       types ([noncumul_inds]) *)
    if (Environ.lookup_mind (fst ind) ctx.env).Declarations.mind_variance <> None then
      raise (Outside "cumulative inductive type");
    M.Lind (model_ind ctx ind, model_instance ctx u)
  | Genlambda.Lprod (dom, codom) -> M.Lprod (tm dom, tm codom)
  | Genlambda.Llet (_, d, b) -> M.Llet (anon, tm d, tm b)
  | Genlambda.Lvar _ -> raise (Outside "section variable")
  | Genlambda.Levar _ -> raise (Outside "evar")
  | Genlambda.Lconst (kn, u) ->
    M.Lconst (model_const ctx kn, model_instance ctx u)
  | Genlambda.Lproj (p, c) ->
    M.Lproj ({ M.proj_ind = model_ind ctx (Names.Projection.Repr.inductive p);
               M.proj_npars = nat_of_int (Names.Projection.Repr.npars p);
               M.proj_arg = nat_of_int (Names.Projection.Repr.arg p) }, tm c)
  | Genlambda.Lprim ((kn, u), op, args) when model_arr_op op <> None ->
    M.Lcamlprim (model_const ctx kn, model_instance ctx u, Option.get (model_arr_op op), tms args)
  | Genlambda.Lprim ((kn, u), op, args) ->
    (* the constant genlambda keeps is the one of the term, before
       [get_alias] (genlambda.ml:772-776) *)
    if not (UVars.Instance.is_empty u) then
      raise (Outside "primitive operation with a universe instance");
    M.Lprim (model_const ctx kn, model_prim_op op, tms args)
  | Genlambda.Lfix ((rec_args, _inds, init), (_names, types, bodies)) ->
    M.Lfix (nat_of_int init,
            List.init (Array.length bodies) (fun i ->
                { M.lf_rarg = nat_of_int rec_args.(i);
                  M.lf_type = tm types.(i); M.lf_body = tm bodies.(i) }))
  | Genlambda.Lcofix (init, (_names, types, bodies)) ->
    M.Lcofix (nat_of_int init,
              List.init (Array.length bodies) (fun i -> (tm types.(i), tm bodies.(i))))
  | Genlambda.Lparray (args, def) ->
    let margs = tms args in
    (* the blob of a constant literal, as [Vmbytegen] builds it
       ([Vmlambda.as_value 0], hash-consed) *)
    (match Vmlambda.as_value 0 args with
     | Some lv ->
       let v = Vmlambda.get_lval lv in
       let es = List.map (function
           | M.Lint t -> M.SCint t | M.Luint i -> M.SCuint i | M.Lval c -> c
           | _ -> raise (Outside "array literal: a value the model does not read as one")) margs in
       if not (List.mem_assoc es ctx.blobs) then ctx.blobs <- ctx.blobs @ [es, v]
     | None -> ());
    M.Lparray (margs, tm def)
  | Genlambda.Luint i -> M.Luint i
  | Genlambda.Lfloat _ -> raise (Outside "primitive float")
  | Genlambda.Lstring _ -> raise (Outside "primitive string")

(* ------------------------------------------------------------------------ *)
(* The model's code -> Rocq's [to_patch] *)

(* [univs] is the universe mode of [Vmbytegen.compile]: [None] for
   [Global], [Some (qlen, ulen)] for [Bound (qlen, ulen)], the body of a
   constant with [ulen] universe variables. *)
let model_compile ctx univs (lam : M.lambda) =
  let md = match univs with
    | None -> M.Global
    | Some (0, ulen) -> M.Bound (nat_of_int ulen)
    | Some _ -> raise (Outside "constant with sort quality variables") in
  let ge = {
    (* the table of an inductive type is built once per term, as the
       compiler asks for it at each match on that type *)
    M.ge_rtbl = (let cache = Hashtbl.create 7 in fun ind ->
        let i = int_of_nat ind.M.inductive_ind in
        match Hashtbl.find_opt cache i with
        | Some l -> l
        | None ->
          let l = List.map (fun (t, a) -> nat_of_int t, nat_of_int a)
              (Array.to_list (rtbl_of ctx (List.nth ctx.inds i))) in
          Hashtbl.add cache i l; l);
    (* the other fields are read by [Emit.globals] and [Emit.image_segments]
       only, not by [Bytegen.compile] *)
    M.ge_sort_key = (fun _ -> nat_of_int 0);
    M.ge_ind_key = (fun _ -> nat_of_int 0);
    M.ge_const_key = (fun _ -> nat_of_int 0);
    M.ge_const_val = (fun _ -> M.Vint (Uint63.of_int 0));
    M.ge_link = [];
    M.ge_makeaccu = nat_of_int 0;
    M.ge_level_key = (fun _ -> nat_of_int 0);
    M.ge_univ = md } in
  let t0 = Sys.time () in
  let cp = measure "bytegen" (fun () ->
      match univs with
      | Some (_, ulen) when ulen > 0 ->
        (* the closure that takes the instance ([compile_link_at], case
           [compile_poly_at]); the body of a constant is closed *)
        { M.cp_fv = []; M.cp_segments = fst (M.compile_link_at ge (nat_of_int 0) md lam) }
      | _ -> M.compile ge lam) in
  let t1 = Sys.time () in
  (* the profiling reruns are not counted in [t_core] *)
  if profiling then begin
    let segs = cp.M.cp_segments in
    ignore (measure "list" (fun () -> M.to_memory_one segs));
    ignore (measure "array" (fun () -> M.to_memory_wo segs))
  end;
  let t1b = Sys.time () in
  let (code, relocs), slots =
    if Lazy.force array_emitter then M.to_memory_wo cp.M.cp_segments
    else let (l, relocs), slots = M.to_memory_one cp.M.cp_segments in (M.Inr l, relocs), slots in
  let t2 = Sys.time () in
  let n, iter = match code with
    | M.Inl a ->
      let n = Parray.length_int a in
      n, (fun set -> for i = 0 to n - 1 do set i (int_of_z (Parray.get a (Uint63.of_int i))) done)
    | M.Inr l ->
      (* no List.map: OCaml's is not a tail call, and the code can be long *)
      let l = Vmcnum.int_list_of_z_list l in
      List.length l, (fun set -> List.iteri set l) in
  let slots = List.rev (List.rev_map int_of_z slots) in
  let t3 = Sys.time () in
  t_core := !t_core +. (t1 -. t0) +. (t3 -. t1b);
  t_bytegen := !t_bytegen +. (t1 -. t0);
  t_tomem := !t_tomem +. (t2 -. t1b);
  t_slots := !t_slots +. (t3 -. t2);
  let reloc = function
    | M.Reloc_annot a ->
      (* Rocq's relocation table of the inductive type itself (as
         [Vmbytegen] puts it in the annotation): the same data, and the same
         sharing in the .vo files *)
      let rtbl = Array.of_list (List.map (fun (t, a) -> int_of_nat t, int_of_nat a) a.M.rtbl) in
      let rtbl =
        match List.find_opt (fun ind -> rtbl_of ctx ind = rtbl) ctx.inds with
        | Some ind -> rtbl_of ctx ind
        | None -> rtbl in
      Vmemitcodes.Reloc_annot
        { Vmvalues.rtbl;
          tailcall = a.M.tailcall; max_stack_size = int_of_nat a.M.max_stack_size }
    | M.Reloc_const (M.Const_b0 t) -> Vmemitcodes.Reloc_const (Vmvalues.Const_b0 (int_of_nat t))
    | M.Reloc_const (M.Const_sort s) ->
      Vmemitcodes.Reloc_const (Vmvalues.Const_sort (fst (List.find (fun (_, s') -> s' = s) ctx.sorts)))
    | M.Reloc_const (M.Const_ind ind) ->
      Vmemitcodes.Reloc_const (Vmvalues.Const_ind (List.nth ctx.inds (int_of_nat ind.M.inductive_ind)))
    | M.Reloc_const (M.Const_val c) -> Vmemitcodes.Reloc_const (Vmvalues.Const_val (List.assoc c ctx.vals))
    | M.Reloc_const (M.Const_uint i) -> Vmemitcodes.Reloc_const (Vmvalues.Const_uint i)
    | M.Reloc_const (M.Const_univ_instance u) ->
      Vmemitcodes.Reloc_const (Vmvalues.Const_univ_instance (List.assoc u ctx.insts))
    | M.Reloc_const (M.Const_blob es) -> Vmemitcodes.Reloc_const (Vmvalues.Const_val (List.assoc es ctx.blobs))
    | M.Reloc_caml_prim o -> Vmemitcodes.Reloc_caml_prim (caml_prim_of o)
    | M.Reloc_getglobal (_, kn) ->
      Vmemitcodes.Reloc_getglobal (List.nth ctx.consts (int_of_string (string_of_bytestring kn))) in
  let fv = Array.of_list (List.map (function
      | M.FVrel i -> Vmbytecodes.FVrel (int_of_nat i)
      (* as [Vmbytegen.compile], which asserts that the instance is not a
         free variable of the code *)
      | M.FVuniv -> assert false) cp.M.cp_fv) in
  Vmemitcodes.of_words fv n iter slots (List.map reloc relocs)

(* ------------------------------------------------------------------------ *)

let compile ~univs env lam stock =
  let model () =
    let ctx = { env; inds = []; sorts = []; levels = []; insts = []; consts = []; vals = []; blobs = [] } in
    if (match univs with Some (_, ulen) -> ulen > 0 | None -> false)
    && not (Int.Set.is_empty (Genlambda.free_rels lam)) then
      raise (Outside "universe-polymorphic body with free variables");
    model_compile ctx univs (to_model ctx lam) in
  match Lazy.force mode with
  | Stock -> incr n_stock; stock ()
  | Model ->
    (match model () with
     | r -> incr n_model; r
     | exception Outside why ->
       incr n_stock;
       (match Hashtbl.find_opt outside why with
        | Some n -> incr n | None -> Hashtbl.add outside why (ref 1));
       stock ())
  | Strict ->
    (match model () with
     | r -> incr n_model; r
     | exception Outside why -> failwith ("VMC_COMPILER=strict: the term is outside the model: " ^ why))
  | Check ->
    let measure f =
      let a0 = Gc.allocated_bytes () and t0 = Sys.time () in
      let r = f () in
      let t1 = Sys.time () and a1 = Gc.allocated_bytes () in
      r, t1 -. t0, a1 -. a0 in
    let s, ts, as_ = measure stock in
    (match measure model with
     | r, tm, am ->
       incr n_model;
       t_model := !t_model +. tm; t_stock := !t_stock +. ts;
       a_model := !a_model +. am; a_stock := !a_stock +. as_;
       if tm > fst !worst then worst := (tm, ts);
       if not (Vmemitcodes.equal_patches r s) then
         failwith "VMC_COMPILER=check: the model's code differs from Rocq's";
       r
     | exception Outside why ->
       incr n_stock;
       (match Hashtbl.find_opt outside why with
        | Some n -> incr n | None -> Hashtbl.add outside why (ref 1));
       s)
