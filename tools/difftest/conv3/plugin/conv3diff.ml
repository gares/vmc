(* Word-level differential test of the conversion test
   (README.md of this directory): Rocq's [Vconv] against the L3 model
   [conv3] (theories/Refine/ConvL3.v), through its executable checker
   [ConvL3Check.cv] (theories/Test/ConvL3Check.v, extracted to
   Vmc_conv3_model), run on the heap words of the real VM values.

   This plugin runs inside a Rocq built by scripts/vmbuild.sh (variant
   [hybrid]: the verified C handlers; or [switch]: upstream's interpreter),
   whose bytecode is not threaded: a code word holds the opcode number, as
   in the model.

   For a pair [t1], [t2] and a conversion problem [pb] (CONV: [t1] and
   [t2] convertible; CUMUL: [t1] a subtype of [t2]):
   - real side: [Vconv.vm_conv_gen pb];
   - model side: [Vmsymtable.val_of_constr] gives the two VM values (the
     same compilation and evaluation as [vm_conv_gen]), the checker reads
     them as words of the live OCaml heap (below), with
     - [look]: a block of the heap, its tag and fields as model words
       ([WInt], [WPtr], [WAtom], [WInfix], and [WCode] for the code
       pointers of closures and bytecode wrappers);
     - [code c]: the 32-bit code word at address [4 c] (Rocq's own
       [rocq_int_tcode]);
     - the payload decoders: the [id_key] of an [Aid] atom decoded by its
       tag ([RelKey n], or [ConstKey kn]), [inductive] and [Sorts.t]
       values, compared with [Environ.QConstant.equal], [Environ.QInd.equal]
       and [Conversion.sort_cmp_universes pb'] as [Vconv] does, where [pb']
       is the problem the checker has at the two sorts ([pb] at the head
       and through codomains of products, [Conv] everywhere else);
     - the universe instances: the levels of an instance word read as
       [Univ.Level.t] blocks, a sort instantiated by
       [UVars.subst_instance_sort], a constant or an inductive type
       polymorphic when its universe context is not empty (as [Vconv]'s
       [table_key_instance] and [conv_atom]), two instances compared with
       [Conversion.convert_instances ~flex:false]; a cumulative inductive
       type is not decoded (OUTSIDE);
     - the re-entries, built by the checker as [conv3] builds them
       ([apply_fresh3], [apply_whd3], [type_of_switch3], [branch_arg3],
       [apply_switch3], [conv_fix3]'s types and [mk_fix_body3],
       [conv_cofix3]'s types and [mk_cofix_body3]) from
       primitives: [Vmvalues.val_of_rel], a block allocation (closures
       with raw code pointers, as [rocq_set_bytecode_field] writes them),
       a [MAKEACCU n] fragment ([Vmvalues.mkAccuCode n]), and one run of
       the real interpreter ([Vmsymtable.vm_interp]) after vm.ml's stack
       set-up ([rocq_push_ra], [rocq_push_vstack]) on the code, stack,
       environment and frame the checker read from words;
   - reference: the kernel's standard conversion for [pb]
     ([Conversion.conv] or [Conversion.conv_leq]), as a third opinion.

   Every value the checker reads (the two values, every re-entry result,
   recursively through product domains, block fields, accumulator
   arguments, switch stacks, fixpoints, cofixpoints and their arguments)
   is also cross-checked: the model's readers ([whd_val_c],
   [closure_arity3_c], [read_switch_c], [read_annot_c], [read_fix_c],
   [read_cofix_c], [current_cofix_c]) on its words against Rocq's
   [Vmvalues.whd_val], [closure_arity], the [vswitch] record,
   [current_fix], [fix_types], [rec_args], [fix_env], [current_cofix],
   [cofix_types] and [cofix_env]. A difference is a reader DIFF.

   Verdicts:
   - [AGREE]    same answer (flagged if the standard conversion differs);
   - [KNOWN]    Vconv says convertible, conv3 and the standard conversion
                say not convertible, a stuck match over extended tags was
                compared, and the Rocq under test has Rocq 9.3.0's
                [branch_arg] (rocq-prover/rocq#22760, probed at load time);
   - [KNOWN]    Vconv raises the anomaly of [Vm.decompose_vfun2] (a
                closure of arity 0: a fixpoint body without a leading
                lambda, as convdiff's KNOWN) and the checker stops on the
                arity ([SArity]);
   - [GAP]      the checker stops on a cofixpoint it does not read: a
                word Rocq reads as [Vcofix] that [whd_val_c] does not read,
                or a cofixpoint whose block [read_cofix_c] does not read
                ([SCofix]);
   - [OUTSIDE]  the checker stops on an atom outside the fragment
                (a section variable or an evar: [VarKey], [EvarKey], or
                a cumulative inductive type), or on an instance it does
                not decode (with qualities);
   - [SKIP]     the bytecode compiler rejects a term;
   - [DIFF]     anything else, or a reader difference. *)

module M = Vmc_conv3_model

(* ------------------------------------------------------------------------ *)
(* Numbers *)

let rec nat_of_int_acc acc n = if n <= 0 then acc else nat_of_int_acc (M.S acc) (n - 1)
let nat_of_int n = nat_of_int_acc M.O n
let int_of_nat n = let rec go acc = function M.O -> acc | M.S n -> go (acc + 1) n in go 0 n

let rec pos_of_int n =
  if n = 1 then M.XH
  else if n land 1 = 0 then M.XO (pos_of_int (n lsr 1))
  else M.XI (pos_of_int (n lsr 1))
let rec int_of_pos = function
  | M.XH -> 1
  | M.XO p -> 2 * int_of_pos p
  | M.XI p -> 2 * int_of_pos p + 1
let z_of_int n = if n = 0 then M.Z0 else if n > 0 then M.Zpos (pos_of_int n) else M.Zneg (pos_of_int (- n))
let int_of_z = function M.Z0 -> 0 | M.Zpos p -> int_of_pos p | M.Zneg p -> - (int_of_pos p)

(* ------------------------------------------------------------------------ *)
(* The live heap as a model heap

   A block met by the checker gets an identity (a positive), and the table
   [objs] keeps the OCaml value: it is a GC root, so the value stays alive
   and is updated when the collector moves it. Blocks are never written
   after their initialisation (ConvL3.v), so a block's reading is cached.
   A closure has one identity: [current_cofix3] compares the closure of a
   cofixpoint with the closures of its block as words (OCaml's physical
   equality in [current_cofix]), so [register] looks a closure up among
   the closures already met. Another block met twice may get two
   identities: the readers never compare them. The only write to an
   existing block, the memoisation of a forced cofixpoint (its accumulator
   gets a new atom), changes nothing the readers see: the atom of either
   tag has the closure of the body as field 0 ([wv_cofix]). *)

let objs : Obj.t array ref = ref (Array.make 1024 (Obj.repr 0))
let nobjs = ref 0
let blocks : (int, M.block) Hashtbl.t = Hashtbl.create 1024
let atoms : (int, Obj.t) Hashtbl.t = Hashtbl.create 16

let closure_ids : int list ref = ref []

let reset_heap () =
  objs := Array.make 1024 (Obj.repr 0); nobjs := 0; Hashtbl.reset blocks; closure_ids := []

let rec register (o : Obj.t) : int =
  if Obj.tag o = Obj.closure_tag then
    match List.find_opt (fun i -> (!objs).(i) == o) !closure_ids with
    | Some i -> i
    | None -> let i = register_new o in closure_ids := i :: !closure_ids; i
  else register_new o

and register_new (o : Obj.t) : int =
  if !nobjs + 1 >= Array.length !objs then begin
    let a = Array.make (2 * Array.length !objs) (Obj.repr 0) in
    Array.blit !objs 0 a 0 (Array.length !objs); objs := a
  end;
  incr nobjs; (!objs).(!nobjs) <- o; !nobjs

let obj_of_blk (b : M.positive) : Obj.t =
  let i = int_of_pos b in
  if i < 1 || i > !nobjs then failwith "conv3diff: unknown block" else (!objs).(i)

(* A code address as a model code index: OCaml's opcode_t is int32_t. *)
let code_index (addr : nativeint) : M.z =
  if Nativeint.rem addr 4n <> 0n then failwith "conv3diff: misaligned code pointer";
  z_of_int (Nativeint.to_int (Nativeint.div addr 4n))

let word_of_obj (o : Obj.t) : M.word =
  if Obj.is_int o then M.WInt (z_of_int (Obj.obj o : int))
  else if Obj.size o = 0 then begin
    (* a static atom: Atom(tag) *)
    Hashtbl.replace atoms (Obj.tag o) o; M.WAtom (z_of_int (Obj.tag o))
  end
  else if Obj.tag o = Obj.infix_tag then
    (* function [off/3] of a block of mutually recursive closures *)
    let off = Obj.size o in
    M.WInfix (pos_of_int (register (Obj.add_offset o (Int32.of_int (- off * 8)))), z_of_int off)
  else M.WPtr (pos_of_int (register o))

let obj_of_word (w : M.word) : Obj.t =
  match w with
  | M.WInt n -> Obj.repr (int_of_z n)
  | M.WPtr b -> obj_of_blk b
  | M.WInfix (b, k) -> Obj.add_offset (obj_of_blk b) (Int32.of_int (8 * int_of_z k))
  | M.WAtom t -> Hashtbl.find atoms (int_of_z t)
  | M.WCode _ | M.WRet _ -> failwith "conv3diff: a code word is not a value"

(* An odd raw word: an OCaml integer (an info word, an Infix header). *)
let int_word (r : nativeint) : M.word = M.WInt (z_of_int (Nativeint.to_int (Nativeint.shift_right r 1)))

(* The fields of a block as model words. A closure ([Closure_tag]): up to
   its environment (the start of environment of its info word, field 1),
   every third field from 0 is a code pointer, the others are info words
   and Infix headers (ModelFix's [rec_funs]); then values. A bytecode
   wrapper ([Abstract_tag], [tcode]): a code pointer. Other unscanned
   blocks (strings, floats, custom blocks) are not read by the model:
   their fields are placeholders. A block of tag 0 and size 1, which
   [whd_val] reads as an array (vmvalues.ml:366-368), is a [Parray] handle
   when its field has the shape of [Array (a, def)] or [Updated (i, v, p)]
   (parray.ml:82-84; the levels of a universe instance are an OCaml array
   of size 1 of a record [{ hash; data }], which is not that shape):
   it is the model's abstract block [Block parray_tag (def :: elements)]
   of its logical value, read with [Parray.to_array], which reroots the
   handle as [Parray.fold_left2] does in [Vconv]. *)
let parray_tag = 256

let is_parray (o : Obj.t) : bool =
  Obj.tag o = 0 && Obj.size o = 1 &&
  let k = Obj.field o 0 in
  Obj.is_block k &&
  ((Obj.tag k = 0 && Obj.size k = 2 && Obj.is_block (Obj.field k 0) && Obj.tag (Obj.field k 0) = 0) ||
   (Obj.tag k = 1 && Obj.size k = 3 && Obj.is_int (Obj.field k 0) && Obj.is_block (Obj.field k 2)
    && Obj.tag (Obj.field k 2) = 0 && Obj.size (Obj.field k 2) = 1))

let block_of_obj (o : Obj.t) : M.block =
  let tag = Obj.tag o and size = Obj.size o in
  if is_parray o then begin
    let (es, d) = Parray.to_array (Obj.obj o : Obj.t Parray.t) in
    { M.blk_tag = z_of_int parray_tag;
      M.blk_fields = word_of_obj d :: Array.to_list (Array.map word_of_obj es) }
  end else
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
    else if tag >= Obj.no_scan_tag then List.init size (fun _ -> M.WInt M.Z0)
    else List.init size (fun i -> word_of_obj (Obj.field o i)) in
  { M.blk_tag = z_of_int tag; M.blk_fields = fields }

let look () (b : M.positive) : M.block option =
  let i = int_of_pos b in
  match Hashtbl.find_opt blocks i with
  | Some bl -> Some bl
  | None ->
    if i < 1 || i > !nobjs then None
    else begin
      let bl = block_of_obj (!objs).(i) in
      Hashtbl.replace blocks i bl; Some bl
    end

(* The code: [rocq_int_tcode] reads the code word at an offset of the code
   pointer of a [tcode] (an [Abstract_tag] block whose field is the code
   pointer); [code_ptr] is such a block, pointed at the address. *)
external int_tcode : Obj.t -> int -> int = "rocq_int_tcode"
let code_ptr = Obj.new_block Obj.abstract_tag 1
let code (c : M.z) : M.z option =
  Obj.set_raw_field code_ptr 0 (Nativeint.mul 4n (Nativeint.of_int (int_of_z c)));
  Some (z_of_int (int_tcode code_ptr 0))

(* ------------------------------------------------------------------------ *)
(* Payload decoders *)

(* The payload of an [Aid] atom: OCaml's [id_key] (vmvalues.ml:248-252),
   read by its tag: [ConstKey] 0 and [VarKey] 1 hold a block ([Constant.t],
   [Id.t]), [RelKey] 2 and [EvarKey] 3 an immediate. *)
let dec_key (p : M.word) : Vmvalues.id_key option =
  let o = obj_of_word p in
  if not (Obj.is_block o) || Obj.size o <> 1 then None
  else match Obj.tag o with
    | 0 | 1 when Obj.is_block (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
    | 2 | 3 when Obj.is_int (Obj.field o 0) -> Some (Obj.obj o : Vmvalues.id_key)
    | _ -> None

let dec_rel (_h : unit) (p : M.word) : M.nat option =
  match dec_key p with
  | Some (Vmvalues.RelKey n) -> Some (nat_of_int n)
  | Some (Vmvalues.ConstKey _ | Vmvalues.VarKey _ | Vmvalues.EvarKey _) | None -> None

let dec_const (_h : unit) (p : M.word) : Names.Constant.t option =
  match dec_key p with
  | Some (Vmvalues.ConstKey c) -> Some c
  | Some (Vmvalues.RelKey _ | Vmvalues.VarKey _ | Vmvalues.EvarKey _) | None -> None

(* Is the constant universe-polymorphic? ([Vconv.table_key_instance]: its
   stack then starts with a universe instance) *)
let const_poly env (c : Names.Constant.t) : bool =
  not (UVars.AbstractContext.is_constant (Environ.constant_context env c))

(* A level of an instance: a [Univ.Level.t], a block [{ hash; data }]. *)
let dec_level (_h : unit) (w : M.word) : Univ.Level.t option =
  match obj_of_word w with
  | o when Obj.is_block o && Obj.tag o = 0 && Obj.size o = 2 && Obj.is_int (Obj.field o 0) ->
    Some (Obj.obj o : Univ.Level.t)
  | _ -> None
  | exception _ -> None

(* The instance of the levels [ls], without qualities (the checker reads
   only instances without qualities, [inst_words_c]). *)
let instance_of_levels (ls : Univ.Level.t list) : UVars.Instance.t =
  UVars.Instance.of_array ([||], Array.of_list ls)

(* [Vmvalues.whd_accu]'s instantiation of a sort atom. *)
let subst_sort (ls : Univ.Level.t list) (s : Sorts.t) : Sorts.t =
  UVars.subst_instance_sort (instance_of_levels ls) s

(* A cumulative inductive type is outside [conv3] ([Vconv] compares its
   instances with its variances). *)
let dec_ind env (p : M.word) : Names.inductive option =
  match obj_of_word p with
  | o when Obj.is_block o && Obj.tag o = 0 && Obj.size o = 2 && Obj.is_int (Obj.field o 1) ->
    let ind = (Obj.obj o : Names.inductive) in
    if (Environ.lookup_mind (fst ind) env).Declarations.mind_variance <> None then None else Some ind
  | _ -> None

(* Is the inductive type universe-polymorphic? ([Vconv.conv_atom]: its
   stack then starts with a universe instance) *)
let ind_poly env ((mi, _) : Names.inductive) : bool =
  not (UVars.AbstractContext.is_constant
         (Declareops.inductive_polymorphic_context (Environ.lookup_mind mi env)))

let dec_sort (p : M.word) : Sorts.t option = Some (Obj.obj (obj_of_word p) : Sorts.t)

(* ------------------------------------------------------------------------ *)
(* Reader cross-check: the model's readers against Rocq's on a value *)

let fuel = 100_000
let nfuel = nat_of_int fuel
let mismatches : string list ref = ref []
let checked = ref 0
let mismatch s = if not (List.mem s !mismatches) then mismatches := s :: !mismatches

let rec pp_word = function
  | M.WInt n -> Printf.sprintf "int %d" (int_of_z n)
  | M.WPtr b -> Printf.sprintf "ptr #%d" (int_of_pos b)
  | M.WAtom t -> Printf.sprintf "atom %d" (int_of_z t)
  | M.WCode c -> Printf.sprintf "code %x" (4 * int_of_z c)
  | M.WRet c -> Printf.sprintf "ret %x" (4 * int_of_z c)
  | M.WInfix (b, k) -> Printf.sprintf "infix #%d+%d" (int_of_pos b) (int_of_z k)

let pp_kind (k : Vmvalues.kind) = Pp.string_of_ppcmds (Vmvalues.pr_kind k)

let is_cofix_kind (k : Vmvalues.kind) =
  match k with
  | Values.Vcofix _ -> true
  | _ -> false

let same (w : M.word) (o : Obj.t) = obj_of_word w == o

(* What the cross-check met, over the whole run (printed by the summary):
   evidence that the corpus exercises each reader. *)
let features : (string, int) Hashtbl.t = Hashtbl.create 16
let ext_switch_seen = ref false   (* in the current pair *)
let feature f =
  if f = "switch: extended tags" then ext_switch_seen := true;
  Hashtbl.replace features f (1 + (match Hashtbl.find_opt features f with Some n -> n | None -> 0))

let budget = ref 0

(* The sort atom of payload [p] (the field of [at]) and the instance
   word [u], read as Rocq reads them. *)
let same_instance (p_obj : Obj.t) (p : M.word) (u : M.word) : bool =
  same p p_obj &&
  (match M.dec_inst_c look dec_level () u with
   | Some ls -> UVars.Instance.equal (instance_of_levels ls) (Vmvalues.uni_instance (Obj.obj (obj_of_word u)))
   | None -> false)

(* A universe instance met where Rocq reads values (a switch stack, an
   environment): code reads it, [whd_val] never does. *)
let is_instance (o : Obj.t) : bool =
  Obj.is_block o && Obj.tag o = 0 && Obj.size o = 2 &&
  M.dec_inst_c look dec_level () (word_of_obj o) <> None

let rec crosscheck depth (o : Obj.t) =
  if depth > 0 && !budget > 0 && is_instance o then feature "universe instance (not a value)"
  else if depth > 0 && !budget > 0 then begin
    decr budget; incr checked;
    let w = word_of_obj o in
    let rk = Vmvalues.whd_val (Obj.obj o) in
    let mw = M.whd_val_c look code nfuel () w in
    let bad what = mismatch (Printf.sprintf "%s: model reads %s, Rocq reads %s" what
                               (match mw with None -> "nothing" | Some _ -> "another kind") (pp_kind rk)) in
    match rk, mw with
    | Values.Vconst n, Some (M.W3const z) -> feature "integer"; if int_of_z z <> n then bad "integer"
    | Values.Vblock b, Some (M.W3block (t, fs)) ->
      feature (if Vmvalues.bsize b = 0 then "static atom block" else "block");
      if Vmvalues.btag b >= Obj.last_non_constant_constructor_tag then feature "block of extended tag";
      if int_of_z t <> Vmvalues.btag b || List.length fs <> Vmvalues.bsize b then bad "block"
      else List.iteri (fun i f ->
          let v = Obj.repr (Vmvalues.bfield b i) in
          if not (same f v) then bad "block field";
          crosscheck (depth - 1) v) fs
    | Values.Vprod p, Some (M.W3prod (d, c)) ->
      feature "product";
      if not (same d (Obj.repr (Vmvalues.dom p)) && same c (Obj.repr (Vmvalues.codom p))) then bad "product";
      crosscheck (depth - 1) (Obj.repr (Vmvalues.dom p))
    | Values.Vfun f, Some (M.W3fun _) ->
      feature (if M.is_opc code (match M.closure_of_c look () w with Some (c, _) -> c | None -> M.Z0) M.RESTART
               then "closure: partial application (RESTART)" else "closure");
      if Obj.size o > 2 then feature "closure with environment";
      let ra = try Some (Vmvalues.closure_arity f) with Failure _ -> None in
      let ma = Option.map int_of_z (M.closure_arity3_c look code () w) in
      if ra <> ma then
        mismatch (Printf.sprintf "closure arity: model %s, Rocq %s"
                    (match ma with Some a -> string_of_int a | None -> "none")
                    (match ra with Some a -> string_of_int a | None -> "failure"))
    | Values.Vaccu (a, stk), Some (M.W3accu (_, a3, stk3)) ->
      let ao = Obj.repr a in
      (* the first argument of a universe-polymorphic constant or
         inductive type is its instance, not a value *)
      let inst_first = ref (match a with
          | Vmvalues.Aid (Vmvalues.ConstKey c) -> const_poly (Global.env ()) c
          | Vmvalues.Aind ind -> ind_poly (Global.env ()) ind
          | _ -> false) in
      feature (match a3, a with
          | M.A3id _, Vmvalues.Aid (Vmvalues.ConstKey _) -> "accumulator: constant"
          | M.A3id _, _ -> "accumulator: variable" | M.A3ind _, _ -> "accumulator: inductive type"
          | M.A3sort _, _ -> "accumulator: sort"
          | M.A3sort_inst _, _ -> "accumulator: sort applied to an instance"
          | M.A3rel _, _ -> "accumulator: function of a fixpoint copy (MAKEACCU)");
      let atom_ok = match a3 with
        | M.A3id p -> Obj.tag ao = 0 && same p (Obj.field ao 0)
        | M.A3ind p -> Obj.tag ao = 1 && same p (Obj.field ao 0)
        | M.A3sort p -> Obj.tag ao = 2 && same p (Obj.field ao 0)
        | M.A3sort_inst (p, u) ->
          (* Rocq's atom is the instantiated sort, a new value *)
          (match a, M.sort_c look dec_sort dec_level subst_sort () a3 with
           | Vmvalues.Asort s, Some s3 -> Sorts.equal s s3 && same_instance (Obj.field (Obj.field o 2) 0) p u
           | _ -> false)
        | M.A3rel n ->
          (* [whd_val] on a [VCaccu] closure: [Aid (RelKey (int_tcode (fun_code o) 1))] *)
          (match a with Vmvalues.Aid (Vmvalues.RelKey m) -> m = int_of_z n | _ -> false) in
      if not atom_ok then bad "atom";
      if List.length stk <> List.length stk3 then bad "accumulator stack"
      else List.iter2 (fun z z3 -> match z, z3 with
          | Vmvalues.Zapp args, M.Z3app ws ->
            feature "accumulator arguments";
            if Vmvalues.nargs args <> List.length ws then bad "accumulator arguments"
            else List.iteri (fun i w ->
                let v = Obj.repr (Vmvalues.arg args i) in
                if not (same w v) then bad "accumulator argument";
                if i = 0 && !inst_first then begin
                  feature (match a with
                      | Vmvalues.Aind _ -> "universe instance of an inductive type"
                      | _ -> "universe instance of a constant");
                  match M.dec_inst_c look dec_level () w with
                  | Some ls when UVars.Instance.equal (instance_of_levels ls) (Vmvalues.uni_instance (Obj.obj v)) -> ()
                  | _ -> bad "universe instance"
                end
                else crosscheck (depth - 1) v) ws;
            inst_first := false
          | Vmvalues.Zswitch sw, M.Z3switch z ->
            feature (if sw.Vmvalues.sw_annot.Vmvalues.tailcall then "switch: tail" else "switch: non-tail");
            if Array.length sw.Vmvalues.sw_stk > 0 then feature "switch: with a stack";
            if Array.exists (fun (t, a) -> t >= Obj.last_non_constant_constructor_tag && a > 0)
                sw.Vmvalues.sw_annot.Vmvalues.rtbl then feature "switch: extended tags";
            if not (same z (Obj.repr sw)) then bad "switch record";
            crosscheck_switch depth sw z
          | Vmvalues.Zfix (f, args), M.Z3fix (f3, ws) ->
            feature "accumulator: stuck fixpoint (fix_app)";
            if not (same f3 (Obj.repr f)) then bad "fix_app fixpoint";
            if Vmvalues.nargs args <> List.length ws then bad "fix_app arguments"
            else List.iteri (fun i w ->
                let v = Obj.repr (Vmvalues.arg args i) in
                if not (same w v) then bad "fix_app argument";
                crosscheck (depth - 1) v) ws;
            crosscheck (depth - 1) (Obj.repr f)
          | Vmvalues.Zproj n, M.Z3proj m ->
            feature "accumulator: stuck projection";
            if n <> int_of_z m then bad "projection index"
          | _ -> bad "zipper") stk stk3
    | Values.Vfix (f, oargs), Some (M.W3fix (_, f3, margs)) ->
      let fo = Obj.repr f in
      if not (same f3 fo) then bad "fixpoint";
      (match oargs, margs with
       | None, None ->
         feature (if Obj.tag fo = Obj.infix_tag then "fixpoint (Infix pointer)" else "fixpoint")
       | Some args, Some ws ->
         feature "fixpoint: partial application (VCfix_partial)";
         if Vmvalues.nargs args <> List.length ws then bad "fixpoint arguments"
         else List.iteri (fun i w ->
             let v = Obj.repr (Vmvalues.arg args i) in
             if not (same w v) then bad "fixpoint argument";
             crosscheck (depth - 1) v) ws
       | _ -> bad "fixpoint arguments");
      crosscheck_fix depth f f3
    | Values.Vcofix (vcf, to_up, oargs), Some (M.W3cofix (w3, cf3, margs)) ->
      let cfo = Obj.repr vcf in
      if not (same cf3 cfo) then bad "cofixpoint closure";
      if not (same w3 (Obj.repr to_up)) then bad "cofixpoint accumulator";
      let ao = Obj.field o 2 in
      feature (if Obj.tag ao = Vmvalues.cofix_evaluated_tag then "cofixpoint (evaluated)" else "cofixpoint");
      (match oargs, margs with
       | None, None -> ()
       | Some args, Some ws ->
         feature "cofixpoint: applied";
         if Vmvalues.nargs args <> List.length ws then bad "cofixpoint arguments"
         else List.iteri (fun i w ->
             let v = Obj.repr (Vmvalues.arg args i) in
             if not (same w v) then bad "cofixpoint argument";
             crosscheck (depth - 1) v) ws
       | _ -> bad "cofixpoint arguments");
      crosscheck_cofix depth vcf cf3
    | Values.Varray _, _ when not (is_parray o) ->
      mismatch "array: Rocq reads an array, the block is not a Parray handle"
    | Values.Varray t, Some (M.W3array (es, d)) ->
      feature "array";
      let (ts, td) = Parray.to_array t in
      if Array.length ts <> List.length es then bad "array length"
      else begin
        List.iteri (fun i e ->
            let v = Obj.repr ts.(i) in
            if not (same e v) then bad "array element";
            crosscheck (depth - 1) v) es;
        if not (same d (Obj.repr td)) then bad "array default";
        crosscheck (depth - 1) (Obj.repr td)
      end
    | _, None when is_cofix_kind rk -> feature "cofixpoint (not read)"
    | (Values.Vint64 _ | Values.Vfloat64 _ | Values.Vstring _), None -> ()
    | _ -> bad "value"
  end

and crosscheck_switch depth (sw : Vmvalues.vswitch) (z : M.word) =
  let open Vmvalues in
  match M.read_switch_c look () z with
  | None -> mismatch "switch record: model reads nothing"
  | Some s3 ->
    let tcode_index (t : tcode) = code_index (Obj.raw_field (Obj.repr t) 0) in
    if s3.M.s3_type_code <> tcode_index sw.sw_type_code || s3.M.s3_code <> tcode_index sw.sw_code
    then mismatch "switch record: code pointers";
    if not (same s3.M.s3_annot (Obj.repr sw.sw_annot) && same s3.M.s3_env (Obj.repr sw.sw_env))
    then mismatch "switch record: annotation or environment";
    if List.length s3.M.s3_stk <> Array.length sw.sw_stk then mismatch "switch record: stack size"
    else List.iteri (fun i w ->
        if not (same w (Obj.repr sw.sw_stk.(i))) then mismatch "switch record: stack";
        crosscheck (depth - 1) (Obj.repr sw.sw_stk.(i))) s3.M.s3_stk;
    match M.read_annot_c look () s3.M.s3_annot with
    | None -> mismatch "switch annotation: model reads nothing"
    | Some (rt, tc) ->
      let rt = List.map (fun (t, a) -> int_of_z t, int_of_z a) rt in
      if rt <> Array.to_list sw.sw_annot.rtbl then mismatch "switch annotation: rtbl";
      if tc <> sw.sw_annot.tailcall then mismatch "switch annotation: tailcall"

(* [read_fix_c] against [current_fix], [fix_types], [rec_args] (the operand
   of each GRABREC) and [fix_env]; then the free variables of the block. *)
and crosscheck_fix depth (f : Vmvalues.vfix) (f3 : M.word) =
  match M.read_fix_c look () f3 with
  | None -> mismatch "fixpoint block: model reads nothing"
  | Some r ->
    let fb = Vmvalues.first_fix f in
    if int_of_nat r.M.fb_idx <> Vmvalues.current_fix f then mismatch "fixpoint: current_fix";
    let tys = Vmvalues.fix_types fb in
    let tcode_index (t : Vmvalues.tcode) = code_index (Obj.raw_field (Obj.repr t) 0) in
    if List.length r.M.fb_tcodes <> Array.length tys then mismatch "fixpoint: number of functions"
    else List.iteri (fun i c -> if c <> tcode_index tys.(i) then mismatch "fixpoint: type code")
        r.M.fb_tcodes;
    let ra = Vmvalues.rec_args f in
    if List.length r.M.fb_codes <> Array.length ra then mismatch "fixpoint: number of codes"
    else List.iteri (fun i c ->
        match code (z_of_int (int_of_z c + 1)) with
        | Some z when int_of_z z = ra.(i) -> ()
        | _ -> mismatch "fixpoint: recursive argument") r.M.fb_codes;
    if not (same (M.fix_env_c r) (Obj.repr (Vmvalues.fix_env fb))) then mismatch "fixpoint: environment";
    let nf = List.length r.M.fb_tcodes and fs = r.M.fb_fields in
    let fbo = Obj.repr fb in
    if List.length fs <> Obj.size fbo then mismatch "fixpoint: block size"
    else List.iteri (fun i w ->
        if i >= 3 * nf - 1 && i < Obj.size fbo - 1 then begin
          feature "fixpoint: free variable";
          let v = Obj.field fbo i in
          if not (same w v) then mismatch "fixpoint: free variable";
          crosscheck (depth - 1) v
        end) fs

(* [read_cofix_c] and [current_cofix_c] against [current_cofix],
   [cofix_types] (their number and code pointers) and [cofix_env]; then the
   free variables of the closure. *)
and crosscheck_cofix depth (vcf : Vmvalues.vcofix) (cf3 : M.word) =
  match M.read_cofix_c look code nfuel () cf3 with
  | None -> mismatch "cofixpoint block: model reads nothing"
  | Some ((fs, tcs), cfs) ->
    let tys = Vmvalues.cofix_types vcf in
    let tcode_index (t : Vmvalues.tcode) = code_index (Obj.raw_field (Obj.repr t) 0) in
    let nf = Array.length tys in
    if List.length tcs <> nf then mismatch "cofixpoint: number of cofixpoints"
    else List.iteri (fun i c -> if c <> tcode_index tys.(i) then mismatch "cofixpoint: type code") tcs;
    (match M.current_cofix_c cf3 cfs with
     | Some i when int_of_nat i = Vmvalues.current_cofix vcf -> ()
     | _ -> mismatch "cofixpoint: current_cofix");
    if not (same cf3 (Obj.repr (Vmvalues.cofix_env vcf))) then mismatch "cofixpoint: environment";
    let cfo = Obj.repr vcf in
    if List.length fs <> Obj.size cfo then mismatch "cofixpoint: closure size"
    else List.iteri (fun i w ->
        if i >= nf + 2 && i < Obj.size cfo - 1 then begin
          feature "cofixpoint: free variable";
          let v = Obj.field cfo i in
          if not (same w v) then mismatch "cofixpoint: free variable";
          crosscheck (depth - 1) v
        end) fs

let crosscheck_word (w : M.word) = budget := 20_000; crosscheck 200 (obj_of_word w)

(* ------------------------------------------------------------------------ *)
(* Re-entries: vm.ml's functions *)

let oracle_error : string option ref = ref None
(* After a reader difference no more re-entry is run: the interpreter
   would run on inputs the model misread (and may crash). *)
let oracle name f =
  if !mismatches <> [] then None else
  try let r = f () in r
  with e when CErrors.noncritical e || (match e with Assert_failure _ -> true | _ -> false) ->
    (if !oracle_error = None then oracle_error := Some (name ^ ": " ^ Printexc.to_string e)); None

let result (v : Vmvalues.values) : M.word =
  let w = word_of_obj (Obj.repr v) in crosscheck_word w; w

(* The primitives are vm.ml's: its externals, and [Vmsymtable.vm_interp]
   (vm.ml's [interprete]); every input comes from the checker: the code
   index of the closure, the arguments, the switch record's code, stack
   and environment as the model read them, the tail-call flag and the
   branch argument. vm.ml's own [stop] and [popstop_code] are not exported:
   this plugin allocates the same code ([rocq_pushpop]: [STOP], or
   [POP n; STOP]). *)
external push_ra : Vmvalues.tcode -> unit = "rocq_push_ra"
external push_vstack : Vmvalues.vstack -> int -> unit = "rocq_push_vstack"
external mk_popstop_code : int -> Vmvalues.tcode = "rocq_pushpop"

let popstop_tbl : (int, Vmvalues.tcode) Hashtbl.t = Hashtbl.create 16
let popstop_code n =
  match Hashtbl.find_opt popstop_tbl n with
  | Some c -> c
  | None -> let c = mk_popstop_code n in Hashtbl.replace popstop_tbl n c; c
let stop = popstop_code 0

(* A [tcode] for a model code index. *)
let tcode_of_index (c : M.z) : Vmvalues.tcode =
  let b = Obj.new_block Obj.abstract_tag 1 in
  Obj.set_raw_field b 0 (Nativeint.mul 4n (Nativeint.of_int (int_of_z c)));
  Obj.obj b

let value (w : M.word) : Vmvalues.values = Obj.obj (obj_of_word w)
let vstack (ws : M.word list) : Vmvalues.vstack = Array.of_list (List.map value ws)

let fresh () k m =
  oracle "val_of_rel" (fun () ->
      let k = int_of_nat k in
      Some ((), List.init (int_of_nat m) (fun i -> result (Vmvalues.val_of_rel (k + i)))))

(* A new block. A closure ([mk_fix_body3]'s copy of a block of fixpoints
   and its body closures) has code pointers ([WCode]), written raw as
   [rocq_set_bytecode_field] writes them, and info words or Infix headers
   ([WInt] of the raw word, see [int_word]); its info word (field 1) is
   written first, so that the collector, which scans a closure from the
   start of environment it gives, never scans a code pointer. *)
type field = Raw of nativeint | Val of Obj.t

let alloc () t ws =
  oracle "alloc" (fun () ->
      let t = int_of_z t in
      if t = Obj.closure_tag then begin
        let fs = List.map (function
            | M.WCode c -> Raw (Nativeint.mul 4n (Nativeint.of_int (int_of_z c)))
            | M.WInt n -> Val (Obj.repr (int_of_z n))
            | w -> Val (obj_of_word w)) ws in
        let n = List.length fs in
        if n < 2 then None
        else begin
          let b = Obj.new_block Obj.closure_tag n in
          (match List.nth fs 1 with Val v when Obj.is_int v -> Obj.set_field b 1 v
                                  | _ -> failwith "conv3diff: a closure without an info word");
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

(* [apply_varray]: [push_ra stop], the arguments, then the closure's code
   with the closure as accumulator and environment. *)
let apply () c vf args =
  oracle "apply_varray" (fun () ->
      let n = List.length args in
      if n = 0 then None
      else begin
        let tc = tcode_of_index c and args = vstack args and f = value vf in
        push_ra stop;
        push_vstack args 0;
        Some ((), result (Vmsymtable.vm_interp tc f (Obj.magic f : Vmvalues.vm_env) (n - 1)))
      end)

(* [type_of_switch]. *)
let tysw () (sw : M.vswitch3) =
  oracle "type_of_switch" (fun () ->
      let tc = tcode_of_index sw.M.s3_type_code and stk = vstack sw.M.s3_stk in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word sw.M.s3_env) in
      push_vstack stk 0;
      Some ((), result (Vmsymtable.vm_interp tc Vmvalues.crazy_val env 0)))

(* [apply_switch]; the stack size to reserve is the annotation's
   [max_stack_size] (not read by the model: a resource, not a value). *)
let branch () (sw : M.vswitch3) tailcall arg =
  oracle "apply_switch" (fun () ->
      let c = tcode_of_index sw.M.s3_code and stk = vstack sw.M.s3_stk in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word sw.M.s3_env) in
      let mss = (Obj.obj (Obj.field (obj_of_word sw.M.s3_annot) 2) : int) in
      let a = value arg in
      if tailcall then (push_ra stop; push_vstack stk mss)
      else (push_vstack stk mss; push_ra (popstop_code (Array.length stk)));
      Some ((), result (Vmsymtable.vm_interp c a env 0)))

(* [reduce_fix]'s run of a type: [interprete c crazy_val (fix_env fb) 0],
   with an empty stack. *)
let fixtype () tc et =
  oracle "reduce_fix (types)" (fun () ->
      let c = tcode_of_index tc in
      let env : Vmvalues.vm_env = Obj.obj (obj_of_word et) in
      Some ((), result (Vmsymtable.vm_interp c Vmvalues.crazy_val env 0)))

(* [relaccu_code n]: a [MAKEACCU n] fragment ([Vmvalues.mkAccuCode n], as
   vmvalues.ml allocates them), one per level. MAKEACCU reads the atom
   table [Vmvalues.get_atom_rel ()] at [n]: vmvalues.ml grows it in
   [relaccu_code]; this plugin only uses levels the table covers. *)
let accu_tbl : (int, Vmvalues.tcode) Hashtbl.t = Hashtbl.create 16
let makeaccu n =
  oracle "mkAccuCode" (fun () ->
      let n = int_of_nat n in
      if n >= Array.length (Vmvalues.get_atom_rel ()) then None
      else begin
        let c = match Hashtbl.find_opt accu_tbl n with
          | Some c -> c
          | None -> let c = Vmvalues.mkAccuCode n in Hashtbl.replace accu_tbl n c; c in
        Some (code_index (Obj.raw_field (Obj.repr c) 0))
      end)

(* The static [accumulate] code: the code pointer of a fresh variable
   ([obj_of_atom]). *)
let accumulate_index = code_index (Obj.raw_field (Obj.repr (Vmvalues.val_of_rel 0)) 0)

(* The model re-enters the machine only on a heap without dangling pointer
   ([GC.heap_ptrs]). The heap here is OCaml's own, which this plugin cannot
   walk: the condition is assumed of it, not checked. *)
let heap_closed () = true

let ops = { M.so_code = code; M.so_accumulate = accumulate_index; M.so_fresh = fresh; M.so_alloc = alloc; M.so_apply = apply;
            M.so_type = tysw; M.so_branch = branch; M.so_fixtype = fixtype; M.so_makeaccu = makeaccu;
            M.so_ptrs = heap_closed }

(* ------------------------------------------------------------------------ *)
(* The three sides *)

exception Outside of string

type answer = Conv | NotConv | NoAnswer of string

let string_of_answer = function
  | Conv -> "convertible"
  | NotConv -> "not convertible"
  | NoAnswer s -> "no answer (" ^ s ^ ")"

(* The conversion problem of a comparison: Rocq's and the model's. *)
type pb = Conversion.conv_pb
let string_of_pb = function Conversion.CONV -> "CONV" | Conversion.CUMUL -> "CUMUL"
let model_pb = function Conversion.CONV -> M.Conv | Conversion.CUMUL -> M.Cumul
let rocq_pb = function M.Conv -> Conversion.CONV | M.Cumul -> Conversion.CUMUL

let real_side pb env sigma t1 t2 : answer =
  match Vconv.vm_conv_gen pb sigma env
          (Environ.universes env, Conversion.checked_universes) t1 t2 with
  | Result.Ok _ -> Conv
  | Result.Error _ -> NotConv
  | exception (Sys.Break as e) -> raise e
  | exception e -> NoAnswer ("exception " ^ Printexc.to_string e)

let reference_side pb env t1 t2 : answer =
  match (match pb with Conversion.CONV -> Conversion.conv env t1 t2
                     | Conversion.CUMUL -> Conversion.conv_leq env t1 t2) with
  | Result.Ok () -> Conv
  | Result.Error () -> NotConv
  | exception (Sys.Break as e) -> raise e
  | exception e -> NoAnswer ("exception " ^ Printexc.to_string e)

let string_of_stuck = function
  | M.SFuel -> "out of fuel"
  | M.SRead w -> "no reading of " ^ pp_word w
  | M.SArity -> "closure arity (decompose_vfun2's 0 < arity)"
  | M.SEta -> "eta against a value that is not a function or an accumulator"
  | M.SDec -> "atom payload outside the fragment"
  | M.SSwitch w -> "switch record or annotation not read: " ^ pp_word w
  | M.SFix w -> "block of fixpoints not read: " ^ pp_word w
  | M.SCofix w -> "cofixpoint not read: " ^ pp_word w
  | M.SOracle -> "re-entry failed"

let string_of_verdict = function
  | M.VConv -> "convertible"
  | M.VNot -> "not convertible"
  | M.VStuck s -> "stuck (" ^ string_of_stuck s ^ ")"

(* The model side: the values, as [vm_conv_gen] computes them, and the
   checker at depth [nb_rel env = 0] with the problem [pb]. Two sorts are
   compared as [Vconv.sort_cmp_universes] compares them, with the problem
   the checker passes: [sort_pbs] records it for the summary. *)
let sort_pbs : (string, int) Hashtbl.t = Hashtbl.create 4
let model_side pb env sigma t1 t2 : M.verdict =
  let v1 = Vmsymtable.val_of_constr env sigma t1 and v2 = Vmsymtable.val_of_constr env sigma t2 in
  let w1 = result v1 and w2 = result v2 in
  let univs = Environ.universes env in
  let ind_eqb i1 i2 = Environ.QInd.equal env i1 i2 in
  let const_eqb c1 c2 = Environ.QConstant.equal env c1 c2 in
  let sort_convb mpb s1 s2 =
    let r = match fst (Conversion.sort_cmp_universes (rocq_pb mpb) s1 s2
                         (univs, Conversion.checked_universes)) with
      | Result.Ok _ -> true
      | Result.Error _ -> false in
    let key = Printf.sprintf "%s %s" (string_of_pb (rocq_pb mpb)) (if r then "accepted" else "rejected") in
    Hashtbl.replace sort_pbs key (1 + (match Hashtbl.find_opt sort_pbs key with Some n -> n | None -> 0));
    r in
  let inst_convb ls1 ls2 =
    match fst (Conversion.convert_instances ~flex:false (instance_of_levels ls1) (instance_of_levels ls2)
                 (univs, Conversion.checked_universes)) with
    | Result.Ok _ -> true
    | Result.Error _ -> false in
  M.cv look dec_rel dec_const const_eqb (dec_ind env) ind_eqb dec_sort sort_convb
    dec_level subst_sort (const_poly env) (ind_poly env) inst_convb ops ops nfuel
    (model_pb pb) M.O () w1 () w2

(* Does the Rocq under test have the [Vmvalues.branch_arg] of Rocq 9.3.0
   (rocq-prover/rocq#22760: the fresh variables of an extended-tag
   constructor start at [k + 1]), fixed in 9.3.1 by PR #22811, which
   [conv3]'s [branch_arg3] mirrors? *)
let branch_arg_bug =
  let b = Obj.repr (Vmvalues.branch_arg 0 (Obj.last_non_constant_constructor_tag + 5, 1)) in
  Obj.field b 1 == Obj.repr (Vmvalues.val_of_rel 1)

(* Is the word a cofixpoint, as Rocq reads it? *)
let reads_as_cofix (w : M.word) =
  try is_cofix_kind (Vmvalues.whd_val (Obj.obj (obj_of_word w))) with _ -> false

let contains (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

(* ------------------------------------------------------------------------ *)
(* Tests *)

type verdict =
  | Agree of answer * string list
  | Known of string
  | Gap of string
  | Outside_v of string
  | Skip of string
  | Diff of string

let results : (pb * string * verdict) list ref = ref []
let total_checked = ref 0

let check pb name env sigma t1 t2 =
  reset_heap (); mismatches := []; checked := 0; oracle_error := None; ext_switch_seen := false;
  let verdict =
    try
      (try ignore (Vmsymtable.val_of_constr env sigma t1); ignore (Vmsymtable.val_of_constr env sigma t2)
       with Not_found | Invalid_argument _ | Vmerrors.CompileError _ ->
         raise (Outside "the bytecode compiler rejects it"));
      let real = real_side pb env sigma t1 t2 in
      let model = try model_side pb env sigma t1 t2
        with e when CErrors.noncritical e -> M.VStuck M.SOracle in
      let refc = reference_side pb env t1 t2 in
      let flags = if refc <> real then ["standard conversion: " ^ string_of_answer refc] else [] in
      let desc () = Printf.sprintf "Vconv: %s, conv3: %s, standard conversion: %s%s"
          (string_of_answer real) (string_of_verdict model) (string_of_answer refc)
          (match !oracle_error with Some e -> "; re-entry error: " ^ e | None -> "") in
      if !mismatches <> [] then
        Diff ("reader: " ^ String.concat "; " (List.rev !mismatches) ^ "; " ^ desc ())
      else match real, model with
        | Conv, M.VConv | NotConv, M.VNot -> Agree (real, flags)
        | NoAnswer r, M.VStuck M.SArity
          when contains r "vm.ml" && contains r "line 79" && contains r "Assertion failed" ->
          Known ("Vconv: anomaly (Vm.decompose_vfun2: closure of arity 0, a fixpoint body \
                  without a leading lambda), conv3: no rule (arity 0)")
        | Conv, M.VNot when refc = NotConv && branch_arg_bug && !ext_switch_seen ->
          Known "Vconv: convertible, conv3 and the standard conversion: not convertible; \
                 the Rocq under test has Rocq 9.3.0's Vmvalues.branch_arg on extended tags \
                 (rocq-prover/rocq#22760, fixed by PR #22811 in 9.3.1, mirrored by conv3)"
        | _, M.VStuck (M.SRead w) when reads_as_cofix w ->
          Gap ("the checker does not read this cofixpoint; " ^ desc ())
        | _, M.VStuck (M.SCofix w) ->
          Gap ("the checker does not read the block of this cofixpoint (" ^ pp_word w ^ "); " ^ desc ())
        | _, M.VStuck M.SDec -> Outside_v (desc ())
        | _ -> Diff (desc ())
    with
    | Outside what -> Skip what
    | Failure msg -> Diff msg
    | e when CErrors.noncritical e -> Diff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e))
  in
  total_checked := !total_checked + !checked;
  reset_heap ();
  results := (pb, name, verdict) :: !results;
  let open Pp in
  let head = match verdict with
    | Agree (a, []) -> str "AGREE (" ++ str (string_of_answer a) ++ str ")"
    | Agree (a, fl) -> str "AGREE (" ++ str (string_of_answer a) ++ str "; "
                       ++ prlist_with_sep (fun () -> str "; ") str fl ++ str ")"
    | Known s -> str "KNOWN (" ++ str s ++ str ")"
    | Gap s -> str "GAP (" ++ str s ++ str ")"
    | Outside_v s -> str "OUTSIDE (" ++ str s ++ str ")"
    | Skip s -> str "SKIP (" ++ str s ++ str ")"
    | Diff s -> str "DIFF (" ++ str s ++ str ")" in
  Feedback.msg_notice (str "[conv3diff] " ++ str name ++ str " [" ++ str (string_of_pb pb) ++ str "]: " ++ head
                       ++ str (Printf.sprintf " [%d values cross-checked]" !checked))

let interp env sigma c =
  let sigma, c = Constrintern.interp_constr_evars env sigma c in
  if Evarutil.has_undefined_evars sigma c then
    CErrors.user_err Pp.(str "[conv3diff] the term has unresolved existential variables");
  sigma, c

(* Which problems a command runs: VMC_CONV3_PB=own, the command's own
   ([VMCConv]: CONV, [VMCCumul]: CUMUL); VMC_CONV3_PB=both (the default),
   CONV then CUMUL for every pair, whatever the command. *)
let both =
  match Sys.getenv_opt "VMC_CONV3_PB" with
  | None | Some "both" -> true
  | Some "own" -> false
  | Some s -> failwith ("conv3diff: VMC_CONV3_PB=" ^ s ^ " (own or both expected)")

let run pb name c1 c2 =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, t1 = interp env sigma c1 in
  let sigma, t2 = interp env sigma c2 in
  let sigma = Evd.minimize_universes sigma in
  let t1 = EConstr.to_constr sigma t1 and t2 = EConstr.to_constr sigma t2 in
  let env = Environ.push_context_set ~strict:false (Evd.universe_context_set sigma) env in
  List.iter (fun pb -> check pb name env (Genlambda.empty_evars env) t1 t2)
    (if both then [Conversion.CONV; Conversion.CUMUL] else [pb])

let summary_pb pb =
  let l = List.filter_map (fun (p, n, v) -> if p = pb then Some (n, v) else None) (List.rev !results) in
  let count f = List.length (List.filter (fun (_, v) -> f v) l) in
  let ac = count (function Agree (Conv, _) -> true | _ -> false)
  and an = count (function Agree (NotConv, _) -> true | _ -> false)
  and fl = count (function Agree (_, _ :: _) -> true | _ -> false)
  and kn = count (function Known _ -> true | _ -> false)
  and gp = count (function Gap _ -> true | _ -> false)
  and ou = count (function Outside_v _ -> true | _ -> false)
  and sk = count (function Skip _ -> true | _ -> false)
  and df = count (function Diff _ -> true | _ -> false) in
  if l <> [] then
    Feedback.msg_notice
      Pp.(str (Printf.sprintf "[conv3diff] SUMMARY %s: %d pairs: %d agree (%d convertible, %d not convertible; %d flagged), %d known, %d gap (cofixpoints), %d outside, %d skipped, %d DIFF"
                 (string_of_pb pb) (List.length l) (ac + an) ac an fl kn gp ou sk df));
  List.filter_map (fun (n, v) -> match v with
      | Diff _ -> Some (n ^ " [" ^ string_of_pb pb ^ "]") | _ -> None) l

let summary () =
  let diffs = summary_pb Conversion.CONV in
  let diffs = diffs @ summary_pb Conversion.CUMUL in
  let open Pp in
  let pr_tbl t = prlist_with_sep (fun () -> str ", ") (fun (f, n) -> str (Printf.sprintf "%s %d" f n))
      (List.sort compare (Hashtbl.fold (fun f n l -> (f, n) :: l) t [])) in
  Feedback.msg_notice (str (Printf.sprintf "[conv3diff] values cross-checked: %d" !total_checked));
  Feedback.msg_notice (str "[conv3diff] readers exercised: " ++ pr_tbl features);
  Feedback.msg_notice (str "[conv3diff] sort comparisons of the checker: " ++ pr_tbl sort_pbs);
  Hashtbl.reset features; Hashtbl.reset sort_pbs;
  results := []; total_checked := 0;
  if diffs <> [] then
    CErrors.user_err (str "[conv3diff] differences: " ++ prlist_with_sep (fun () -> str ", ") str diffs)
