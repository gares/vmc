(* Differential test of the compiler model (theories/Compile/, extracted to
   Vmc_model) against Rocq's bytecode compiler (Genlambda, Vmbytegen,
   Vmemitcodes), on closed (or explicitly opened) terms.

   For a term [c]:
   - real side: [Vmbytegen.compile] (what [vm_compute] runs on a term), then
     the words of the code before relocation patching, the positions of the
     relocation slots and the relocation of each slot;
   - model side: the lambda term that the real side compiled
     ([Vmlambda.lambda_of_constr], i.e. after [Genlambda.optimize]),
     translated to the model's IR (theories/Lambda/Syntax.v: 0-based
     indices), compiled by [Bytegen.compile] (in the mode [Global], as
     [Vmbytegen.compile] compiles a term; the bodies of constants:
     bodydiff.ml) and [Emit.to_memory];
   - optimiser: the lambda term before [Genlambda.optimize] (genlambda's
     translation, [Genlambda.Make] instantiated as [Vmlambda] does),
     translated to the model's IR and optimised by the extracted
     [Optimize.optimize], is compared with the translation of
     [Genlambda.optimize]'s output.
   Both word streams are disassembled (opcode names and arities from
   c/src/rocq_instruct.h and c/src/rocq_arity.h), label offsets (including
   the return-type label of MAKESWITCHBLOCK) are resolved to instruction
   indices and relocation slots replaced by their contents; then the two
   listings are compared. The code of match return types is compared as
   the rest (the model compiles it as vmbytegen.ml does).

   Classification of each test:
   - [EXACT]       same words and same relocations, nothing normalised;
   - [OK]          same listing after the documented normalisations (listed):
                   labels and relocation identifiers compared symbolically;
   - [SKIP]        the lambda term is outside the model's IR (with the
                   deviation it corresponds to, e.g. universe-polymorphic
                   inductive types);
   - [DIFF]        an unexplained difference: a bug in the model, or an
                   undocumented deviation;
   and, for the optimiser, [optimize: same] (or [same (identity)] when the
   pass leaves the term unchanged), [optimize: SKIP] (the term
   before optimisation is outside the model's IR) or [optimize: DIFF] (a
   difference, counted as a failure). *)

open Names

(* ------------------------------------------------------------------------ *)
(* Opcode table, read from the generated C headers of c/src/ *)

let root () =
  match Sys.getenv_opt "VMC_DIFFTEST_ROOT" with
  | Some r -> r
  | None -> CErrors.user_err Pp.(str "VMC_DIFFTEST_ROOT is not set (run scripts/difftest.sh)")

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

let opcodes : (string array * int array) Lazy.t = lazy (
  let dir = Filename.concat (root ()) "c/src" in
  let instr = read_file (Filename.concat dir "rocq_instruct.h") in
  let arity = read_file (Filename.concat dir "rocq_arity.h") in
  let body s =
    let i = String.index s '{' and j = String.rindex s '}' in
    String.sub s (i + 1) (j - i - 1) in
  let items s =
    String.split_on_char ',' (body s)
    |> List.map String.trim |> List.filter (fun x -> x <> "") in
  let names = Array.of_list (items instr) in
  let arities = Array.of_list (List.map int_of_string (items arity)) in
  (* rocq_instruct.h ends with STOP, rocq_arity.h has one entry per opcode *)
  if Array.length names <> Array.length arities then
    CErrors.user_err Pp.(str "rocq_instruct.h and rocq_arity.h disagree");
  names, arities)

(* ------------------------------------------------------------------------ *)
(* Disassembly and normalisation of a word stream *)

type operand =
  | Int of int
  | Lab of int     (* absolute word position *)
  | Typ of int     (* MAKESWITCHBLOCK's return-type code, absolute position *)
  | Slot of string (* relocation contents *)

type instr = { pos : int; name : string; ops : operand list }

exception Disasm of string

(* The opcodes CHECK<OP>INT63 (vmemitcodes.ml:380-410, [check_prim_op]),
   each followed by one relocation slot. *)
let is_check_int63 name =
  let n = String.length name in
  n > 10 && String.sub name 0 5 = "CHECK" && String.sub name (n - 5) 5 = "INT63"

(* The opcodes CHECKCAMLCALL* (vmemitcodes.ml:434-438, 548-551), followed
   by a label relative to its own word and the slot of the OCaml function. *)
let is_check_caml_call name =
  String.length name >= 13 && String.sub name 0 13 = "CHECKCAMLCALL"

let disassemble (words : int array) (slot : int -> string) : instr list =
  let names, arities = Lazy.force opcodes in
  let n = Array.length words in
  let word p = if p < n then words.(p) else raise (Disasm (Printf.sprintf "truncated at %d" p)) in
  let rec go p acc =
    if p >= n then List.rev acc else
    let op = word p in
    if op < 0 || op >= Array.length names then
      raise (Disasm (Printf.sprintf "bad opcode %d at %d" op p));
    let name = names.(op) in
    let lab k = Lab (k + word k) in
    let ins, next =
      match name with
      | "PUSH_RETADDR" | "BRANCH" -> [lab (p + 1)], p + 2
      | "CLOSURE" -> [Int (word (p + 1)); lab (p + 2)], p + 3
      | "MAKESWITCHBLOCK" ->
        [Typ (p + 1 + word (p + 1)); lab (p + 2); Slot (slot (p + 3)); Int (word (p + 4))], p + 5
      | "GETGLOBAL" | "PUSHGETGLOBAL" -> [Slot (slot (p + 1))], p + 2
      | "SUBSTINSTANCE" ->
        (* vmemitcodes.ml:508-509: the slot of the instance *)
        [Slot (slot (p + 1))], p + 2
      | _ when is_check_int63 name ->
        (* vmemitcodes.ml:544-546: the opcode, then the slot of the
           constant ([slot_for_getglobal]) *)
        [Slot (slot (p + 1))], p + 2
      | _ when is_check_caml_call name -> [lab (p + 1); Slot (slot (p + 2))], p + 3
      | "SWITCH" ->
        let sizes = word (p + 1) in
        let lenb = sizes land 0xFF and lenc = sizes lsr 8 in
        let org = p + 2 in
        let tbl = List.init (lenc + lenb) (fun i -> Lab (org + word (org + i))) in
        Int lenc :: Int lenb :: tbl, org + lenc + lenb
      | "CLOSUREREC" | "CLOSURECOFIX" ->
        (* vmemitcodes.ml:492-505: the number of functions, of free
           variables, the start function, then the labels of the types and
           of the bodies, each array relative to its own first word *)
        let nf = word (p + 1) in
        let labs org = List.init nf (fun i -> Lab (org + word (org + i))) in
        let org_t = p + 4 in
        let org_b = org_t + nf in
        [Int nf; Int (word (p + 2)); Int (word (p + 3))] @ labs org_t @ labs org_b, org_b + nf
      | _ ->
        let a = arities.(op) in
        if a < 0 then raise (Disasm ("unsupported opcode " ^ name));
        List.init a (fun i -> Int (word (p + 1 + i))), p + 1 + a
    in
    go next ({ pos = p; name; ops = ins } :: acc)
  in
  go 0 []

(* The normalised listing: labels (including MAKESWITCHBLOCK's return-type
   label) as instruction indices, relocation slots as their contents. *)
let listing (code : instr list) : string list =
  let idx = Hashtbl.create 97 in
  List.iteri (fun k i -> Hashtbl.replace idx i.pos k) code;
  let lab q = match Hashtbl.find_opt idx q with
    | Some k -> "@" ^ string_of_int k
    | None -> "@?" ^ string_of_int q in
  let op = function
    | Int n -> string_of_int n
    | Lab q -> lab q
    | Typ q -> "typ" ^ lab q
    | Slot s -> "[" ^ s ^ "]" in
  List.map (fun i -> String.concat " " (i.name :: List.map op i.ops)) code

let raw_listing (code : instr list) : string list =
  let op = function
    | Int n -> string_of_int n | Lab q -> "@" ^ string_of_int q
    | Typ q -> "typ@" ^ string_of_int q | Slot s -> "[" ^ s ^ "]" in
  List.map (fun i -> Printf.sprintf "%3d: %s" i.pos
                       (String.concat " " (i.name :: List.map op i.ops))) code

(* ------------------------------------------------------------------------ *)
(* Real side: Rocq's compiler *)

(* Mirrors of the private types of rocq/kernel/vmemitcodes.ml (Rocq 9.3.0,
   unchanged in 9.3.1, lines 86-97, 119-124, 240-249): [Vmemitcodes.to_patch] and [patches] are
   abstract, and the code is only otherwise available after loading it into
   the C interpreter. Same constructor order and arities; payloads that are
   not inspected are [Obj.t]. Checked by [check_layout]. *)
type nonsubst_reloc =
  | SReloc_Const_sort of Sorts.t
  | SReloc_Const_evar of Obj.t
  | SReloc_Const_b0 of int
  | SReloc_Const_univ_instance of UVars.Instance.t
  | SReloc_Const_val of Vmvalues.structured_values
  | SReloc_Const_uint of Uint63.t
  | SReloc_Const_float of Obj.t
  | SReloc_Const_string of Obj.t
  | SReloc_annot of Vmvalues.annot_switch
  | SReloc_caml_prim of Vmbytecodes.caml_prim

type subst_reloc =
  | SReloc_Const_ind of inductive
  | SReloc_getglobal of Constant.t
  | SReloc_indirect of int

type patches_mirror = { reloc_infos : subst_reloc array }

type to_patch_mirror = {
  tp_code : string;
  tp_fv : Vmbytecodes.fv;
  tp_pos : string;
  tp_reloc : nonsubst_reloc array;
}

let check_layout (tp : Obj.t) (pl : Obj.t) =
  let ok = Obj.is_block tp && Obj.tag tp = 0 && Obj.size tp = 4
           && Obj.tag (Obj.field tp 0) = Obj.string_tag
           && Obj.tag (Obj.field tp 2) = Obj.string_tag
           && Obj.is_block pl && Obj.size pl = 1 in
  if not ok then CErrors.anomaly Pp.(str "vmcdiff: unexpected layout of Vmemitcodes.to_patch")

(* Vmemitcodes.decompress_code (vmemitcodes.ml:204-233) *)
let decompress_code src =
  let sz = String.length src in
  let buf = Buffer.create (sz * 4) in
  let i = ref 0 in
  while !i < sz do
    let c01, c23 =
      match String.get src !i with
      | '\000' .. '\251' as c -> i := !i + 1; (Char.code c, 0)
      | '\252' -> i := !i + 2; (String.get_uint8 src (!i - 1) + 0xff00, 0xffff)
      | '\253' -> i := !i + 3; (String.get_uint16_le src (!i - 2), 0)
      | '\254' -> i := !i + 4; (String.get_uint16_le src (!i - 3), String.get_uint8 src (!i - 1))
      | '\255' -> i := !i + 5; (String.get_uint16_le src (!i - 4), String.get_int16_le src (!i - 2))
    in
    Buffer.add_uint16_le buf c01;
    Buffer.add_uint16_le buf c23
  done;
  Buffer.to_bytes buf

(* Vmemitcodes.Positions.iter (vmemitcodes.ml:66-115) *)
let positions s =
  let input pos =
    let c = Char.code s.[!pos] in
    if c = 0 then (let c = String.get_int32_be s (!pos + 1) in pos := !pos + 5; Int32.to_int c)
    else (pos := !pos + 1; c) in
  let pos = ref 0 and cur = ref 0 and res = ref [] in
  while !pos < String.length s do
    cur := input pos + !cur; res := !cur :: !res
  done;
  List.rev !res

let pp_rtbl rtbl =
  String.concat ";" (List.map (fun (t, a) -> Printf.sprintf "(%d,%d)" t a) rtbl)

let annot_string rtbl tc mss =
  Printf.sprintf "annot rtbl=[%s] tailcall=%b mss=%d" (pp_rtbl rtbl) tc mss

let rec sv_string (v : Obj.t) =
  if Obj.is_int v then string_of_int (Obj.obj v)
  else if Obj.tag v < Obj.no_scan_tag then
    Printf.sprintf "%d{%s}" (Obj.tag v)
      (String.concat "," (List.init (Obj.size v) (fun i -> sv_string (Obj.field v i))))
  else "<opaque>"

let sort_string s = Pp.string_of_ppcmds (Sorts.raw_pr s)

(* A constant by its canonical name, as MetaRocq quotes it
   ([Constant.canonical], ast_quoter.ml): a constant that a module includes
   has several user names ([BinPos.Pos.pred_double] is
   [PosDef.Pos.pred_double]) and is one constant of the model. *)
let constant_string (c : Constant.t) = KerName.to_string (Constant.canonical c)

(* A universe instance, printed as its quoting ([model_level], below) to
   the model's levels; sort qualities are printed apart (the model has
   none). *)
let instance_printer : (UVars.Instance.t -> string) ref = ref (fun _ -> "?")
let real_instance_string u = !instance_printer u

let real_reloc_string env tp_reloc = function
  | SReloc_Const_ind ind -> "ind " ^ Pp.string_of_ppcmds (Printer.pr_inductive env ind)
  | SReloc_getglobal c -> "global " ^ constant_string c
  | SReloc_indirect i ->
    match tp_reloc.(i) with
    | SReloc_Const_b0 t -> "b0 " ^ string_of_int t
    | SReloc_annot a -> annot_string (Array.to_list a.Vmvalues.rtbl) a.tailcall a.max_stack_size
    | SReloc_Const_val v -> "val " ^ sv_string (Obj.repr v)
    | SReloc_Const_sort s -> "sort " ^ sort_string s
    | SReloc_Const_evar _ -> "evar"
    | SReloc_Const_univ_instance u -> "univ_instance " ^ real_instance_string u
    | SReloc_Const_uint i -> "uint " ^ Uint63.to_string i
    | SReloc_Const_float _ -> "float"
    | SReloc_Const_string _ -> "string"
    | SReloc_caml_prim p -> "caml_prim " ^ CPrimitives.to_string (Vmbytecodes.caml_prim_to_prim p)

type compiled = {
  words : int array;
  slot : int -> string;          (* the relocation of the slot at a word position *)
  slot_positions : int list option; (* recorded by the compiler, when available *)
  fv : int list;                 (* FVrel indices *)
}

let rec real_compile env c : compiled =
  match Vmbytegen.compile ~fail_on_error:true env (Genlambda.empty_evars env) c with
  | None -> CErrors.user_err Pp.(str "the VM is disabled")
  | Some (_mask, tp, pl) -> real_code env tp pl

and real_code env tp pl : compiled =
    check_layout (Obj.repr tp) (Obj.repr pl);
    let tp : to_patch_mirror = Obj.magic tp and pl : patches_mirror = Obj.magic pl in
    let bytes = decompress_code tp.tp_code in
    let words = Array.init (Bytes.length bytes / 4)
        (fun i -> Int32.to_int (Bytes.get_int32_le bytes (4 * i))) in
    let pos = List.map (fun bp -> bp / 4) (positions tp.tp_pos) in
    let slot p =
      if not (List.mem p pos) then raise (Disasm (Printf.sprintf "word %d is not a relocation slot" p));
      real_reloc_string env tp.tp_reloc pl.reloc_infos.(words.(p)) in
    let fv = Array.to_list tp.tp_fv |> List.map (function
        | Vmbytecodes.FVrel i -> i
        | Vmbytecodes.FVnamed _ -> CErrors.user_err Pp.(str "named free variable")) in
    { words; slot; slot_positions = Some pos; fv }

(* ------------------------------------------------------------------------ *)
(* Model side: Genlambda's lambda term -> the model's IR -> extracted compiler *)

module M = Vmc_model

let rec nat_of_int n = if n <= 0 then M.O else M.S (nat_of_int (n - 1))
let rec int_of_nat = function M.O -> 0 | M.S n -> 1 + int_of_nat n
let int_of_pos p =
  let rec go = function M.XH -> 1 | M.XO p -> 2 * go p | M.XI p -> 2 * go p + 1 in go p
let int_of_z = function M.Z0 -> 0 | M.Zpos p -> int_of_pos p | M.Zneg p -> - int_of_pos p

exception Outside of string

let anon : M.aname = { M.binder_name = M.NAnon; M.binder_relevance = M.Relevant }

(* The inductive types and sorts met. An inductive type is translated to
   the model's [inductive] numbered by order of appearance (the model only
   compares inductives for equality, in [ge_rtbl] and in the relocation
   table); its relocation table ([ge_rtbl]) is the one of its declaration
   ([mind_reloc_tbl], which genlambda also stores in [Lcase]). A sort is
   translated to PCUIC's [sort] (below); both are printed back, in the
   relocations, as the real ones. The foreign keys [ge_sort_key] and
   [ge_ind_key] (the names of the OCaml payloads of the global data, which
   only [Emit.globals] reads) are the same numbering. *)
type ctx = {
  env : Environ.env;
  mutable inds : inductive list;
  mutable sorts : (Sorts.t * M.Sort.t) list;
  mutable consts : Constant.t list;
  mutable levels : (M.Level.t_ * Univ.Level.t) list;
}

let ind_index ctx ind =
  let rec find k = function
    | [] -> ctx.inds <- ctx.inds @ [ind]; k
    | i :: l -> if Ind.CanOrd.equal i ind then k else find (k + 1) l in
  find 0 ctx.inds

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

(* Global constants are numbered by order of appearance too: the model
   only compares their names for equality (the sharing of relocations, the
   [ConstKey] atoms); the name is the number, as a byte string. *)
let const_index ctx c =
  let rec find k = function
    | [] -> ctx.consts <- ctx.consts @ [c]; k
    | c' :: l -> if Constant.CanOrd.equal c c' then k else find (k + 1) l in
  find 0 ctx.consts

let model_const ctx c : M.kername =
  (M.MPfile [], bytestring (string_of_int (const_index ctx c)))

(* Sorts as MetaRocq quotes them: [Set] is [Type] of the level [lzero], a
   universe is the set of its level expressions (a sorted list, kept
   canonical with [LevelExprSet.Raw.add]); named levels by their name. *)
let model_level_of (l : Univ.Level.t) : M.Level.t =
  if Univ.Level.is_set l then M.Level.Coq_lzero
  else match Univ.Level.var_index l with
    | Some n -> M.Level.Coq_lvar (nat_of_int n)
    | None -> M.Level.Coq_level (bytestring (Univ.Level.to_string l))

(* The levels met, for the way back ([rocq_level]). *)
let model_level_ctx ctx (l : Univ.Level.t) : M.Level.t =
  let ml = model_level_of l in
  if not (List.mem_assoc ml ctx.levels) then ctx.levels <- ctx.levels @ [ml, l];
  ml

let rocq_level ctx (ml : M.Level.t) : Univ.Level.t =
  match ml with
  | M.Level.Coq_lzero -> Univ.Level.set
  | M.Level.Coq_lvar n -> Univ.Level.var (int_of_nat n)
  | M.Level.Coq_level _ ->
    match List.assoc_opt ml ctx.levels with
    | Some l -> l
    | None -> failwith "rocq_level: a level the quoting did not meet"

let level_string (l : M.Level.t) : string =
  match l with
  | M.Level.Coq_lzero -> "Set"
  | M.Level.Coq_lvar n -> "Var(" ^ string_of_int (int_of_nat n) ^ ")"
  | M.Level.Coq_level s -> string_of_bytestring s

let model_instance_string (u : M.Level.t list) : string =
  "@{" ^ String.concat " " (List.map level_string u) ^ "}"

let () = instance_printer := (fun u ->
    let qs, us = UVars.Instance.to_array u in
    (if qs = [||] then "" else "qualities " ^ Pp.string_of_ppcmds (UVars.Instance.pr Sorts.raw_printer u) ^ " ")
    ^ model_instance_string (List.map model_level_of (Array.to_list us)))

(* The levels of an instance, without sort qualities (outside the model). *)
let model_instance ctx (u : UVars.Instance.t) : M.Level.t list =
  let qs, us = UVars.Instance.to_array u in
  if qs <> [||] then raise (Outside "universe instance with sort qualities");
  List.map (model_level_ctx ctx) (Array.to_list us)

let model_universe ctx (u : Univ.Universe.t) : M.Universe.t =
  List.fold_left (fun acc (l, k) -> M.LevelExprSet.Raw.add (model_level_ctx ctx l, nat_of_int k) acc)
    [] (Univ.Universe.repr u)

let model_sort ctx (s : Sorts.t) : M.Sort.t =
  let ms = match s with
    | Sorts.SProp -> M.Sort.Coq_sSProp
    | Sorts.Prop -> M.Sort.Coq_sProp
    | Sorts.Set -> M.Sort.Coq_sType (model_universe ctx Univ.Universe.type0)
    | Sorts.Type u -> M.Sort.Coq_sType (model_universe ctx u)
    | Sorts.GSort _ | Sorts.VSort _ -> raise (Outside "Lsort of a sort with a quality variable") in
  if not (List.exists (fun (s', _) -> Sorts.equal s s') ctx.sorts) then
    ctx.sorts <- ctx.sorts @ [s, ms];
  ms

(* The way back, for the sorts the conversion model compares (instantiated
   sorts and the levels of instances included). *)
let rocq_sort ctx (s : M.Sort.t) : Sorts.t =
  match s with
  | M.Sort.Coq_sSProp -> Sorts.sprop
  | M.Sort.Coq_sProp -> Sorts.prop
  | M.Sort.Coq_sType u ->
    Sorts.sort_of_univ
      (Univ.Universe.unrepr (List.map (fun (l, k) -> rocq_level ctx l, int_of_nat k) u))

let max_small_tag = 1 lsl 16

(* The structured constant of a pre-built block ([Vmlambda.as_value]), with
   logical tags (Syntax.v's [sconst]): a constructor with tag [t >= 245] is
   a block of tag 245 whose field 0 is [t - 245] (as [Vmbytegen.nest_block]),
   un-nested here. *)
let rec sconst_of (v : Obj.t) : M.sconst =
  if Obj.is_int v then
    (* an immediate field: a constant constructor ([Lint tag]) or a
       primitive integer ([Luint i], [Vmvalues.val_of_uint i] is the
       immediate [i] on 64 bits), which the value does not distinguish;
       read as a tag when small, as an integer otherwise (unary [nat]s of
       large integers would not fit in memory). Both print as the same
       immediate ([sconst_string]) and are the same machine word. *)
    let n : int = Obj.obj v in
    if 0 <= n && n < max_small_tag then M.SCint (nat_of_int n)
    else M.SCuint (Uint63.of_int n)
  else if Obj.tag v < Obj.no_scan_tag then
    let fields = List.init (Obj.size v) (fun i -> Obj.field v i) in
    let tag, args =
      match Obj.tag v, fields with
      | t, f0 :: args when t = Obj.last_non_constant_constructor_tag && Obj.is_int f0 ->
        t + (Obj.obj f0 : int), args
      | t, _ when t = Obj.last_non_constant_constructor_tag -> raise (Outside "Lval of an ill-formed nested block")
      | t, args -> t, args in
    M.SCblock (nat_of_int tag, List.map sconst_of args)
  else raise (Outside "Lval of a non-block value (primitive integer, float or string)")

(* The value [Vmlambda.as_value] builds for a structured constant (nested
   for tags >= 245), printed as [sv_string] prints the real one. *)
let rec sconst_string = function
  | M.SCint n -> string_of_int (int_of_nat n)
  | M.SCuint i -> string_of_int (Obj.magic (Obj.repr i) : int) (* the immediate, as [sv_string] *)
  | M.SCblock (t, args) ->
    let t = int_of_nat t in
    let fields = List.map sconst_string args in
    let t, fields =
      if t < Obj.last_non_constant_constructor_tag then t, fields
      else Obj.last_non_constant_constructor_tag,
           string_of_int (t - Obj.last_non_constant_constructor_tag) :: fields in
    Printf.sprintf "%d{%s}" t (String.concat "," fields)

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
  | op -> raise (Outside ("primitive operation " ^ CPrimitives.to_string op
                          ^ " (not one of the 30 of PrimOps.prim_op)"))

(* The operations on arrays ([ArrOps.arr_op]), and back for printing. *)
let model_arr_op (op : CPrimitives.t) : M.arr_op option =
  match op with
  | CPrimitives.Arraymake -> Some M.Arraymake | Arrayget -> Some M.Arrayget
  | Arraydefault -> Some M.Arraydefault | Arrayset -> Some M.Arrayset
  | Arraycopy -> Some M.Arraycopy | Arraylength -> Some M.Arraylength
  | _ -> None

let rocq_arr_op (op : M.arr_op) : CPrimitives.t =
  match op with
  | M.Arraymake -> CPrimitives.Arraymake | M.Arrayget -> Arrayget
  | M.Arraydefault -> Arraydefault | M.Arrayset -> Arrayset
  | M.Arraycopy -> Arraycopy | M.Arraylength -> Arraylength

let rec to_model ctx (l : Vmlambda.lambda) : M.lambda =
  let tm = to_model ctx in
  let tms a = List.map tm (Array.to_list a) in
  match Genlambda.node l with
  | Genlambda.Lrel (_, n) -> M.Lrel (nat_of_int (n - 1))
  | Genlambda.Llam (ids, body) -> M.Llam (List.map (fun _ -> anon) (Array.to_list ids), tm body)
  | Genlambda.Lapp (f, args) -> M.Lapp (tm f, tms args)
  | Genlambda.Lint tag -> M.Lint (nat_of_int tag)
  | Genlambda.Lmakeblock (_, tag, args) -> M.Lmakeblock (nat_of_int tag, tms args)
  | Genlambda.Lval v -> M.Lval (sconst_of (Obj.repr (Vmlambda.get_lval v)))
  | Genlambda.Lcase ((ci, rtbl, _), typ, a, brs) ->
    let ind = ci.Constr.ci_ind in
    if rtbl <> rtbl_of ctx ind then raise (Outside "case annotation with a foreign relocation table");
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
  | Genlambda.Lvar _ -> raise (Outside "Lvar")
  | Genlambda.Levar _ -> raise (Outside "Levar")
  | Genlambda.Lconst (kn, u) ->
    (* a global constant, after genlambda's [get_alias] (its unused
       arguments are already the dummy [Lint 0] in the application), with
       its universe instance; constants marked [Register Inline] are
       unfolded by genlambda and never reach this case *)
    M.Lconst (model_const ctx kn, model_instance ctx u)
  | Genlambda.Lproj (p, c) ->
    (* the projection's inductive type, number of parameters and index
       (PCUIC's [projection], Syntax.v); the compiler reads the index *)
    M.Lproj ({ M.proj_ind = model_ind ctx (Names.Projection.Repr.inductive p);
               M.proj_npars = nat_of_int (Names.Projection.Repr.npars p);
               M.proj_arg = nat_of_int (Names.Projection.Repr.arg p) }, tm c)
  | Genlambda.Lprim ((kn, u), op, args) when model_arr_op op <> None ->
    (* an operation on arrays, with its type parameter and its instance *)
    M.Lcamlprim (model_const ctx kn, model_instance ctx u, Option.get (model_arr_op op), tms args)
  | Genlambda.Lprim ((kn, u), op, args) ->
    (* the constant genlambda keeps is the one of the term, before
       [get_alias] (genlambda.ml:772-776) *)
    if not (UVars.Instance.is_empty u) then
      raise (Outside "Lprim with a universe instance");
    M.Lprim (model_const ctx kn, model_prim_op op, tms args)
  | Genlambda.Lfix ((rec_args, _inds, init), (_names, types, bodies)) ->
    (* the names and the inductive types of the recursive arguments are
       dropped (Syntax.v); the bodies are under the [ndef] recursive
       variables, the types are not: the 1-based indices of both are
       converted uniformly, as for the other binders *)
    M.Lfix (nat_of_int init,
            List.init (Array.length bodies) (fun i ->
                { M.lf_rarg = nat_of_int rec_args.(i);
                  M.lf_type = tm types.(i); M.lf_body = tm bodies.(i) }))
  | Genlambda.Lcofix (init, (_names, types, bodies)) ->
    (* as [Lfix]: the bodies (eta-expanded by genlambda) are under the
       [ndef] recursive variables, the types are not *)
    M.Lcofix (nat_of_int init,
              List.init (Array.length bodies) (fun i -> (tm types.(i), tm bodies.(i))))
  | Genlambda.Lparray (args, def) -> M.Lparray (tms args, tm def)
  | Genlambda.Luint i -> M.Luint i
  | Genlambda.Lfloat _ -> raise (Outside "Lfloat")
  | Genlambda.Lstring _ -> raise (Outside "Lstring")

(* The model's code for [lam]: a term in the mode [Global] ([md = None]),
   or the body of a constant in the mode [md] ([compile_link_at]). *)
let model_compile ?md ctx (lam : M.lambda) : compiled =
  let index_of eq x l =
    let rec go k = function
      | [] -> raise (Disasm "model: unknown foreign constant")
      | y :: l -> if eq x y then k else go (k + 1) l in
    go 0 l in
  let ind_of (ind : M.inductive) = List.nth ctx.inds (int_of_nat ind.M.inductive_ind) in
  let ge = {
    M.ge_rtbl = (fun ind ->
        List.map (fun (t, a) -> nat_of_int t, nat_of_int a) (Array.to_list (rtbl_of ctx (ind_of ind))));
    M.ge_sort_key = (fun s -> nat_of_int (index_of (fun s (_, s') -> s = s') s ctx.sorts));
    M.ge_ind_key = (fun ind -> ind.M.inductive_ind);
    (* the payload name of a [ConstKey] atom and the linked value of a
       slot: read by [Emit.globals] only, not by the code *)
    M.ge_const_key = (fun _ -> M.O);
    M.ge_const_val = (fun _ -> M.Vint0 (Uint63.of_int 0));
    (* the bodies the model links after the term: not compared here *)
    M.ge_link = [];
    (* the fragments after the program: not compared either *)
    M.ge_makeaccu = M.O;
    (* the payload names of the levels of a closed instance: read by
       [Emit.globals] only *)
    M.ge_level_key = (fun _ -> M.O);
    M.ge_univ = M.Global } in
  let cp = match md with
    | None -> M.compile ge lam
    | Some md -> { M.cp_fv = []; M.cp_segments = fst (M.compile_link_at ge M.O md lam) } in
  let code, relocs = M.to_memory cp.M.cp_segments in
  let words = Array.of_list (List.map int_of_z code) in
  let reloc_string = function
    | M.Reloc_annot a ->
      annot_string (List.map (fun (t, a) -> int_of_nat t, int_of_nat a) a.M.rtbl0) (* the field [rtbl]; [Conv.rtbl] took the name *)
        a.M.tailcall (int_of_nat a.M.max_stack_size)
    | M.Reloc_const (M.Const_b0 t) -> "b0 " ^ string_of_int (int_of_nat t)
    | M.Reloc_const (M.Const_sort s) ->
      "sort " ^ sort_string (fst (List.nth ctx.sorts (int_of_nat (ge.M.ge_sort_key s))))
    | M.Reloc_const (M.Const_ind ind) ->
      "ind " ^ Pp.string_of_ppcmds (Printer.pr_inductive ctx.env (ind_of ind))
    | M.Reloc_const (M.Const_val c) -> "val " ^ sconst_string c
    | M.Reloc_const (M.Const_uint i) -> "uint " ^ Uint63.to_string i
    | M.Reloc_const (M.Const_univ_instance u) -> "univ_instance " ^ model_instance_string u
    | M.Reloc_const (M.Const_blob es) -> "val " ^ sconst_string (M.SCblock (M.O, es))
    | M.Reloc_caml_prim o -> "caml_prim " ^ CPrimitives.to_string (rocq_arr_op o)
    | M.Reloc_getglobal (_, kn) ->
      let k = int_of_string (string_of_bytestring kn) in
      "global " ^ constant_string (List.nth ctx.consts k) in
  let relocs = Array.of_list (List.map reloc_string relocs) in
  let slot p =
    let id = words.(p) in
    if id < 0 || id >= Array.length relocs then
      raise (Disasm (Printf.sprintf "word %d: no relocation %d" p id));
    relocs.(id) in
  { words; slot; slot_positions = None; fv = List.map (function M.FVrel i -> int_of_nat i | M.FVuniv -> -1) cp.M.cp_fv }

(* ------------------------------------------------------------------------ *)
(* Tests *)

type verdict = Exact | Ok of string list | Skip of string | Diff of string

(* The optimiser comparison *)
type overdict = OSame of bool (* the pass changed the term *) | OSkip of string | ODiff of string

let results : (string * verdict * overdict) list ref = ref []

let slot_ops code =
  List.concat_map (fun i ->
      List.concat (List.mapi (fun k o -> match o with
          | Slot _ -> [i.pos + 1 + k]
          | _ -> []) i.ops)) code

let pr_lines title l =
  Pp.(str title ++ fnl () ++ prlist_with_sep fnl (fun s -> str "    " ++ str s) l)

(* Side-by-side diff of two listings, from the first difference. *)
let side_by_side a b =
  let a = Array.of_list a and b = Array.of_list b in
  let n = max (Array.length a) (Array.length b) in
  let get t i = if i < Array.length t then t.(i) else "" in
  let first = ref (-1) in
  for i = n - 1 downto 0 do if get a i <> get b i then first := i done;
  let lo = max 0 (!first - 3) in
  List.init (n - lo) (fun k ->
      let i = lo + k in
      Printf.sprintf "%s %3d  %-40s | %s" (if get a i = get b i then " " else "*") i (get a i) (get b i))

(* Genlambda's translation before [Genlambda.optimize]: [Vmlambda.Lambda]
   is not exported, so [Genlambda.Make] is instantiated here exactly as
   vmlambda.ml (lines 73-82) does, with the exported [Vmlambda.as_value]
   (which carries the hash-consing table of pre-built blocks). Then
   [Vmlambda.lambda_of_constr env sigma c] is
   [Genlambda.optimize (Raw.lambda_of_constr env sigma c)] (vmlambda.ml:92-96);
   [check] verifies it on each term. *)
module Raw = Genlambda.Make (struct
    type value = Vmlambda.lval
    let as_value = Vmlambda.as_value
    let check_inductive (_, i) mb =
      let { Declarations.mind_typename = name; mind_nb_args; mind_nb_constant; _ } =
        mb.Declarations.mind_packets.(i) in
      Vmerrors.check_compilable_ind ~name ~mind_nb_args ~mind_nb_constant
  end)

(* A printer for the model's IR (0-based indices), for the details. *)
let rec pp_mlam (l : M.lambda) : string =
  let args l = String.concat " " (List.map pp_mlam l) in
  match l with
  | M.Lrel n -> "#" ^ string_of_int (int_of_nat n)
  | M.Llam (ids, b) -> Printf.sprintf "(fun^%d => %s)" (List.length ids) (pp_mlam b)
  | M.Lapp (f, a) -> Printf.sprintf "(%s %s)" (pp_mlam f) (args a)
  | M.Lint t -> "int:" ^ string_of_int (int_of_nat t)
  | M.Lmakeblock (t, a) -> Printf.sprintf "(makeblock %d %s)" (int_of_nat t) (args a)
  | M.Lcase (_, pt, sc, brs) ->
    Printf.sprintf "(case <%s> %s of %s | %s)" (pp_mlam pt) (pp_mlam sc)
      (String.concat " | " (List.map pp_mlam brs.M.constant_branches))
      (String.concat " | " (List.map (fun (ids, b) ->
           Printf.sprintf "\\%d. %s" (List.length ids) (pp_mlam b)) brs.M.nonconstant_branches))
  | M.Lsort _ -> "sort"
  | M.Lind (i, u) -> "ind" ^ string_of_int (int_of_nat i.M.inductive_ind)
                     ^ (if u = [] then "" else model_instance_string u)
  | M.Lprod (d, c) -> Printf.sprintf "(prod %s %s)" (pp_mlam d) (pp_mlam c)
  | M.Llet (_, d, b) -> Printf.sprintf "(let %s in %s)" (pp_mlam d) (pp_mlam b)
  | M.Lval c -> "val:" ^ sconst_string c
  | M.Lfix (init, defs) ->
    Printf.sprintf "(fix^%d [%s])" (int_of_nat init)
      (String.concat "; " (List.map (fun d ->
           Printf.sprintf "rarg %d : %s := %s" (int_of_nat d.M.lf_rarg)
             (pp_mlam d.M.lf_type) (pp_mlam d.M.lf_body)) defs))
  | M.Lcofix (init, defs) ->
    Printf.sprintf "(cofix^%d [%s])" (int_of_nat init)
      (String.concat "; " (List.map (fun (ty, bd) ->
           Printf.sprintf "%s := %s" (pp_mlam ty) (pp_mlam bd)) defs))
  | M.Lproj (p, c) -> Printf.sprintf "(proj %d %s)" (int_of_nat p.M.proj_arg) (pp_mlam c)
  | M.Lconst ((_, kn), u) -> "const:" ^ string_of_bytestring kn
                             ^ (if u = [] then "" else model_instance_string u)
  | M.Luint i -> "uint:" ^ Uint63.to_string i
  | M.Lprim ((_, kn), _, a) -> Printf.sprintf "(prim %s %s)" (string_of_bytestring kn) (args a)
  | M.Lparray (a, d) -> Printf.sprintf "[|%s | %s|]" (args a) (pp_mlam d)
  | M.Lcamlprim ((_, kn), u, op, a) ->
    Printf.sprintf "(camlprim %s %s%s %s)" (CPrimitives.to_string (rocq_arr_op op))
      (string_of_bytestring kn) (if u = [] then "" else model_instance_string u) (args a)

(* The optimiser: the extracted [Optimize.optimize] on the term before
   optimisation, against [Genlambda.optimize]. *)
let check_optimize env ctx body (opt : M.lambda option) : overdict * Pp.t =
  let sigma = Genlambda.empty_evars env in
  match to_model ctx (Raw.lambda_of_constr env sigma body) with
  | exception Outside what -> OSkip ("before optimisation, outside the model's IR: " ^ what), Pp.mt ()
  | raw ->
    let ropt = to_model ctx (Genlambda.optimize (Raw.lambda_of_constr env sigma body)) in
    if opt <> None && opt <> Some ropt then
      ODiff "Genlambda.optimize on Raw differs from Vmlambda.lambda_of_constr", Pp.mt ()
    else
      let mopt = M.optimize raw in
      if mopt = ropt then OSame (raw <> ropt), Pp.mt ()
      else ODiff "Optimize.optimize differs from Genlambda.optimize",
           Pp.(str "  before:   " ++ str (pp_mlam raw) ++ fnl ()
               ++ str "  real:     " ++ str (pp_mlam ropt) ++ fnl ()
               ++ str "  model:    " ++ str (pp_mlam mopt))

(* Hazards of the code the VM runs: an [Llet]
   whose definition is a variable, and a [PUSHACCMANY n nb] with
   [n <= nb - 2], which Rocq 9.3.0's interpreter executes by reading stack
   slots it has not written yet (rocq_interp.c:421-431 at 9.3.0:
   [sp[i-1] = sp[first+i]] after [sp -= size]; the peephole rule of
   vmemitcodes.ml:562-575 assumes the repeated [Kacc n] reads below the
   pushed values). Both are harmless with the fix of rocq-prover/rocq#22931
   (in 9.3.1 and in the verified C copy), which the proofs cover since the
   [wf_lam] hypothesis on such lets was dropped. *)
let rec let_of_var (l : M.lambda) : bool =
  let any = List.exists let_of_var in
  match l with
  | M.Llet (_, M.Lrel _, _) -> true
  | M.Llet (_, d, b) -> let_of_var d || let_of_var b
  | M.Lrel _ | M.Lint _ | M.Lsort _ | M.Lind _ | M.Lval _ | M.Lconst _ | M.Luint _ -> false
  | M.Llam (_, b) -> let_of_var b
  | M.Lprim (_, _, a) | M.Lcamlprim (_, _, _, a) -> any a
  | M.Lparray (a, d) -> any a || let_of_var d
  | M.Lapp (f, a) -> let_of_var f || any a
  | M.Lmakeblock (_, a) -> any a
  | M.Lcase (_, pt, sc, brs) ->
    let_of_var pt || let_of_var sc || any brs.M.constant_branches
    || List.exists (fun (_, b) -> let_of_var b) brs.M.nonconstant_branches
  | M.Lprod (d, c) -> let_of_var d || let_of_var c
  | M.Lfix (_, defs) -> List.exists (fun d -> let_of_var d.M.lf_type || let_of_var d.M.lf_body) defs
  | M.Lcofix (_, defs) -> List.exists (fun (ty, bd) -> let_of_var ty || let_of_var bd) defs
  | M.Lproj (_, c) -> let_of_var c

let unsafe_pushaccmany (code : instr list) : string list =
  List.filter_map (fun i -> match i.name, i.ops with
      | "PUSHACCMANY", [Int n; Int nb] when n <= nb - 2 ->
        Some (Printf.sprintf "PUSHACCMANY %d %d at word %d" n nb i.pos)
      | _ -> None) code

let hazards : (string * string) list ref = ref []

(* The comparison of the code Rocq compiles for [body] with the model's
   compilation of the model term [ml] (its inductive types, sorts and
   constants numbered in [ctx]): the verdict, the listings (always for a
   difference; with VMC_DIFFTEST_LISTING, also when they agree) and the
   real code. Also used by the test of the model's own translation
   (trdiff.ml). *)
let rec compare_code env ctx body (ml : M.lambda) : verdict * Pp.t * instr list =
  compare_compiled (real_compile env body) (model_compile ctx ml)

and compare_compiled (real : compiled) (model : compiled) : verdict * Pp.t * instr list =
  let rcode = disassemble real.words real.slot in
  let mcode = disassemble model.words model.slot in
  (* the disassembler finds exactly the compiler's relocation slots *)
  (match real.slot_positions with
   | Some pos when List.sort compare pos <> List.sort compare (slot_ops rcode) ->
     raise (Disasm "relocation slots of the real code not found by disassembly")
   | _ -> ());
  let rl = listing rcode and ml = listing mcode in
  let raw_eq = real.words = model.words
               && List.map real.slot (slot_ops rcode) = List.map model.slot (slot_ops mcode) in
  let norms = ["labels and relocation identifiers compared symbolically"] in
  let fv_ok = real.fv = model.fv in
  let rfv = real.fv and mfv = model.fv in
  let detail =
    Pp.(pr_lines "  real (raw):" (raw_listing rcode) ++ fnl ()
        ++ pr_lines "  model (raw):" (raw_listing mcode) ++ fnl ()
        ++ pr_lines "  normalised, real | model:" (side_by_side rl ml)
        ++ (if fv_ok then mt () else
              fnl () ++ str "  free variables: real "
              ++ prlist_with_sep spc int rfv ++ str ", model " ++ prlist_with_sep spc int mfv)) in
  (* VMC_DIFFTEST_LISTING: the listings of the tests that agree too *)
  let same = if Sys.getenv_opt "VMC_DIFFTEST_LISTING" = None then Pp.mt () else detail in
  let v, d =
    if raw_eq && fv_ok then Exact, same
    else if rl = ml && fv_ok then Ok norms, same
    else if not fv_ok then Diff "different free variables", detail
    else Diff "different code", detail in
  v, d, rcode

let check name nopen (c : Constr.t) =
  let env = Global.env () in
  let ctx_rel, body = Term.decompose_lambda_n_decls nopen c in
  let env = Environ.push_rel_context ctx_rel env in
  let ctx = { env; inds = []; sorts = []; consts = []; levels = [] } in
  let mlam = ref None in
  let verdict, details =
    try
      let lam = Vmlambda.lambda_of_constr env (Genlambda.empty_evars env) body in
      match to_model ctx lam with
      | exception Outside what -> Skip ("outside the model's IR: " ^ what), Pp.mt ()
      | ml ->
        mlam := Some ml;
        let v, d, rcode = compare_code env ctx body ml in
        if let_of_var ml then hazards := (name, "let of a variable") :: !hazards;
        List.iter (fun h -> hazards := (name, h ^ " (reads unwritten stack slots)") :: !hazards)
          (unsafe_pushaccmany rcode);
        v, d
    with
    | Disasm msg -> Diff ("disassembly failed: " ^ msg), Pp.mt ()
    | e when CErrors.noncritical e ->
      Diff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)), Pp.mt ()
  in
  let overdict, odetails =
    try check_optimize env ctx body !mlam
    with e when CErrors.noncritical e ->
      ODiff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)), Pp.mt () in
  results := (name, verdict, overdict) :: !results;
  let open Pp in
  let head = match verdict with
    | Exact -> str "EXACT"
    | Ok n -> str "OK (" ++ prlist_with_sep (fun () -> str "; ") str n ++ str ")"
    | Skip s -> str "SKIP (" ++ str s ++ str ")"
    | Diff s -> str "DIFF (" ++ str s ++ str ")" in
  let ohead = match overdict with
    | OSame true -> str "optimize: same"
    | OSame false -> str "optimize: same (identity)"
    | OSkip s -> str "optimize: SKIP (" ++ str s ++ str ")"
    | ODiff s -> str "optimize: DIFF (" ++ str s ++ str ")" in
  let details = if ismt odetails then details
    else if ismt details then odetails else details ++ fnl () ++ odetails in
  let hz = List.filter_map (fun (n, h) -> if n = name then Some h else None) (List.rev !hazards) in
  Feedback.msg_notice (str "[vmcdiff] " ++ str name ++ str ": " ++ head ++ str "; " ++ ohead
                       ++ (if hz = [] then mt () else
                             str "; HAZARD: " ++ prlist_with_sep (fun () -> str ", ") str hz)
                       ++ (if ismt details then mt () else fnl () ++ details))

let run name nopen c =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, c = Constrintern.interp_constr_evars env sigma c in
  if Evarutil.has_undefined_evars sigma c then
    CErrors.user_err Pp.(str "[vmcdiff] " ++ str name ++ str ": the term has unresolved existential variables");
  let c = EConstr.to_constr sigma c in
  check name nopen c;
  c

let summary () =
  let l = List.rev !results in
  let count f = List.length (List.filter (fun (_, v, _) -> f v) l) in
  let ocount f = List.length (List.filter (fun (_, _, o) -> f o) l) in
  let ex = count (function Exact -> true | _ -> false)
  and ok = count (function Ok _ -> true | _ -> false)
  and sk = count (function Skip _ -> true | _ -> false)
  and df = count (function Diff _ -> true | _ -> false) in
  let osame = ocount (function OSame _ -> true | _ -> false)
  and ochg = ocount (function OSame true -> true | _ -> false)
  and osk = ocount (function OSkip _ -> true | _ -> false)
  and odf = ocount (function ODiff _ -> true | _ -> false) in
  let open Pp in
  Feedback.msg_notice
    (str (Printf.sprintf "[vmcdiff] SUMMARY: %d tests: %d exact, %d ok after normalisation, %d skipped, %d unexplained differences; optimize: %d same (%d changed by the pass), %d skipped, %d differences; %d tests with hazards"
            (List.length l) ex ok sk df osame ochg osk odf
            (List.length (List.sort_uniq compare (List.map fst !hazards)))));
  if df > 0 || odf > 0 then
    CErrors.user_err (str "[vmcdiff] differences: "
                      ++ prlist_with_sep (fun () -> str ", ") str
                        (List.filter_map (fun (n, v, o) -> match v, o with
                             | Diff _, _ | _, ODiff _ -> Some n | _ -> None) l))
