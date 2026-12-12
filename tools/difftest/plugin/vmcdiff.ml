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
     indices), compiled by [Bytegen.compile] and [Emit.to_memory].
   Both word streams are disassembled (opcode names and arities from
   c/src/rocq_instruct.h and c/src/rocq_arity.h), label offsets are resolved
   to instruction indices and relocation slots replaced by their contents;
   the code of match return types is removed on both sides (the model
   compiles a placeholder, PLAN.md); then the two listings are compared.

   Classification of each test:
   - [EXACT]       same words and same relocations, nothing normalised;
   - [OK]          same listing after the documented normalisations (listed);
   - [EXPECTED]    the listings differ, by a documented deviation of the model
                   (Lval: the model has no pre-built constant blocks);
   - [SKIP]        the lambda term is outside the model's IR;
   - [DIFF]        an unexplained difference: a bug in the model, or an
                   undocumented deviation. *)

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
      | "SWITCH" ->
        let sizes = word (p + 1) in
        let lenb = sizes land 0xFF and lenc = sizes lsr 8 in
        let org = p + 2 in
        let tbl = List.init (lenc + lenb) (fun i -> Lab (org + word (org + i))) in
        Int lenc :: Int lenb :: tbl, org + lenc + lenb
      | _ ->
        let a = arities.(op) in
        if a < 0 then raise (Disasm ("unsupported opcode " ^ name));
        List.init a (fun i -> Int (word (p + 1 + i))), p + 1 + a
    in
    go next ({ pos = p; name; ops = ins } :: acc)
  in
  go 0 []

(* The code reachable from the return-type entries: removed on both sides. *)
let typ_region (code : instr list) : (int, unit) Hashtbl.t =
  let at = Hashtbl.create 97 and prev = Hashtbl.create 97 in
  let rec index pr = function
    | [] -> ()
    | i :: l -> Hashtbl.replace at i.pos i; Option.iter (fun p -> Hashtbl.replace prev i.pos p) pr;
      index (Some i) l in
  index None code;
  let next = Hashtbl.create 97 in
  let rec nx = function i :: (j :: _ as l) -> Hashtbl.replace next i.pos j.pos; nx l | _ -> () in
  nx code;
  let seen = Hashtbl.create 97 in
  let rec visit p =
    if not (Hashtbl.mem seen p) then
      match Hashtbl.find_opt at p with
      | None -> ()
      | Some i ->
        Hashtbl.replace seen p ();
        (* a closure entry after GRAB is preceded by its RESTART *)
        (match i.name, Hashtbl.find_opt prev p with
         | "GRAB", Some j when j.name = "RESTART" -> visit j.pos
         | _ -> ());
        List.iter (function Lab q | Typ q -> visit q | _ -> ()) i.ops;
        let stops = ["STOP"; "RETURN"; "APPTERM"; "APPTERM1"; "APPTERM2"; "APPTERM3";
                     "SWITCH"; "BRANCH"; "RESTART"] in
        if not (List.mem i.name stops) then Option.iter visit (Hashtbl.find_opt next p)
  in
  List.iter (fun i -> List.iter (function Typ q -> visit q | _ -> ()) i.ops) code;
  seen

(* The normalised listing: return-type code removed, labels as instruction
   indices. *)
let listing (code : instr list) : string list =
  let typ = typ_region code in
  let kept = List.filter (fun i -> not (Hashtbl.mem typ i.pos)) code in
  let idx = Hashtbl.create 97 in
  List.iteri (fun k i -> Hashtbl.replace idx i.pos k) kept;
  let op = function
    | Int n -> string_of_int n
    | Lab q -> (match Hashtbl.find_opt idx q with Some k -> "@" ^ string_of_int k
                                               | None -> "@?" ^ string_of_int q)
    | Typ _ -> "<typ>"
    | Slot s -> "[" ^ s ^ "]" in
  List.map (fun i -> String.concat " " (i.name :: List.map op i.ops)) kept

let raw_listing (code : instr list) : string list =
  let op = function
    | Int n -> string_of_int n | Lab q -> "@" ^ string_of_int q
    | Typ q -> "typ@" ^ string_of_int q | Slot s -> "[" ^ s ^ "]" in
  List.map (fun i -> Printf.sprintf "%3d: %s" i.pos
                       (String.concat " " (i.name :: List.map op i.ops))) code

let has_typ code = List.exists (fun i -> List.exists (function Typ _ -> true | _ -> false) i.ops) code

(* ------------------------------------------------------------------------ *)
(* Real side: Rocq's compiler *)

(* Mirrors of the private types of rocq/kernel/vmemitcodes.ml (Rocq 9.3.0,
   lines 86-97, 119-124, 240-249): [Vmemitcodes.to_patch] and [patches] are
   abstract, and the code is only otherwise available after loading it into
   the C interpreter. Same constructor order and arities; payloads that are
   not inspected are [Obj.t]. Checked by [check_layout]. *)
type nonsubst_reloc =
  | SReloc_Const_sort of Obj.t
  | SReloc_Const_evar of Obj.t
  | SReloc_Const_b0 of int
  | SReloc_Const_univ_instance of Obj.t
  | SReloc_Const_val of Vmvalues.structured_values
  | SReloc_Const_uint of Obj.t
  | SReloc_Const_float of Obj.t
  | SReloc_Const_string of Obj.t
  | SReloc_annot of Vmvalues.annot_switch
  | SReloc_caml_prim of Obj.t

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

let real_reloc_string env tp_reloc = function
  | SReloc_Const_ind ind -> "ind " ^ Pp.string_of_ppcmds (Printer.pr_inductive env ind)
  | SReloc_getglobal c -> "global " ^ Constant.to_string c
  | SReloc_indirect i ->
    match tp_reloc.(i) with
    | SReloc_Const_b0 t -> "b0 " ^ string_of_int t
    | SReloc_annot a -> annot_string (Array.to_list a.Vmvalues.rtbl) a.tailcall a.max_stack_size
    | SReloc_Const_val v -> "val " ^ sv_string (Obj.repr v)
    | SReloc_Const_sort _ -> "sort"
    | SReloc_Const_evar _ -> "evar"
    | SReloc_Const_univ_instance _ -> "univ_instance"
    | SReloc_Const_uint _ -> "uint"
    | SReloc_Const_float _ -> "float"
    | SReloc_Const_string _ -> "string"
    | SReloc_caml_prim _ -> "caml_prim"

type compiled = {
  words : int array;
  slot : int -> string;          (* the relocation of the slot at a word position *)
  slot_positions : int list option; (* recorded by the compiler, when available *)
  fv : int list;                 (* FVrel indices *)
}

let real_compile env c : compiled =
  match Vmbytegen.compile ~fail_on_error:true env (Genlambda.empty_evars env) c with
  | None -> CErrors.user_err Pp.(str "the VM is disabled")
  | Some (_mask, tp, pl) ->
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

(* The inductive types met, numbered; the model's [ge_rtbl] reads their
   relocation tables from genlambda's case annotations. *)
type ctx = { mutable inds : (inductive * (int * int) array) list }

let ind_index ctx ind rtbl =
  let rec find k = function
    | [] -> ctx.inds <- ctx.inds @ [ind, rtbl]; k
    | (i, _) :: l -> if Ind.CanOrd.equal i ind then k else find (k + 1) l in
  find 0 ctx.inds

let rec of_sv (v : Obj.t) : M.lambda =
  if Obj.is_int v then M.Lint (nat_of_int (Obj.obj v))
  else if Obj.tag v < Obj.no_scan_tag then
    M.Lmakeblock (nat_of_int (Obj.tag v), List.init (Obj.size v) (fun i -> of_sv (Obj.field v i)))
  else raise (Outside "Lval of a non-block value")

(* [lval] is set when an [Lval] node was translated to [Lint]/[Lmakeblock];
   [typ_fv] when the return type of a match mentions variables bound outside
   it (the real compiler compiles it with the free-variable environment of
   the enclosing function, vmbytegen.ml:717, so these variables may enter the
   closure environment; the model's placeholder mentions none). *)
let rec to_model ctx lval typ_fv (l : Vmlambda.lambda) : M.lambda =
  let tm = to_model ctx lval typ_fv in
  let tms a = List.map tm (Array.to_list a) in
  match Genlambda.node l with
  | Genlambda.Lrel (_, n) -> M.Lrel (nat_of_int (n - 1))
  | Genlambda.Llam (ids, body) -> M.Llam (List.map (fun _ -> anon) (Array.to_list ids), tm body)
  | Genlambda.Lapp (f, args) -> M.Lapp (tm f, tms args)
  | Genlambda.Lint tag -> M.Lint (nat_of_int tag)
  | Genlambda.Lmakeblock (_, tag, args) -> M.Lmakeblock (nat_of_int tag, tms args)
  | Genlambda.Lval v -> lval := true; of_sv (Obj.repr (Vmlambda.get_lval v))
  | Genlambda.Lcase ((ci, rtbl, _), typ, a, brs) ->
    if not (Int.Set.is_empty (Genlambda.free_rels typ)) then typ_fv := true;
    let k = ind_index ctx ci.Constr.ci_ind rtbl in
    let ind = { M.inductive_mind = (M.MPfile [], M.String.EmptyString);
                M.inductive_ind = nat_of_int k } in
    let ci' = { M.ci_ind = ind; M.ci_npar = nat_of_int ci.Constr.ci_npar;
                M.ci_relevance = M.Relevant } in
    let brs' = {
      M.constant_branches = tms brs.Genlambda.constant_branches;
      M.nonconstant_branches =
        List.map (fun (ids, b) -> List.map (fun _ -> anon) (Array.to_list ids), tm b)
          (Array.to_list brs.Genlambda.nonconstant_branches) } in
    M.Lcase (ci', tm a, brs')
  | Genlambda.Lvar _ -> raise (Outside "Lvar")
  | Genlambda.Levar _ -> raise (Outside "Levar")
  | Genlambda.Lprod _ -> raise (Outside "Lprod")
  | Genlambda.Llet _ -> raise (Outside "Llet")
  | Genlambda.Lconst _ -> raise (Outside "Lconst")
  | Genlambda.Lproj _ -> raise (Outside "Lproj")
  | Genlambda.Lprim _ -> raise (Outside "Lprim")
  | Genlambda.Lfix _ -> raise (Outside "Lfix")
  | Genlambda.Lcofix _ -> raise (Outside "Lcofix")
  | Genlambda.Lparray _ -> raise (Outside "Lparray")
  | Genlambda.Luint _ -> raise (Outside "Luint")
  | Genlambda.Lfloat _ -> raise (Outside "Lfloat")
  | Genlambda.Lstring _ -> raise (Outside "Lstring")
  | Genlambda.Lsort _ -> raise (Outside "Lsort")
  | Genlambda.Lind _ -> raise (Outside "Lind")

let model_compile ctx (lam : M.lambda) : compiled =
  let ge (ind : M.inductive) : M.reloc_table =
    let _, rtbl = List.nth ctx.inds (int_of_nat ind.M.inductive_ind) in
    List.map (fun (t, a) -> nat_of_int t, nat_of_int a) (Array.to_list rtbl) in
  let cp = M.compile ge lam in
  let code, relocs = M.to_memory cp.M.cp_segments in
  let words = Array.of_list (List.map int_of_z code) in
  let reloc_string = function
    | M.Reloc_annot a ->
      annot_string (List.map (fun (t, a) -> int_of_nat t, int_of_nat a) a.M.rtbl)
        a.M.tailcall (int_of_nat a.M.max_stack_size)
    | M.Reloc_const t -> "b0 " ^ string_of_int (int_of_nat t) in
  let relocs = Array.of_list (List.map reloc_string relocs) in
  let slot p =
    let id = words.(p) in
    if id < 0 || id >= Array.length relocs then
      raise (Disasm (Printf.sprintf "word %d: no relocation %d" p id));
    relocs.(id) in
  { words; slot; slot_positions = None; fv = List.map int_of_nat cp.M.cp_fv }

(* ------------------------------------------------------------------------ *)
(* Tests *)

type verdict = Exact | Ok of string list | Expected of string list | Skip of string | Diff of string

let results : (string * verdict) list ref = ref []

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

let check name nopen (c : Constr.t) =
  let env = Global.env () in
  let ctx_rel, body = Term.decompose_lambda_n_decls nopen c in
  let env = Environ.push_rel_context ctx_rel env in
  let verdict, details =
    try
      let lam = Vmlambda.lambda_of_constr env (Genlambda.empty_evars env) body in
      let ctx = { inds = [] } and lval = ref false and typ_fv = ref false in
      match to_model ctx lval typ_fv lam with
      | exception Outside what -> Skip ("outside the model's IR: " ^ what), Pp.mt ()
      | mlam ->
        let real = real_compile env body in
        let model = model_compile ctx mlam in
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
        let norms = if has_typ rcode then ["return-type code of matches removed (model: placeholder)"] else [] in
        let fv_ok = real.fv = model.fv in
        let rfv = real.fv and mfv = model.fv in
        let detail =
          Pp.(pr_lines "  real (raw):" (raw_listing rcode) ++ fnl ()
              ++ pr_lines "  model (raw):" (raw_listing mcode) ++ fnl ()
              ++ pr_lines "  normalised, real | model:" (side_by_side rl ml)
              ++ (if fv_ok then mt () else
                    fnl () ++ str "  free variables: real "
                    ++ prlist_with_sep spc int rfv ++ str ", model " ++ prlist_with_sep spc int mfv)) in
        if raw_eq && fv_ok then Exact, Pp.mt ()
        else if rl = ml && fv_ok then Ok norms, Pp.mt ()
        else if !lval && List.exists (fun l -> CString.string_contains ~where:l ~what:"[val ") rl then
          Expected ["Lval: the model compiles pre-built constant blocks as MAKEBLOCK (theories/Lambda/Syntax.v)"], detail
        else if !typ_fv then
          Expected ["a match return type mentions outer variables, which the real compiler may add to the closure environment; the model compiles a placeholder (M2)"], detail
        else Diff (if fv_ok then "different code" else "different free variables"), detail
    with
    | Disasm msg -> Diff ("disassembly failed: " ^ msg), Pp.mt ()
    | e when CErrors.noncritical e ->
      Diff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)), Pp.mt ()
  in
  results := (name, verdict) :: !results;
  let open Pp in
  let head = match verdict with
    | Exact -> str "EXACT"
    | Ok n -> str "OK (" ++ prlist_with_sep (fun () -> str "; ") str n ++ str ")"
    | Expected n -> str "EXPECTED (" ++ prlist_with_sep (fun () -> str "; ") str n ++ str ")"
    | Skip s -> str "SKIP (" ++ str s ++ str ")"
    | Diff s -> str "DIFF (" ++ str s ++ str ")" in
  Feedback.msg_notice (str "[vmcdiff] " ++ str name ++ str ": " ++ head
                       ++ (if ismt details then mt () else fnl () ++ details))

let run name nopen c =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, c = Constrintern.interp_constr_evars env sigma c in
  if Evarutil.has_undefined_evars sigma c then
    CErrors.user_err Pp.(str "[vmcdiff] " ++ str name ++ str ": the term has unresolved existential variables");
  let c = EConstr.to_constr sigma c in
  check name nopen c

let summary () =
  let l = List.rev !results in
  let count f = List.length (List.filter (fun (_, v) -> f v) l) in
  let ex = count (function Exact -> true | _ -> false)
  and ok = count (function Ok _ -> true | _ -> false)
  and expd = count (function Expected _ -> true | _ -> false)
  and sk = count (function Skip _ -> true | _ -> false)
  and df = count (function Diff _ -> true | _ -> false) in
  let open Pp in
  Feedback.msg_notice
    (str (Printf.sprintf "[vmcdiff] SUMMARY: %d tests: %d exact, %d ok after normalisation, %d expected differences, %d skipped, %d unexplained differences"
            (List.length l) ex ok expd sk df));
  if df > 0 then
    CErrors.user_err (str "[vmcdiff] unexplained differences: "
                      ++ prlist_with_sep (fun () -> str ", ") str
                        (List.filter_map (fun (n, v) -> match v with Diff _ -> Some n | _ -> None) l))
