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
   c/src/rocq_instruct.h and c/src/rocq_arity.h), label offsets (including
   the return-type label of MAKESWITCHBLOCK) are resolved to instruction
   indices and relocation slots replaced by their contents; then the two
   listings are compared. The code of match return types is compared as
   the rest (the model compiles it as vmbytegen.ml does).

   Classification of each test:
   - [EXACT]       same words and same relocations, nothing normalised;
   - [OK]          same listing after the documented normalisations (listed);
   - [EXPECTED]    the listings differ, by a documented deviation of the model
                   (Lval: the model has no pre-built constant blocks;
                   checked by [lval_only_diff]);
   - [SKIP]        the lambda term is outside the model's IR (with the
                   deviation it corresponds to, e.g. Llet of a beta-redex,
                   universe-polymorphic inductive types);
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
   lines 86-97, 119-124, 240-249): [Vmemitcodes.to_patch] and [patches] are
   abstract, and the code is only otherwise available after loading it into
   the C interpreter. Same constructor order and arities; payloads that are
   not inspected are [Obj.t]. Checked by [check_layout]. *)
type nonsubst_reloc =
  | SReloc_Const_sort of Sorts.t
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

let sort_string s = Pp.string_of_ppcmds (Sorts.raw_pr s)

let real_reloc_string env tp_reloc = function
  | SReloc_Const_ind ind -> "ind " ^ Pp.string_of_ppcmds (Printer.pr_inductive env ind)
  | SReloc_getglobal c -> "global " ^ Constant.to_string c
  | SReloc_indirect i ->
    match tp_reloc.(i) with
    | SReloc_Const_b0 t -> "b0 " ^ string_of_int t
    | SReloc_annot a -> annot_string (Array.to_list a.Vmvalues.rtbl) a.tailcall a.max_stack_size
    | SReloc_Const_val v -> "val " ^ sv_string (Obj.repr v)
    | SReloc_Const_sort s -> "sort " ^ sort_string s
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

(* Sorts as MetaRocq quotes them: [Set] is [Type] of the level [lzero], a
   universe is the set of its level expressions (a sorted list, kept
   canonical with [LevelExprSet.Raw.add]); named levels by their name. *)
let model_level (l : Univ.Level.t) : M.Level.t =
  if Univ.Level.is_set l then M.Level.Coq_lzero
  else match Univ.Level.var_index l with
    | Some n -> M.Level.Coq_lvar (nat_of_int n)
    | None -> M.Level.Coq_level (bytestring (Univ.Level.to_string l))

let model_universe (u : Univ.Universe.t) : M.Universe.t =
  List.fold_left (fun acc (l, k) -> M.LevelExprSet.Raw.add (model_level l, nat_of_int k) acc)
    [] (Univ.Universe.repr u)

let model_sort ctx (s : Sorts.t) : M.Sort.t =
  let ms = match s with
    | Sorts.SProp -> M.Sort.Coq_sSProp
    | Sorts.Prop -> M.Sort.Coq_sProp
    | Sorts.Set -> M.Sort.Coq_sType (model_universe Univ.Universe.type0)
    | Sorts.Type u -> M.Sort.Coq_sType (model_universe u)
    | Sorts.GSort _ | Sorts.VSort _ -> raise (Outside "Lsort of a sort with a quality variable") in
  if not (List.exists (fun (s', _) -> Sorts.equal s s') ctx.sorts) then
    ctx.sorts <- ctx.sorts @ [s, ms];
  ms

(* The constructor application that a pre-built constant block represents
   ([Vmlambda.as_value]): a constructor with tag [t >= 245] is a block of
   tag 245 whose field 0 is [t - 245] (as [Vmbytegen.nest_block]). *)
let rec of_sv (v : Obj.t) : M.lambda =
  if Obj.is_int v then M.Lint (nat_of_int (Obj.obj v))
  else if Obj.tag v < Obj.no_scan_tag then
    let fields = List.init (Obj.size v) (fun i -> Obj.field v i) in
    let tag, args =
      match Obj.tag v, fields with
      | t, f0 :: args when t = Obj.last_non_constant_constructor_tag && Obj.is_int f0 ->
        t + (Obj.obj f0 : int), args
      | t, _ when t = Obj.last_non_constant_constructor_tag -> raise (Outside "Lval of an ill-formed nested block")
      | t, args -> t, args in
    M.Lmakeblock (nat_of_int tag, List.map of_sv args)
  else raise (Outside "Lval of a non-block value")

(* [lval] is set when an [Lval] node was translated to [Lint]/[Lmakeblock];
   [in_typ] is true inside the return type of a match. *)
let rec to_model ctx lval in_typ (l : Vmlambda.lambda) : M.lambda =
  let tm = to_model ctx lval in_typ in
  let tms a = List.map tm (Array.to_list a) in
  match Genlambda.node l with
  | Genlambda.Lrel (_, n) -> M.Lrel (nat_of_int (n - 1))
  | Genlambda.Llam (ids, body) -> M.Llam (List.map (fun _ -> anon) (Array.to_list ids), tm body)
  | Genlambda.Lapp (f, args) -> M.Lapp (tm f, tms args)
  | Genlambda.Lint tag -> M.Lint (nat_of_int tag)
  | Genlambda.Lmakeblock (_, tag, args) -> M.Lmakeblock (nat_of_int tag, tms args)
  | Genlambda.Lval v -> lval := true; of_sv (Obj.repr (Vmlambda.get_lval v))
  | Genlambda.Lcase ((ci, rtbl, _), typ, a, brs) ->
    let ind = ci.Constr.ci_ind in
    if rtbl <> rtbl_of ctx ind then raise (Outside "case annotation with a foreign relocation table");
    let ci' = { M.ci_ind = model_ind ctx ind; M.ci_npar = nat_of_int ci.Constr.ci_npar;
                M.ci_relevance = M.Relevant } in
    let pt = to_model ctx lval true typ in
    let brs' = {
      M.constant_branches = tms brs.Genlambda.constant_branches;
      M.nonconstant_branches =
        List.map (fun (ids, b) -> List.map (fun _ -> anon) (Array.to_list ids), tm b)
          (Array.to_list brs.Genlambda.nonconstant_branches) } in
    M.Lcase (ci', pt, tm a, brs')
  | Genlambda.Lsort s -> M.Lsort (model_sort ctx s)
  | Genlambda.Lind (ind, u) ->
    if not (UVars.Instance.is_empty u) then
      raise (Outside "Lind with a universe instance (universe-polymorphic inductive type: \
                      rejected by Translate.v, PLAN.md)");
    M.Lind (model_ind ctx ind)
  | Genlambda.Lprod (dom, codom) -> M.Lprod (tm dom, tm codom)
  | Genlambda.Llet _ when in_typ ->
    raise (Outside "Llet in a match return type (a let-in or a beta-redex that \
                    Genlambda.optimize keeps)")
  | Genlambda.Llet _ -> raise (Outside "Llet")
  | Genlambda.Lvar _ -> raise (Outside "Lvar")
  | Genlambda.Levar _ -> raise (Outside "Levar")
  | Genlambda.Lconst _ -> raise (Outside "Lconst")
  | Genlambda.Lproj _ -> raise (Outside "Lproj")
  | Genlambda.Lprim _ -> raise (Outside "Lprim")
  | Genlambda.Lfix _ -> raise (Outside "Lfix")
  | Genlambda.Lcofix _ -> raise (Outside "Lcofix")
  | Genlambda.Lparray _ -> raise (Outside "Lparray")
  | Genlambda.Luint _ -> raise (Outside "Luint")
  | Genlambda.Lfloat _ -> raise (Outside "Lfloat")
  | Genlambda.Lstring _ -> raise (Outside "Lstring")

let model_compile ctx (lam : M.lambda) : compiled =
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
    M.ge_ind_key = (fun ind -> ind.M.inductive_ind) } in
  let cp = M.compile ge lam in
  let code, relocs = M.to_memory cp.M.cp_segments in
  let words = Array.of_list (List.map int_of_z code) in
  let reloc_string = function
    | M.Reloc_annot a ->
      annot_string (List.map (fun (t, a) -> int_of_nat t, int_of_nat a) a.M.rtbl)
        a.M.tailcall (int_of_nat a.M.max_stack_size)
    | M.Reloc_const (M.Const_b0 t) -> "b0 " ^ string_of_int (int_of_nat t)
    | M.Reloc_const (M.Const_sort s) ->
      "sort " ^ sort_string (fst (List.nth ctx.sorts (int_of_nat (ge.M.ge_sort_key s))))
    | M.Reloc_const (M.Const_ind ind) ->
      "ind " ^ Pp.string_of_ppcmds (Printer.pr_inductive ctx.env (ind_of ind)) in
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

(* [Lval] check: the real code may differ from the model's only where it
   loads a pre-built constant block ([GETGLOBAL]/[PUSHGETGLOBAL] of a [val]
   relocation) and the model builds the same block ([CONST*], [PUSH*],
   [MAKEBLOCK*]). The listings are aligned (longest common subsequence,
   label operands ignored); every unaligned hunk must have the same effect
   on the accumulator and the stack in both codes (symbolic execution of
   the hunk), and the label operands of the aligned instructions must
   correspond under the alignment. Returns the reason of a failure. *)
let lval_only_diff (r : instr list) (m : instr list) : string option =
  let ra = Array.of_list r and ma = Array.of_list m in
  let key i = String.concat " " (i.name :: List.map (function
      | Int n -> string_of_int n | Lab _ -> "@" | Typ _ -> "typ@" | Slot s -> "[" ^ s ^ "]") i.ops) in
  let rk = Array.map key ra and mk = Array.map key ma in
  let nr = Array.length ra and nm = Array.length ma in
  let lcs = Array.make_matrix (nr + 1) (nm + 1) 0 in
  for i = nr - 1 downto 0 do
    for j = nm - 1 downto 0 do
      lcs.(i).(j) <- if rk.(i) = mk.(j) then lcs.(i + 1).(j + 1) + 1
        else max lcs.(i + 1).(j) lcs.(i).(j + 1)
    done
  done;
  (* the alignment, as aligned pairs and hunks (real part, model part) *)
  let rec walk i j hr hm acc =
    let flush acc = if hr = [] && hm = [] then acc else `Hunk (List.rev hr, List.rev hm) :: acc in
    if i < nr && j < nm && rk.(i) = mk.(j) then walk (i + 1) (j + 1) [] [] (`Pair (i, j) :: flush acc)
    else if i < nr && (j >= nm || lcs.(i + 1).(j) >= lcs.(i).(j + 1)) then walk (i + 1) j (i :: hr) hm acc
    else if j < nm then walk i (j + 1) hr (j :: hm) acc
    else List.rev (flush acc) in
  let al = walk 0 0 [] [] [] in
  (* symbolic execution of a hunk: values are printed as [sv_string] *)
  let exec code =
    let accu = ref "?accu" and stack = ref [] and under = ref 0 in
    let pop () = match !stack with
      | v :: l -> stack := l; v
      | [] -> incr under; "?" ^ string_of_int !under in
    let push () = stack := !accu :: !stack in
    let const = function
      | Slot s when String.length s > 4 && String.sub s 0 4 = "val " -> String.sub s 4 (String.length s - 4)
      | Slot s when String.length s > 3 && String.sub s 0 3 = "b0 " -> String.sub s 3 (String.length s - 3)
      | Int n -> string_of_int n
      | _ -> raise Exit in
    let block n tag =
      let f0 = !accu in
      let fs = List.init (n - 1) (fun _ -> pop ()) in
      accu := Printf.sprintf "%d{%s}" tag (String.concat "," (f0 :: fs)) in
    try
      List.iter (fun i -> match i.name, i.ops with
          | "PUSH", [] -> push ()
          | ("CONST0" | "CONST1" | "CONST2" | "CONST3"), [] -> accu := String.make 1 i.name.[5]
          | ("PUSHCONST0" | "PUSHCONST1" | "PUSHCONST2" | "PUSHCONST3"), [] ->
            push (); accu := String.make 1 i.name.[9]
          | ("CONSTINT" | "GETGLOBAL"), [o] -> accu := const o
          | ("PUSHCONSTINT" | "PUSHGETGLOBAL"), [o] -> push (); accu := const o
          | "MAKEBLOCK", [Int n; Int tag] -> block n tag
          | ("MAKEBLOCK1" | "MAKEBLOCK2" | "MAKEBLOCK3" | "MAKEBLOCK4"), [Int tag] ->
            block (Char.code i.name.[9] - Char.code '0') tag
          | _ -> raise Exit) code;
      Some (!accu, !stack, !under)
    with Exit -> None in
  let pos_map = Hashtbl.create 97 in
  let hunk_ok = List.for_all (function
      | `Pair (i, j) -> Hashtbl.replace pos_map ra.(i).pos ma.(j).pos; true
      | `Hunk (hr, hm) ->
        let rc = List.map (fun i -> ra.(i)) hr and mc = List.map (fun j -> ma.(j)) hm in
        (match hm with j :: _ -> List.iter (fun i -> Hashtbl.replace pos_map ra.(i).pos ma.(j).pos) hr
                     | [] -> ());
        List.exists (fun i -> List.exists (function
            | Slot s -> String.length s > 4 && String.sub s 0 4 = "val " | _ -> false) i.ops) rc
        && (match exec rc, exec mc with Some a, Some b -> a = b | _ -> false)) al in
  if not hunk_ok then Some "a difference other than a pre-built constant block"
  else
    let labels_ok = List.for_all (function
        | `Pair (i, j) ->
          List.for_all2 (fun a b -> match a, b with
              | (Lab q | Typ q), (Lab q' | Typ q') -> Hashtbl.find_opt pos_map q = Some q'
              | _ -> true) ra.(i).ops ma.(j).ops
        | `Hunk _ -> true) al in
    if labels_ok then None else Some "labels do not correspond"

let check name nopen (c : Constr.t) =
  let env = Global.env () in
  let ctx_rel, body = Term.decompose_lambda_n_decls nopen c in
  let env = Environ.push_rel_context ctx_rel env in
  let verdict, details =
    try
      let lam = Vmlambda.lambda_of_constr env (Genlambda.empty_evars env) body in
      let ctx = { env; inds = []; sorts = [] } and lval = ref false in
      match to_model ctx lval false lam with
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
        if raw_eq && fv_ok then Exact, Pp.mt ()
        else if rl = ml && fv_ok then Ok norms, Pp.mt ()
        else if not fv_ok then Diff "different free variables", detail
        else if !lval then
          match lval_only_diff rcode mcode with
          | None -> Expected ["Lval: the model builds pre-built constant blocks with MAKEBLOCK \
                               (theories/Lambda/Syntax.v); no other difference"], detail
          | Some why -> Diff ("different code (with Lval): " ^ why), detail
        else Diff "different code", detail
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
