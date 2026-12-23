(* Differential test of the compiled body of a global constant
   ([VMCDiffBody "name" c]): Rocq's [Vmbytegen.compile_constant_body]
   (what the kernel stores in [const_body_code] when it declares [c]) against
   the model.

   - [body]: when Rocq compiles the body ([BCdefined]), genlambda's lambda
     term of the body ([Vmlambda.lambda_of_constr], what
     [compile_constant_body] compiles), translated to the model's IR, is
     compiled by the extracted [compile_link_at] in the mode the model links
     the constant with ([Link.v]: [Global] for a monomorphic constant,
     [Bound nu] for one with [nu] universe variables, where Rocq uses
     [Bound (0, nu)]); the code is compared as in vmcdiff.ml, and the masks
     of unused parameters ([Syntax.body_mask] of that term, Rocq's mask);
   - [ctable]: the model's own decision for the constant ([Ctable.ccode] on
     the quoted environment, convdiff.ml's [register_const]): the same kind
     ([BCalias] of the same constant, [BCconstant], [BCdefined] for a
     monomorphic constant, [BCdefined_poly nu] for one with [nu] universe
     variables), the same mask, and the same code for the model's own
     lambda term, compiled in the same mode.

   Verdicts: [EXACT], [OK] (as in vmcdiff.ml), [ALIAS] / [CONSTANT] (Rocq
   does not compile the body; only [ctable] is compared), [OUTSIDE] (the
   quoting rejects the body), [KNOWN] (for [ctable]: a different mask or
   code, and the body applies a universe-polymorphic constant to an
   argument its mask marks unused, which genlambda replaces by a dummy and
   the model's translation keeps: the deviation of [Translate.get_alias]),
   [DIFF] (counted as a failure). *)

open Names
module M = Vmc_model
open Vmcdiff

type bverdict = BExact | BOk | BNone of string | BOutside of string | BKnown of string | BDiff of string

let results : (string * bverdict * bverdict * overdict) list ref = ref []

let mode nu = if nu = 0 then M.Global else M.Bound (nat_of_int nu)

let mask_string m = String.concat "" (List.map (fun b -> if b then "1" else "0") m)

let of_verdict = function
  | Exact -> BExact
  | Ok _ -> BOk
  | Skip s -> BOutside s
  | Diff s -> BDiff s

let check_code (real : compiled) ctx nu (rmask : bool list) (ml : M.lambda) : bverdict * Pp.t =
  let mmask = M.body_mask ml in
  let v, d, _ = compare_compiled real (model_compile ~md:(mode nu) ctx ml) in
  if rmask <> mmask then
    BDiff (Printf.sprintf "masks: Rocq %s, model %s" (mask_string rmask) (mask_string mmask)), d
  else of_verdict v, d

let check name (c : Constant.t) =
  let env = Global.env () in
  let cb = Environ.lookup_constant c env in
  let qlen, nu = UVars.AbstractContext.size (Declareops.constant_polymorphic_context cb) in
  let ctx = { env; inds = []; sorts = []; consts = []; levels = [] } in
  let details = ref (Pp.mt ()) in
  let add d = if not (Pp.ismt d) then
      details := if Pp.ismt !details then d else Pp.(!details ++ fnl () ++ d) in
  let real_bc =
    Vmbytegen.compile_constant_body ~fail_on_error:true env cb.Declarations.const_universes
      cb.Declarations.const_body in
  let real = match real_bc with
    | Vmemitcodes.BCdefined (mask, tp, pl) ->
      `Defined (Array.to_list mask, real_code env tp pl)
    | Vmemitcodes.BCalias k -> `Alias k
    | Vmemitcodes.BCconstant -> `Constant
    | Vmemitcodes.BCuncompiled -> `Constant in
  let body = match cb.Declarations.const_body with
    | Declarations.Def b -> Some b
    | _ -> None in
  (* the [body] line *)
  let bv, ov =
    try
      if qlen <> 0 then BOutside "polymorphic in sort qualities", OSkip "qualities" else
      match real, body with
      | `Defined (rmask, rc), Some b ->
        let lam = Vmlambda.lambda_of_constr env (Genlambda.empty_evars env) b in
        (match to_model ctx lam with
         | exception Outside what -> BOutside ("outside the model's IR: " ^ what), OSkip what
         | ml ->
           let v, d = check_code rc ctx nu rmask ml in
           add d;
           let o, od = check_optimize env ctx b (Some ml) in
           add od; v, o)
      | `Alias k, _ -> BNone ("ALIAS of " ^ constant_string k), OSkip "alias"
      | _, _ -> BNone "CONSTANT", OSkip "no body"
    with
    | Disasm msg -> BDiff ("disassembly failed: " ^ msg), OSkip "error"
    | e when CErrors.noncritical e ->
      BDiff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)), OSkip "error" in
  (* the [ctable] line *)
  let tv =
    try
      let q = { Convdiff.vctx = ctx; minds = []; qconsts = []; qprims = [] } in
      let kn = Convdiff.register_const q c in
      let pt = Convdiff.prim_table q in
      let sigma = Convdiff.model_env q in
      let mbc = M.vm_ccode pt (fst sigma) kn in
      let kname = function
        | M.BCdefined _ -> "BCdefined" | M.BCdefined_poly (n, _, _) -> "BCdefined_poly " ^ string_of_int (int_of_nat n)
        | M.BCalias (_, k) -> "BCalias " ^ string_of_bytestring k | M.BCconstant -> "BCconstant" in
      match real, mbc with
      | _, None -> BDiff "the model's table has no entry for the constant"
      | `Alias k, Some (M.BCalias (_, k')) ->
        if constant_string k = string_of_bytestring k' then BExact
        else BDiff ("alias of " ^ string_of_bytestring k' ^ ", Rocq: of " ^ constant_string k)
      | `Constant, Some M.BCconstant -> BExact
      | `Defined (rmask, rc), Some (M.BCdefined (m, lb)) when nu = 0 ->
        let v, d = check_code rc ctx nu rmask (Trdiff.renumber q lb) in
        add d; v
      | `Defined (rmask, rc), Some (M.BCdefined_poly (n, m, lb)) when int_of_nat n = nu ->
        let v, d = check_code rc ctx nu rmask (Trdiff.renumber q lb) in
        add d; v
      | `Defined _, Some (M.BCconstant) when body <> None ->
        (* Ctable.v's deviation: a body outside the translation's fragment *)
        BOutside "the model's translation rejects the body (BCconstant)"
      | _, Some bc ->
        BDiff (Printf.sprintf "model %s, Rocq %s" (kname bc)
                 (match real with
                  | `Defined _ -> Printf.sprintf "BCdefined with %d universe variables" nu
                  | `Alias k -> "BCalias " ^ constant_string k
                  | `Constant -> "BCconstant"))
    with
    | Outside what -> BOutside ("not quoted: " ^ what)
    | Disasm msg -> BDiff ("disassembly failed: " ^ msg)
    | Failure msg -> BDiff msg
    | e when CErrors.noncritical e -> BDiff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)) in
  let tv = match tv, body with
    | BDiff r, Some b when Trdiff.masked_poly_call env b && (r = "different code" || String.starts_with ~prefix:"masks:" r) ->
      BKnown (Trdiff.known_mask_deviation ^ ": " ^ r)
    | _ -> tv in
  results := (name, bv, tv, ov) :: !results;
  let open Pp in
  let pv = function
    | BExact -> str "EXACT"
    | BOk -> str "OK (labels and relocation identifiers compared symbolically)"
    | BNone s -> str s
    | BOutside s -> str "OUTSIDE (" ++ str s ++ str ")"
    | BKnown s -> str "KNOWN (" ++ str s ++ str ")"
    | BDiff s -> str "DIFF (" ++ str s ++ str ")" in
  let po = match ov with
    | OSame true -> str "optimize: same"
    | OSame false -> str "optimize: same (identity)"
    | OSkip s -> str "optimize: SKIP (" ++ str s ++ str ")"
    | ODiff s -> str "optimize: DIFF (" ++ str s ++ str ")" in
  Feedback.msg_notice (str "[vmcdiff] " ++ str name ++ str " [body, " ++ int nu
                       ++ str " universe variables]: " ++ pv bv ++ str "; " ++ po
                       ++ str "; ctable: " ++ pv tv
                       ++ (if ismt !details then mt () else fnl () ++ !details))

let run name (r : Libnames.qualid) = check name (Nametab.locate_constant r)

let is_diff_any b t o =
  (match b with BDiff _ -> true | _ -> false) || (match t with BDiff _ -> true | _ -> false)
  || (match o with ODiff _ -> true | _ -> false)

(* Prints the summary line (if a body was tested) and returns the names of
   the failed tests. *)
let summary () : string list =
  let l = List.rev !results in
  if l <> [] then begin
    let count f = List.length (List.filter f l) in
    let is_diff = function BDiff _ -> true | _ -> false in
    Feedback.msg_notice (Pp.str (Printf.sprintf
      "[vmcdiff] SUMMARY [body]: %d constants: code %d exact, %d ok, %d not compiled by Rocq (alias or constant), %d outside, %d differences; ctable %d exact, %d ok, %d outside, %d known (polymorphic masks), %d differences; optimize %d differences"
      (List.length l)
      (count (fun (_, b, _, _) -> b = BExact)) (count (fun (_, b, _, _) -> b = BOk))
      (count (fun (_, b, _, _) -> match b with BNone _ -> true | _ -> false))
      (count (fun (_, b, _, _) -> match b with BOutside _ -> true | _ -> false))
      (count (fun (_, b, _, _) -> is_diff b))
      (count (fun (_, _, t, _) -> t = BExact)) (count (fun (_, _, t, _) -> t = BOk))
      (count (fun (_, _, t, _) -> match t with BOutside _ -> true | _ -> false))
      (count (fun (_, _, t, _) -> match t with BKnown _ -> true | _ -> false))
      (count (fun (_, _, t, _) -> is_diff t))
      (count (fun (_, _, _, o) -> match o with ODiff _ -> true | _ -> false))))
  end;
  List.filter_map (fun (n, b, t, o) ->
      if is_diff_any b t o then Some (n ^ " [body]") else None) l
