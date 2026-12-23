(* Differential test of the model's own translation of cofixpoints, of
   local definitions and of primitive integers (theories/Lambda/Translate.v),
   run by VMCDiff on every term that contains a cofixpoint or a [let],
   itself or in the body of a transparent constant it names (transitively),
   an integer literal or a primitive operation, after vmcdiff.ml's test.

   Primitive integers: vmcdiff.ml translates genlambda's [Luint] and
   [Lprim] (built by [lambda_of_prim], [expand_prim]); here the model's
   own [lambda_of_term] translates the quoted literals ([tPrim]) and the
   applications of the constants of the table of primitive operations,
   filled from Rocq's environment ([Convdiff.prim_table]: the constants
   with a [Primitive op] body, quoted as axioms as TemplateRocq does, and
   the registered [bool] and [comparison]); its [lambda_of_prim] and
   [expand_prim] are compared with genlambda's through the code.

   vmcdiff.ml compiles genlambda's lambda term, in which the bodies of the
   cofixpoints are already eta-expanded by [Reduction.eta_expand]
   (genlambda.ml, the [CoFix] case); the model's translation of
   cofixpoints ([cofix_body_gen], the syntactic [eta_expand_syn]) and of
   [tLetIn] is not used there. The body of a constant matters through the
   mask of its unused parameters ([Ctable.ccode]), which the code of the
   term shows (erased arguments). Here the unexpanded Rocq term is quoted
   to a PCUIC term
   (convdiff.ml's [quote]: [CoFix] becomes [tCoFix] with each [rarg] the
   number of products of the type, as MetaRocq's quoter sets it), the
   extracted [vm_code_of_term] (translation and optimisation passes)
   gives the model's lambda term, whose inductive types and constants are
   renumbered as vmcdiff.ml numbers them, and the extracted compiler's code
   is compared with Rocq's code of the term ([Vmcdiff.compare_code]).

   Verdicts ("[vmcdiff] name [translation]: ..."):
   - [EXACT], [OK]   as in vmcdiff.ml;
   - [OUTSIDE]       the term is outside the fragment: a cofixpoint whose
                     type is not a sequence of syntactic products ending in
                     an applied inductive type or whose body has more
                     leading abstractions than the type has products
                     ([cofix_eta_ok], checked here on the Rocq term), or a
                     construct that the quoting rejects (e.g. a cast), or
                     a constant marked [Register Inline], which genlambda
                     unfolds and MetaRocq's environments do not mark;
   - [KNOWN]         different code, and for some cofixpoint of the term
                     Rocq's [Reduction.eta_expand] differs from the
                     syntactic expansion: the documented deviation of
                     Translate.v ([eta_expand] weak-head normalises the
                     type and the body, [whd_all]; the model does not);
   - [KNOWN]         also: different code, and the term (or the body of a
                     constant it names) applies a universe-polymorphic
                     constant to an argument that its mask marks unused:
                     genlambda erases it, the model's translation keeps it
                     (the deviation of [Translate.get_alias]);
   - [DIFF]          anything else (counted as a failure): different code
                     while [eta_expand] is the syntactic expansion on every
                     cofixpoint, or [vm_code_of_term] rejecting a term
                     whose cofixpoints are in the fragment (or accepting
                     one outside it). *)

open Names
module M = Vmc_model
open Vmcdiff

(* Does [p] hold of a subterm of [c], or of a subterm of the body of a
   transparent constant [c] names, transitively? *)
let exists_unfolding env (p : Constr.t -> bool) (c : Constr.t) : bool =
  let seen = ref Cset_env.empty in
  let rec go c =
    p c
    || (match Constr.kind c with
        | Constr.Const (kn, _) when not (Cset_env.mem kn !seen) ->
          seen := Cset_env.add kn !seen;
          (match (Environ.lookup_constant kn env).Declarations.const_body with
           | Declarations.Def b -> go b
           | _ -> false)
        | _ -> false)
    || Constr.fold (fun b c -> b || go c) false c in
  go c

let is_tested c = match Constr.kind c with
  | Constr.CoFix _ | Constr.LetIn _ -> true
  | _ -> false

let is_inlined env c = match Constr.kind c with
  | Constr.Const (kn, _) -> (Environ.lookup_constant kn env).Declarations.const_inline_code
  | _ -> false

(* ------------------------------------------------------------------------ *)
(* Translate.v's syntactic conditions and [eta_expand_syn], on Rocq terms *)

let rec prod_arity c = match Constr.kind c with Constr.Prod (_, _, b) -> 1 + prod_arity b | _ -> 0
let rec lam_arity c = match Constr.kind c with Constr.Lambda (_, _, b) -> 1 + lam_arity b | _ -> 0
let rec is_ind_app c = match Constr.kind c with
  | Constr.Ind _ -> true | Constr.App (f, _) -> is_ind_app f | _ -> false
let rec prod_ind c = match Constr.kind c with Constr.Prod (_, _, b) -> prod_ind b | _ -> is_ind_app c

(* [cofix_eta_ok]; [cofix_rarg_ok] holds when [prod_ind] does, since the
   quoted [rarg] then counts exactly the leading products *)
let eta_ok ty bd = prod_ind ty && lam_arity bd <= prod_arity ty

let rec prod_lams ty body = match Constr.kind ty with
  | Constr.Prod (na, a, b) -> Constr.mkLambda (na, a, prod_lams b body)
  | _ -> body

let eta_prod ty t =
  let d = prod_arity ty in
  if d = 0 then t
  else prod_lams ty (Term.applistc (Vars.lift d t) (List.init d (fun i -> Constr.mkRel (d - i))))

let rec eta_expand_syn ty t = match Constr.kind t, Constr.kind ty with
  | Constr.Lambda (na, a, b), Constr.Prod (_, _, bty) -> Constr.mkLambda (na, a, eta_expand_syn bty b)
  | _ -> eta_prod ty t

(* Each cofixpoint of the term: [`Outside] if it is outside the fragment,
   [`Whd] if Rocq's [eta_expand] (in the environment genlambda uses: the
   cofixpoints of the block pushed, the type lifted over them) differs from
   [eta_expand_syn], [`Same] otherwise. *)
let classify env (c : Constr.t) =
  let sigma = Evd.from_env env in
  let rec visit env acc (c : EConstr.t) =
    let acc = match Constr.kind (EConstr.Unsafe.to_constr c) with
      | Constr.CoFix (_, (names, tys, bds)) ->
        let n = Array.length tys in
        let envb = Environ.push_rec_types (names, tys, bds) env in
        let r = ref acc in
        Array.iteri (fun j ty ->
            let k =
              if not (eta_ok ty bds.(j)) then `Outside
              else
                let lty = Vars.lift n ty in
                if Constr.equal (Reduction.eta_expand envb bds.(j) lty) (eta_expand_syn lty bds.(j))
                then `Same else `Whd in
            r := k :: !r) tys;
        !r
      | _ -> acc in
    Termops.fold_constr_with_full_binders env sigma EConstr.push_rel visit env acc c in
  visit env [] (EConstr.of_constr c)

(* ------------------------------------------------------------------------ *)
(* The model's term, renumbered as vmcdiff.ml numbers inductive types and
   constants ([model_ind], [model_const]), so that [model_compile] prints
   its relocations back *)

let renumber (q : Convdiff.qctx) (l : M.lambda) : M.lambda =
  let ind (i : M.inductive) : M.inductive =
    match List.find_opt (fun (_, kn) -> kn = i.M.inductive_mind) q.Convdiff.minds with
    | Some (mind, _) -> model_ind q.Convdiff.vctx (mind, int_of_nat i.M.inductive_ind)
    | None -> failwith "renumber: unknown inductive type" in
  let const (kn : M.kername) : M.kername =
    match List.find_opt (fun (_, kn', _, _) -> kn' = kn) q.Convdiff.qconsts with
    | Some (c, _, _, _) -> model_const q.Convdiff.vctx c
    | None -> failwith "renumber: unknown constant" in
  let rec go (l : M.lambda) : M.lambda =
    let gos = List.map go in
    match l with
    | M.Lrel _ | M.Lint _ | M.Lsort _ | M.Lval _ | M.Luint _ -> l
    | M.Llam (ids, b) -> M.Llam (ids, go b)
    | M.Lapp (f, a) -> M.Lapp (go f, gos a)
    | M.Lmakeblock (t, a) -> M.Lmakeblock (t, gos a)
    | M.Lcase (ci, pt, sc, brs) ->
      M.Lcase ({ ci with M.ci_ind = ind ci.M.ci_ind }, go pt, go sc,
               { M.constant_branches = gos brs.M.constant_branches;
                 M.nonconstant_branches =
                   List.map (fun (ids, b) -> ids, go b) brs.M.nonconstant_branches })
    | M.Lind (i, u) -> M.Lind (ind i, u)
    | M.Lprod (d, c) -> M.Lprod (go d, go c)
    | M.Llet (na, d, b) -> M.Llet (na, go d, go b)
    | M.Lfix (i, defs) ->
      M.Lfix (i, List.map (fun d -> { d with M.lf_type = go d.M.lf_type; M.lf_body = go d.M.lf_body }) defs)
    | M.Lcofix (i, defs) -> M.Lcofix (i, List.map (fun (t, b) -> go t, go b) defs)
    | M.Lproj (p, c) -> M.Lproj ({ p with M.proj_ind = ind p.M.proj_ind }, go c)
    | M.Lconst (kn, u) -> M.Lconst (const kn, u)
    | M.Lprim (kn, op, a) -> M.Lprim (const kn, op, gos a)
  in
  go l

(* The mask of the compiled body of [c] after its aliases, if it is
   universe-polymorphic. *)
let rec poly_mask env (c : Constant.t) : bool array option =
  let cb = Environ.lookup_constant c env in
  match Vmbytegen.compile_constant_body ~fail_on_error:false env cb.Declarations.const_universes
          cb.Declarations.const_body with
  | Vmemitcodes.BCalias c' -> poly_mask env c'
  | Vmemitcodes.BCdefined (mask, _, _) when Declareops.constant_is_polymorphic cb -> Some mask
  | _ -> None

(* An application of a universe-polymorphic constant to an argument its
   mask marks unused. *)
let rec masked_poly_call env (t : Constr.t) : bool =
  (match Constr.kind t with
   | Constr.App (f, args) ->
     (match Constr.kind f with
      | Constr.Const (c, _) ->
        (match poly_mask env c with
         | Some m -> Array.exists Fun.id
                       (Array.mapi (fun i b -> not b && i < Array.length args) m)
         | None -> false)
      | _ -> false)
   | _ -> false)
  || Constr.fold (fun b t -> b || masked_poly_call env t) false t

let known_mask_deviation =
  "a universe-polymorphic constant is applied to an argument its mask marks unused: \
   genlambda erases it, the model's translation keeps it (Translate.v, get_alias)"

(* ------------------------------------------------------------------------ *)
(* Tests *)

type tverdict = TExact | TOk | TOutside of string | TKnown of string | TDiff of string

let results : (string * tverdict) list ref = ref []

let check name nopen (c : Constr.t) =
  let env = Global.env () in
  if exists_unfolding env is_tested c || Convdiff.has_prim env c then begin
    let ctx_rel, body = Term.decompose_lambda_n_decls nopen c in
    let env = Environ.push_rel_context ctx_rel env in
    let kinds = classify env body in
    let outside = List.mem `Outside kinds and whd = List.mem `Whd kinds in
    let q = { Convdiff.vctx = { env; inds = []; sorts = []; consts = []; levels = [] };
              minds = []; qconsts = []; qprims = [] } in
    let details = ref (Pp.mt ()) in
    let verdict =
      try
        if exists_unfolding env (is_inlined env) body then
          raise (Outside "a constant marked Register Inline");
        let p = Convdiff.quote q body in
        let pt = Convdiff.prim_table q in
        let sigma = Convdiff.model_env q in
        match M.vm_code_of_term pt (fst sigma) p with
        | None when outside ->
          TOutside "a cofixpoint whose type is not syntactic products ending in an applied \
                    inductive type, or whose body has more abstractions (cofix_eta_ok)"
        | None -> TDiff "vm_lambda_of_term rejects the term, which is in the fragment"
        | Some _ when outside ->
          TDiff "vm_lambda_of_term accepts a cofixpoint outside the fragment (the plugin's \
                 cofix_eta_ok is wrong)"
        | Some lam ->
          let ml = renumber q lam in
          let v, d, _ = compare_code env q.Convdiff.vctx body ml in
          let rl = to_model q.Convdiff.vctx (Vmlambda.lambda_of_constr env (Genlambda.empty_evars env) body) in
          let terms = Pp.(str "  genlambda: " ++ str (pp_mlam rl) ++ fnl ()
                          ++ str "  model:     " ++ str (pp_mlam ml)) in
          match v with
          | Exact -> details := d; TExact
          | Ok _ -> details := d; TOk
          | Skip s -> TDiff ("unexpected skip: " ^ s)
          | Diff r ->
            details := Pp.(terms ++ fnl () ++ d);
            if exists_unfolding env (masked_poly_call env) body then
              TKnown (known_mask_deviation ^ ": " ^ r)
            else if whd then
              TKnown ("Rocq's Reduction.eta_expand weak-head normalises (whd_all) the type or \
                       the body of a cofixpoint, the model's eta_expand_syn does not \
                       (Translate.v, DEVIATION of the tCoFix case): " ^ r)
            else TDiff r
      with
      | Outside what -> TOutside ("not quoted: " ^ what)
      | Disasm msg -> TDiff ("disassembly failed: " ^ msg)
      | Failure msg -> TDiff msg
      | e when CErrors.noncritical e ->
        TDiff ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e)) in
    results := (name, verdict) :: !results;
    let open Pp in
    let head = match verdict with
      | TExact -> str "EXACT"
      | TOk -> str "OK (labels and relocation identifiers compared symbolically)"
      | TOutside s -> str "OUTSIDE (" ++ str s ++ str ")"
      | TKnown s -> str "KNOWN (" ++ str s ++ str ")"
      | TDiff s -> str "DIFF (" ++ str s ++ str ")" in
    Feedback.msg_notice (str "[vmcdiff] " ++ str name ++ str " [translation]: " ++ head
                         ++ (if ismt !details then mt () else fnl () ++ !details))
  end

(* Prints the summary line (if a cofixpoint, a let or a primitive integer was
   met) and returns the names of the failed tests. *)
let summary () : string list =
  let l = List.rev !results in
  if l <> [] then begin
    let count f = List.length (List.filter (fun (_, v) -> f v) l) in
    Feedback.msg_notice (Pp.str (Printf.sprintf
      "[vmcdiff] SUMMARY [translation]: %d tests with cofixpoints, lets or primitive integers: %d exact, %d ok after normalisation, %d outside the fragment, %d known (whd_all or polymorphic mask deviations), %d unexplained differences"
      (List.length l)
      (count (function TExact -> true | _ -> false))
      (count (function TOk -> true | _ -> false))
      (count (function TOutside _ -> true | _ -> false))
      (count (function TKnown _ -> true | _ -> false))
      (count (function TDiff _ -> true | _ -> false))))
  end;
  List.filter_map (fun (n, v) -> match v with TDiff _ -> Some n | _ -> None) l

let fail (failed : string list) =
  if failed <> [] then
    CErrors.user_err Pp.(str "[vmcdiff] translation differences: "
                         ++ prlist_with_sep (fun () -> str ", ") str failed)
