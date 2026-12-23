(* Differential test of the conversion test: Rocq's
   [Vconv] against the executable model of theories/Lambda/ConvFun.v
   (extracted to Vmc_model), on pairs of closed terms.

   A pair [t1], [t2] is tested twice, once for each conversion problem
   [pb]: CONV ([t1] convertible with [t2]) and CUMUL ([t1] a subtype of
   [t2]); [pb] is threaded through the model exactly where vconv.ml has
   it. For each problem:
   - real side: [Vconv.vm_conv_gen pb] (the VM conversion test without
     [vm_conv]'s syntactic-equality shortcut), at depth [nb_rel env = 0]:
     both terms compiled and run by the VM, then [Vconv.conv_val] on the
     values; the terms are compiled once before, so that
     [vm_conv_gen]'s fallback to the standard conversion on a compilation
     failure cannot happen silently;
   - model side: the terms are quoted to PCUIC terms (below) together with
     the PCUIC environment of their inductive types, translated by the
     extracted [vm_lambda_of_term] (the code [conv_term_sound] is about),
     evaluated by [eval_fun] and compared by [conv_val_fun] (both in
     [conv_closed_fun], whose [Some true] implies a [conv_val] derivation:
     [ConvFun.conv_closed_fun_sound]); the model's [sort_cmpb pb'] is the
     kernel's own universe check ([Conversion.sort_cmp_universes pb'], what
     [Vconv] calls: equality for CONV, [<=] for CUMUL), where [pb'] is the
     problem the model has reached at that sort (CONV in a domain, under a
     lambda, in an argument or in a branch, whatever [pb] is);
   - reference: the kernel's standard conversion ([Conversion.conv] for
     CONV, [Conversion.conv_leq] for CUMUL: the reduction-machine test with
     eta), as a third opinion.

   Verdicts:
   - [AGREE]       Vconv and the model give the same answer (convertible or
                   not); flagged if the standard conversion differs or the
                   two terms do not have the same type (the VM relies on it);
   - [KNOWN]       Vconv says convertible, the model and the standard
                   conversion say not convertible, and a match over an
                   inductive type with an extended constructor tag (>= 245,
                   [Obj.last_non_constant_constructor_tag]) with arguments
                   occurs: Rocq 9.3.0's [Vmvalues.branch_arg] bug
                   (rocq-prover/rocq#22760, fixed by PR #22811, in Rocq
                   9.3.1, which the model mirrors);
   - [KNOWN]       also: Vconv raises the anomaly of [Vm.decompose_vfun2]
                   ([assert (0 < arity)], vm.ml:79) and the model gives no
                   answer: two fixpoints with a body without a leading
                   lambda (a let-in before it, e.g. from a beta-redex that
                   [simplify] turns into a let), whose body closure has
                   arity 0 (GRAB -1); Rocq 9.3.0 and 9.3.1 (9.4's genlambda
                   eta-expands the bodies, PR #22661);
   - [SKIP]        a term is outside the fragment (primitive values,
                   casts, universe-polymorphic inductive types, a cofixpoint
                   outside [Translate.cofix_eta_ok], ...), with the
                   reason;
   - [DISAGREE]    anything else: an unexplained difference. *)

module M = Vmc_model
open Vmcdiff

let rec nat_of_int_acc acc n = if n <= 0 then acc else nat_of_int_acc (M.S acc) (n - 1)
let nat_of_int n = nat_of_int_acc M.O n

(* ------------------------------------------------------------------------ *)
(* Quoting a closed Rocq term to a PCUIC term, in the fragment of
   Translate.v. The binder names, the binder types of the contexts of a
   match and the universe instances of constructors are not read by the
   translation (only lengths and let-bodies of contexts): names are
   anonymous, context types are placeholders ([Extract.vm_case]).
   Inductive types are named by their kernel name. *)

type qctx = {
  vctx : Vmcdiff.ctx;                                  (* sorts, for [model_sort] *)
  mutable minds : (Names.MutInd.t * M.kername) list;   (* inductive blocks met *)
  mutable qconsts : (Names.Constant.t * M.kername * int * M.term0 option) list;
    (* constants met, oldest first: a body names only older constants *)
  mutable qprims : (M.kername * M.prim_op) list;
    (* the primitive operations among them ([Primitive op] bodies) *)
}

let kername_of (mind : Names.MutInd.t) : M.kername =
  (M.MPfile [], bytestring (Names.MutInd.to_string mind))

let register q (mind : Names.MutInd.t) : M.kername =
  match List.find_opt (fun (m, _) -> Names.MutInd.CanOrd.equal m mind) q.minds with
  | Some (_, kn) -> kn
  | None ->
    let mib = Environ.lookup_mind mind q.vctx.env in
    let open Declarations in
    if Declareops.inductive_is_polymorphic mib then
      raise (Outside "universe-polymorphic inductive type");
    Array.iter (fun p ->
        (* primitive records are in the model: [tProj] is translated
           ([Lproj]); the projections need nothing of the environment *)
        if p.mind_nrealdecls <> p.mind_nrealargs then
          raise (Outside "inductive type with let-ins in its indices");
        if p.mind_consnrealdecls <> p.mind_consnrealargs then
          raise (Outside "constructor with let-ins in its arguments"))
      mib.mind_packets;
    let kn = kername_of mind in
    q.minds <- q.minds @ [mind, kn];
    kn

let model_inductive q ((mind, i) : Names.inductive) : M.inductive =
  { M.inductive_mind = register q mind; M.inductive_ind = nat_of_int i }

(* The PCUIC environment: for each block, the number of parameters and
   the arities (real arguments, no let-in) of the constructors. *)
let model_env q : M.PCUICEnvironment.global_env_ext =
  M.pcuic_env (List.map (fun (mind, kn) ->
      let mib = Environ.lookup_mind mind q.vctx.env in
      let bodies = Array.to_list (Array.map (fun p ->
          List.map nat_of_int (Array.to_list p.Declarations.mind_consnrealargs))
          mib.Declarations.mind_packets) in
      ((kn, nat_of_int mib.Declarations.mind_nparams), bodies)) q.minds)
    (List.rev_map (fun (_, kn, nu, b) -> ((kn, nat_of_int nu), b)) q.qconsts)

(* A constant is named by its kernel name; its body (if transparent) is
   quoted when the constant is first met, so that the constants it names
   come before it, with the number of its universe variables (the levels
   [Var i] of the body are quoted to [lvar i]). A primitive operation
   ([Primitive op], one of the 30 of [PrimOps.prim_op]) is quoted as
   TemplateRocq quotes it, an axiom (no body), and entered in the table of
   primitive operations ([prim_table]). Constants polymorphic in sort
   qualities, symbols and the other primitive operations are outside the
   model. *)
let cofix_rarg (ty : Constr.t) : int =
  Context.Rel.nhyps (fst (Term.decompose_prod_decls ty))

let rec register_const q (c : Names.Constant.t) : M.kername =
  match List.find_opt (fun (c', _, _, _) -> Names.Constant.CanOrd.equal c c') q.qconsts with
  | Some (_, kn, _, _) -> kn
  | None ->
    let cb = Environ.lookup_constant c q.vctx.env in
    let open Declarations in
    let qlen, nu = UVars.AbstractContext.size (Declareops.constant_polymorphic_context cb) in
    if qlen <> 0 then raise (Outside "constant polymorphic in sort qualities");
    let body = match cb.const_body with
      | Def b -> Some (quote q b)
      | Undef _ | OpaqueDef _ -> None
      | Primitive op ->
        let mop = Vmcdiff.model_prim_op op in
        let kn = (M.MPfile [], bytestring (Names.Constant.to_string c)) in
        q.qprims <- q.qprims @ [kn, mop];
        None
      | Symbol _ -> raise (Outside "symbol") in
    let kn = (M.MPfile [], bytestring (constant_string c)) in
    q.qconsts <- q.qconsts @ [c, kn, nu, body];
    kn

and quote q (c : Constr.t) : M.term0 =
  let open Constr in
  match kind c with
  | Rel n -> M.TRel (nat_of_int (n - 1))
  | Sort s -> M.TSort (model_sort q.vctx s)
  | Prod (_, a, b) -> M.TProd (anon, quote q a, quote q b)
  | Lambda (_, a, b) -> M.TLambda (anon, quote q a, quote q b)
  | App (f, args) -> Array.fold_left (fun f a -> M.TApp (f, quote q a)) (quote q f) args
  | Ind (ind, u) ->
    if not (UVars.Instance.is_empty u) then raise (Outside "inductive type with a universe instance");
    M.TInd (model_inductive q ind, [])
  | Construct ((ind, j), _) -> M.TConstruct (model_inductive q ind, nat_of_int (j - 1), [])
  | Case (ci, u, params, ((nas, ret), _), iv, d, brs) ->
    if not (UVars.Instance.is_empty u) then raise (Outside "match with a universe instance");
    (match iv with NoInvert -> () | CaseInvert _ -> raise (Outside "match with an inversion (SProp)"));
    let ind = model_inductive q ci.ci_ind in
    let anons a = List.rev (List.map (fun _ -> anon) (Array.to_list a)) in
    M.vm_case ind (nat_of_int ci.ci_npar) (List.map (quote q) (Array.to_list params))
      (anons nas) (quote q ret) (quote q d)
      (List.map (fun (bnas, b) -> anons bnas, quote q b) (Array.to_list brs))
  | LetIn (_, d, t, b) -> M.TLetIn (anon, quote q d, quote q t, quote q b)
  | Cast _ -> raise (Outside "cast")
  | Const (c, u) ->
    let kn = register_const q c in
    (* PCUIC's instances are universes: each level [l] is quoted as the
       universe [{(l, 0)}] ([Instance.of_level_instance]) *)
    M.TConst (kn, List.map (fun l -> [l, M.O]) (model_instance q.vctx u))
  | Var _ -> raise (Outside "section variable")
  | Evar _ | Meta _ -> raise (Outside "existential variable")
  | Proj (p, _, c) ->
    M.TProj ({ M.proj_ind = model_inductive q (Names.Projection.inductive p);
               M.proj_npars = nat_of_int (Names.Projection.npars p);
               M.proj_arg = nat_of_int (Names.Projection.arg p) }, quote q c)
  | Fix ((rargs, i), (_, tys, bds)) ->
    M.TFix (List.init (Array.length tys) (fun j ->
        { M.dname = anon; M.dtype = quote q tys.(j); M.dbody = quote q bds.(j);
          M.rarg = nat_of_int rargs.(j) }), nat_of_int i)
  | CoFix (i, (_, tys, bds)) ->
    (* Rocq's [CoFix] has no [rarg]: it is set to the number of products
       of the type, as MetaRocq's quoter does ([cofixpoint_arities],
       template-rocq/src/quoter.ml: [Term.decompose_prod_decls], counting
       the assumptions) *)
    M.TCoFix (List.init (Array.length tys) (fun j ->
        { M.dname = anon; M.dtype = quote q tys.(j); M.dbody = quote q bds.(j);
          M.rarg = nat_of_int (cofix_rarg tys.(j)) }), nat_of_int i)
  | Int i -> M.TPrim (M.ExistT (M.PrimInt, M.PrimIntModel i))
  | Float _ | String _ | Array _ -> raise (Outside "primitive value (float, string or array)")

(* The table of primitive operations ([PrimRed.prim_table]), filled from
   Rocq's environment: the constants met whose body is [Primitive op]
   ([qprims]), the inductive types the kernel registered for the results
   of the comparisons, carries and pairs ([Retroknowledge.retro_bool],
   [retro_cmp], [retro_carry], [retro_pair]: [Register ... as
   kernel.ind_bool], [kernel.ind_cmp], [kernel.ind_carry],
   [kernel.ind_pair]) and the type of the integers ([retro_int63], named
   as [register_const] names constants). When one of these is not
   registered, its slot holds a dummy name that no term names. *)
let prim_table q : M.prim_table =
  let rk = Environ.retroknowledge q.vctx.env in
  let dummy = { M.inductive_mind = (M.MPfile [], M.String.EmptyString); M.inductive_ind = M.O } in
  let reg = function Some ((ind, _) : Names.constructor) -> model_inductive q ind | None -> dummy in
  let b = reg (Option.map fst rk.Retroknowledge.retro_bool) in
  let c = reg (Option.map (fun (eq, _, _) -> eq) rk.Retroknowledge.retro_cmp) in
  let ca = reg (Option.map fst rk.Retroknowledge.retro_carry) in
  let pa = reg rk.Retroknowledge.retro_pair in
  let ki = match rk.Retroknowledge.retro_int63 with
    | Some c -> (M.MPfile [], bytestring (Names.Constant.to_string c))
    | None -> (M.MPfile [], M.String.EmptyString) in
  M.vm_prim_table q.qprims b c ki ca pa

(* Whether a term names a primitive integer (a literal or a primitive
   operation): such a term is also translated by the model itself
   (trdiff.ml). *)
let rec has_prim env (c : Constr.t) : bool =
  (match Constr.kind c with
   | Constr.Int _ -> true
   | Constr.Const (kn, _) ->
     (match (Environ.lookup_constant kn env).Declarations.const_body with
      | Declarations.Primitive _ -> true
      | _ -> false)
   | _ -> false)
  || Constr.fold (fun b c -> b || has_prim env c) false c

(* ------------------------------------------------------------------------ *)
(* The three sides *)

type answer = Conv | NotConv | NoAnswer of string

let string_of_answer = function
  | Conv -> "convertible"
  | NotConv -> "not convertible"
  | NoAnswer s -> "no answer (" ^ s ^ ")"

let fuel = 100_000

let string_of_pb = function Conversion.CONV -> "CONV" | Conversion.CUMUL -> "CUMUL"

let model_pb = function Conversion.CONV -> M.Conv | Conversion.CUMUL -> M.Cumul
let rocq_pb = function M.Conv -> Conversion.CONV | M.Cumul -> Conversion.CUMUL

let real_side pb env t1 t2 : answer =
  let sigma = Genlambda.empty_evars env in
  (try ignore (Vmsymtable.val_of_constr env sigma t1); ignore (Vmsymtable.val_of_constr env sigma t2)
   with Not_found | Invalid_argument _ | Vmerrors.CompileError _ ->
     raise (Outside "the bytecode compiler rejects it"));
  match Vconv.vm_conv_gen pb sigma env
          (Environ.universes env, Conversion.checked_universes) t1 t2 with
  | Result.Ok _ -> Conv
  | Result.Error _ -> NotConv
  | exception (Sys.Break as e) -> raise e
  | exception e -> NoAnswer ("exception " ^ Printexc.to_string e)

let model_side pb q t1 t2 : answer * M.lambda * M.lambda =
  let p1 = quote q t1 and p2 = quote q t2 in
  let pt = prim_table q in
  let sigma = model_env q in
  let lam p = match M.vm_code_of_term pt (fst sigma) p with
    | Some l -> l
    | None -> raise (Outside "vm_lambda_of_term rejects it (Translate.v)") in
  let l1 = lam p1 and l2 = lam p2 in
  (* sorts: back to the Rocq sorts they quote, compared as [Vconv] does *)
  let rocq_sort s = Vmcdiff.rocq_sort q.vctx s in
  let univs = Environ.universes q.vctx.env in
  let sort_cmpb pb' s1 s2 =
    match fst (Conversion.sort_cmp_universes (rocq_pb pb') (rocq_sort s1) (rocq_sort s2)
                 (univs, Conversion.checked_universes)) with
    | Result.Ok _ -> true
    | Result.Error _ -> false in
  let ans = match M.vm_conv_closed pt sigma sort_cmpb (model_pb pb) (nat_of_int fuel) l1 l2 with
    | Some true -> Conv
    | Some false -> NotConv
    | None -> NoAnswer "out of fuel or stuck" in
  ans, l1, l2

let reference_side pb env t1 t2 : answer =
  match (match pb with Conversion.CONV -> Conversion.conv env t1 t2
                     | Conversion.CUMUL -> Conversion.conv_leq env t1 t2) with
  | Result.Ok () -> Conv
  | Result.Error () -> NotConv
  | exception (Sys.Break as e) -> raise e
  | exception e -> NoAnswer ("exception " ^ Printexc.to_string e)

(* The relocation tables of the model ([Conv.rtbl] on the quoted
   environment) are Rocq's ([mind_reloc_tbl]). *)
let check_rtbl q =
  let sigma = model_env q in
  List.iter (fun (mind, kn) ->
      let mib = Environ.lookup_mind mind q.vctx.env in
      Array.iteri (fun i p ->
          let ci = { M.ci_ind = { M.inductive_mind = kn; M.inductive_ind = nat_of_int i };
                     M.ci_npar = nat_of_int mib.Declarations.mind_nparams;
                     M.ci_relevance = M.Relevant } in
          let mt = List.map (fun (t, a) -> int_of_nat t, int_of_nat a) (M.rtbl sigma ci) in
          if mt <> Array.to_list p.Declarations.mind_reloc_tbl then
            failwith ("relocation table of " ^ Names.Id.to_string p.Declarations.mind_typename
                      ^ ": model " ^ pp_rtbl mt ^ ", Rocq "
                      ^ pp_rtbl (Array.to_list p.Declarations.mind_reloc_tbl)))
        mib.Declarations.mind_packets) q.minds

(* The shape of rocq-prover/rocq#22760: a match over an inductive type
   with a constructor of extended tag (>= 245) that has arguments. *)
let rec has_extended_match env (c : Constr.t) : bool =
  let open Constr in
  (match kind c with
   | Case (ci, _, _, _, _, _, _) ->
     let mib = Environ.lookup_mind (fst ci.ci_ind) env in
     Array.exists (fun (t, a) -> t >= Obj.last_non_constant_constructor_tag && a > 0)
       mib.Declarations.mind_packets.(snd ci.ci_ind).Declarations.mind_reloc_tbl
   | _ -> false)
  || Constr.fold (fun b c -> b || has_extended_match env c) false c

let contains (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

(* The VM relies on the two terms having the same type, or both being
   types ([Conv.vm_inv]). *)
let same_type env sigma t1 t2 =
  let ty1 = Retyping.get_type_of env sigma (EConstr.of_constr t1)
  and ty2 = Retyping.get_type_of env sigma (EConstr.of_constr t2) in
  Reductionops.is_conv env sigma ty1 ty2
  || (EConstr.isSort sigma (Reductionops.whd_all env sigma ty1)
      && EConstr.isSort sigma (Reductionops.whd_all env sigma ty2))

(* A constant with a universe instance in the model's code. *)
let rec has_poly_const (l : M.lambda) : bool =
  let any = List.exists has_poly_const in
  match l with
  | M.Lconst (_, _ :: _) -> true
  | M.Lrel _ | M.Lint _ | M.Lsort _ | M.Lind _ | M.Lval _ | M.Lconst _ | M.Luint _ -> false
  | M.Llam (_, b) | M.Lproj (_, b) -> has_poly_const b
  | M.Lapp (f, a) -> has_poly_const f || any a
  | M.Lmakeblock (_, a) | M.Lprim (_, _, a) -> any a
  | M.Lcase (_, pt, sc, brs) ->
    has_poly_const pt || has_poly_const sc || any brs.M.constant_branches
    || List.exists (fun (_, b) -> has_poly_const b) brs.M.nonconstant_branches
  | M.Lprod (d, c) | M.Llet (_, d, c) -> has_poly_const d || has_poly_const c
  | M.Lfix (_, defs) -> List.exists (fun d -> has_poly_const d.M.lf_type || has_poly_const d.M.lf_body) defs
  | M.Lcofix (_, defs) -> List.exists (fun (t, b) -> has_poly_const t || has_poly_const b) defs

(* ------------------------------------------------------------------------ *)
(* Tests *)

type verdict =
  | Agree of answer * string list   (* the common answer, flags *)
  | Known of string
  | Skip of string
  | Disagree of string

let results : (Conversion.conv_pb * string * verdict) list ref = ref []

let check pb name env sigma t1 t2 =
  let q = { vctx = { env; inds = []; sorts = []; consts = []; levels = [] }; minds = []; qconsts = [];
            qprims = [] } in
  let details = ref Pp.(mt ()) in
  let verdict =
    try
      let model, l1, l2 = model_side pb q t1 t2 in
      check_rtbl q;
      let real = real_side pb env t1 t2 in
      let refc = reference_side pb env t1 t2 in
      let flags =
        (if refc <> real then ["standard conversion: " ^ string_of_answer refc] else [])
        @ (if same_type env sigma t1 t2 then [] else ["the terms do not have the same type"]) in
      let sreal = string_of_answer real and smodel = string_of_answer model
      and sref = string_of_answer refc in
      let short s = if String.length s <= 300 then s else String.sub s 0 300 ^ " ..." in
      let show () =
        details := Pp.(str "  model code 1: " ++ str (short (pp_mlam l1)) ++ fnl ()
                       ++ str "  model code 2: " ++ str (short (pp_mlam l2)) ++ fnl ()
                       ++ str "  Vconv: " ++ str sreal ++ str "; model: " ++ str smodel
                       ++ str "; standard conversion: " ++ str sref) in
      match real, model with
      | (Conv, Conv) | (NotConv, NotConv) -> Agree (model, flags)
      | NoAnswer r, NoAnswer _ when contains r "vm.ml" && contains r "line 79"
                                    && contains r "Assertion failed" ->
        show ();
        Known "Vconv: anomaly (Vm.decompose_vfun2: closure of arity 0, a fixpoint body \
               without a leading lambda, Rocq 9.3.0 and 9.3.1), model: no answer (no derivation)"
      | Conv, NotConv when refc = NotConv && (has_extended_match env t1 || has_extended_match env t2) ->
        show ();
        Known "Vconv: convertible, model and standard conversion: not convertible; \
               Rocq 9.3.0's Vmvalues.branch_arg on extended tags (rocq-prover/rocq#22760, \
               fixed by PR #22811, mirrored by the model)"
      | _ ->
        show ();
        let why = match model with
          | NoAnswer _ when has_poly_const l1 || has_poly_const l2 ->
            " (the code applies a constant to a universe instance, which ConvFun.eval_fun \
             does not evaluate: its case [Lconst _ (_ :: _)] is [None])"
          | _ -> "" in
        Disagree (Printf.sprintf "Vconv: %s, model: %s, standard conversion: %s%s"
                    (string_of_answer real) (string_of_answer model) (string_of_answer refc) why)
    with
    | Outside what -> Skip what
    | Failure msg -> Disagree msg
    | e when CErrors.noncritical e -> Disagree ("exception: " ^ Pp.string_of_ppcmds (CErrors.print e))
  in
  results := (pb, name, verdict) :: !results;
  let open Pp in
  let head = match verdict with
    | Agree (a, []) -> str "AGREE (" ++ str (string_of_answer a) ++ str ")"
    | Agree (a, fl) -> str "AGREE (" ++ str (string_of_answer a) ++ str "; "
                       ++ prlist_with_sep (fun () -> str "; ") str fl ++ str ")"
    | Known s -> str "KNOWN (" ++ str s ++ str ")"
    | Skip s -> str "SKIP (" ++ str s ++ str ")"
    | Disagree s -> str "DISAGREE (" ++ str s ++ str ")" in
  let name = match pb with Conversion.CONV -> name | Conversion.CUMUL -> name ^ " [CUMUL]" in
  Feedback.msg_notice (str "[convdiff] " ++ str name ++ str ": " ++ head
                       ++ (if ismt !details then mt () else fnl () ++ !details))

let interp env sigma c =
  let sigma, c = Constrintern.interp_constr_evars env sigma c in
  if Evarutil.has_undefined_evars sigma c then
    CErrors.user_err Pp.(str "[convdiff] the term has unresolved existential variables");
  sigma, c

(* The universes the elaboration creates (e.g. for the return type of a
   dependent match) are minimised and added to the environment, as a
   definition would declare them. *)
let run name c1 c2 =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, t1 = interp env sigma c1 in
  let sigma, t2 = interp env sigma c2 in
  let sigma = Evd.minimize_universes sigma in
  let t1 = EConstr.to_constr sigma t1 and t2 = EConstr.to_constr sigma t2 in
  let env = Environ.push_context_set ~strict:false (Evd.universe_context_set sigma) env in
  check Conversion.CONV name env sigma t1 t2;
  check Conversion.CUMUL name env sigma t1 t2

let summary () =
  let failed = ref [] in
  List.iter (fun pb ->
      let l = List.filter_map (fun (pb', n, v) -> if pb' = pb then Some (n, v) else None)
          (List.rev !results) in
      let count f = List.length (List.filter (fun (_, v) -> f v) l) in
      let ac = count (function Agree (Conv, _) -> true | _ -> false)
      and an = count (function Agree (NotConv, _) -> true | _ -> false)
      and fl = count (function Agree (_, _ :: _) -> true | _ -> false)
      and kn = count (function Known _ -> true | _ -> false)
      and sk = count (function Skip _ -> true | _ -> false)
      and df = count (function Disagree _ -> true | _ -> false) in
      Feedback.msg_notice
        (Pp.str (Printf.sprintf "[convdiff] SUMMARY %s: %d pairs: %d agree (%d convertible, %d not convertible; %d flagged), %d known upstream discrepancies, %d skipped, %d unexplained disagreements"
                (string_of_pb pb) (List.length l) (ac + an) ac an fl kn sk df));
      failed := !failed @ List.filter_map (fun (n, v) -> match v with
          | Disagree _ -> Some (n ^ " (" ^ string_of_pb pb ^ ")") | _ -> None) l)
    [Conversion.CONV; Conversion.CUMUL];
  if !failed <> [] then
    CErrors.user_err Pp.(str "[convdiff] disagreements: "
                         ++ prlist_with_sep (fun () -> str ", ") str !failed)
