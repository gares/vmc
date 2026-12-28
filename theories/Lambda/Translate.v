(** * L1: translation from PCUIC terms to the lambda IR

    [lambda_of_term Σ CT t] follows [Genlambda.Make.lambda_of_constr]
    (rocq/kernel/genlambda.ml) on the fragment: [tRel], [tLambda],
    [tLetIn], [tApp], [tConstruct], [tCase] (with its return predicate),
    [tSort], [tInd], [tProd], [tFix], [tCoFix], [tProj] (genlambda's
    [Lproj (Projection.repr p, c)]) and [tConst kn u]. It returns [None]
    outside the fragment. [CT] is the table of the compiled bodies of
    the constants of the environment ([ctable], Syntax.v; the
    [const_body_code] that genlambda reads with [get_alias]).
    - A constant is translated as in [Genlambda.lambda_of_app]: its aliases
      are followed ([get_alias]), and its arguments at the positions the
      mask of its compiled body marks unused are replaced by the dummy
      [Lint 0], untranslated ([mask_args]). Constants marked
      [Register Inline] ([const_inline_code]), which genlambda unfolds,
      do not exist in MetaRocq's environments.
    - A constant of the table of primitive operations
      ([PrimRed.prim_table], an implicit argument of the translation: the
      [Primitive op] bodies that genlambda reads, which MetaRocq's
      environments do not have) is translated as genlambda's
      [lambda_of_prim] (genlambda.ml:566-586): with exactly
      [prim_arity op] arguments, [Lprim kn op args]; with more, [Lprim] on
      the first ones applied to the others; with fewer (or none), the
      eta-expansion [expand_prim] ([Llam] over [Lprim] of the
      variables) applied to them. genlambda tests [Primitive] after
      [get_alias]; the port tests the table first, which is the same under
      [PrimRed.prim_table_wf]: a primitive constant has no body, so it is
      [BCconstant] and [get_alias] returns it itself, and no alias leads to
      a primitive constant, since [Vmbytegen.compile_constant_body]
      compiles a body that names one instead of making it an alias
      (vmbytegen.ml:993-1000, [Ctable.compile_constant_body]): e.g.
      [Definition myadd := add] is a defined constant whose code is the
      eta-expansion of [add]. The universe instance
      must be empty.
    - An integer literal [tPrim (primInt; primIntModel i)] is
      [Luint i] (genlambda.ml:760); an array literal of length at most
      [max_length] (the kernel's typing bound) is [Lparray] of its
      elements and default, its universe and type dropped
      (genlambda.ml:766-768); the other primitive values are out of the
      fragment ([None]).
    - An application of a constant of the table of operations on arrays
      ([pt_arr_op]) is [Lcamlprim] at the level instance, with the type
      parameter among the arguments, eta-expanded or applied to the extra
      arguments as [lambda_of_prim] ([lambda_of_camlprim]).

    Known gaps and deviations:
    - The IR produced here is genlambda's before its pre-built values
      ([Lval], [Vmlambda.as_value] in [makeblock]) and before
      [Genlambda.optimize]: those are separate passes ([lval_pass],
      [simplify], [remove_let], Optimize.v), composed with this translation
      in [vm_lambda_of_term], the term the VM compiles (proved correct in
      OptimizeCorrect.v).
    - Parameters of constructors are dropped without being translated, as in
      genlambda; they may therefore lie outside the slice. The same holds for
      the binder types of [tLambda] and [tLetIn] and the contexts of
      branches.
    - The return type of a match is translated as genlambda translates the
      predicate [fun (indices) (x : I params indices) => P] built by
      [Inductive.expand_case]: the abstraction of the translation of
      [preturn] over the names of [pcontext] (merged by [mkLlam], as
      [decompose_lambda] does). The parameters, which only occur in the
      (dropped) binder types, are not translated.
    - A local definition [tLetIn] is translated as [Llet], anywhere in a
      translated term (types of fixpoints and products included). What
      stays rejected are the let-ins of the contexts of a match: branches
      and return predicates whose context ([bcontext], [pcontext])
      contains one, i.e. matches on an inductive type with a let-in in the
      arguments of a constructor or in its indices (genlambda eta-expands
      such branches with [lam_lift], and translates the let-ins of a
      predicate context as [Llet]); and a let-in among the leading
      products of the type of a cofixpoint ([tCoFix] below).
    - [tInd ind u] and [tConst kn u] keep their instances, as lists of
      levels ([Lind ind lu], [Lconst kn lu], [lambda_of_const]); [tSort] is
      translated as is.
    - An over-applied constructor (more arguments than parameters plus
      arity) is rejected; genlambda builds an over-full block. Such a term is
      ill-typed.
    - Universe instances of constructors are ignored, as in genlambda.
    - [tFix]: the types and bodies are translated, as genlambda does in
      Rocq 9.3.0 and 9.3.1. The conditional eta-expansion of the bodies of
      rocq-prover/rocq PR #22661 (commit 2efdc9b62, Rocq 9.4) is not
      mirrored: the target is Rocq 9.3.1. The inductive types of the
      recursive arguments, which genlambda computes by weak-head
      normalising the types ([get_fix_struct]), are dropped (Syntax.v).
    - [tCoFix]: genlambda translates the types, and the bodies after
      [Reduction.eta_expand env body (lift ndef type)] (genlambda.ml, the
      [CoFix] case; reduction.ml), so that the body of a cofixpoint has as
      many abstractions as its type has products (the code of the body,
      vmbytegen.ml's [Lcofix] case, relies on it: it takes exactly that
      number of arguments). With [n] products [ctxt] in the type and [k]
      abstractions [ctxt'] over [t] in the body, [d = n - k],
      [eta_expand] builds
      [it_mkLambda ctxt' (it_mkLambda (the last d of ctxt) (applistc (lift d t) [Rel d; ...; Rel 1]))].
      The port does the same, syntactically ([eta_expand_syn]; nothing
      changes when [d = 0]), and translates the result: the abstractions
      are merged in one [Llam] and the application goes through the
      application case of the translation ([lambda_of_cofix_body], which
      computes the code of the expanded term from the subterms of the
      body, [lambda_of_term] being structural;
      [LiftL.lambda_of_cofix_body_eq]: it is the translation of
      [eta_expand_syn]). The type must be a sequence of [tProd] ending in
      an applied inductive type, and the body must have at most as many
      leading [tLambda] as the type has products ([cofix_eta_ok]; typing
      excludes more under the first condition); the other cofixpoints
      are outside the fragment ([None]).
      PCUIC's [tCoFix] also gives each cofixpoint a [rarg], which Rocq's
      [CoFix] does not have and which the VM cannot compare, while PCUIC's
      conversion requires it to be the same on both sides. MetaRocq's
      quoting sets it to the number of products of the type
      ([Quoter.cofixpoint_arities]); only these cofixpoints are
      translated ([cofix_rarg_ok], part of [cofix_eta_ok]), so that
      cofixpoints with convertible types have the same [rarg].
      DEVIATION: [eta_expand] finds the products of the type and the
      abstractions of the body after weak-head normalisation
      ([whd_decompose_prod], [whd_decompose_lambda]: it also sees those
      behind a constant, a redex or a let-in, and replaces the body under its
      abstractions by its weak-head normal form); the kernel's weak-head
      reduction is not modelled, so the port only sees the syntactic
      ones. Whenever the type is a sequence of syntactic products ending
      in an applied inductive type, both find the same number of
      products, hence the same arity, the same [GRAB] and the same
      continuation; the two codes of a body differ by that reduction of
      the body only. *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
  PCUICSigmaCalculus PCUICSize PCUICClosed.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import PrimOps ArrOps PrimRed ConvEta.
From VMC.Lambda Require Import Syntax.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

(** ** Constructor tags ([mind_reloc_tbl], kernel/indtypes.ml)

    Constant constructors are numbered from 0, non-constant ones from 1, in
    declaration order and separately. [ars] lists the arities (numbers of
    non-parameter arguments, without let-ins) of the constructors. *)

Fixpoint count_const (ars : list nat) : nat :=
  match ars with
  | [] => 0
  | a :: ars => (if a =? 0 then 1 else 0) + count_const ars
  end.

Fixpoint count_block (ars : list nat) : nat :=
  match ars with
  | [] => 0
  | a :: ars => (if a =? 0 then 0 else 1) + count_block ars
  end.

Definition ctor_tag (ars : list nat) (c : nat) : nat :=
  if nth c ars 0 =? 0 then count_const (firstn c ars)
  else S (count_block (firstn c ars)).

Definition cstr_arities (oib : one_inductive_body) : list nat :=
  map cstr_arity (ind_ctors oib).

(** ** Helpers *)

Definition is_assumption_context (Γ : context) : bool :=
  forallb (fun d => match decl_body d with None => true | Some _ => false end) Γ.

(** ** Primitive operations ([Genlambda.lambda_of_prim]) *)

(** [Genlambda.expand_prim]: the eta-expansion of a primitive operation
    of arity [arity]. *)
Definition expand_prim (kn : kername) (op : prim_op) (arity : nat) : lambda :=
  Llam (repeat anonR arity) (Lprim kn op (Lrels arity)).

(** [Genlambda.lambda_of_prim], on the translated arguments. *)
Definition lambda_of_prim (kn : kername) (op : prim_op) (args : list lambda) : lambda :=
  let arity := prim_arity op in
  match Nat.compare #|args| arity with
  | Eq => Lprim kn op args
  | Gt => mkLapp (Lprim kn op (firstn arity args)) (skipn arity args)
  | Lt => mkLapp (expand_prim kn op arity) args
  end.

(** The eta-expansion of an operation on arrays, of arity [arity] (its
    type parameter included). *)
Definition expand_camlprim (kn : kername) (u : list Level.t) (op : arr_op) (arity : nat) : lambda :=
  Llam (repeat anonR arity) (Lcamlprim kn u op (Lrels arity)).

(** [Genlambda.lambda_of_prim] for an operation compiled to an OCaml
    call: one type parameter and [arr_nargs op] arguments. *)
Definition lambda_of_camlprim (kn : kername) (u : list Level.t) (op : arr_op)
    (args : list lambda) : lambda :=
  let arity := S (arr_nargs op) in
  match Nat.compare #|args| arity with
  | Eq => Lcamlprim kn u op args
  | Gt => mkLapp (Lcamlprim kn u op (firstn arity args)) (skipn arity args)
  | Lt => mkLapp (expand_camlprim kn u op arity) args
  end.

(** The integer of an integer literal. *)
Definition prim_int_of (p : prim_val term) : option int :=
  match p.π2 with
  | primIntModel i => Some i
  | _ => None
  end.

(** ** Universe instances

    A Rocq instance is an array of levels; MetaRocq's instances are lists
    of universes, the levels being the universes [Universe.of_level l]. *)
Definition level_of_universe (s : Universe.t) : option Level.t :=
  match LevelExprSet.elements s with
  | [(l, _)] => if ReflectEq.eqb s (Universe.of_level l) then Some l else None
  | _ => None
  end.

Definition levels_of_instance (u : Instance.t) : option (list Level.t) :=
  map_option_out (map level_of_universe u).

Lemma level_of_universe_spec s l : level_of_universe s = Some l -> s = Universe.of_level l.
Proof.
rw /level_of_universe; case: LevelExprSet.elements => [|[l' n] [|? ?]] //.
by case: eqb_spec => // -> [<-].
Qed.

Lemma level_of_universe_of_level l : level_of_universe (Universe.of_level l) = Some l.
Proof. by rw /level_of_universe /=; case: eqb_spec. Qed.

Lemma levels_of_instance_spec u lu :
  levels_of_instance u = Some lu -> u = Instance.of_level_instance lu.
Proof.
elim: u lu => [|s u IH] lu /=; first by case=> <-.
rw /levels_of_instance /=; case E: (level_of_universe s) => [l|] //.
case E': (map_option_out _) => [lu'|] // [<-].
by rw (level_of_universe_spec _ _ E) (IH lu' E').
Qed.

Lemma levels_of_instance_of_level lu :
  levels_of_instance (Instance.of_level_instance lu) = Some lu.
Proof.
rw /levels_of_instance; elim: lu => //= l lu IH.
by rw level_of_universe_of_level IH.
Qed.

Lemma length_levels_of_instance u lu : levels_of_instance u = Some lu -> #|lu| = #|u|.
Proof. by move/levels_of_instance_spec ->; rw /Instance.of_level_instance length_map. Qed.

Section Translation.
Context `{PT : prim_table} (Σ : global_env) (CT : ctable).

(** [Genlambda.makeblock], without the inductive type and the [Lval]
    optimisation: [nparams] parameters are still expected, [args]
    are the (translated) non-parameter arguments. *)
Definition makeblock (tag nparams arity : nat)
    (args : list lambda) : option lambda :=
  if (0 <? nparams) || (#|args| <? arity) then
    Some (mkLapp (expand_constructor tag nparams arity) args)
  else if #|args| =? arity then
    Some (match arity with 0 => Lint tag | S _ => Lmakeblock tag args end)
  else None.

(** The [Construct] case of [Genlambda.lambda_of_app]: [largs] are the
    translations of all the arguments, parameters included; the parameters
    are dropped. *)
Definition lambda_of_construct (ind : inductive) (c : nat)
    (largs : list (option lambda)) : option lambda :=
  match lookup_constructor Σ ind c with
  | Some (mib, oib, cdecl) =>
    let npars := ind_npars mib in
    let tag := ctor_tag (cstr_arities oib) c in
    if npars <? #|largs| then
      match map_option_out (skipn npars largs) with
      | Some args => makeblock tag 0 (cstr_arity cdecl) args
      | None => None
      end
    else makeblock tag (npars - #|largs|) (cstr_arity cdecl) []
  | None => None
  end.

(** The branches of [Lcase] (the loop in the [Case] case of
    [lambda_of_constr]): [lbs] are the translations of the bodies of
    [brs]. *)
Fixpoint lambda_of_branches (ctors : list constructor_body)
    (brs : list (branch term)) (lbs : list (option lambda))
    : option (list lambda * list (list aname * lambda)) :=
  match ctors, brs, lbs with
  | [], [], [] => Some ([], [])
  | cdecl :: ctors, br :: brs, Some lb :: lbs =>
    if is_assumption_context (bcontext br) && (#|bcontext br| =? cstr_arity cdecl) then
      match lambda_of_branches ctors brs lbs with
      | Some (cs, bs) =>
        if cstr_arity cdecl =? 0 then Some (lb :: cs, bs)
        else Some (cs, (List.rev (map decl_name (bcontext br)), lb) :: bs)
      | None => None
      end
    else None
  | _, _, _ => None
  end.

(** The return-type code of a match: the translation of the predicate
    [fun pcontext => preturn], given the translation [lt] of [preturn]. *)
Definition lambda_of_pred (p : predicate term) (lt : option lambda) : option lambda :=
  if is_assumption_context (pcontext p) then
    match lt with
    | Some lt => Some (mkLlam (List.rev (map decl_name (pcontext p))) lt)
    | None => None
    end
  else None.

(** The [Case] case of [lambda_of_constr], given the translations [lt] of
    the return type, [lc] of the scrutinee and [lbs] of the branch
    bodies. *)
Definition lambda_of_case (ci : case_info) (p : predicate term) (brs : list (branch term))
    (lt : option lambda) (lc : lambda) (lbs : list (option lambda)) : option lambda :=
  match lookup_inductive Σ (ci_ind ci) with
  | Some (mib, oib) =>
    if ci_npar ci =? ind_npars mib then
      match lambda_of_pred p lt, lambda_of_branches (ind_ctors oib) brs lbs with
      | Some pt, Some (cs, bs) => Some (Lcase ci pt lc (mk_lam_branches cs bs))
      | _, _ => None
      end
    else None
  | None => None
  end.

(** [Genlambda.get_alias]: follows the aliases ([BCalias]) of the table
    of compiled bodies and returns the constant reached and the mask of
    its used parameters ([BCdefined] and [BCdefined_poly], whose mask
    covers the parameters of the body, not the instance; empty for
    [BCconstant]). The chain of
    aliases is bounded by the number of declarations of [Σ] (an alias
    names an earlier constant); on a longer chain the translation fails. *)
Fixpoint get_alias (fuel : nat) (kn : kername) : option (kername * list bool) :=
  match CT kn with
  | Some (BCalias kn') =>
    match fuel with
    | 0 => None
    | S fuel => get_alias fuel kn'
    end
  | Some (BCdefined mask _) => Some (kn, mask)
  | Some (BCdefined_poly _ mask _) => Some (kn, mask)
  | Some BCconstant => Some (kn, [])
  | None => None
  end.

(** The arguments of a constant after [Genlambda.lambda_of_app]'s erasure of
    unused arguments: an argument whose position is masked is replaced by
    the dummy [Lint 0] (without being translated). *)
Definition mask_args (mask : list bool) (largs : list (option lambda)) : list (option lambda) :=
  mapi (fun i a => if mask_keep mask i then a else Some (Lint 0)) largs.

(** The size of the universe instance of a constant of [Σ]: the number of
    variables of its universe context ([consistent_instance]). *)
Definition const_inst_size (kn : kername) : option nat :=
  match lookup_env Σ kn with
  | Some (ConstantDecl cb) => Some #|abstract_instance (cst_universes cb)|
  | _ => None
  end.

(** Every constant of the parts of [t] that the translation reads has an
    instance of the size of its universe context. The translation does not
    test it, as genlambda; typing gives it
    ([OptimizeCorrect.typing_insts_ok]), and the delta reduction of an
    alias to its target needs it. *)
Fixpoint insts_ok (t : term) : bool :=
  match t with
  | tConst kn u =>
      match const_inst_size kn with Some n => n =? #|u| | None => false end
  | tProd _ A B | tLambda _ A B => insts_ok A && insts_ok B
  | tLetIn _ d A b => insts_ok d && insts_ok A && insts_ok b
  | tApp f a => insts_ok f && insts_ok a
  | tCase _ p c brs =>
      insts_ok p.(preturn) && insts_ok c && forallb (fun br => insts_ok br.(bbody)) brs
  | tProj _ c => insts_ok c
  | tFix mfix _ | tCoFix mfix _ => forallb (fun d => insts_ok d.(dtype) && insts_ok d.(dbody)) mfix
  | tPrim (primArray; primArrayModel a) =>
      forallb insts_ok a.(array_value) && insts_ok a.(array_default)
  | _ => true
  end.

(** The [Const] case of [Genlambda.lambda_of_app], given the translations
    [largs] of the arguments: [Lconst] of the constant after its aliases,
    with the universe instance, applied to the arguments it uses and to
    dummies ([mask_args]). A primitive operation has the empty instance.
    The instance must be a list of levels ([levels_of_instance]; Rocq's
    instances always are). *)
Definition lambda_of_const (kn : kername) (u : Instance.t) (largs : list (option lambda))
    : option lambda :=
  match pt_op kn with
  | Some op =>
    match u with
    | [] => option_map (lambda_of_prim kn op) (map_option_out largs)
    | _ => None
    end
  | None =>
    match pt_arr_op kn with
    | Some op =>
      match levels_of_instance u with
      | Some lu => option_map (lambda_of_camlprim kn lu op) (map_option_out largs)
      | None => None
      end
    | None =>
    match levels_of_instance u, get_alias #|declarations Σ| kn with
    | Some lu, Some (kn', mask) =>
      match map_option_out (mask_args mask largs) with
      | Some las => Some (mkLapp (Lconst kn' lu) las)
      | None => None
      end
    | _, _ => None
    end
    end
  end.

(** The numbers of leading abstractions and of leading products of a
    term. *)
Fixpoint lam_arity (t : term) : nat :=
  match t with tLambda _ _ b => S (lam_arity b) | _ => 0 end.
Fixpoint prod_arity (t : term) : nat :=
  match t with tProd _ _ b => S (prod_arity b) | _ => 0 end.

(** The type is a sequence of products ending in an applied inductive
    type, syntactically (see the head of the file). *)
Fixpoint is_ind_app (t : term) : bool :=
  match t with tInd _ _ => true | tApp f _ => is_ind_app f | _ => false end.
Fixpoint prod_ind (t : term) : bool :=
  match t with tProd _ _ b => prod_ind b | _ => is_ind_app t end.

(** The type of this cofixpoint is a sequence of products ending in an
    applied inductive type, and its [rarg] is the number of these
    products, as MetaRocq's quoting sets it (see the head of the file). *)
Definition cofix_rarg_ok (d : def term) : bool :=
  prod_ind (dtype d) && (rarg d =? prod_arity (dtype d)).

(** Moreover its body has at most as many leading abstractions as its
    type has products: [Reduction.eta_expand] adds the missing ones
    ([eta_expand_syn]). *)
Definition cofix_eta_ok (d : def term) : bool :=
  (lam_arity (dbody d) <=? prod_arity (dtype d)) && cofix_rarg_ok d.

(** ** [Reduction.eta_expand], syntactically

    [rels n] = [[tRel (n-1); ...; tRel 0]] (Spec/ConvEta.v): [eta_args]. *)

(** The binder names of the leading products of [T], and the abstraction
    of [body] over them ([it_mkLambda_or_LetIn body ctxt], [ctxt] being
    the products of [T]). *)
Fixpoint prod_names (T : term) : list aname :=
  match T with tProd na _ B => na :: prod_names B | _ => [] end.
Fixpoint prod_lams (T body : term) : term :=
  match T with tProd na A B => tLambda na A (prod_lams B body) | _ => body end.

(** [eta_prod T t]: [t], which has no abstraction left, expanded along
    the [d] products of what is left of its type [T]:
    [fun y1 .. yd => (lift d t) y1 .. yd]; [t] itself when [d = 0]. *)
Definition eta_prod (T t : term) : term :=
  match prod_arity T with
  | 0 => t
  | S _ as d => prod_lams T (mkApps (lift0 d t) (rels d))
  end.

(** [Reduction.eta_expand env t T], without the weak-head reductions:
    the abstractions of [t] are kept, each one against a product of [T],
    and what is left is expanded along the products left ([eta_prod]). *)
Fixpoint eta_expand_syn (T t : term) : term :=
  match t, T with
  | tLambda na A b, tProd _ _ B => tLambda na A (eta_expand_syn B b)
  | _, _ => eta_prod T t
  end.

(** ** Facts on the shapes of types *)

Lemma lam_arity_lift n k t : lam_arity (lift n k t) = lam_arity t.
Proof. by elim: t k => //= na A _ b IH k; rw IH. Qed.

Lemma prod_arity_lift n k t : prod_arity (lift n k t) = prod_arity t.
Proof. by elim: t k => //= na A _ b IH k; rw IH. Qed.

Lemma prod_names_lift n k t : prod_names (lift n k t) = prod_names t.
Proof. by elim: t k => //= na A _ b IH k; rw IH. Qed.

Lemma length_prod_names t : #|prod_names t| = prod_arity t.
Proof. by elim: t => //= na A _ b ->. Qed.

Lemma is_ind_app_lift n k t : is_ind_app (lift n k t) = is_ind_app t.
Proof. by elim: t k => //= m k; case: (_ <=? _). Qed.

Lemma prod_ind_lift n k t : prod_ind (lift n k t) = prod_ind t.
Proof.
  elim: t k => //=;
    try solve [by move=> m k; case: (_ <=? _) | by move=> *; exact: is_ind_app_lift].
Qed.

Lemma prod_arity_size T : prod_arity T + prod_arity T < size T.
Proof.
elim: T; try (by move=> *; exact: size_pos).
by move=> na A _ B IH /=; have := size_pos A; lia.
Qed.

Lemma prod_lams_0 T X : prod_arity T = 0 -> prod_lams T X = X.
Proof. by case: T. Qed.

(** One product at a time. *)
Lemma eta_prod_S na A B t :
  eta_prod (tProd na A B) t = tLambda na A (eta_prod B (tApp (lift0 1 t) (tRel 0))).
Proof.
rw /eta_prod /=; case E: (prod_arity B) => [|d]; first by rw prod_lams_0.
rw /= (simpl_lift t 1 0 (S d) 0); try lia.
by rw Nat.add_0_r (_ : S d + 1 = S (S d)); first lia.
Qed.

Lemma eta_prod_0 T t : prod_arity T = 0 -> eta_prod T t = t.
Proof. by rw /eta_prod => ->. Qed.

Lemma closedn_prod_lams T : forall k X, closedn k T -> closedn (prod_arity T + k) X -> closedn k (prod_lams T X).
Proof.
  elim: T => //= na A _ B IH k X /andP [HA HB] HX.
  by rw HA /=; apply: IH => //; rw (_ : prod_arity B + S k = S (prod_arity B + k)) //; lia.
Qed.

Lemma closedn_eta_prod k T t : closedn k T -> closedn k t -> closedn k (eta_prod T t).
Proof.
  rw /eta_prod => HT Ht; case E: (prod_arity T) => [|d] //.
  by apply: closedn_prod_lams => //; rw E; exact: closedn_lift_rels.
Qed.

Lemma is_ind_app_mkApps t : is_ind_app t -> exists i u args, t = mkApps (tInd i u) args.
Proof.
  elim: t => //= [f IH a _ /IH [i [u [args ->]]]|i u _].
  - by exists i, u, (args ++ [a]); rw mkApps_app.
  - by exists i, u, [].
Qed.

Lemma is_ind_app_mkApps_tInd i u args : is_ind_app (mkApps (tInd i u) args).
Proof. by induction args as [|a args IH] using rev_ind => //; rw mkApps_app. Qed.

Lemma prod_ind_ind_app T : prod_ind T -> is_ind_app T -> prod_arity T = 0.
Proof. by case: T. Qed.

(** An applied constant (a primitive type) is not a product ending in an
    applied inductive type. *)
Lemma is_ind_app_const k u args : is_ind_app (mkApps (tConst k u) args) = false.
Proof. by induction args as [|a args IH] using rev_ind => //; rw mkApps_app. Qed.

Lemma prod_ind_const k u args : prod_ind (mkApps (tConst k u) args) = false.
Proof. by induction args as [|a args _] using rev_ind => //; rw mkApps_app /= is_ind_app_const. Qed.

(** A type that is a sequence of products ending in an applied inductive
    type keeps this shape, and its number of products, under
    instantiation: so does the [rarg] condition of a cofixpoint. *)
Lemma is_ind_app_inst σ t : is_ind_app t -> is_ind_app (inst σ t).
Proof. by elim: t => //= t IH u _; exact: IH. Qed.

Lemma prod_ind_inst σ t : prod_ind t -> prod_ind (inst σ t).
Proof.
elim: t σ => //=.
- by move=> na A _ B IH σ; exact: IH.
- by move=> t _ u _ σ; exact: is_ind_app_inst.
Qed.

Lemma prod_arity_inst σ t : prod_ind t -> prod_arity (inst σ t) = prod_arity t.
Proof. by elim: t σ => //= na A _ B IH σ /IH ->. Qed.

(** The expansion along a type of the fragment commutes with
    instantiation. *)
Lemma eta_prod_inst T : forall σ t, prod_ind T ->
  inst σ (eta_prod T t) = eta_prod (inst σ T) (inst σ t).
Proof.
elim: T; try (by move=> * /=; rw !eta_prod_0 // prod_arity_inst).
move=> na A _ B IHB σ t Hp; rw /= in Hp.
rw eta_prod_S [inst σ (tLambda _ _ _)]/= [inst σ (tProd _ _ _)]/= eta_prod_S IHB //.
by rw /= (inst_up 1 σ (lift0 1 t)) -liftn_inst /up.
Qed.

(** The type of a cofixpoint of the fragment keeps its shape and its
    number of products under substitution. *)
Lemma prod_ind_subst σ T : prod_ind T -> prod_ind (subst σ 0 T).
Proof. by rw PCUICSigmaCalculus.subst_inst; exact: prod_ind_inst. Qed.

Lemma prod_arity_subst σ T : prod_ind T -> prod_arity (subst σ 0 T) = prod_arity T.
Proof. by rw PCUICSigmaCalculus.subst_inst; exact: prod_arity_inst. Qed.

Lemma prod_ind_split T : prod_ind T ->
  exists Δ ind u args, T = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) args) /\
    context_assumptions Δ = prod_arity T.
Proof.
elim: T => //=.
- move=> na A _ B IH /IH [Δ [ind [u [args [-> E]]]]].
  exists (Δ ++ [vass na A]), ind, u, args; split; first by rw it_mkProd_or_LetIn_app.
  by rw context_assumptions_app /= E; lia.
- move=> f _ a _ H; have [i [u [args E]]] := is_ind_app_mkApps (tApp f a) H.
  by exists [], i, u, args.
- by move=> ind u _; exists [], ind, u, [].
Qed.

(** The translation of [eta_expand_syn T t], given the translation [rec]
    of the subterms of [t] ([lambda_of_term] is structural, and the
    expanded term is not a subterm). [spine_eta_gen n f largs] is the
    translation of [mkApps (lift0 n f) args], [largs] being the
    translations of [args]: the application case of the translation
    ([lambda_of_app]), where the code of a lifted subterm is the lifted
    code of the subterm ([liftL]). *)
Section CofixBody.
Context (rec : term -> option lambda).

Fixpoint spine_eta_gen (n : nat) (f : term) (largs : list (option lambda)) : option lambda :=
  match f with
  | tApp g b => spine_eta_gen n g (option_map (liftL n 0) (rec b) :: largs)
  | tConstruct ind c _ => lambda_of_construct ind c largs
  | tConst kn u => lambda_of_const kn u largs
  | _ =>
    match rec f, map_option_out largs with
    | Some lf, Some las => Some (Lapp (liftL n 0 lf) las)
    | _, _ => None
    end
  end.

(** The translation of [eta_prod T t]. *)
Definition eta_prod_gen (T t : term) : option lambda :=
  match prod_arity T with
  | 0 => rec t
  | S _ as d =>
    match spine_eta_gen d t (map Some (Lrels d)) with
    | Some lb => Some (mkLlam (prod_names T) lb)
    | None => None
    end
  end.

Fixpoint cofix_body_gen (t T : term) : option lambda :=
  match t, T with
  | tLambda na _ b, tProd _ _ B =>
    match cofix_body_gen b B with
    | Some lb => Some (mkLlam [na] lb)
    | None => None
    end
  | _, _ => eta_prod_gen T t
  end.

End CofixBody.

(** [lambda_of_constr]. An application is traversed down its spine
    ([lambda_of_app]): a constructor head drops the parameters, any other
    head [f] gives [Lapp (lambda_of_term f) args]. Since [f] is not an
    application, [Lapp] is what genlambda's [mkLapp] builds here. The
    body of a cofixpoint is translated after [eta_expand_syn], along the
    products of its type ([cofix_body_gen]; the lifted type genlambda
    passes has the same products). *)
Fixpoint lambda_of_term (t : term) : option lambda :=
  match t with
  | tRel n => Some (Lrel n)
  | tLambda na _ b =>
    match lambda_of_term b with
    | Some lb => Some (mkLlam [na] lb)
    | None => None
    end
  | tLetIn na d _ b =>
    match lambda_of_term d, lambda_of_term b with
    | Some ld, Some lb => Some (Llet na ld lb)
    | _, _ => None
    end
  | tApp f a =>
    let fix spine (f : term) (largs : list (option lambda)) : option lambda :=
      match f with
      | tApp g b => spine g (lambda_of_term b :: largs)
      | tConstruct ind c _ => lambda_of_construct ind c largs
      | tConst kn u => lambda_of_const kn u largs
      | _ =>
        match lambda_of_term f, map_option_out largs with
        | Some lf, Some las => Some (Lapp lf las)
        | _, _ => None
        end
      end in
    spine f [lambda_of_term a]
  | tConstruct ind c _ => lambda_of_construct ind c []
  | tConst kn u => lambda_of_const kn u []
  | tCase ci p c brs =>
    match lambda_of_term c with
    | Some lc =>
      lambda_of_case ci p brs (lambda_of_term (preturn p)) lc
        ((fix go (brs : list (branch term)) : list (option lambda) :=
            match brs with
            | [] => []
            | br :: brs => lambda_of_term (bbody br) :: go brs
            end) brs)
    | None => None
    end
  | tSort s => Some (Lsort s)
  | tInd ind u => option_map (Lind ind) (levels_of_instance u)
  | tProd na A B =>
    match lambda_of_term A, lambda_of_term B with
    | Some ld, Some lc => Some (Lprod ld (Llam [na] lc))
    | _, _ => None
    end
  | tFix mfix i =>
    match (fix go (ds : list (def term)) : option (list lfixdef) :=
             match ds with
             | [] => Some []
             | d :: ds =>
               match lambda_of_term (dtype d), lambda_of_term (dbody d), go ds with
               | Some lt, Some lb, Some lds => Some (mk_lfixdef (rarg d) lt lb :: lds)
               | _, _, _ => None
               end
             end) mfix with
    | Some defs => Some (Lfix i defs)
    | None => None
    end
  | tProj p c =>
    match lambda_of_term c with
    | Some lc => Some (Lproj p lc)
    | None => None
    end
  | tCoFix mfix i =>
    match (fix go (ds : list (def term)) : option (list (lambda * lambda)) :=
             match ds with
             | [] => Some []
             | d :: ds =>
               match lambda_of_term (dtype d),
                     cofix_body_gen lambda_of_term (dbody d) (dtype d), go ds with
               | Some lt, Some lb, Some lds =>
                   if cofix_eta_ok d then Some ((lt, lb) :: lds) else None
               | _, _, _ => None
               end
             end) mfix with
    | Some defs => Some (Lcofix i defs)
    | None => None
    end
  | tPrim (primArray; primArrayModel a) =>
    if Nat.leb #|a.(array_value)| max_length_nat then
      match (fix go (l : list term) : option (list lambda) :=
               match l with
               | [] => Some []
               | t :: l =>
                 match lambda_of_term t, go l with
                 | Some lt, Some ls => Some (lt :: ls)
                 | _, _ => None
                 end
               end) a.(array_value), lambda_of_term a.(array_default) with
      | Some ls, Some ld => Some (Lparray ls ld)
      | _, _ => None
      end
    else None
  | tPrim p => option_map Luint (prim_int_of p)
  | _ => None
  end.

End Translation.

(** ** Unfolding lemmas *)

Section Unfold.
Context `{PT : prim_table} (Σ : global_env) (CT : ctable).
Local Abbreviation lot := (lambda_of_term Σ CT).

(** The spine traversal of [lambda_of_term], as a top-level function. *)
Fixpoint lambda_of_spine (f : term) (largs : list (option lambda)) : option lambda :=
  match f with
  | tApp g b => lambda_of_spine g (lot b :: largs)
  | tConstruct ind c _ => lambda_of_construct Σ ind c largs
  | tConst kn u => lambda_of_const Σ CT kn u largs
  | _ =>
    match lot f, map_option_out largs with
    | Some lf, Some las => Some (Lapp lf las)
    | _, _ => None
    end
  end.

Lemma lot_tApp f a : lot (tApp f a) = lambda_of_spine f [lot a].
Proof.
  rw /=; move: [lot a]; elim: f => //= g IHg b _ l; exact: IHg.
Qed.

Lemma map_lot_rels n : map lot (rels n) = map Some (Lrels n).
Proof. by elim: n => //= n ->. Qed.

(** The translation of the functions of a block of fixpoints. *)
Fixpoint lambda_of_fixdefs (ds : list (def term)) : option (list lfixdef) :=
  match ds with
  | [] => Some []
  | d :: ds =>
    match lot (dtype d), lot (dbody d), lambda_of_fixdefs ds with
    | Some lt, Some lb, Some lds => Some (mk_lfixdef (rarg d) lt lb :: lds)
    | _, _, _ => None
    end
  end.

Lemma lot_tFix mfix i :
  lot (tFix mfix i) =
  match lambda_of_fixdefs mfix with
  | Some defs => Some (Lfix i defs)
  | None => None
  end.
Proof. by []. Qed.

(** The translation of the body of a cofixpoint ([cofix_body_gen] on
    the translation). *)
Definition lambda_of_spine_eta := spine_eta_gen Σ CT lot.
Definition lambda_of_eta_prod := eta_prod_gen Σ CT lot.
Definition lambda_of_cofix_body := cofix_body_gen Σ CT lot.

(** The translation of the cofixpoints of a block. *)
Fixpoint lambda_of_cofixdefs (ds : list (def term)) : option (list (lambda * lambda)) :=
  match ds with
  | [] => Some []
  | d :: ds =>
    match lot (dtype d), lambda_of_cofix_body (dbody d) (dtype d), lambda_of_cofixdefs ds with
    | Some lt, Some lb, Some lds =>
        if cofix_eta_ok d then Some ((lt, lb) :: lds) else None
    | _, _, _ => None
    end
  end.

Lemma lot_tCoFix mfix i :
  lot (tCoFix mfix i) =
  match lambda_of_cofixdefs mfix with
  | Some defs => Some (Lcofix i defs)
  | None => None
  end.
Proof. by []. Qed.

Lemma lot_tCase ci p c brs :
  lot (tCase ci p c brs) =
  match lot c with
  | Some lc => lambda_of_case Σ ci p brs (lot (preturn p)) lc (map (fun br => lot (bbody br)) brs)
  | None => None
  end.
Proof.
  by rw /=; case: (lot c).
Qed.

Lemma lambda_of_spine_mkApps h args largs :
  lambda_of_spine (mkApps h args) largs = lambda_of_spine h (map lot args ++ largs).
Proof. by elim: args h largs => //= a args IH h largs; rw IH. Qed.

(** Every term is an application spine whose head is not an application. *)
Lemma app_view t : exists h args, t = mkApps h args /\ ~~ isApp h.
Proof.
  elim: t; try by move=> *; eexists _, []; split.
  move=> f [h [args [-> Hh]]] a _; exists h, (args ++ [a]); split => //.
  by rw mkApps_app.
Qed.

Lemma lot_mkApps_spine h args :
  args <> [] -> lot (mkApps h args) = lambda_of_spine h (map lot args).
Proof.
  case/(@exists_last _) => args' [a ->].
  by rw mkApps_app (lot_tApp (mkApps h args')) lambda_of_spine_mkApps map_app.
Qed.

Lemma lot_mkApps_construct ind c u args :
  lot (mkApps (tConstruct ind c u) args) = lambda_of_construct Σ ind c (map lot args).
Proof.
  case: args => [|a args] //.
  by rw lot_mkApps_spine.
Qed.

Definition isConstruct (t : term) : bool :=
  match t with tConstruct _ _ _ => true | _ => false end.

Definition isConst (t : term) : bool :=
  match t with tConst _ _ => true | _ => false end.

Lemma lot_mkApps_const kn u args :
  lot (mkApps (tConst kn u) args) = lambda_of_const Σ CT kn u (map lot args).
Proof.
  case: args => [|a args] //.
  by rw lot_mkApps_spine.
Qed.

Lemma lot_mkApps_other h args :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h -> args <> [] ->
  lot (mkApps h args) =
  match lot h, map_option_out (map lot args) with
  | Some lf, Some las => Some (Lapp lf las)
  | _, _ => None
  end.
Proof. by move=> Ha Hc Hk /lot_mkApps_spine ->; case: h Ha Hc Hk. Qed.

End Unfold.

(** ** Inversion: the shapes of a successful translation *)

Definition isLlam (l : lambda) : bool :=
  match l with Llam _ _ => true | _ => false end.

Lemma expand_constructor_eq tag k a :
  0 < k + a ->
  expand_constructor tag k a = Llam (repeat anonR (k + a)) (expand_body tag a).
Proof.
  rw /expand_constructor; case: (k + a) => [|n] H; first lia.
  by rw /=; case: a.
Qed.

Section Spec.
Context `{PT : prim_table} (Σ : global_env) (CT : ctable).
Local Abbreviation lot := (lambda_of_term Σ CT).

(** [ctor_info Σ ind c mib oib cdecl tag]: constructor [c] of [ind] is
    declared by [mib], [oib], [cdecl] and has tag [tag]. *)
Definition ctor_info ind c mib oib cdecl tag : Prop :=
  lookup_constructor Σ ind c = Some (mib, oib, cdecl) /\
  tag = ctor_tag (cstr_arities oib) c.

Inductive lot_spec : term -> lambda -> Prop :=
| ls_rel n : lot_spec (tRel n) (Lrel n)
| ls_lam_merge na A t1 ids b :
    lot t1 = Some (Llam ids b) ->
    lot_spec (tLambda na A t1) (Llam (na :: ids) b)
| ls_lam_one na A t1 b :
    lot t1 = Some b -> ~~ isLlam b ->
    lot_spec (tLambda na A t1) (Llam [na] b)
| ls_app h args lf las :
    ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h -> args <> [] ->
    lot h = Some lf -> Forall2 (fun a l => lot a = Some l) args las ->
    lot_spec (mkApps h args) (Lapp lf las)
| ls_ctor_params ind c u pars mib oib cdecl tag :
    (** missing parameters or arguments, no argument given: eta-expanded *)
    ctor_info ind c mib oib cdecl tag ->
    #|pars| <= ind_npars mib -> 0 < ind_npars mib - #|pars| + cstr_arity cdecl ->
    lot_spec (mkApps (tConstruct ind c u) pars)
      (Llam (repeat anonR (ind_npars mib - #|pars| + cstr_arity cdecl))
         (expand_body tag (cstr_arity cdecl)))
| ls_ctor_partial ind c u pars args mib oib cdecl tag las :
    (** all parameters, some but not all arguments *)
    ctor_info ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> 0 < #|args| < cstr_arity cdecl ->
    Forall2 (fun a l => lot a = Some l) args las ->
    lot_spec (mkApps (tConstruct ind c u) (pars ++ args))
      (Lapp (Llam (repeat anonR (cstr_arity cdecl)) (expand_body tag (cstr_arity cdecl))) las)
| ls_ctor_const ind c u pars mib oib cdecl tag :
    ctor_info ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> cstr_arity cdecl = 0 ->
    lot_spec (mkApps (tConstruct ind c u) pars) (Lint tag)
| ls_ctor_block ind c u pars args mib oib cdecl tag las :
    ctor_info ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> #|args| = cstr_arity cdecl -> 0 < #|args| ->
    Forall2 (fun a l => lot a = Some l) args las ->
    lot_spec (mkApps (tConstruct ind c u) (pars ++ args)) (Lmakeblock tag las)
| ls_case ci p c brs pt lc mib oib cs bs :
    lot c = Some lc ->
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
    ci_npar ci = ind_npars mib ->
    lambda_of_pred p (lot (preturn p)) = Some pt ->
    lambda_of_branches (ind_ctors oib) brs (map (fun br => lot (bbody br)) brs) = Some (cs, bs) ->
    lot_spec (tCase ci p c brs) (Lcase ci pt lc (mk_lam_branches cs bs))
| ls_sort s : lot_spec (tSort s) (Lsort s)
| ls_ind ind lu : lot_spec (tInd ind (Instance.of_level_instance lu)) (Lind ind lu)
| ls_prod na A B ld lc :
    lot A = Some ld -> lot B = Some lc ->
    lot_spec (tProd na A B) (Lprod ld (Llam [na] lc))
| ls_letin na d A b ld lb :
    lot d = Some ld -> lot b = Some lb ->
    lot_spec (tLetIn na d A b) (Llet na ld lb)
| ls_fix mfix i defs :
    lambda_of_fixdefs Σ CT mfix = Some defs ->
    lot_spec (tFix mfix i) (Lfix i defs)
| ls_proj p c lc :
    lot c = Some lc ->
    lot_spec (tProj p c) (Lproj p lc)
| ls_cofix mfix i defs :
    lambda_of_cofixdefs Σ CT mfix = Some defs ->
    lot_spec (tCoFix mfix i) (Lcofix i defs)
| ls_uint i : lot_spec (tInt i) (Luint i)
| ls_prim kn op args las :
    pt_op kn = Some op ->
    Forall2 (fun a l => lot a = Some l) args las ->
    lot_spec (mkApps (tConst kn []) args) (lambda_of_prim kn op las)
| ls_parray a ls ld :
    #|array_value a| <= max_length_nat ->
    map_option_out (map lot (array_value a)) = Some ls -> lot (array_default a) = Some ld ->
    lot_spec (tPrim (primArray; primArrayModel a)) (Lparray ls ld)
| ls_camlprim kn op lu args las :
    pt_op kn = None -> pt_arr_op kn = Some op ->
    Forall2 (fun a l => lot a = Some l) args las ->
    lot_spec (mkApps (tConst kn (Instance.of_level_instance lu)) args)
      (lambda_of_camlprim kn lu op las)
| ls_const kn lu args kn' mask las :
    pt_op kn = None -> pt_arr_op kn = None ->
    get_alias CT #|declarations Σ| kn = Some (kn', mask) ->
    map_option_out (mask_args mask (map lot args)) = Some las ->
    lot_spec (mkApps (tConst kn (Instance.of_level_instance lu)) args) (mkLapp (Lconst kn' lu) las).

Lemma lot_construct_spec ind c u args l :
  lambda_of_construct Σ ind c (map lot args) = Some l ->
  lot_spec (mkApps (tConstruct ind c u) args) l.
Proof.
  rw /lambda_of_construct.
  case E: (lookup_constructor Σ ind c) => [[[mib oib] cdecl]|] //.
  have Hi : ctor_info ind c mib oib cdecl (ctor_tag (cstr_arities oib) c) by [].
  rw length_map; case: Nat.ltb_spec => Hlt.
  - rw -map_skipn; case Eo: (map_option_out _) => [las|] // .
    have Hl := opt_list_map_Forall2 _ _ _ Eo.
    have Hlen : #|las| = #|args| - ind_npars mib.
      by rw -(Forall2_length Hl) length_skipn.
    rw -(firstn_skipn (ind_npars mib) args).
    have Hp : #|firstn (ind_npars mib) args| = ind_npars mib.
      by rw length_firstn; lia.
    rw /makeblock /=; case: Nat.ltb_spec => Ha.
    + case=> <-.
      have -> : mkLapp (expand_constructor (ctor_tag (cstr_arities oib) c) 0 (cstr_arity cdecl)) las
              = Lapp (Llam (repeat anonR (cstr_arity cdecl))
                        (expand_body (ctor_tag (cstr_arities oib) c) (cstr_arity cdecl))) las.
        rw expand_constructor_eq /=; first lia.
        by case: las Hlen {Hl Ha Eo} => [|? ?] /=; first lia.
      apply: (ls_ctor_partial _ _ _ _ _ mib oib cdecl) => //; rw length_skipn; lia.
    + case: Nat.eqb_spec => // Ha' [<-].
      move: Ha'; case Ea: (cstr_arity cdecl) => [|n] Ha'.
      * lia.
      * apply: (ls_ctor_block _ _ _ _ _ mib oib cdecl) => //; rw ?Ea length_skipn; lia.
  - rw /makeblock /=.
    case: (Nat.ltb_spec 0 (ind_npars mib - #|args|)) => Hk /=.
    + case=> <-; rw expand_constructor_eq; first lia.
      apply: (ls_ctor_params _ _ _ _ mib oib cdecl) => //; lia.
    + case: (Nat.ltb_spec 0 (cstr_arity cdecl)) => Ha /=.
      * case=> <-; rw expand_constructor_eq; first lia.
        apply: (ls_ctor_params _ _ _ _ mib oib cdecl) => //; lia.
      * have Ha0 : cstr_arity cdecl = 0 by lia.
        rw Ha0 => -[<-]; apply: (ls_ctor_const _ _ _ _ mib oib cdecl) => //; lia.
Qed.

Lemma lot_tPrim_array a :
  lot (tPrim (primArray; primArrayModel a)) =
  if Nat.leb #|array_value a| max_length_nat then
    match map_option_out (map lot (array_value a)), lot (array_default a) with
    | Some ls, Some ld => Some (Lparray ls ld)
    | _, _ => None
    end
  else None.
Proof.
rw /=; case: (_ <=? _) => //.
have -> // : forall l, (fix go (l : list term) : option (list lambda) :=
                         match l with
                         | [] => Some []
                         | t :: l => match lot t, go l with
                                     | Some lt, Some ls => Some (lt :: ls)
                                     | _, _ => None
                                     end
                         end) l = map_option_out (map lot l).
by elim => //= t l ->; case: (lot t).
Qed.

Lemma lot_specP t l : lot t = Some l -> lot_spec t l.
Proof.
  case: (app_view t) => h [args [-> Hh]].
  case: args => [|a args].
  - case: h Hh => //.
    + by move=> n _ /= [<-]; constructor.
    + by move=> s _ [<-]; constructor.
    + move=> na A B _ /=.
      case EA: (lot A) => [ld|] //; case EB: (lot B) => [lc|] // [<-].
      exact: ls_prod.
    + move=> na A t1 _ /=; case E: (lot t1) => [lb|] // [<-].
      case: lb E => /=; try by move=> *; apply: ls_lam_one.
      by move=> ids b E; apply: ls_lam_merge.
    + move=> na d A b _ /=.
      case Ed: (lot d) => [ld|] //; case Eb: (lot b) => [lb|] // [<-].
      exact: ls_letin.
    + move=> kn u _ /=; rw /lambda_of_const.
      case Ep: (pt_op kn) => [op|].
      * by case: u => // -[<-]; apply: (ls_prim _ _ [] []).
      * case Ea: (pt_arr_op kn) => [op|].
        { case El: (levels_of_instance u) => [lu|] //= [<-].
          by rw (levels_of_instance_spec _ _ El); apply: (ls_camlprim _ _ _ [] []). }
        case El: (levels_of_instance u) => [lu|] //.
        case E: (get_alias _ _ _) => [[kn' mask]|] // [<-].
        by rw (levels_of_instance_spec _ _ El); apply: (ls_const _ _ [] _ _ [] Ep Ea E).
    + move=> ind u _ /=; case El: (levels_of_instance u) => [lu|] //= [<-].
      by rw (levels_of_instance_spec _ _ El); constructor.
    + by move=> ind c u _; exact: (lot_construct_spec _ _ _ []).
    + move=> ci p c brs _; rw (lot_tCase _ _ ci p c brs).
      case Ec: (lot c) => [lc|] //; rw /lambda_of_case.
      case Ei: (lookup_inductive _ _) => [[mib oib]|] //.
      case: Nat.eqb_spec => // Hn.
      case Ep: (lambda_of_pred _ _) => [pt|] //.
      case Eb: (lambda_of_branches _ _ _) => [[cs bs]|] // [<-].
      exact: (ls_case _ _ _ _ _ _ mib oib).
    + move=> p c _ /=; case E: (lot c) => [lc|] // [<-].
      exact: ls_proj.
    + move=> mfix i _; rw lot_tFix.
      case E: (lambda_of_fixdefs _ _ _) => [defs|] // [<-].
      exact: ls_fix.
    + move=> mfix i _; rw lot_tCoFix.
      case E: (lambda_of_cofixdefs _ _ _) => [defs|] // [<-].
      exact: ls_cofix.
    + move=> [tg m] _; case: m => [i|f|str|a].
      * by move=> [<-]; exact: ls_uint.
      * by [].
      * by [].
      * rw lot_tPrim_array; case: Nat.leb_spec => // hl.
        case E1: (map_option_out _) => [ls|] //; case E2: (lot _) => [ld|] // [<-].
        exact: ls_parray.
  - case Hk: (isConst h).
    { case: h Hh Hk => // kn u _ _; rw lot_mkApps_const /lambda_of_const.
      case Ep: (pt_op kn) => [op|].
      * case: u => //; case E: (map_option_out _) => [las|] // [<-].
        by apply: ls_prim => //; apply: opt_list_map_Forall2.
      * case Ea: (pt_arr_op kn) => [op|].
        { case El: (levels_of_instance u) => [lu|] //.
          case E: (map_option_out _) => [las|] //; rw /option_map => -[<-].
          rw (levels_of_instance_spec _ _ El); apply: ls_camlprim => //.
          exact: opt_list_map_Forall2. }
        case El: (levels_of_instance u) => [lu|] //.
        case E: (get_alias _ _ _) => [[kn' mask]|] //.
        case E': (map_option_out _) => // [las] [<-].
        by rw (levels_of_instance_spec _ _ El); apply: (ls_const _ _ _ _ _ _ Ep Ea E E'). }
    case Hc: (isConstruct h).
    + case: h Hh Hc Hk => // ind c u _ _ _; rw lot_mkApps_construct.
      exact: lot_construct_spec.
    + rw lot_mkApps_other //; first (by rw Hc); first by rw Hk.
      case Eh: (lot h) => [lf|] //; case Eo: (map_option_out _) => [las|] // [<-].
      apply: ls_app => //; first (by rw Hc); first by rw Hk.
      exact: opt_list_map_Forall2.
Qed.

End Spec.

(** ** Branch selection: the branch [Lcase] picks by tag is the translation
    of the branch PCUIC picks by constructor index *)

Lemma ctor_tag_cons_S a ars c :
  ctor_tag (a :: ars) (S c) =
  if nth c ars 0 =? 0 then (if a =? 0 then 1 else 0) + ctor_tag ars c
  else (if a =? 0 then 0 else 1) + ctor_tag ars c.
Proof. by rw /ctor_tag /=; case: (nth c ars 0 =? 0); case: (a =? 0). Qed.

Lemma ctor_tag_block ars c :
  nth c ars 0 <> 0 -> ctor_tag ars c = S (ctor_tag ars c - 1).
Proof. by rw /ctor_tag; case: Nat.eqb_spec => //= _ _; lia. Qed.

Lemma branches_const ctors brs lbs cs bs c cdecl :
  lambda_of_branches ctors brs lbs = Some (cs, bs) ->
  nth_error ctors c = Some cdecl -> cstr_arity cdecl = 0 ->
  exists br lb, nth_error brs c = Some br /\ nth_error lbs c = Some (Some lb) /\
    nth_error cs (ctor_tag (map cstr_arity ctors) c) = Some lb /\ bcontext br = [].
Proof.
  elim: ctors brs lbs cs bs c => [|cd ctors IH] [|br brs] [|[lb|] lbs] cs bs c //=.
  1: by move=> _; rw nth_error_nil.
  case: ifP => // /andP [Hass /Nat.eqb_spec Hlen].
  case E: (lambda_of_branches ctors brs lbs) => [[cs' bs']|] //.
  case: c => [|c] /=.
  - move=> + [Hc] Ha; rw -Hc in Ha; rw Ha /= => -[<- _].
    exists br, lb; do 3 split => //.
    by apply/length_zero_iff_nil; rw Hlen.
  - move=> Hif Hn Ha.
    have [br' [lb' [H1 [H2 [H3 H4]]]]] := IH _ _ _ _ _ E Hn Ha.
    exists br', lb'; do 3 split => //.
    rw ctor_tag_cons_S (nth_map_arity _ _ _ Hn) Ha /=.
    by case: (cstr_arity cd =? 0) Hif => -[<- _].
Qed.

Lemma branches_block ctors brs lbs cs bs c cdecl :
  lambda_of_branches ctors brs lbs = Some (cs, bs) ->
  nth_error ctors c = Some cdecl -> cstr_arity cdecl <> 0 ->
  exists br lb, nth_error brs c = Some br /\ nth_error lbs c = Some (Some lb) /\
    nth_error bs (ctor_tag (map cstr_arity ctors) c - 1) =
      Some (List.rev (map decl_name (bcontext br)), lb) /\
    is_assumption_context (bcontext br) /\ #|bcontext br| = cstr_arity cdecl.
Proof.
  elim: ctors brs lbs cs bs c => [|cd ctors IH] [|br brs] [|[lb|] lbs] cs bs c //=.
  1: by move=> _; rw nth_error_nil.
  case: ifP => // /andP [Hass /Nat.eqb_spec Hlen].
  case E: (lambda_of_branches ctors brs lbs) => [[cs' bs']|] //.
  case: c => [|c] /=.
  - move=> + [Hc] Ha; rw -Hc in Ha.
    have /Nat.eqb_spec/negbTE -> := Ha.
    move=> -[_ <-]; exists br, lb; rw /ctor_tag /= -Hc.
    have /Nat.eqb_spec/negbTE -> := Ha.
    by rw /= Hlen.
  - move=> Hif Hn Ha.
    have [br' [lb' [H1 [H2 [H3 H4]]]]] := IH _ _ _ _ _ E Hn Ha.
    exists br', lb'; do 2 split => //; split => //.
    have Hnth := nth_map_arity _ _ _ Hn.
    have /Nat.eqb_spec/negbTE Ha' := Ha.
    rw ctor_tag_cons_S Hnth Ha'.
    have := ctor_tag_block (map cstr_arity ctors) c ltac:(by rw Hnth).
    move: (ctor_tag _ c) H3 => [|k] H3 // _.
    case: (cstr_arity cd =? 0) Hif => -[_ <-]; first exact: H3.
    by move: H3; rw /= Nat.sub_0_r.
Qed.
