(** * L1: the passes the VM compiler runs between translation and code
    generation

    [Vmlambda.lambda_of_constr] (rocq/kernel/vmlambda.ml) is
    [Genlambda.optimize] applied to the output of
    [Genlambda.lambda_of_constr], whose [makeblock] builds the closed
    constructor applications as pre-built values ([Lval], through
    [Vmlambda.as_value]). [vm_lambda_of_term] mirrors it on the fragment:
    - [lval_pass]: the [as_value] case of [Genlambda.makeblock], as a
      bottom-up pass after [lambda_of_term] (Translate.v), which builds
      [Lmakeblock] where genlambda's [makeblock] may build [Lval]: a block
      whose (translated) arguments are all constant constructors ([Lint]),
      integer literals ([Luint], [Vmlambda.is_value]) or pre-built values
      ([Lval]) becomes [Lval]. [lambda_of_term] builds
      [Lmakeblock] only where [makeblock] does (a fully applied
      constructor), besides the bodies of eta-expanded constructors
      ([expand_constructor]), whose arguments are variables and so never
      values: the pass changes exactly the nodes [as_value] changes.
    - [simplify] ([Genlambda.simplify]) and [remove_let]
      ([Genlambda.remove_let]), composed as in [Genlambda.optimize].

    ** Deviations from the OCaml code (all on purpose)
    - de Bruijn indices are 0-based (Syntax.v).
    - Substitutions ([Esubst.subs] in OCaml) are functions [nat -> lambda];
      [sid], [scons], [slift], [sliftn], [sshift] are [subs_id 0],
      [subs_cons], [subs_lift], [subs_liftn], [subs_shft (1, _)], and
      looking a variable up ([lam_subst_rel], through [expand_rel]) is
      applying the function. Lifting ([lam_lift], [lam_exlift]) is
      [lift_lam], substitution ([lam_exsubst]) is [csubst].
    - [simplify] is structurally recursive on a fuel argument: OCaml's
      [simplify_app] calls [simplify] on substituted arguments
      ([lam_subst_args] in the [Lapp] case), which are not subterms. With
      fuel [vm_fuel l] (larger than the depth of the recursion of OCaml's
      [simplify] on [l]) the result is OCaml's; when the fuel runs out the
      pass returns the plain substitution ([csubst]), which is just as
      correct (OptimizeCorrect.v proves the pass correct for any fuel).
    - In [simplify_app], OCaml substitutes the arguments of a nested
      application eagerly ([lam_subst_args substf args']) and continues
      with the identity substitution for all the arguments; the port keeps
      every pending argument with its own substitution (a pair), and
      simplifies it when OCaml simplifies its substituted version. The
      substitutions involved only map variables to terms that can be
      substituted ([can_subst]: variables, values, sorts, inductive types),
      so simplifying a term under such a substitution gives the same result
      as simplifying its substituted version under the identity.
    - The physical-equality shortcuts of the OCaml code ([f == f'],
      [Array.Smart.map]) only avoid reallocating equal terms. *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Spec Require Import PrimRed.
From VMC.Lambda Require Import Syntax Translate.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Pre-built values ([Vmlambda.as_value], [Genlambda.makeblock]) *)

(** [Vmlambda.get_value], on the values of the fragment ([Vmlambda.is_value]
    holds exactly when it returns [Some]). *)
Definition get_value (l : lambda) : option sconst :=
  match l with
  | Lint tag => Some (SCint tag)
  | Lval c => Some c
  | Luint i => Some (SCuint i)
  | _ => None
  end.

(** [Vmlambda.as_value]: [Some] if all the arguments are values. *)
Definition as_value (tag : nat) (args : list lambda) : option sconst :=
  match map_option_out (map get_value args) with
  | Some cs => Some (SCblock tag cs)
  | None => None
  end.

(** The [as_value] case of [Genlambda.makeblock], on every [Lmakeblock] of a
    translated term, bottom-up (genlambda translates the arguments first). *)
Fixpoint lval_pass (l : lambda) : lambda :=
  match l with
  | Lmakeblock tag args =>
      let args := map lval_pass args in
      match as_value tag args with
      | Some c => Lval c
      | None => Lmakeblock tag args
      end
  | Llam ids b => Llam ids (lval_pass b)
  | Lapp f args => Lapp (lval_pass f) (map lval_pass args)
  | Lcase ci pt sc (mk_lam_branches cs bs) =>
      Lcase ci (lval_pass pt) (lval_pass sc)
        (mk_lam_branches (map lval_pass cs) (map (fun '(ids, b) => (ids, lval_pass b)) bs))
  | Lprod d c => Lprod (lval_pass d) (lval_pass c)
  | Llet na d b => Llet na (lval_pass d) (lval_pass b)
  | Lfix init defs =>
      Lfix init (map (fun '(mk_lfixdef r ty bd) => mk_lfixdef r (lval_pass ty) (lval_pass bd)) defs)
  | Lproj p c => Lproj p (lval_pass c)
  | Lcofix init defs =>
      Lcofix init (map (fun '(ty, bd) => (lval_pass ty, lval_pass bd)) defs)
  | Lprim kn op args => Lprim kn op (map lval_pass args)
  | Lparray args def => Lparray (map lval_pass args) (lval_pass def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map lval_pass args)
  | Lrel _ | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => l
  end.

(** ** Lifting and substitution *)

(** [lift_lam] ([Genlambda.lam_lift]) is in Syntax.v. *)

Definition sub := nat -> lambda.

(** [subs_id 0] *)
Definition sid : sub := Lrel.
(** [subs_cons] *)
Definition scons (a : lambda) (s : sub) : sub :=
  fun i => match i with 0 => a | S i => s i end.
(** [subs_lift] *)
Definition slift (s : sub) : sub :=
  fun i => match i with 0 => Lrel 0 | S i => lift_lam 1 0 (s i) end.
(** [subs_liftn] *)
Definition sliftn (n : nat) (s : sub) : sub := Nat.iter n slift s.
(** [subs_shft (1, _)] *)
Definition sshift (s : sub) : sub := fun i => lift_lam 1 0 (s i).

(** [lam_exsubst] *)
Fixpoint csubst (s : sub) (l : lambda) : lambda :=
  match l with
  | Lrel i => s i
  | Llam ids b => mkLlam ids (csubst (sliftn #|ids| s) b)
  | Lapp f args => mkLapp (csubst s f) (map (csubst s) args)
  | Lmakeblock tag args => Lmakeblock tag (map (csubst s) args)
  | Lcase ci pt sc (mk_lam_branches cs bs) =>
      Lcase ci (csubst s pt) (csubst s sc)
        (mk_lam_branches (map (csubst s) cs)
           (map (fun '(ids, b) => (ids, csubst (sliftn #|ids| s) b)) bs))
  | Lprod d c => Lprod (csubst s d) (csubst s c)
  | Llet na d b => Llet na (csubst s d) (csubst (slift s) b)
  | Lfix init defs =>
      Lfix init (map (fun '(mk_lfixdef r ty bd) =>
                        mk_lfixdef r (csubst s ty) (csubst (sliftn #|defs| s) bd)) defs)
  | Lproj p c => Lproj p (csubst s c)
  | Lcofix init defs =>
      Lcofix init (map (fun '(ty, bd) => (csubst s ty, csubst (sliftn #|defs| s) bd)) defs)
  | Lprim kn op args => Lprim kn op (map (csubst s) args)
  | Lparray args def => Lparray (map (csubst s) args) (csubst s def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map (csubst s) args)
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => l
  end.

(** ** [Genlambda.simplify]

    [simplify s l] simplifies [l] substituted by [s] (OCaml comment):
    - it reduces a [let] whose definition can be substituted;
    - it turns a beta-redex into [let]s (an argument that can be
      substituted is substituted instead);
    - it moves arguments under [let]s. *)

(** [Genlambda.can_subst]: [Lint] is excluded in OCaml too ("TODO"). *)
Definition can_subst (l : lambda) : bool :=
  match l with
  | Lrel _ | Lval _ | Lsort _ | Lind _ _ | Lconst _ _ | Luint _ => true
  | _ => false
  end.

(** Pending arguments, each with its substitution. *)
Definition sargs := list (sub * lambda).

Definition shift_args (args : sargs) : sargs :=
  map (fun '(s, a) => (sshift s, a)) args.

Fixpoint simplify (F : nat) (s : sub) (l : lambda) {struct F} : lambda :=
  match F with
  | 0 => csubst s l
  | S F =>
  match l with
  | Lrel i => s i
  | Llet na d b =>
      let d' := simplify F s d in
      if can_subst d' then simplify F (scons d' s) b
      else Llet na d' (simplify F (slift s) b)
  | Lapp f args => simplify_app F s f (map (pair s) args)
  | Llam ids b => mkLlam ids (simplify F (sliftn #|ids| s) b)
  | Lmakeblock tag args => Lmakeblock tag (map (simplify F s) args)
  | Lcase ci pt sc (mk_lam_branches cs bs) =>
      Lcase ci (simplify F s pt) (simplify F s sc)
        (mk_lam_branches (map (simplify F s) cs)
           (map (fun '(ids, b) => (ids, simplify F (sliftn #|ids| s) b)) bs))
  | Lprod d c => Lprod (simplify F s d) (simplify F s c)
  | Lfix init defs =>
      Lfix init (map (fun '(mk_lfixdef r ty bd) =>
                        mk_lfixdef r (simplify F s ty) (simplify F (sliftn #|defs| s) bd)) defs)
  | Lproj p c => Lproj p (simplify F s c)
  | Lcofix init defs =>
      Lcofix init (map (fun '(ty, bd) =>
                          (simplify F s ty, simplify F (sliftn #|defs| s) bd)) defs)
  | Lprim kn op args => Lprim kn op (map (simplify F s) args)
  | Lparray args def => Lparray (map (simplify F s) args) (simplify F s def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map (simplify F s) args)
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => l
  end
  end

(** [simplify_app substf f substa args] *)
with simplify_app (F : nat) (sf : sub) (f : lambda) (args : sargs) {struct F} : lambda :=
  match F with
  | 0 => mkLapp (csubst sf f) (map (fun '(s, a) => csubst s a) args)
  | S F =>
  match f with
  | Lrel i =>
      match sf i with
      | Llam ids body => reduce_lapp F sid ids body args
      | f' => mkLapp f' (map (fun '(s, a) => simplify F s a) args)
      end
  | Llam ids body => reduce_lapp F sf ids body args
  | Llet na d b =>
      let d' := simplify F sf d in
      if can_subst d' then simplify_app F (scons d' sf) b args
      else Llet na d' (simplify_app F (slift sf) b (shift_args args))
  | Lapp f args' => simplify_app F sf f (map (pair sf) args' ++ args)
  | _ => mkLapp (simplify F sf f) (map (fun '(s, a) => simplify F s a) args)
  end
  end

(** [reduce_lapp substf lids body substa largs] *)
with reduce_lapp (F : nat) (sf : sub) (lids : list aname) (body : lambda) (args : sargs)
    {struct F} : lambda :=
  match F with
  | 0 => mkLapp (csubst sf (mkLlam lids body)) (map (fun '(s, a) => csubst s a) args)
  | S F =>
  match lids, args with
  | id :: lids, (sa, a) :: args =>
      let a := simplify F sa a in
      if can_subst a then reduce_lapp F (scons a sf) lids body args
      else Llet id a (reduce_lapp F (slift sf) lids body (shift_args args))
  | [], [] => simplify F sf body
  | _ :: _, [] => Llam lids (simplify F (sliftn #|lids| sf) body)
  | [], _ => simplify_app F sf body args
  end
  end.

(** The size of a term, bounding the depth of the recursion of OCaml's
    [simplify]: every call either goes to a subterm or consumes a pending
    argument. *)
Fixpoint lsize (l : lambda) : nat :=
  match l with
  | Lrel _ | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => 1
  | Llam _ b => S (lsize b)
  | Lapp f args => S (lsize f + list_sum (map (fun a => S (lsize a)) args))
  | Lmakeblock _ args => S (list_sum (map (fun a => S (lsize a)) args))
  | Lcase _ pt sc (mk_lam_branches cs bs) =>
      S (lsize pt + lsize sc + list_sum (map (fun a => S (lsize a)) cs)
         + list_sum (map (fun '(_, b) => S (lsize b)) bs))
  | Lprod d c => S (lsize d + lsize c)
  | Llet _ d b => S (lsize d + lsize b)
  | Lfix _ defs =>
      S (list_sum (map (fun '(mk_lfixdef _ ty bd) => S (lsize ty) + S (lsize bd)) defs))
  | Lproj _ c => S (lsize c)
  | Lcofix _ defs =>
      S (list_sum (map (fun '(ty, bd) => S (lsize ty) + S (lsize bd)) defs))
  | Lprim _ _ args => S (list_sum (map (fun a => S (lsize a)) args))
  | Lparray args def => S (lsize def + list_sum (map (fun a => S (lsize a)) args))
  | Lcamlprim _ _ _ args => S (list_sum (map (fun a => S (lsize a)) args))
  end.

Definition vm_fuel (l : lambda) : nat := 4 * lsize l + 4.

(** ** [Genlambda.remove_let] *)

(** [Genlambda.occurrence k kind l] for the 0-based variable [k]; [None]
    is OCaml's [Not_found] exception. With [kind = true]: [Some true] if
    [k] does not occur in [l], [Some false] if it occurs once and not under
    an abstraction; with [kind = false]: [Some false] if [k] does not
    occur. *)
Fixpoint occurrence (k : nat) (kind : bool) (l : lambda) : option bool :=
  match l with
  | Lrel n => if n =? k then (if kind then Some false else None) else Some kind
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => Some kind
  | Lprod d c =>
      match occurrence k kind d with Some kind => occurrence k kind c | None => None end
  | Llam ids b =>
      match occurrence (#|ids| + k) false b with Some _ => Some kind | None => None end
  | Llet _ d b =>
      match occurrence k kind d with Some kind => occurrence (S k) kind b | None => None end
  | Lapp f args =>
      match occurrence k kind f with
      | Some kind =>
          fold_left (fun r a => match r with Some kind => occurrence k kind a | None => None end)
            args (Some kind)
      | None => None
      end
  | Lparray args def =>
      fold_left (fun r a => match r with Some kind => occurrence k kind a | None => None end)
        args (occurrence k kind def)
  | Lmakeblock _ args | Lprim _ _ args | Lcamlprim _ _ _ args =>
      fold_left (fun r a => match r with Some kind => occurrence k kind a | None => None end)
        args (Some kind)
  | Lcase _ t a (mk_lam_branches cs bs) =>
      match occurrence k kind t with
      | Some kind =>
        match occurrence k kind a with
        | Some kind =>
            (* [r := occurrence k kind c && !r] for every branch, in order *)
            let r := fold_left (fun r c =>
                       match r, occurrence k kind c with
                       | Some r, Some o => Some (o && r)
                       | _, _ => None
                       end) cs (Some kind) in
            fold_left (fun r '(ids, c) =>
                match r, occurrence (#|ids| + k) kind c with
                | Some r, Some o => Some (o && r)
                | _, _ => None
                end) bs r
        | None => None
        end
      | None => None
      end
  | Lfix _ defs =>
      (* the types as arguments, the bodies with [kind = false] *)
      match fold_left (fun r '(mk_lfixdef _ ty _) =>
                         match r with Some kind => occurrence k kind ty | None => None end)
              defs (Some kind) with
      | Some kind =>
          match fold_left (fun r '(mk_lfixdef _ _ bd) =>
                             match r with
                             | Some kd => occurrence (#|defs| + k) kd bd
                             | None => None
                             end) defs (Some false) with
          | Some _ => Some kind
          | None => None
          end
      | None => None
      end
  | Lproj _ c => occurrence k kind c
  | Lcofix _ defs =>
      (* as [Lfix] *)
      match fold_left (fun r '(ty, _) =>
                         match r with Some kind => occurrence k kind ty | None => None end)
              defs (Some kind) with
      | Some kind =>
          match fold_left (fun r '(_, bd) =>
                             match r with
                             | Some kd => occurrence (#|defs| + k) kd bd
                             | None => None
                             end) defs (Some false) with
          | Some _ => Some kind
          | None => None
          end
      | None => None
      end
  end.

(** [Genlambda.occur_once] *)
Definition occur_once (l : lambda) : bool :=
  match occurrence 0 true l with Some _ => true | None => false end.

(** [Genlambda.is_value] (not [Vmlambda.is_value]) *)
Definition is_value (l : lambda) : bool :=
  match l with
  | Lrel _ | Lval _ | Lsort _ | Lind _ _ | Lint _ | Llam _ _ | Lfix _ _ | Lcofix _ _ | Lconst _ _
  | Luint _ => true
  | Lprod _ _ | Llet _ _ _ | Lapp _ _ | Lcase _ _ _ _ | Lmakeblock _ _ | Lproj _ _
  | Lprim _ _ _ | Lparray _ _ | Lcamlprim _ _ _ _ => false
  end.

(** [Genlambda.remove_let]: removes a [let] whose variable occurs at most
    once in its body, not under an abstraction, when the body is a
    value. *)
Fixpoint remove_let (s : sub) (l : lambda) : lambda :=
  match l with
  | Lrel i => s i
  | Llet na d b =>
      let d' := remove_let s d in
      if is_value b && occur_once b then remove_let (scons d' s) b
      else Llet na d' (remove_let (slift s) b)
  | Llam ids b => mkLlam ids (remove_let (sliftn #|ids| s) b)
  | Lapp f args => mkLapp (remove_let s f) (map (remove_let s) args)
  | Lmakeblock tag args => Lmakeblock tag (map (remove_let s) args)
  | Lcase ci pt sc (mk_lam_branches cs bs) =>
      Lcase ci (remove_let s pt) (remove_let s sc)
        (mk_lam_branches (map (remove_let s) cs)
           (map (fun '(ids, b) => (ids, remove_let (sliftn #|ids| s) b)) bs))
  | Lprod d c => Lprod (remove_let s d) (remove_let s c)
  | Lfix init defs =>
      Lfix init (map (fun '(mk_lfixdef r ty bd) =>
                        mk_lfixdef r (remove_let s ty) (remove_let (sliftn #|defs| s) bd)) defs)
  | Lproj p c => Lproj p (remove_let s c)
  | Lcofix init defs =>
      Lcofix init (map (fun '(ty, bd) =>
                          (remove_let s ty, remove_let (sliftn #|defs| s) bd)) defs)
  | Lprim kn op args => Lprim kn op (map (remove_let s) args)
  | Lparray args def => Lparray (map (remove_let s) args) (remove_let s def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map (remove_let s) args)
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => l
  end.

(** ** [Genlambda.optimize] and [Vmlambda.lambda_of_constr] *)

Definition optimize (l : lambda) : lambda :=
  remove_let sid (simplify (vm_fuel l) sid l).

Definition vm_lambda (l : lambda) : lambda := optimize (lval_pass l).

(** The lambda term the VM compiles for [t]. *)
Definition vm_lambda_of_term `{PT : prim_table} (Σ : global_env) (CT : ctable) (t : term)
    : option lambda :=
  option_map vm_lambda (lambda_of_term Σ CT t).
