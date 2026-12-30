(** * L1: the lambda IR

    A Rocq model of the subset of [Genlambda.node] (rocq/kernel/genlambda.ml)
    needed so far: variables, n-ary abstraction, n-ary application,
    constructors (constant constructors as immediate integers, non-constant
    ones as blocks), match on constructors (with the code of its return
    type), sorts, inductive types, products, local definitions,
    pre-built constant values, fixpoints, cofixpoints and primitive
    projections.

    Differences with genlambda, all deliberate:
    - de Bruijn indices are 0-based, as in PCUIC's [tRel] (genlambda's [Lrel]
      is 1-based, as [Constr.Rel]); the [Name.t] of [Lrel] is dropped.
    - [Lmakeblock] carries only the tag and the arguments: genlambda's
      [Lmakeblock] also carries the inductive type, which only the native
      compiler reads ([vmbytegen.ml] ignores it). Constructors are thus,
      as in the VM, an immediate integer ([Lint]) or a block, identified by
      their tag alone, and a match dispatches on the tag alone (the VM's
      [SWITCH]). That the tag belongs to the matched inductive type is a
      consequence of typing, an explicit hypothesis of [eval_sound]
      (Denote.v), not a check of the model.
    - [Lcase] carries the [case_info] of PCUIC instead of genlambda's
      [case_annot] (case_info, reloc table, finiteness). Its second
      component is, as in genlambda, the code of the return type: the
      translation of the return predicate, an abstraction over the indices
      and the matched term ([Inductive.expand_case]).
    - [Lsort] and [Lind] carry PCUIC's [sort] and [inductive]. The
      universe instance of [Lind] and [Lconst] ([pinductive],
      [pconstant]) is a list of levels (MetaRocq's [Level.t], whose
      [lvar n] is Rocq's [Var n]): a Rocq instance also has an array of
      sort qualities, always empty here (MetaRocq has no sort
      polymorphism).
    - [Llet] carries an [aname] for genlambda's [Name.t binder_annot]; the
      translation (Translate.v) never produces it: it comes from
      [Genlambda.simplify] (Optimize.v), which turns the beta-redexes whose
      argument cannot be substituted into [Llet].
    - [Lfix init defs] carries, for each function of the block, its
      recursive argument (0-based, as PCUIC's [rarg] and genlambda's
      [rec_args]), the code of its type and the code of its body (under
      the [#|defs|] recursive variables of the block, the last function
      being [Lrel 0], as in PCUIC's [fix_subst] and genlambda);
      genlambda's [Lfix] also carries the names of the functions and the
      inductive types of their recursive arguments, which only the native
      compiler reads ([vmbytegen.ml] ignores them), so they are dropped.
      The bodies are genlambda's of Rocq 9.3.0/9.3.1, not eta-expanded
      (the eta-expansion of rocq-prover/rocq PR #22661 is in 9.4 only).
    - [Lcofix init defs] carries, for each cofixpoint of the block, the
      code of its type and the code of its body (a pair; the body under
      the [#|defs|] recursive variables of the block, as for [Lfix]);
      genlambda's names are dropped. The bodies are eta-expanded by the
      translation, as genlambda does ([Reduction.eta_expand];
      [Translate.eta_expand_syn], see Translate.v).
    - [Lproj p c] carries PCUIC's [projection] (the record's inductive
      type, its number of parameters and the index of the field) for
      genlambda's [Projection.Repr.t]; as in [vmbytegen.ml]
      ([Kproj (Projection.Repr.arg p)]), only the index [proj_arg p] is
      used by the compiler and the evaluation, the rest relates the code
      to PCUIC's [tProj].
    - As in genlambda, [Lconst kn u] names
      the constant after [get_alias] (never a [BCalias] constant); what
      the constant stands for (its compiled body, or an accumulator) is in
      the table [ctable] of the compiled bodies of the global environment
      ([body_code] below, the [const_body_code] of the kernel's
      environment).
    - [Lval] carries a structured constant [sconst] for genlambda's ['v]
      ([Vmlambda.lval], the hash and the OCaml value of a pre-built
      block). The constant is a tree of constant constructors ([SCint]) and
      blocks ([SCblock]) with logical tags, as [Lint] and [Lmakeblock]: for
      a tag above [last_non_constant_constructor_tag] [Vmlambda.as_value]
      nests the block (tag 245, the extra tag as field 0), which the port
      does when it encodes the constant as an L2 value ([Emit.value_of_sconst]),
      as the compiler does for [Lmakeblock] ([code_makeblock]). The hash
      (used by [Vmlambda]'s hash-consing of equal blocks) is not modelled:
      sharing is not observable on immutable blocks. A field may be a
      primitive integer ([SCuint]): [Vmlambda.as_value] accepts [Luint]
      arguments ([is_value]), whose value is the immediate
      [val_of_uint i].
    - [Luint i] is a primitive integer literal, genlambda's [Luint]
      (distinct from [Lint], a constant constructor, as in genlambda).
    - [Lprim kn op args] is the primitive operation [op] of the constant
      [kn] applied to exactly [prim_arity op] arguments, genlambda's
      [Lprim] without the universe instance (only [tConst kn []] is
      translated); the translation produces it from an application of a
      constant of the table [PrimRed.prim_table] ([lambda_of_prim],
      Translate.v). Only the integer operations of [PrimOps.prim_op] are
      covered.
    - [Lparray args def] is an array literal, genlambda's [Lparray]
      (genlambda.ml:766-768: the universe and the type of the literal are
      dropped).
    - [Lcamlprim kn u op args] is the operation [op] on arrays of the
      constant [kn] at the instance [u], applied to its type parameter
      and its [arr_nargs op] real arguments ([args] is the parameter
      first): genlambda's [Lprim] of an operation that [Vmbytegen]
      compiles to an OCaml call ([get_caml_prim], [Kcamlprim]).
      [Lfloat] and [Lstring] are not modelled. *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import PrimOps ArrOps.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** Branches of a match, as [Genlambda.lam_branches]: the constant
    constructors are indexed by their tag (from 0), the non-constant ones by
    their tag minus 1 (block tags start at 1, tag 0 being the accumulator
    tag), each with the names of the constructor's arguments. *)
Record lam_branches_gen (lambda : Type) := mk_lam_branches {
  constant_branches : list lambda;
  nonconstant_branches : list (list aname * lambda) }.
Arguments mk_lam_branches {lambda}.
Arguments constant_branches {lambda}.
Arguments nonconstant_branches {lambda}.

(** A function of a block of mutual fixpoints ([Lfix]): its recursive
    argument, the code of its type and the code of its body. *)
Record lfixdef_gen (lambda : Type) := mk_lfixdef {
  lf_rarg : nat;
  lf_type : lambda;
  lf_body : lambda }.
Arguments mk_lfixdef {lambda}.
Arguments lf_rarg {lambda}.
Arguments lf_type {lambda}.
Arguments lf_body {lambda}.

(** A structured constant ([Vmvalues.structured_values] built by
    [Vmlambda.as_value]): a constant constructor or a block of tag [tag]
    (from 1) whose fields are structured constants. *)
Inductive sconst : Type :=
| SCint (tag : nat)
| SCblock (tag : nat) (args : list sconst)
| SCuint (i : int).

Inductive lambda : Type :=
| Lrel (n : nat)
    (** variable, 0-based de Bruijn index *)
| Llam (ids : list aname) (body : lambda)
    (** n-ary abstraction; [ids] is never empty and lists the binders
        outermost first *)
| Lapp (f : lambda) (args : list lambda)
    (** n-ary application; [args] is never empty *)
| Lint (tag : nat)
    (** constant constructor with tag [tag] (from 0) *)
| Lmakeblock (tag : nat) (args : list lambda)
    (** non-constant constructor: block with tag [tag] (from 1) *)
| Lcase (ci : case_info) (pt : lambda) (scrut : lambda) (brs : lam_branches_gen lambda)
    (** match on [scrut] with return-type code [pt]; the branches of
        non-constant constructors bind the constructor arguments, the last
        argument being [Lrel 0] *)
| Lsort (s : sort)
    (** a sort *)
| Lind (ind : inductive) (u : list Level.t)
    (** an inductive type at the universe instance [u] *)
| Lprod (dom codom : lambda)
    (** a product; as in genlambda, [codom] is the abstraction
        [Llam [na] B] of the codomain [B] (built without merging) *)
| Llet (na : aname) (def body : lambda)
    (** local definition: [body] binds the value of [def] as [Lrel 0] *)
| Lval (c : sconst)
    (** a pre-built constant constructor value *)
| Lfix (init : nat) (defs : list (lfixdef_gen lambda))
    (** the function [init] of a block of mutual fixpoints *)
| Lproj (p : projection) (c : lambda)
    (** the primitive projection [p] of [c] *)
| Lcofix (init : nat) (defs : list (lambda * lambda))
    (** the cofixpoint [init] of a block of mutual cofixpoints: for each
        one, the code of its type and the code of its body *)
| Lconst (kn : kername) (u : list Level.t)
    (** the global constant [kn] at the universe instance [u] *)
| Luint (i : int)
    (** a primitive integer literal *)
| Lprim (kn : kername) (op : prim_op) (args : list lambda)
    (** the primitive operation [op] of the constant [kn], applied to
        exactly [prim_arity op] arguments *)
| Lparray (args : list lambda) (def : lambda)
    (** an array literal: its elements and its default *)
| Lcamlprim (kn : kername) (u : list Level.t) (op : arr_op) (args : list lambda)
    (** the operation [op] on arrays of the constant [kn] at the instance
        [u], applied to its type parameter and [arr_nargs op] arguments *)
.

Abbreviation lam_branches := (lam_branches_gen lambda).
Abbreviation lfixdef := (lfixdef_gen lambda).

(** [Genlambda.mkLapp]: application, merging nested applications. *)
Definition mkLapp (f : lambda) (args : list lambda) : lambda :=
  match args with
  | [] => f
  | _ :: _ =>
    match f with
    | Lapp f' args' => Lapp f' (args' ++ args)
    | _ => Lapp f args
    end
  end.

(** [Genlambda.mkLlam]: abstraction, merging nested abstractions. *)
Definition mkLlam (ids : list aname) (body : lambda) : lambda :=
  match ids with
  | [] => body
  | _ :: _ =>
    match body with
    | Llam ids' body' => Llam (ids ++ ids') body'
    | _ => Llam ids body
    end
  end.

(** The anonymous, relevant binder annotation ([Context.anonR]). *)
Definition anonR : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** [Lrels n] = [[Lrel (n-1); ...; Lrel 0]]: the last [n] variables, in
    binding order ([Genlambda.make_args n 1]). *)
Fixpoint Lrels (n : nat) : list lambda :=
  match n with
  | 0 => []
  | S n => Lrel n :: Lrels n
  end.

(** The body of the eta-expansion of a constructor with [arity] arguments
    ([Genlambda.expand_constructor]). *)
Definition expand_body (tag arity : nat) : lambda :=
  match arity with
  | 0 => Lint tag
  | S _ => Lmakeblock tag (Lrels arity)
  end.

(** [Genlambda.expand_constructor ind tag nparams arity], without [ind]. *)
Definition expand_constructor (tag nparams arity : nat) : lambda :=
  mkLlam (repeat anonR (nparams + arity)) (expand_body tag arity).

Lemma length_Lrels n : #|Lrels n| = n.
Proof. by elim: n => //= n ->. Qed.

(** [Genlambda.decompose_Llam] *)
Definition decompose_Llam (l : lambda) : list aname * lambda :=
  match l with
  | Llam ids b => (ids, b)
  | _ => ([], l)
  end.

(** ** Induction principles for nested types *)

Lemma sconst_ind_all (P : sconst -> Prop) :
  (forall t, P (SCint t)) -> (forall t args, Forall P args -> P (SCblock t args)) ->
  (forall i, P (SCuint i)) ->
  forall c, P c.
Proof.
move=> Hi Hb Hu; fix IH 1 => -[t|t args|i]; first exact: Hi; last exact: Hu.
apply: Hb.
exact: ((fix F l : Forall P l :=
           match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
Qed.

Lemma lambda_ind_all (P : lambda -> Prop) :
  (forall n, P (Lrel n)) ->
  (forall ids b, P b -> P (Llam ids b)) ->
  (forall f args, P f -> Forall P args -> P (Lapp f args)) ->
  (forall tag, P (Lint tag)) ->
  (forall tag args, Forall P args -> P (Lmakeblock tag args)) ->
  (forall ci pt sc brs, P pt -> P sc -> Forall P (constant_branches brs) ->
     Forall (fun p => P p.2) (nonconstant_branches brs) -> P (Lcase ci pt sc brs)) ->
  (forall s, P (Lsort s)) ->
  (forall ind u, P (Lind ind u)) ->
  (forall d c, P d -> P c -> P (Lprod d c)) ->
  (forall na d b, P d -> P b -> P (Llet na d b)) ->
  (forall c, P (Lval c)) ->
  (forall init defs, Forall (fun d => P (lf_type d) /\ P (lf_body d)) defs -> P (Lfix init defs)) ->
  (forall p c, P c -> P (Lproj p c)) ->
  (forall init defs, Forall (fun d => P d.1 /\ P d.2) defs -> P (Lcofix init defs)) ->
  (forall kn u, P (Lconst kn u)) ->
  (forall i, P (Luint i)) ->
  (forall kn op args, Forall P args -> P (Lprim kn op args)) ->
  (forall args def, Forall P args -> P def -> P (Lparray args def)) ->
  (forall kn u op args, Forall P args -> P (Lcamlprim kn u op args)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase Hsort Hind Hprod Hlet Hval Hfix Hproj Hcofix Hconst Huint Hprim
  Hparr Hcaml.
fix IH 1 => -[n|ids b|f args|tag|tag args|ci pt sc [cs bs]|s|ind u|d c|na d b|c|init defs|p c|init defs|kn u
             |i|kn op args|args def|kn u op args].
- exact: Hrel.
- exact: Hlam (IH b).
- apply: Happ (IH f) _.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- exact: Hint.
- apply: Hmb.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcase (IH pt) (IH sc) _ _.
  + exact: ((fix F l : Forall P l :=
               match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) cs).
  + exact: ((fix F (l : list (list aname * lambda)) : Forall (fun p => P p.2) l :=
               match l with
               | [] => Forall_nil _
               | a :: l => Forall_cons _ (IH a.2) (F l)
               end) bs).
- exact: Hsort.
- exact: Hind.
- exact: Hprod (IH d) (IH c).
- exact: Hlet (IH d) (IH b).
- exact: Hval.
- apply: Hfix.
  exact: ((fix F (l : list lfixdef) : Forall (fun d => P (lf_type d) /\ P (lf_body d)) l :=
             match l with
             | [] => Forall_nil _
             | a :: l => Forall_cons _ (conj (IH (lf_type a)) (IH (lf_body a))) (F l)
             end) defs).
- exact: Hproj (IH c).
- apply: Hcofix.
  exact: ((fix F (l : list (lambda * lambda)) : Forall (fun d => P d.1 /\ P d.2) l :=
             match l with
             | [] => Forall_nil _
             | a :: l => Forall_cons _ (conj (IH a.1) (IH a.2)) (F l)
             end) defs).
- exact: Hconst.
- exact: Huint.
- apply: Hprim.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hparr (IH def).
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcaml.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
Qed.

(** [lambda_ind_all], with also a hypothesis on the body under the
    abstraction of each function of a block ([decompose_Llam]). *)
Lemma lambda_ind_decompose (P : lambda -> Prop) :
  (forall n, P (Lrel n)) ->
  (forall ids b, P b -> P (Llam ids b)) ->
  (forall f args, P f -> Forall P args -> P (Lapp f args)) ->
  (forall tag, P (Lint tag)) ->
  (forall tag args, Forall P args -> P (Lmakeblock tag args)) ->
  (forall ci pt sc brs, P pt -> P sc -> Forall P (constant_branches brs) ->
     Forall (fun p => P p.2) (nonconstant_branches brs) -> P (Lcase ci pt sc brs)) ->
  (forall s, P (Lsort s)) ->
  (forall ind u, P (Lind ind u)) ->
  (forall d c, P d -> P c -> P (Lprod d c)) ->
  (forall na d b, P d -> P b -> P (Llet na d b)) ->
  (forall c, P (Lval c)) ->
  (forall init defs,
     Forall (fun d => P (lf_type d) /\ P (lf_body d) /\ P (snd (decompose_Llam (lf_body d)))) defs ->
     P (Lfix init defs)) ->
  (forall p c, P c -> P (Lproj p c)) ->
  (forall init defs,
     Forall (fun d => P d.1 /\ P d.2 /\ P (snd (decompose_Llam d.2))) defs ->
     P (Lcofix init defs)) ->
  (forall kn u, P (Lconst kn u)) ->
  (forall i, P (Luint i)) ->
  (forall kn op args, Forall P args -> P (Lprim kn op args)) ->
  (forall args def, Forall P args -> P def -> P (Lparray args def)) ->
  (forall kn u op args, Forall P args -> P (Lcamlprim kn u op args)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase Hsort Hind Hprod Hlet Hval Hfix Hproj Hcofix Hconst Huint Hprim
  Hparr Hcaml.
fix IH 1 => -[n|ids b|f args|tag|tag args|ci pt sc [cs bs]|s|ind u|d c|na d b|c|init defs|p c|init defs|kn u
             |i|kn op args|args def|kn u op args].
- exact: Hrel.
- exact: Hlam (IH b).
- apply: Happ (IH f) _.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- exact: Hint.
- apply: Hmb.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcase (IH pt) (IH sc) _ _.
  + exact: ((fix F l : Forall P l :=
               match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) cs).
  + exact: ((fix F (l : list (list aname * lambda)) : Forall (fun p => P p.2) l :=
               match l with
               | [] => Forall_nil _
               | a :: l => Forall_cons _ (IH a.2) (F l)
               end) bs).
- exact: Hsort.
- exact: Hind.
- exact: Hprod (IH d) (IH c).
- exact: Hlet (IH d) (IH b).
- exact: Hval.
- apply: Hfix.
  (* the body of a function is compiled under its abstraction: the
     hypothesis is also given for the body of [Llam] *)
  exact: ((fix F (l : list lfixdef) : Forall (fun d => P (lf_type d) /\ P (lf_body d) /\
                                         P (snd (decompose_Llam (lf_body d)))) l :=
             match l with
             | [] => Forall_nil _
             | a :: l =>
                 Forall_cons _
                   (conj (IH (lf_type a))
                      (conj (IH (lf_body a))
                         (match lf_body a as t return lf_body a = t -> P (snd (decompose_Llam t)) with
                          | Llam _ b => fun _ => IH b
                          | _ => fun E => eq_rect _ P (IH (lf_body a)) _ E
                          end erefl)))
                   (F l)
             end) defs).
- exact: Hproj (IH c).
- apply: Hcofix.
  exact: ((fix F (l : list (lambda * lambda)) : Forall (fun d => P d.1 /\ P d.2 /\
                                         P (snd (decompose_Llam d.2))) l :=
             match l with
             | [] => Forall_nil _
             | a :: l =>
                 Forall_cons _
                   (conj (IH a.1)
                      (conj (IH a.2)
                         (match a.2 as t return a.2 = t -> P (snd (decompose_Llam t)) with
                          | Llam _ b => fun _ => IH b
                          | _ => fun E => eq_rect _ P (IH a.2) _ E
                          end erefl)))
                   (F l)
             end) defs).
- exact: Hconst.
- exact: Huint.
- apply: Hprim.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hparr (IH def).
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcaml.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
Qed.

(** [lam_exlift (el_liftn n (el_shft k el_id))] ([Genlambda.lam_lift k]
    for [n = 0]): adds [k] to the variables [>= n]. Like every OCaml
    function built on [map_lam_with_binders], it rebuilds abstractions and
    applications with [mkLlam] and [mkLapp]. *)
Fixpoint lift_lam (k n : nat) (l : lambda) : lambda :=
  match l with
  | Lrel i => if n <=? i then Lrel (k + i) else Lrel i
  | Llam ids b => mkLlam ids (lift_lam k (#|ids| + n) b)
  | Lapp f args => mkLapp (lift_lam k n f) (map (lift_lam k n) args)
  | Lmakeblock tag args => Lmakeblock tag (map (lift_lam k n) args)
  | Lcase ci pt sc (mk_lam_branches cs bs) =>
      Lcase ci (lift_lam k n pt) (lift_lam k n sc)
        (mk_lam_branches (map (lift_lam k n) cs)
           (map (fun '(ids, b) => (ids, lift_lam k (#|ids| + n) b)) bs))
  | Lprod d c => Lprod (lift_lam k n d) (lift_lam k n c)
  | Llet na d b => Llet na (lift_lam k n d) (lift_lam k (S n) b)
  | Lfix init defs =>
      Lfix init (map (fun '(mk_lfixdef r ty bd) =>
                        mk_lfixdef r (lift_lam k n ty) (lift_lam k (#|defs| + n) bd)) defs)
  | Lproj p c => Lproj p (lift_lam k n c)
  | Lcofix init defs =>
      Lcofix init (map (fun '(ty, bd) =>
                          (lift_lam k n ty, lift_lam k (#|defs| + n) bd)) defs)
  | Lprim kn op args => Lprim kn op (map (lift_lam k n) args)
  | Lparray args def => Lparray (map (lift_lam k n) args) (lift_lam k n def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map (lift_lam k n) args)
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => l
  end.

(** Plain de Bruijn lifting of lambda code: adds [n] to the variables
    [>= k], and rebuilds nothing. It is what [Vars.lift n] on the source
    term amounts to on its code ([LiftL.lot_lift]); [lift_lam] also merges
    abstractions and applications. *)
Fixpoint liftL (n k : nat) (l : lambda) : lambda :=
  match l with
  | Lrel i => Lrel (if i <? k then i else i + n)
  | Llam ids b => Llam ids (liftL n (k + #|ids|) b)
  | Lapp f args => Lapp (liftL n k f) (map (liftL n k) args)
  | Lint tag => Lint tag
  | Lmakeblock tag args => Lmakeblock tag (map (liftL n k) args)
  | Lcase ci pt sc brs =>
    Lcase ci (liftL n k pt) (liftL n k sc)
      (mk_lam_branches (map (liftL n k) (constant_branches brs))
         (map (fun '(ids, b) => (ids, liftL n (k + #|ids|) b)) (nonconstant_branches brs)))
  | Lsort s => Lsort s
  | Lind ind u => Lind ind u
  | Lprod d c => Lprod (liftL n k d) (liftL n k c)
  | Llet na d b => Llet na (liftL n k d) (liftL n (S k) b)
  | Lval c => Lval c
  | Lfix init defs =>
    Lfix init (map (fun '(mk_lfixdef r ty bd) =>
                      mk_lfixdef r (liftL n k ty) (liftL n (k + #|defs|) bd)) defs)
  | Lproj p c => Lproj p (liftL n k c)
  | Lcofix init defs =>
    Lcofix init (map (fun '(ty, bd) => (liftL n k ty, liftL n (k + #|defs|) bd)) defs)
  | Lconst kn u => Lconst kn u
  | Luint i => Luint i
  | Lprim kn op args => Lprim kn op (map (liftL n k) args)
  | Lparray args def => Lparray (map (liftL n k) args) (liftL n k def)
  | Lcamlprim kn u op args => Lcamlprim kn u op (map (liftL n k) args)
  end.

(** ** Compiled bodies of global constants

    [Vmemitcodes.body_code], as the model sees it: the code of a defined
    constant ([BCdefined]: the mask of its used parameters and the lambda
    term its bytecode was compiled from), an alias ([BCalias], the
    constant whose body is the constant [kn]), or an accumulator
    ([BCconstant]: axioms, opaque constants, and constants left
    uncompiled, [BCuncompiled], which the linker treats alike,
    [Vmsymtable.slot_for_getglobal]). A [ctable] is the [const_body_code]
    field of every constant of the environment.

    [BCdefined_poly nu mask code] is a defined constant whose universe
    context has [nu > 0] universes: [Vmbytegen.compile] compiles [code]
    in the [Bound nu] mode, to a closure of arity one more than the
    abstraction of [code] whose first parameter is the universe instance
    ([full_arity]). Upstream has one [BCdefined] for both, the mode being
    in the compiled code; the model records it here, its code being the
    lambda term. *)
Inductive body_code :=
| BCdefined (mask : list bool) (code : lambda)
| BCalias (kn : kername)
| BCconstant
| BCdefined_poly (nu : nat) (mask : list bool) (code : lambda).

Definition ctable := kername -> option body_code.

(** The universe-polymorphic constants of [G] have at most [2 ^ 62]
    universe variables: the instance of such a constant is an OCaml
    array, indexed by OCaml [int]s ([Ctable.ccode_univs_bounded]
    gives it for the table of an environment). A class, so that the
    sections and lemmas assuming it pass it on implicitly. *)
Definition ctable_univs_bounded (G : ctable) : Prop :=
  forall kn nu m b, G kn = Some (BCdefined_poly nu m b) -> (Z.of_nat nu <= 2 ^ 62)%Z.
Existing Class ctable_univs_bounded.

(** ** Free variables and the mask of unused parameters *)

(** [k] (0-based) occurs free in [l]: [k + 1] is in [Genlambda.free_rels l]. *)
Fixpoint occurs (k : nat) (l : lambda) : bool :=
  match l with
  | Lrel i => i =? k
  | Llam ids b => occurs (#|ids| + k) b
  | Lapp f args => occurs k f || existsb (occurs k) args
  | Lmakeblock _ args => existsb (occurs k) args
  | Lcase _ pt sc (mk_lam_branches cs bs) =>
      occurs k pt || occurs k sc || existsb (occurs k) cs ||
      existsb (fun '(ids, b) => occurs (#|ids| + k) b) bs
  | Lprod d c => occurs k d || occurs k c
  | Llet _ d b => occurs k d || occurs (S k) b
  | Lfix _ defs =>
      existsb (fun d => occurs k (lf_type d) || occurs (#|defs| + k) (lf_body d)) defs
  | Lproj _ c => occurs k c
  | Lcofix _ defs =>
      existsb (fun '(ty, bd) => occurs k ty || occurs (#|defs| + k) bd) defs
  | Lprim _ _ args => existsb (occurs k) args
  | Lparray args def => existsb (occurs k) args || occurs k def
  | Lcamlprim _ _ _ args => existsb (occurs k) args
  | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ | Luint _ => false
  end.

(** [Vmbytegen.skip_suffix]: drops the trailing [true]s. *)
Fixpoint skip_suffix_aux (l : list bool) : option (list bool) :=
  match l with
  | [] => None
  | b :: l =>
    match skip_suffix_aux l with
    | None => if b then None else Some [b]
    | Some l => Some (b :: l)
    end
  end.

Definition skip_suffix (l : list bool) : list bool :=
  match skip_suffix_aux l with None => [] | Some l => l end.

(** The mask of [Vmbytegen.compile] (vmbytegen.ml:922-930): the parameter
    [i] (0-based, outermost first) of the code [lam] of a constant body is
    used when its variable, [arity - i - 1] (0-based) in the body under the
    abstraction ([decompose_Llam]), occurs free there. *)
Definition body_mask (lam : lambda) : list bool :=
  let '(params, body) := decompose_Llam lam in
  let arity := #|params| in
  skip_suffix (map (fun i => occurs (arity - i - 1) body) (seq 0 arity)).

(** Whether the argument [i] of an application of a constant of mask
    [mask] is kept ([Genlambda.lambda_of_app]: positions past the mask are
    kept). *)
Definition mask_keep (mask : list bool) (i : nat) : bool := nth i mask true.

Lemma mask_keep_nil i : mask_keep [] i = true.
Proof. by case: i. Qed.
