(** * L1: the lambda IR

    A Rocq model of the subset of [Genlambda.node] (rocq/kernel/genlambda.ml)
    needed so far: variables, n-ary abstraction, n-ary application,
    constructors (constant constructors as immediate integers, non-constant
    ones as blocks), match on constructors (with the code of its return
    type), sorts, inductive types and products.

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
    - [Lsort] and [Lind] carry PCUIC's [sort] and [inductive]; [Lind] has no
      universe instance: only inductive types with an empty instance are
      translated (Translate.v), for which [vmbytegen.ml] emits the closed
      constant [Const_ind] (the universe-polymorphic case passes the
      instance as an argument, not modelled).
    - [Lval] (pre-built constant blocks, [Vmlambda.as_value]) is not modelled:
      a fully applied constructor whose arguments are all values is kept as
      [Lmakeblock]. This is an optimisation of the VM (sharing of constant
      blocks) and is observationally the same block. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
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
| Lind (ind : inductive)
    (** an inductive type (empty universe instance) *)
| Lprod (dom codom : lambda)
    (** a product; as in genlambda, [codom] is the abstraction
        [Llam [na] B] of the codomain [B] (built without merging) *)
.

Abbreviation lam_branches := (lam_branches_gen lambda).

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
