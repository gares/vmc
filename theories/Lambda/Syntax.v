(** * L1: the lambda IR

    A Rocq model of the subset of [Genlambda.node] (rocq/kernel/genlambda.ml)
    needed so far: variables, n-ary abstraction, n-ary application,
    constructors (constant constructors as immediate integers, non-constant
    ones as blocks), match on constructors (with the code of its return
    type), sorts, inductive types, products, local definitions and
    pre-built constant values.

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
    - [Llet] carries an [aname] for genlambda's [Name.t binder_annot]; the
      translation (Translate.v) never produces it: it comes from
      [Genlambda.simplify] (Optimize.v), which turns the beta-redexes whose
      argument cannot be substituted into [Llet].
    - [Lval] carries a structured constant [sconst] for genlambda's ['v]
      ([Vmlambda.lval], the hash and the OCaml value of a pre-built
      block). The constant is a tree of constant constructors ([SCint]) and
      blocks ([SCblock]) with logical tags, as [Lint] and [Lmakeblock]: for
      a tag above [last_non_constant_constructor_tag] [Vmlambda.as_value]
      nests the block (tag 245, the extra tag as field 0), which the port
      does when it encodes the constant as an L2 value ([Emit.value_of_sconst]),
      as the compiler does for [Lmakeblock] ([code_makeblock]). The hash
      (used by [Vmlambda]'s hash-consing of equal blocks) is not modelled:
      sharing is not observable on immutable blocks. *)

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

(** A structured constant ([Vmvalues.structured_values] built by
    [Vmlambda.as_value]): a constant constructor or a block of tag [tag]
    (from 1) whose fields are structured constants. *)
Inductive sconst : Type :=
| SCint (tag : nat)
| SCblock (tag : nat) (args : list sconst).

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
| Llet (na : aname) (def body : lambda)
    (** local definition: [body] binds the value of [def] as [Lrel 0] *)
| Lval (c : sconst)
    (** a pre-built constant constructor value *)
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
