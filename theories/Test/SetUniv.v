(** * The universes of a quoted program that computes on data in [Set]

    The environment that MetaRocq quotes for a program that uses
    template-polymorphic types or records of types is not well formed, so a
    theorem that assumes [wf Σ] says nothing about it:
    - [list] is template polymorphic in Rocq: [list nat] is in [Set],
      although the parameter of [list] has a universe level of its own.
      MetaRocq has monomorphic types instead: there, [list nat] is in that
      level, which is above [Set]. In the Four Color Theorem the record
      [config] is in [Set] and has a field of type [list nat]; the functions
      on [list A] lack the constraint that [A] is below that level;
    - the quoted environment does not declare some of the levels that occur
      only in the declaration of an inductive type: those of [prod], or of
      MathComp's [eqType].

    [set_levels] replaces all the universe levels of an environment by
    [Set], except those of the inductive types that have a field which is a
    type: these stay above [Set], and are declared. This is the right
    environment for a program whose data are all in [Set], as if it were
    written with [Set] for [Type]. It changes sorts only: the compiled code
    is the same. That the result is well formed is not proved: it is the
    hypothesis [wf Σ]. WfCheck.v tests it with Rocq's kernel. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From Stdlib Require Import List.
Import ListNotations.

Definition map_univ (f : Level.t -> Level.t) (u : Universe.t) : Universe.t :=
  match List.map (fun e : LevelExpr.t => (f e.1, e.2)) (LevelExprSet.elements u) with
  | [] => u
  | e :: es => Universe.from_kernel_repr e es
  end.

Section Map.
Variable g : Universe.t -> Universe.t.

Definition map_sort (s : sort) : sort := Sort.map g s.

(** Without universe polymorphism: the instances are empty. *)
Fixpoint map_sorts (t : term) : term :=
  match t with
  | tSort s => tSort (map_sort s)
  | tEvar ev args => tEvar ev (List.map map_sorts args)
  | tCast c k t => tCast (map_sorts c) k (map_sorts t)
  | tProd na A B => tProd na (map_sorts A) (map_sorts B)
  | tLambda na A b => tLambda na (map_sorts A) (map_sorts b)
  | tLetIn na b A t => tLetIn na (map_sorts b) (map_sorts A) (map_sorts t)
  | tApp u v => tApp (map_sorts u) (List.map map_sorts v)
  | tCase ci p c brs =>
      tCase ci (map_predicate id map_sorts map_sorts p) (map_sorts c)
        (List.map (map_branch map_sorts) brs)
  | tProj p c => tProj p (map_sorts c)
  | tFix mfix i => tFix (List.map (map_def map_sorts map_sorts) mfix) i
  | tCoFix mfix i => tCoFix (List.map (map_def map_sorts map_sorts) mfix) i
  | tArray u arr d ty => tArray (g u) (List.map map_sorts arr) (map_sorts d) (map_sorts ty)
  | tRel _ | tVar _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tInt _ | tFloat _ | tString _ => t
  end.

Definition map_body_sorts (b : one_inductive_body) : one_inductive_body :=
  let b := map_one_inductive_body 0 0 (fun _ => map_sorts) b in
  {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := map_sort (ind_sort b);
     ind_type := ind_type b; ind_kelim := ind_kelim b; ind_ctors := ind_ctors b;
     ind_projs := ind_projs b; ind_relevance := ind_relevance b |}.

Definition map_decl_sorts (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl (map_constant_body map_sorts c)
  | InductiveDecl m => InductiveDecl
      {| ind_finite := ind_finite m; ind_npars := ind_npars m;
         ind_params := map_context map_sorts (ind_params m);
         ind_bodies := List.map map_body_sorts (ind_bodies m);
         ind_universes := ind_universes m; ind_variance := ind_variance m |}
  end.

End Map.

(** Is [t] a type of types, [A1 -> ... -> Type]? *)
Fixpoint is_arity (t : term) : bool :=
  match t with
  | tSort (sType _) => true
  | tProd _ _ B => is_arity B
  | _ => false
  end.

(** The sorts, when they are a level, of the inductive types with such a
    field. An algebraic sort [max(u, v+1)] needs nothing: it stays above
    [Set] when [u] and [v] are replaced. *)
Definition levels_above (Σ : global_env) : list Level.t :=
  let of_body b :=
    if existsb (fun c => existsb (fun d => is_arity (decl_type d)) (cstr_args c)) (ind_ctors b) then
      match ind_sort b with
      | sType u => match LevelExprSet.elements u with [(Level.level s, 0)] => [Level.level s] | _ => [] end
      | _ => []
      end
    else [] in
  flat_map (fun d => match d.2 with InductiveDecl m => flat_map of_body (ind_bodies m) | _ => [] end)
    (declarations Σ).

(** Every constraint between the remaining levels is gone with the levels:
    the set of constraints is empty. *)
Definition set_levels (Σ : global_env) : global_env :=
  let above := levels_above Σ in
  let f l := if existsb (eqb l) above then l else Level.lzero in
  {| universes := (List.fold_right LevelSet.add (LevelSet.singleton Level.lzero) above,
                   UnivConstraintSet.empty);
     declarations := List.map (fun d => (d.1, map_decl_sorts (map_univ f) d.2)) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

(** Rocq declares [array@{u}] and its operations with a named universe
    variable, and MetaRocq quotes the name, but its [primitive_invariants
    primArray] compares the universe context of [array] with
    [array_uctx = ([nAnon], ∅)] by equality: in the quoted environment no
    array literal is typable ([type_Prim]). The names of the variables of a
    universe context have no meaning. [anon_univs ks] replaces them by
    [nAnon] in the constants [ks], and changes nothing else. *)
Definition anon_univs (ks : list kername) (Σ : global_env) : global_env :=
  let anon (c : constant_body) :=
    match cst_universes c with
    | Polymorphic_ctx (ns, cs) =>
        {| cst_type := cst_type c; cst_body := cst_body c;
           cst_universes := Polymorphic_ctx (List.map (fun _ => nAnon) ns, cs);
           cst_relevance := cst_relevance c |}
    | Monomorphic_ctx => c
    end in
  {| universes := universes Σ;
     declarations := List.map (fun d =>
       match d.2 with
       | ConstantDecl c => if existsb (eqb d.1) ks then (d.1, ConstantDecl (anon c)) else d
       | InductiveDecl _ => d
       end) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.
