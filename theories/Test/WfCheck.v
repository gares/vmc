(** * Rocq's kernel accepts the environments of the tests

    The theorems of TopApplicable.v and TypesApplicable.v assume [wf Σ]. If
    this hypothesis were false they would say nothing, which happens easily:
    the environment that MetaRocq quotes is not always well formed
    (SetUniv.v). [wf Σ] is not proved (MetaRocq takes the guard condition as
    an axiom), but Rocq can be asked: [check_env] declares again, one by
    one, all the declarations of an environment, as they are in it, and
    fails if the kernel rejects one.
    - Each declaration gets a new name, and refers to the new names of the
      previous ones.
    - Universes: the levels that the environment declares become the fresh
      universe [u]; a level that it does not declare becomes one that does
      not exist, and is rejected. At the end the kernel must have added no
      constraint on [u]. At most one level besides [Set], and no constraint,
      are supported: this is enough for the four environments.
    - Nothing is template polymorphic, as in MetaRocq.
    - An inductive type is quoted back, and must be the one of the
      environment: so the data that the kernel computes (sort, elimination,
      indices, constructors) are right there too.
    - A constant without a body (an axiom or an opaque constant) only has its
      type checked.

    This is a test, not a proof of [wf Σ]: it trusts the quoting of MetaRocq
    and the agreement of its typing rules with those of the kernel. The last
    part shows that the environments of [Fix] and [FourColor] are rejected
    as they are quoted, without [SetUniv.set_levels]. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import All ReflectAst.
From MetaRocq.Utils Require Import utils.
From VMC.Test Require Import SetUniv TopApplicable.
From VMC.Test Require TypesApplicable.
From Stdlib Require Import List ssreflect.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations MonadNotation.

(** The body of the constants without a body. No theorem uses it. *)
Axiom any : forall T : Set, T.
MetaRocq Quote Definition any_t := any.

Universe u.
MetaRocq Quote Definition type_u := Type@{u}.
Definition lu : Level.t := Eval vm_compute in
  match type_u with
  | tSort (sType v) => match LevelExprSet.elements v with [(l, _)] => l | _ => Level.lzero end
  | _ => Level.lzero
  end.

(** ** New names *)

Section Rename.
Variable tbl : list (kername * kername).

Definition rk (k : kername) : kername :=
  match List.find (fun e => eqb e.1 k) tbl with Some e => e.2 | None => k end.
Definition ri (i : inductive) : inductive := mkInd (rk (inductive_mind i)) (inductive_ind i).

Fixpoint ren (t : term) : term :=
  match t with
  | tConst k i => tConst (rk k) i
  | tInd i v => tInd (ri i) v
  | tConstruct i n v => tConstruct (ri i) n v
  | tEvar ev args => tEvar ev (List.map ren args)
  | tCast c k t => tCast (ren c) k (ren t)
  | tProd na A B => tProd na (ren A) (ren B)
  | tLambda na A b => tLambda na (ren A) (ren b)
  | tLetIn na b A t => tLetIn na (ren b) (ren A) (ren t)
  | tApp f args => tApp (ren f) (List.map ren args)
  | tCase ci p c brs =>
      tCase (mk_case_info (ri (ci_ind ci)) (ci_npar ci) (ci_relevance ci))
        (map_predicate id ren ren p) (ren c) (List.map (map_branch ren) brs)
  | tProj p c => tProj (mkProjection (ri (proj_ind p)) (proj_npars p) (proj_arg p)) (ren c)
  | tFix mfix i => tFix (List.map (map_def ren ren) mfix) i
  | tCoFix mfix i => tCoFix (List.map (map_def ren ren) mfix) i
  | tArray v arr d ty => tArray v (List.map ren arr) (ren d) (ren ty)
  | tRel _ | tVar _ | tSort _ | tInt _ | tFloat _ | tString _ => t
  end.

(** The types and the constructors get the suffix [s]. *)
Definition ren_body (s : string) (b : one_inductive_body) : one_inductive_body :=
  let b := map_one_inductive_body 0 0 (fun _ => ren) b in
  {| ind_name := (ind_name b ++ s)%bs; ind_indices := ind_indices b; ind_sort := ind_sort b;
     ind_type := ind_type b; ind_kelim := ind_kelim b;
     ind_ctors := List.map (fun c =>
       {| cstr_name := (cstr_name c ++ s)%bs; cstr_args := cstr_args c; cstr_indices := cstr_indices c;
          cstr_type := cstr_type c; cstr_arity := cstr_arity c |}) (ind_ctors b);
     ind_projs := ind_projs b; ind_relevance := ind_relevance b |}.

Definition ren_mind (s : string) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m;
     ind_params := map_context ren (ind_params m);
     ind_bodies := List.map (ren_body s) (ind_bodies m);
     ind_universes := ind_universes m; ind_variance := ind_variance m |}.
End Rename.

(** ** Comparing two inductive types

    By their printed form: the equality test of MetaRocq does not compute on
    universes. The kernel writes [max(Set, Set+1)] as [Set+1]: [norm_univ]
    does the same. *)

Definition norm_univ (v : Universe.t) : Universe.t :=
  let es := LevelExprSet.elements v in
  match List.filter (fun e : LevelExpr.t =>
          negb (existsb (fun e' : LevelExpr.t => eqb e'.1 e.1 && Nat.ltb e.2 e'.2) es)) es with
  | [] => v
  | e :: es => Universe.from_kernel_repr e es
  end.

Definition print_decl (d : context_decl) : string :=
  ((if decl_body d is Some b then string_of_term b else "_") ++ " : " ++ string_of_term (decl_type d))%bs.

Definition view_body (b : one_inductive_body) :=
  ((ind_name b, string_of_term (ind_type b), string_of_sort (ind_sort b)),
   (List.map print_decl (ind_indices b), ind_kelim b, ind_relevance b),
   List.map (fun c => ((cstr_name c, string_of_term (cstr_type c), cstr_arity c),
     List.map print_decl (cstr_args c), List.map string_of_term (cstr_indices c))) (ind_ctors b),
   List.map (fun p => (proj_name p, string_of_term (proj_type p), proj_relevance p)) (ind_projs b)).

Definition view (d : global_decl) :=
  if map_decl_sorts norm_univ d is InductiveDecl m then
    Some (ind_finite m, ind_npars m, List.map print_decl (ind_params m), List.map view_body (ind_bodies m))
  else None.

(** ** The environment to declare *)

Definition is_set (l : Level.t) : bool := eqb l Level.lzero.

Definition supported (Σ : global_env) : bool :=
  Nat.leb (List.length (List.filter (fun l => negb (is_set l)) (LevelSet.elements (universes Σ).1))) 1
  && UnivConstraintSet.is_empty (universes Σ).2.

(** The new name of a level: [f l], or a level that does not exist if the
    environment does not declare [l]. *)
Definition new_level (f : Level.t -> Level.t) (Σ : global_env) (l : Level.t) : Level.t :=
  if is_set l then l
  else if LevelSet.mem l (universes Σ).1 then f l else Level.level "undeclared.0"%bs.

(** The declarations [ds], the oldest first, with their names in the module
    [mp]: the [i]-th one gets the suffix [__i]. *)
Fixpoint rename_all (mp : modpath) (tbl : list (kername * kername)) (i : nat)
    (ds : list (kername * global_decl)) : list (kername * global_decl) :=
  match ds with
  | [] => []
  | (k, d) :: ds =>
      let s := ("__" ++ string_of_nat i)%bs in
      let (id, d) :=
        match d with
        | ConstantDecl c => ((k.2 ++ s)%bs, ConstantDecl (map_constant_body (ren tbl) c))
        | InductiveDecl m =>
            let m := ren_mind tbl s m in
            (match ind_bodies m with b :: _ => ind_name b | [] => s end, InductiveDecl m)
        end in
      ((mp, id), d) :: rename_all mp ((k, (mp, id)) :: tbl) (S i) ds
  end.

Definition renamed (f : Level.t -> Level.t) (mp : modpath) (Σ : global_env) : list (kername * global_decl) :=
  rename_all mp [] 0
    (List.rev (List.map (fun d => (d.1, map_decl_sorts (map_univ (new_level f Σ)) d.2)) (declarations Σ))).

(** The level that the environment declares becomes [u]. *)
Definition to_declare := renamed (fun _ => lu).

(** ** The declarations, one by one *)

Definition entry_of (m : mutual_inductive_body) : mutual_inductive_entry :=
  let e := mind_body_to_entry m in
  {| mind_entry_record :=
       if existsb (fun b => negb (Nat.eqb (List.length (ind_projs b)) 0)) (ind_bodies m)
       then Some (Some "r"%bs) else None;
     mind_entry_finite := mind_entry_finite e; mind_entry_params := mind_entry_params e;
     mind_entry_inds := mind_entry_inds e; mind_entry_universes := mind_entry_universes e;
     mind_entry_template := false; mind_entry_variance := mind_entry_variance e;
     mind_entry_private := None |}.

Fixpoint declare_all (ds : list (kername * global_decl)) : TemplateMonad unit :=
  match ds with
  | [] => ret tt
  | (k, ConstantDecl c) :: ds =>
      let b := if cst_body c is Some b then b else tApp any_t [cst_type c] in
      tmMkDefinition k.2 (tCast b Cast (cst_type c)) ;; declare_all ds
  | (k, InductiveDecl m) :: ds => tmMkInductive false (entry_of m) ;; declare_all ds
  end.

(** The inductive types as the kernel has them, quoted back. *)
Fixpoint quote_back (ds : list (kername * global_decl)) : TemplateMonad (list mutual_inductive_body) :=
  match ds with
  | [] => ret []
  | (k, ConstantDecl _) :: ds => quote_back ds
  | (k, InductiveDecl _) :: ds => m <- tmQuoteInductive k ;; ms <- quote_back ds ;; ret (m :: ms)
  end.

Definition has_u : Type@{u+1} := Type@{u}.

Definition declare_env (ds : list (kername * global_decl)) : TemplateMonad unit :=
  declare_all ds ;;
  ms <- quote_back ds ;; tmDefinition "back"%bs ms ;;
  q <- tmQuoteRec has_u ;; ctx <- tmEval all (UnivConstraintSet.elements (universes q.1).2) ;;
  tmDefinition "ctx"%bs ctx ;; ret tt.

(** What remains to be checked after [declare_env]: the inductive types are
    the same, and the only constraint on [u] is [Set < u], which it had at
    its declaration. *)
Definition check (Σ : global_env) (ds : list (kername * global_decl))
    (back : list mutual_inductive_body) (ctx : list UnivConstraint.t) : bool :=
  supported Σ
  && eqb (List.map (fun m => view (InductiveDecl m)) back)
       (flat_map (fun d => if d.2 is InductiveDecl _ then [view d.2] else []) ds)
  && Nat.eqb (List.length ctx) 0.

(** ** The four environments *)

Module Ring.
Definition Σ := Eval vm_compute in TopApplicable.Ring.ring_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back ctx = true. Proof. by vm_compute. Qed.
End Ring.

Module Fix.
Definition Σ := Eval vm_compute in set_levels TopApplicable.Fix.fg_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back ctx = true. Proof. by vm_compute. Qed.
End Fix.

Module FourColor.
Definition Σ := Eval vm_compute in set_levels TopApplicable.FourColor.cf_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back ctx = true. Proof. by vm_compute. Qed.
End FourColor.

(** The one of the two types with variables, as it is quoted: [T2] has the
    level that it declares. *)
Module Types.
Definition Σ := Eval vm_compute in TypesApplicable.types_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back ctx = true. Proof. by vm_compute. Qed.
End Types.

(** ** As quoted, two of them are rejected

    Here the levels keep their names, and so the constraints that they have
    in Rocq. *)

Module FixQuoted.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in renamed id mp TopApplicable.Fix.fg_q.1.
(* a level is used but not declared *)
Fail MetaRocq Run (declare_env ds).
End FixQuoted.

Module FourColorQuoted.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in renamed id mp TopApplicable.FourColor.cf_q.1.
(* the same *)
Fail MetaRocq Run (declare_env ds).
End FourColorQuoted.
