(** * Rocq's kernel accepts the environments of the tests

    The theorems of TopApplicable.v, TypesApplicable.v, UnivApplicable.v
    and PolyIndApplicable.v (and SafeApplicable.v, on the same environments) assume [wf Σ]. If
    this hypothesis were false they would say nothing, which happens easily:
    the environment that MetaRocq quotes is not always well formed
    (SetUniv.v). [wf Σ] is not proved (MetaRocq takes the guard condition as
    an axiom), but Rocq can be asked: [check_env] declares again, one by
    one, all the declarations of an environment, as they are in it, and
    fails if the kernel rejects one.
    - Each declaration gets a new name, and refers to the new names of the
      previous ones.
    - Universes: the levels that the environment declares become the fresh
      universes [u], [u1]; a level that it does not declare becomes one that
      does not exist, and is rejected. At the end the kernel must have added
      no constraint on them. At most two levels besides [Set], and no
      constraint, are supported: this is enough for the six environments.
    - A polymorphic constant is declared in a section whose universes stand
      for its levels, and quoted back: it must have the same type, body and
      universe context, up to the names of the levels. Its uses at an
      instance are checked as in the kernel.
    - Nothing is template polymorphic, as in MetaRocq.
    - An inductive type is quoted back, and must be the one of the
      environment: so the data that the kernel computes (sort, elimination,
      indices, constructors) are right there too. A polymorphic inductive
      type is declared as it is, and must have the same universe context,
      up to the names of the levels, and the same variance.
    - A constant without a body (an axiom or an opaque constant) only has its
      type checked.

    This is a test, not a proof of [wf Σ]: it trusts the quoting of MetaRocq
    and the agreement of its typing rules with those of the kernel. The last
    part shows that the environments of [Fix] and [FourColor] are rejected
    as they are quoted, without [SetUniv.set_levels], and so is the one of
    [Univ] quoted from a tuple. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import All ReflectAst.
From MetaRocq.Utils Require Import utils.
From VMC.Test Require Import SetUniv TopApplicable.
From VMC.Test Require TypesApplicable UnivApplicable PolyIndApplicable ParrayApplicable ParraySound ParrayOpsSound.
From Stdlib Require Import List ssreflect.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations MonadNotation.

(** The body of the constants without a body. No theorem uses it. *)
Axiom any : forall T : Set, T.
MetaRocq Quote Definition any_t := any.

(** The levels of the sorts of the domains of [A1 -> ... -> An -> Prop]. *)
Fixpoint prod_levels (t : term) : list Level.t :=
  match t with
  | tProd _ (tSort (sType v)) B =>
      match LevelExprSet.elements v with [(l, _)] => l :: prod_levels B | _ => [] end
  | _ => []
  end.

Universes u u1.
MetaRocq Quote Definition type_us := (Type@{u} -> Type@{u1} -> Prop).
Definition lus : list Level.t := Eval vm_compute in prod_levels type_us.

(** ** New names *)

Section Rename.
Variable tbl : list (kername * kername).
(** The new universes of the instances. *)
Variable g : Universe.t -> Universe.t.

Definition rk (k : kername) : kername :=
  match List.find (fun e => eqb e.1 k) tbl with Some e => e.2 | None => k end.
Definition ri (i : inductive) : inductive := mkInd (rk (inductive_mind i)) (inductive_ind i).

Fixpoint ren (t : term) : term :=
  match t with
  | tConst k i => tConst (rk k) (List.map g i)
  | tInd i v => tInd (ri i) (List.map g v)
  | tConstruct i n v => tConstruct (ri i) n (List.map g v)
  | tEvar ev args => tEvar ev (List.map ren args)
  | tCast c k t => tCast (ren c) k (ren t)
  | tProd na A B => tProd na (ren A) (ren B)
  | tLambda na A b => tLambda na (ren A) (ren b)
  | tLetIn na b A t => tLetIn na (ren b) (ren A) (ren t)
  | tApp f args => tApp (ren f) (List.map ren args)
  | tCase ci p c brs =>
      tCase (mk_case_info (ri (ci_ind ci)) (ci_npar ci) (ci_relevance ci))
        (map_predicate (List.map g) ren ren p) (ren c) (List.map (map_branch ren) brs)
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

Definition levels (Σ : global_env) : list Level.t :=
  List.filter (fun l => negb (is_set l)) (LevelSet.elements (universes Σ).1).

Definition supported (Σ : global_env) : bool :=
  Nat.leb (List.length (levels Σ)) (List.length lus) && UnivConstraintSet.is_empty (universes Σ).2.

Definition undeclared : Level.t := Level.level "undeclared.0"%bs.

(** The new name of a level: [f l], or a level that does not exist if the
    environment does not declare [l]. The variables of the polymorphic
    constants stay. *)
Definition new_level (f : Level.t -> Level.t) (Σ : global_env) (l : Level.t) : Level.t :=
  match l with
  | Level.lzero | Level.lvar _ => l
  | Level.level _ => if LevelSet.mem l (universes Σ).1 then f l else undeclared
  end.

(** The declarations [ds], the oldest first, with their names in the module
    [mp]: the [i]-th one gets the suffix [__i]. *)
Fixpoint rename_all (g : Universe.t -> Universe.t) (mp : modpath) (tbl : list (kername * kername)) (i : nat)
    (ds : list (kername * global_decl)) : list (kername * global_decl) :=
  match ds with
  | [] => []
  | (k, d) :: ds =>
      let s := ("__" ++ string_of_nat i)%bs in
      let (id, d) :=
        match d with
        | ConstantDecl c => ((k.2 ++ s)%bs, ConstantDecl (map_constant_body (ren tbl g) c))
        | InductiveDecl m =>
            let m := ren_mind tbl g s m in
            (match ind_bodies m with b :: _ => ind_name b | [] => s end, InductiveDecl m)
        end in
      ((mp, id), d) :: rename_all g mp ((k, (mp, id)) :: tbl) (S i) ds
  end.

Definition renamed (f : Level.t -> Level.t) (mp : modpath) (Σ : global_env) : list (kername * global_decl) :=
  let g := map_univ (new_level f Σ) in
  rename_all g mp [] 0 (List.rev (List.map (fun d => (d.1, map_decl_sorts g d.2)) (declarations Σ))).

Fixpoint index (l : Level.t) (ls : list Level.t) : option nat :=
  match ls with
  | [] => None
  | l' :: ls => if eqb l l' then Some 0 else option_map S (index l ls)
  end.

(** The [i]-th level that the environment declares becomes the [i]-th of
    [lus]. *)
Definition to_declare (mp : modpath) (Σ : global_env) :=
  renamed (fun l => if index l (levels Σ) is Some i then nth i lus undeclared else undeclared) mp Σ.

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
      if cst_universes c is Polymorphic_ctx _ then tmFail ("polymorphic: " ++ k.2)%bs else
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

Definition has_u : Type@{max(u+1, u1+1)} := Type@{u} -> Type@{u1}.

(** ** Polymorphic constants

    MetaRocq declares a polymorphic constant only inside a section whose
    polymorphic universes [u0 ... un] stand for the levels of the constant.
    [declare_poly ds i ls] declares the [i]-th declaration with the
    variable [Level.lvar j] replaced by the [j]-th level of [ls], the names
    of the universes of the section; closing the section makes it
    polymorphic again. It uses the commands of MetaRocq's extractable monad,
    which take a quoted type, and are run by a term without universes: the
    constant then has the levels of the section and no other, and its
    declared type, even an algebraic sort. *)

Definition poly_size (d : global_decl) : option nat :=
  match d with
  | ConstantDecl {| cst_universes := Polymorphic_ctx (ns, _) |} => Some (List.length ns)
  | _ => None
  end.

Definition declare_range (ds : list (kername * global_decl)) (i n : nat) : TemplateMonad unit :=
  declare_all (firstn n (skipn i ds)).

Definition declare_poly (ds : list (kername * global_decl)) (i : nat) (ls : list Level.t) :
    Extractable.TM unit :=
  match nth_error ds i with
  | Some (k, ConstantDecl c) =>
      if poly_size (ConstantDecl c) is Some n then
        if Nat.eqb n (List.length ls) then
          let s (t : term) : term := subst_instance (List.map Universe.of_level ls) t in
          let decl := match cst_body c with
            | Some b => Extractable.tmDefinition k.2 (Some (s (cst_type c))) (s b)
            | None => Extractable.tmAxiom k.2 (s (cst_type c))
            end in
          Extractable.tmBind decl (fun _ => Extractable.tmReturn tt)
        else Extractable.tmFail "wrong number of levels"%bs
      else Extractable.tmFail "monomorphic"%bs
  | _ => Extractable.tmFail "not a constant"%bs
  end.

Definition poly_ind (d : global_decl) : bool :=
  if d is InductiveDecl {| ind_universes := Polymorphic_ctx _ |} then true else false.

(** The polymorphic constants as the kernel has them, quoted back. *)
Fixpoint quote_poly (ds : list (kername * global_decl)) : TemplateMonad (list constant_body) :=
  match ds with
  | [] => ret []
  | (k, d) :: ds =>
      if poly_size d is Some _ then c <- tmQuoteConstant k false ;; cs <- quote_poly ds ;; ret (c :: cs)
      else quote_poly ds
  end.

(** The same universe context up to the names of the levels, the same type
    and the same body. *)
Definition same_const (c c' : constant_body) : bool :=
  match cst_universes c, cst_universes c' with
  | Polymorphic_ctx (ns, cs), Polymorphic_ctx (ns', cs') =>
      Nat.eqb (List.length ns) (List.length ns') && UnivConstraintSet.equal cs cs'
  | _, _ => false
  end
  && eqb (string_of_term (cst_type c)) (string_of_term (cst_type c'))
  && eqb (option_map string_of_term (cst_body c)) (option_map string_of_term (cst_body c')).

Fixpoint same_consts (cs cs' : list constant_body) : bool :=
  match cs, cs' with
  | [], [] => true
  | c :: cs, c' :: cs' => same_const c c' && same_consts cs cs'
  | _, _ => false
  end.

(** Two inductive types have the same universe context up to the names of
    the levels, and the same variance. *)
Definition same_ind_univs (m m' : mutual_inductive_body) : bool :=
  match ind_universes m, ind_universes m' with
  | Monomorphic_ctx, Monomorphic_ctx => true
  | Polymorphic_ctx (ns, cs), Polymorphic_ctx (ns', cs') =>
      Nat.eqb (List.length ns) (List.length ns') && UnivConstraintSet.equal cs cs'
  | _, _ => false
  end
  && match ind_variance m, ind_variance m' with
     | None, None => true
     | Some v, Some v' => eqb v v'
     | _, _ => false
     end.

Fixpoint same_ind_univs_all (ms ms' : list mutual_inductive_body) : bool :=
  match ms, ms' with
  | [], [] => true
  | m :: ms, m' :: ms' => same_ind_univs m m' && same_ind_univs_all ms ms'
  | _, _ => false
  end.

(** ** Declaring an environment *)

(** After the declarations: the inductive types and the polymorphic
    constants quoted back, and the constraints on [lus]. *)
Definition declare_end (ds : list (kername * global_decl)) : TemplateMonad unit :=
  ms <- quote_back ds ;; tmDefinition "back"%bs ms ;;
  ps <- quote_poly ds ;; tmDefinition "pback"%bs ps ;;
  q <- tmQuoteRec has_u ;; ctx <- tmEval all (UnivConstraintSet.elements (universes q.1).2) ;;
  tmDefinition "ctx"%bs ctx ;; ret tt.

Definition declare_env (ds : list (kername * global_decl)) : TemplateMonad unit :=
  declare_all ds ;; declare_end ds.

(** What remains to be checked after [declare_end]: the inductive types and
    the polymorphic constants are the same, and the only constraints on the
    levels of [lus] are [Set < l], which they had at their declaration. *)
Definition check (Σ : global_env) (ds : list (kername * global_decl))
    (back : list mutual_inductive_body) (pback : list constant_body) (ctx : list UnivConstraint.t) : bool :=
  supported Σ
  && eqb (List.map (fun m => view (InductiveDecl m)) back)
       (flat_map (fun d => if d.2 is InductiveDecl _ then [view d.2] else []) ds)
  && same_ind_univs_all back (flat_map (fun d => if d.2 is InductiveDecl m then [m] else []) ds)
  && same_consts (flat_map (fun d => if d.2 is ConstantDecl c then
                              if poly_size d.2 is Some _ then [c] else [] else []) ds) pback
  && Nat.eqb (List.length ctx) 0.

(** ** The environments *)

Module Ring.
Definition Σ := Eval vm_compute in TopApplicable.Ring.ring_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End Ring.

Module Fix.
Definition Σ := Eval vm_compute in set_levels TopApplicable.Fix.fg_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End Fix.

Module FourColor.
Definition Σ := Eval vm_compute in set_levels TopApplicable.FourColor.cf_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End FourColor.

(** The one of the two types with variables, as it is quoted: [T2] has the
    level that it declares. *)
Module Types.
Definition Σ := Eval vm_compute in TypesApplicable.types_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End Types.

(** The one with polymorphic constants, as it is quoted: one section for
    each of them. *)
Module Univ.
Definition Σ := Eval vm_compute in UnivApplicable.Univ.prog_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.

(** The blocks below follow this order of the declarations. *)
Example layout : List.map (fun d => poly_size d.2) ds =
  [Some 1; None; Some 1; Some 2; None; None; Some 1; None; None; None; Some 1; None; None; None].
Proof. by vm_compute. Qed.

Section Twice.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "twice_q"%bs)).
#[universes(polymorphic)] Definition twice_ls := Eval vm_compute in prod_levels twice_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 0 twice_ls).
End Twice.
MetaRocq Run (declare_range ds 1 1).
Section Pid.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "pid_q"%bs)).
#[universes(polymorphic)] Definition pid_ls := Eval vm_compute in prod_levels pid_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 2 pid_ls).
End Pid.
Section Swap.
Polymorphic Universes v0 v1.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Type@{v1} -> Prop)) (tmDefinition "swap_q"%bs)).
#[universes(polymorphic)] Definition swap_ls := Eval vm_compute in prod_levels swap_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 3 swap_ls).
End Swap.
MetaRocq Run (declare_range ds 4 2).
Section PA.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "pa_q"%bs)).
#[universes(polymorphic)] Definition pa_ls := Eval vm_compute in prod_levels pa_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 6 pa_ls).
End PA.
MetaRocq Run (declare_range ds 7 3).
Section PT.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "pt_q"%bs)).
#[universes(polymorphic)] Definition pt_ls := Eval vm_compute in prod_levels pt_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 10 pt_ls).
End PT.
MetaRocq Run (declare_range ds 11 3).
MetaRocq Run (declare_end ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End Univ.

(** The one with polymorphic inductive types, as it is quoted: these are
    declared as they are, by [tmMkInductive], and the polymorphic constants
    in one section each. *)
Module PolyInd.
Definition Σ := Eval vm_compute in PolyIndApplicable.PolyInd.prog_q.1.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.

Example layout : List.map (fun d => (poly_size d.2, poly_ind d.2)) ds =
  [(None, true); (Some 1, false); (None, false); (None, true); (Some 2, false); (Some 1, false);
   (None, false); (None, false); (None, false); (None, false); (None, false); (Some 2, false);
   (None, false); (None, false); (None, false); (None, false)].
Proof. by vm_compute. Qed.

MetaRocq Run (declare_range ds 0 1).
Section Phd.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "phd_q"%bs)).
#[universes(polymorphic)] Definition phd_ls := Eval vm_compute in prod_levels phd_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 1 phd_ls).
End Phd.
MetaRocq Run (declare_range ds 2 2).
Section Pfrom.
Polymorphic Universes v0 v1.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Type@{v1} -> Prop)) (tmDefinition "pfrom_q"%bs)).
#[universes(polymorphic)] Definition pfrom_ls := Eval vm_compute in prod_levels pfrom_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 4 pfrom_ls).
End Pfrom.
Section Plen.
Polymorphic Universe v0.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Prop)) (tmDefinition "plen_q"%bs)).
#[universes(polymorphic)] Definition plen_ls := Eval vm_compute in prod_levels plen_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 5 plen_ls).
End Plen.
MetaRocq Run (declare_range ds 6 5).
Section PL.
Polymorphic Universes v0 v1.
#[universes(polymorphic)] MetaRocq Run (tmBind (tmQuote (Type@{v0} -> Type@{v1} -> Prop)) (tmDefinition "pl_q"%bs)).
#[universes(polymorphic)] Definition pl_ls := Eval vm_compute in prod_levels pl_q.
#[universes(polymorphic)] MetaRocq Run (declare_poly ds 11 pl_ls).
End PL.
MetaRocq Run (declare_range ds 12 4).
MetaRocq Run (declare_end ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.

(** The kernel's [plist] and [pbox] are polymorphic, with one level, no
    constraint and no variance. *)
Example poly_back : List.map (fun m => (ind_universes m, ind_variance m)) back =
  [(Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty), None); (Monomorphic_ctx, None);
   (Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty), None); (Monomorphic_ctx, None)].
Proof. by vm_compute. Qed.
End PolyInd.

(** The one with arrays, with [SetUniv.anon_univs]: [int], [array] and
    the six operations are not declared again (MetaRocq cannot declare a
    primitive): the other declarations use Rocq's, whose declarations are
    those of the environment, as MetaRocq quotes them, up to the names of
    the universe variables. *)
Module Parray.
Definition prims : list kername := Eval vm_compute in
  ParrayApplicable.ParrayCommon.kn_of ParrayApplicable.ParrayCommon.q_int :: ParraySound.Arrays.arr_kns.
Definition Σa := Eval vm_compute in
  anon_univs ParraySound.Arrays.arr_kns ParraySound.Arrays.prog_q.1.
Definition Σ := Eval vm_compute in
  {| universes := universes Σa; retroknowledge := retroknowledge Σa;
     declarations := List.filter (fun d => negb (existsb (eqb d.1) prims)) (declarations Σa) |}.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
(** [nat], [idn], [b1], [b2], [mk], [b3]. *)
Example layout : List.length ds = 6. Proof. by vm_compute. Qed.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End Parray.

Module ParrayOps.
Definition Σa := Eval vm_compute in
  anon_univs ParrayOpsSound.Ops.arr_kns ParrayOpsSound.Ops.prog_q.1.
Definition Σ := Eval vm_compute in
  {| universes := universes Σa; retroknowledge := retroknowledge Σa;
     declarations := List.filter (fun d => negb (existsb (eqb d.1) Parray.prims)) (declarations Σa) |}.
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp Σ.
(** [nat], [idn] and the thirteen programs of ParrayOpsSound.v. *)
Example layout : List.length ds = 15. Proof. by vm_compute. Qed.
MetaRocq Run (declare_env ds).
Example accepted : check Σ ds back pback ctx = true. Proof. by vm_compute. Qed.
End ParrayOps.

(** ** Rejected environments

    In the first two the levels keep their names, and so the constraints
    that they have in Rocq. *)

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

(** The environment of [Univ] quoted from a tuple has the
    template-polymorphic [prod], with levels that it does not declare. *)
Module UnivTuple.
Import UnivApplicable.Univ.
MetaRocq Quote Recursively Definition tuple_q := (val_test, four, tA, tA_set, tA', tT, tW).
MetaRocq Run (tmBind (tmCurrentModPath tt) (tmDefinition "mp"%bs)).
Definition ds := Eval vm_compute in to_declare mp tuple_q.1.
Example first_prod : option_map (fun d => d.1.2) (hd_error ds) = Some "prod__0"%bs.
Proof. by vm_compute. Qed.
(* a level is used but not declared *)
Fail MetaRocq Run (declare_range ds 0 1).
End UnivTuple.
