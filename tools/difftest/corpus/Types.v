(** Differential test, corpus 3: sorts, inductive types, products, and
    matches whose return type is not trivial (dependent matches, matches
    returning types or sorts, return types mentioning outer variables).
    The code of a return type is the [typ] label of MAKESWITCHBLOCK. *)

Declare ML Module "vmc.difftest-plugin".

(** Sorts: closed constants, GETGLOBAL with a [Const_sort] relocation. *)
VMCDiff "sort_set" Set.
VMCDiff "sort_prop" Prop.
VMCDiff "sort_sprop" SProp.
VMCDiff "sort_type" Type.
VMCDiff "sort_type_set1" Type@{Set+1}.
(** Two equal sorts share one relocation; PUSHGETGLOBAL. *)
VMCDiff "sort_pair" (fun f : Type -> Type -> Type => f Set Set).
VMCDiff "sort_pair2" (fun f : Type -> Type -> Type => f Set Prop).

(** Inductive types: [Const_ind] relocations. *)
VMCDiff "ind_nat" nat.
VMCDiff "ind_bool_nat" (fun f : Set -> Set -> Set => f bool nat).
VMCDiff "ind_list" (fun A : Type => list A).
VMCDiff "ind_eq" (fun (A : Type) (x : A) => x = x).
(** A universe-polymorphic inductive type: [Lind] with a universe
    instance, outside the model (Translate.v rejects it). *)
Polymorphic Inductive pbox@{u} (A : Type@{u}) : Type@{u} := PBox (a : A).
VMCDiff "ind_poly" (pbox nat).

(** Products: [MAKEBLOCK 2 0] of the domain and the closure of the
    codomain. *)
VMCDiff "prod_arrow" (nat -> nat).
VMCDiff "prod_dep" (forall n : nat, n = n).
VMCDiff "prod_poly" (forall A : Type, A -> A).
VMCDiff "prod_nested" (forall (A : Type) (P : A -> Prop) (x : A), P x -> P x).
VMCDiff "prod_in_lam" (fun A : Type => A -> A).
VMCDiffOpen 1 "prod_open" (fun A : Type => forall x : A, x = x).
VMCDiff "prod_arg" (fun f : Type -> Type => f (nat -> bool)).
VMCDiff "prod_match" (fun b : bool => forall x : (if b then nat else bool), x = x).

(** Matches returning types or sorts. *)
VMCDiff "match_type" (fun b : bool => if b then nat else bool).
VMCDiff "match_sort" (fun b : bool => if b then Prop else Set).
VMCDiff "match_prod" (fun b : bool => if b then nat -> nat else bool).

(** Dependent matches: the return type depends on the matched term. *)
VMCDiff "dep_if" (fun b : bool =>
  match b as b' return (if b' then nat else bool) with true => 0 | false => true end).
VMCDiff "dep_nat" (fun n : nat =>
  match n as m return (match m with 0 => bool | S _ => nat end) with
  | 0 => true | S k => k end).
VMCDiff "dep_fun" (fun (b : bool) (x : if b then nat else bool) =>
  match b as b' return (if b' then nat else bool) -> nat with
  | true => fun n => n | false => fun _ => 0 end x).
VMCDiff "dep_eq_rect" (fun (A : Type) (x : A) (P : A -> Type) (px : P x) (y : A) (e : x = y) =>
  match e in _ = z return P z with eq_refl => px end).
VMCDiff "dep_sig" (fun (A : Type) (P : A -> Prop) (s : {x : A | P x}) =>
  match s as s' return P (match s' with exist _ x _ => x end) with exist _ x p => p end).

(** Return types mentioning variables bound outside the match: the code
    of the return type shares the closure environment of the enclosing
    function. *)
VMCDiffOpen 1 "typ_fv_open" (fun P : bool -> Type => fun (b : bool) (f : P true) (g : P false) =>
  match b return P b with true => f | false => g end).
VMCDiff "typ_fv_closed" (fun (P : bool -> Type) (b : bool) (f : P true) (g : P false) =>
  match b return P b with true => f | false => g end).
VMCDiff "typ_fv_inner" (fun (P : bool -> Type) (f : P true) (g : P false) =>
  fun b : bool => match b return P b with true => f | false => g end).
VMCDiff "typ_fv_nontail" (fun (P : bool -> Type) (h : forall b, P b -> nat) (f : P true) (g : P false) (b : bool) =>
  S (h b (match b return P b with true => f | false => g end))).

(** Indexed families: matches with indices in the return type. *)
Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).
VMCDiff "vec_hd" (fun (A : Type) (n : nat) (v : vec A (S n)) =>
  match v in vec _ m return match m with 0 => unit | S _ => A end with
  | vnil _ => tt | vcons _ _ h _ => h end).
VMCDiff "vec_tl" (fun (A : Type) (n : nat) (v : vec A (S n)) =>
  match v in vec _ m return vec A (match m with 0 => 0 | S k => k end) with
  | vnil _ => vnil A | vcons _ _ _ t => t end).

(** A let-in in the predicate context (the inductive's indices): the
    predicate [fun (X := d) (i : X) (x : LI i) => P] cannot mention [X]
    (only binder types, which are erased, do), so [Genlambda.optimize]
    removes the let ([remove_let]: the body is a value where [X] occurs at
    most once) and the return type is in the model's IR. *)
Inductive LI : let X := nat in X -> Type := LIc : LI 0.
VMCDiff "letin_pctx_nat" (fun (n : nat) (x : LI n) => match x with LIc => true end).
Inductive LI2 : let X := nat -> nat in X -> Type := LI2c : LI2 (fun n => n).
VMCDiff "letin_pctx_prod" (fun (f : nat -> nat) (x : LI2 f) => match x with LI2c => true end).

(** Nested matches in return types and branches. *)
VMCDiff "nested_typ" (fun (b c : bool) =>
  match b as b' return (if b' then (if c then nat else bool) else unit) with
  | true => match c as c' return (if c' then nat else bool) with true => 0 | false => false end
  | false => tt end).

VMCDiffSummary.
