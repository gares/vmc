(** Differential test, corpus 9: cofixpoints ([Lcofix]).

    Rocq's compiler (vmbytegen.ml:672-702): the code of the types (each
    ended by STOP), then the bodies, each a function of the accumulator
    being forced and of its parameters ([add_grab (arity + 1)]: RESTART,
    GRAB arity) ended by [cont_cofix] (the update of the accumulator:
    MAKEBLOCK 2 7, SETFIELD 2, RETURN (arity + 2)), then the free variables
    shared by the types and the bodies and a CLOSURECOFIX; inside a body
    the cofixpoints of the block are fields of the environment (ENVACC).
    genlambda eta-expands the bodies up to the number of products of
    their types ([Reduction.eta_expand], genlambda.ml:752-758). *)

Declare ML Module "vmc.difftest-plugin".

CoInductive stream : Set := scons : nat -> stream -> stream.
CoInductive cotree : Set := conode : nat -> cotree -> cotree -> cotree | coleaf : cotree.

Definition shd (s : stream) : nat := match s with scons x _ => x end.
Definition stl (s : stream) : stream := match s with scons _ t => t end.

(** No argument: the cycle of vmbytegen.ml's comment. *)
VMCDiff "cofix_ones" (cofix ones : stream := scons 1 ones).
VMCDiff "cofix_alt" (cofix alt : stream := scons 0 (scons 1 alt)).

(** With arguments. *)
VMCDiff "cofix_from" (cofix from (n : nat) : stream := scons n (from (S n))).
VMCDiff "cofix_two_args" (cofix f (a b : nat) : stream := scons a (f b a)).
VMCDiff "cofix_map" (cofix map (f : nat -> nat) (s : stream) : stream :=
  match s with scons x t => scons (f x) (map f t) end).
VMCDiff "cofix_zip" (cofix zip (s t : stream) : stream :=
  match s with scons x s' => scons x (zip t s') end).

(** Mutual, each start function. *)
VMCDiff "cofix_mutual_0" (cofix ev (n : nat) : stream := scons n (od (S n))
  with od (n : nat) : stream := scons 0 (ev n) for ev).
VMCDiff "cofix_mutual_1" (cofix ev (n : nat) : stream := scons n (od (S n))
  with od (n : nat) : stream := scons 0 (ev n) for od).
VMCDiff "cofix_mutual_noarg" (cofix a : stream := scons 0 b
  with b : stream := scons 1 c with c : stream := scons 2 a for b).
VMCDiff "cofix_mutual_mixed" (cofix a : stream := scons 0 (b 1)
  with b (n : nat) : stream := scons n a for a).

(** Free variables: of the bodies, of the types, open terms. *)
VMCDiff "cofix_fv" (fun x : nat => cofix c : stream := scons x c).
VMCDiff "cofix_fv2" (fun (x y : nat) (f : nat -> nat) =>
  cofix c (n : nat) : stream := scons (f x) (scons y (c n))).
VMCDiffOpen 1 "cofix_fv_open" (fun x : nat => cofix c : stream := scons x c).
VMCDiffOpen 2 "cofix_fv_open2" (fun (x y : nat) => cofix c (n : nat) : stream := scons y (scons x (c n))).
VMCDiff "cofix_fv_type" (fun A : Set => cofix c (a : A) : stream := scons 0 (c a)).
VMCDiff "cofix_fv_mutual" (fun x y : nat => cofix a : stream := scons x b
  with b : stream := scons y a for a).

(** Nested in a function, applied, under a match, nested cofixpoints, a
    cofixpoint in a fixpoint and a fixpoint in a cofixpoint. *)
VMCDiff "cofix_applied" (fun n : nat => (cofix from (n : nat) : stream := scons n (from (S n))) n).
VMCDiff "cofix_partial" ((cofix f (a b : nat) : stream := scons a (f b a)) 3).
VMCDiff "cofix_in_match" (fun b : bool => if b
  then cofix c : stream := scons 0 c
  else cofix c : stream := scons 1 (scons 2 c)).
VMCDiff "cofix_nested" (cofix outer (n : nat) : stream :=
  scons n ((cofix inner (m : nat) : stream := scons m (outer m)) (S n))).
VMCDiff "cofix_in_fix" (fix f (n : nat) : stream :=
  match n with 0 => cofix c : stream := scons 0 c | S k => scons n (f k) end).
VMCDiff "fix_in_cofix" (cofix c (n : nat) : stream :=
  scons ((fix d (k : nat) : nat := match k with 0 => 0 | S j => S (S (d j)) end) n) (c (S n))).
VMCDiff "cofix_tree" (cofix t (n : nat) : cotree :=
  match n with 0 => coleaf | S k => conode n (t k) (t (S (S n))) end).

(** Forced by a match. *)
VMCDiff "cofix_forced" (match (cofix ones : stream := scons 1 ones) with scons x _ => x end).
VMCDiff "cofix_forced_arg" (fun n : nat =>
  match (cofix from (n : nat) : stream := scons n (from (S n))) n with scons _ t => t end).
VMCDiff "cofix_forced_var" (fun s : stream => match s with scons x t => scons (S x) t end).
VMCDiff "cofix_forced_const" (shd (stl (cofix ones : stream := scons 1 ones))).
VMCDiff "cofix_forced_twice" (fun s : stream =>
  match s with scons x t => match t with scons y _ => x + y end end).

(** A coinductive type with a primitive projection. *)
Set Primitive Projections.
CoInductive pstream : Set := pscons { phd : nat; ptl : pstream }.
Unset Primitive Projections.

VMCDiff "cofix_prim_ones" (cofix ones : pstream := pscons 1 ones).
VMCDiff "cofix_prim_from" (cofix from (n : nat) : pstream := pscons n (from (S n))).
VMCDiff "cofix_prim_proj" (fun s : pstream => s.(ptl).(phd)).
VMCDiff "cofix_prim_forced" ((cofix from (n : nat) : pstream := pscons n (from (S n))) 0).(ptl).(phd).
VMCDiff "cofix_prim_map" (cofix map (f : nat -> nat) (s : pstream) : pstream :=
  pscons (f s.(phd)) (map f s.(ptl))).

(** Bodies whose number of lambdas differs from the number of products of
    the type: fewer (eta-expanded by genlambda) and more (the type is a
    constant, below). *)
VMCDiff "cofix_eta_0" (fun g : nat -> stream =>
  cofix c : nat -> stream := g).
VMCDiff "cofix_eta_1" (fun g : nat -> nat -> stream =>
  cofix c (n : nat) : nat -> stream := g n).
VMCDiff "cofix_eta_rec" (cofix c (n : nat) : nat -> stream :=
  match n with 0 => fun m => scons m (c m m) | S k => fun m => scons k (c k m) end).
VMCDiff "cofix_eta_let" (cofix c (n : nat) : nat -> stream :=
  let k := S n in fun m => scons k (c m k)).
(** Lets that [eta_expand] leaves alone ([whd_all] stops at a
    constructor, and at a match on a variable). *)
VMCDiff "cofix_let_field" (cofix c (n : nat) : stream :=
  scons (let m := S n in m + m) (let k := S n in c (k + k))).
VMCDiff "cofix_let_branch" (cofix c (n : nat) : stream :=
  match n with 0 => let k := S n in scons k (c k) | S k => scons k (c k) end).
VMCDiff "cofix_eta_mutual" (cofix a : nat -> stream := fun m => scons m (b m m)
  with b (n : nat) : nat -> stream := fun m => scons n (a m) for a).

(** A type that is a constant unfolding to a product. *)
Definition sfun : Set := nat -> stream.
Definition sfun2 : Set := nat -> sfun.

VMCDiff "cofix_const_type" (cofix c : sfun := fun n => scons n (c (S n))).
VMCDiff "cofix_const_type_arg" (cofix c (a : nat) : sfun := fun n => scons a (c n a)).
VMCDiff "cofix_const_type2" (cofix c : sfun2 := fun a n => scons a (c n a)).
VMCDiff "cofix_const_type_noeta" (fun g : sfun => cofix c : sfun := g).
VMCDiff "cofix_const_type_part" (fun g : sfun2 => cofix c (a : nat) : sfun := g a).

(** For the test of the model's own translation (the line
    "[translation]", trdiff.ml: the unexpanded term, quoted to PCUIC,
    translated by [vm_lambda_of_term]). Bodies with as many abstractions
    as the type has products, fewer, none; bodies that Rocq's
    [Reduction.eta_expand] reduces ([whd_all]: a redex, a constant, a
    match on a constructor, a cast) where the model does not; mutual,
    nested and open cofixpoints that need the expansion; types with
    parameters, dependent products and a redex. *)
CoInductive lstream (A : Set) : Set := lcons : A -> lstream A -> lstream A.
Definition mkst (n : nat) (s : stream) : stream := scons n s.
Definition from_fun : nat -> stream := cofix from (n : nat) : stream := scons n (from (S n)).

VMCDiff "cofix_eta_0_2" (fun g : nat -> nat -> stream => cofix c : nat -> nat -> stream := g).
VMCDiff "cofix_eta_fv" (fun (g : nat -> nat -> stream) (x : nat) => cofix c : nat -> stream := g x).
VMCDiffOpen 1 "cofix_eta_open" (fun g : nat -> stream => cofix c : nat -> stream := g).
VMCDiff "cofix_eta_nested" (cofix outer (n : nat) : stream :=
  scons n ((cofix inner : nat -> stream := outer) (S n))).
VMCDiff "cofix_eta_nested2" (cofix outer (n : nat) : nat -> stream := fun m =>
  scons n ((cofix inner (k : nat) : nat -> stream := outer k) m m)).
VMCDiff "cofix_eta_mutual2" (fun g : nat -> nat -> stream =>
  cofix a : nat -> nat -> stream := g
  with b (n : nat) : nat -> stream := fun m => scons n (a n m) for b).
VMCDiff "cofix_param" (cofix c (n : nat) : lstream nat := lcons nat n (c (S n))).
VMCDiff "cofix_param_dep" (cofix c (A : Set) (a : A) : lstream A := lcons A a (c A a)).
VMCDiff "cofix_param_eta" (fun g : forall A : Set, A -> lstream A =>
  cofix c (A : Set) : A -> lstream A := g A).
VMCDiff "cofix_body_redex" (cofix c (n : nat) : stream := (fun m => scons m (c (S m))) n).
VMCDiff "cofix_body_redex_eta" (cofix c : nat -> stream :=
  (fun f : nat -> stream => f) (fun m => scons m (c (S m)))).
VMCDiff "cofix_body_const" (cofix c (n : nat) : stream := mkst n (c (S n))).
VMCDiff "cofix_body_const_eta" (cofix c : nat -> stream := from_fun).
VMCDiff "cofix_body_iota" (cofix c : nat -> stream :=
  match 0 with 0 => fun m => scons m (c m) | S _ => fun m => scons 0 (c m) end).
VMCDiff "cofix_body_cast" (cofix c (n : nat) : stream := (scons n (c n) : stream)).
VMCDiff "cofix_mutual_redex" (cofix a : nat -> stream :=
  (fun f : nat -> stream => f) (fun m => scons m (b m))
  with b (n : nat) : stream := scons n (a n) for b).
VMCDiff "cofix_type_redex" (cofix c : (fun T : Set => T) (nat -> stream) :=
  fun n => scons n (c (S n))).

VMCDiffSummary.
