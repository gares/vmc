(** Lists: insertion sort of 3000 pseudo-random small numbers. *)
Fixpoint insert (x : nat) (l : list nat) : list nat :=
  match l with nil => cons x nil | cons y r => if Nat.leb x y then cons x l else cons y (insert x r) end.
Fixpoint isort (l : list nat) : list nat :=
  match l with nil => nil | cons x r => insert x (isort r) end.
Fixpoint gen (n seed : nat) : list nat :=
  match n with 0 => nil | S m => let s := Nat.modulo (seed * 17 + 11) 101 in cons s (gen m s) end.
Fixpoint sorted (l : list nat) : bool :=
  match l with
  | cons x ((cons y _) as r) => andb (Nat.leb x y) (sorted r)
  | _ => true
  end.
Fixpoint len (l : list nat) : nat := match l with nil => 0 | cons _ r => S (len r) end.

Time Eval vm_compute in (let l := isort (gen 3000 7) in (Nat.eqb (len l) 3000, sorted l)).
