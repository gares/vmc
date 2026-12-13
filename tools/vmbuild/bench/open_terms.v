(** Strong reduction: functions applied to a free variable, matches and
    fixpoints stuck on it (ACCUMULATE, MAKESWITCHBLOCK, accumulators). *)
Fixpoint seq (s n : nat) : list nat := match n with 0 => nil | S m => cons s (seq (S s) m) end.
Fixpoint map (f : nat -> nat) (l : list nat) : list nat :=
  match l with nil => nil | cons x r => cons (f x) (map f r) end.
Fixpoint len (l : list nat) : nat := match l with nil => 0 | cons _ r => S (len r) end.
Definition pred2 (x y : nat) : nat := match x with 0 => y | S z => z end.

Time Eval vm_compute in
  fun x : nat => Nat.even (len (map (fun y => Nat.add (pred2 x y) y) (seq 0 (Nat.mul 2000 1000)))).
