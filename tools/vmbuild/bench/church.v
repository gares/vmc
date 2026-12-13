(** Higher order: Church numerals (closures, partial applications: GRAB,
    RESTART, CLOSURE, APPTERM). *)
Definition church := forall A : Type, (A -> A) -> A -> A.
Definition of_nat (n : nat) : church := fun A f x => Nat.iter n f x.
Definition cmul (a b : church) : church := fun A f => a A (b A f).
Definition cadd (a b : church) : church := fun A f x => a A f (b A f x).
Definition to_nat (c : church) : nat := c nat S 0.

Time Eval vm_compute in
  Nat.even (to_nat (cmul (of_nat 4000) (cadd (of_nat 4000) (of_nat 3999)))).
