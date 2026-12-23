(** Open terms: under a binder [x], the elements of the lists are stuck
    on [x] (accumulators with switch zippers), so the conversion compares
    closures (applied to fresh variables) and stuck matches. *)
Fixpoint seq (s n : nat) : list nat := match n with 0 => nil | S m => cons s (seq (S s) m) end.
Fixpoint map (f : nat -> nat) (l : list nat) : list nat :=
  match l with nil => nil | cons x r => cons (f x) (map f r) end.
Definition pred2 (x y : nat) : nat := match x with 0 => y | S z => z end.

Lemma open_list : forall x : nat,
  map (fun y => pred2 x y) (seq 0 20000) = map (pred2 x) (seq 0 20000).
Proof. Time vm_cast_no_check (fun x : nat => eq_refl (map (pred2 x) (seq 0 20000))). Time Qed.
