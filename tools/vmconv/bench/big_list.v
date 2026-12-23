(** Closed data: two lists of 3000 unary numbers computed in two ways. The
    kernel's conversion compares 4.5 million blocks (CONV on blocks). *)
Fixpoint seq (s n : nat) : list nat := match n with 0 => nil | S m => cons s (seq (S s) m) end.
Fixpoint rev_app (l acc : list nat) : list nat :=
  match l with nil => acc | cons x r => rev_app r (cons x acc) end.

Lemma big_list : rev_app (rev_app (seq 0 3000) nil) nil = seq 0 3000.
Proof. Time vm_cast_no_check (eq_refl (seq 0 3000)). Time Qed.
