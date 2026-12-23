(** Reflection: a long computation whose result is [true], compared with
    [true]. The conversion itself is a single comparison; the time is in
    the interpreter. *)
Fixpoint fib (n : nat) : nat :=
  match n with 0 => 0 | S m => match m with 0 => 1 | S k => fib m + fib k end end.

Lemma reflect : Nat.eqb (fib 30) 832040 = true.
Proof. Time vm_cast_no_check (eq_refl true). Time Qed.
