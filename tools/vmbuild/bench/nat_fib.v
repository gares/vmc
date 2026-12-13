(** Unary arithmetic: doubly recursive Fibonacci on [nat] (APPLY/RETURN,
    SWITCH, MAKEBLOCK1 of every [S]). *)
Fixpoint fib (n : nat) : nat :=
  match n with 0 => 0 | S m => match m with 0 => 1 | S k => fib m + fib k end end.

Time Eval vm_compute in Nat.eqb (fib 32) (Nat.mul 2178 1000 + 309).
