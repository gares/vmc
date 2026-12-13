(** Primitive integers (upstream's CHECK*INT63 handlers) in loops run by
    the verified handlers: 10000 times the sum of i * i for i < 3000,
    mod 2^63. *)
From Corelib Require Import PrimInt63.

Fixpoint loop (n : nat) (acc i : int) : int :=
  match n with 0 => acc | S m => loop m (add acc (mul i i)) (add i 1) end.
Fixpoint outer (n k : nat) (acc : int) : int :=
  match n with 0 => acc | S m => outer m k (loop k acc 0) end.

Time Eval vm_compute in outer (Nat.mul 100 100) (Nat.mul 30 100) 0.
