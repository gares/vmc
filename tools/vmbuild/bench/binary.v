(** Binary arithmetic on [positive] (Corelib's BinNums, own operations):
    the number of bits of 1500!. *)
From Corelib Require Import BinNums.

Fixpoint succ (p : positive) : positive :=
  match p with xI q => xO (succ q) | xO q => xI q | xH => xO xH end.
Fixpoint add (p q : positive) : positive :=
  match p, q with
  | xI p', xI q' => xO (add_carry p' q')
  | xI p', xO q' | xO p', xI q' => xI (add p' q')
  | xO p', xO q' => xO (add p' q')
  | xI p', xH | xH, xI p' => xO (succ p')
  | xO p', xH | xH, xO p' => xI p'
  | xH, xH => xO xH
  end
with add_carry (p q : positive) : positive :=
  match p, q with
  | xI p', xI q' => xI (add_carry p' q')
  | xI p', xO q' | xO p', xI q' => xO (add_carry p' q')
  | xO p', xO q' => xI (add p' q')
  | xI p', xH | xH, xI p' => xI (succ p')
  | xO p', xH | xH, xO p' => xO (succ p')
  | xH, xH => xI xH
  end.
Fixpoint mul (p q : positive) : positive :=
  match p with xI p' => add q (xO (mul p' q)) | xO p' => xO (mul p' q) | xH => q end.
Fixpoint of_nat (n : nat) : positive :=
  match n with 0 | 1 => xH | S m => succ (of_nat m) end.
Fixpoint fact (n : nat) : positive :=
  match n with 0 => xH | S m => mul (of_nat n) (fact m) end.
Fixpoint bits (p : positive) : nat :=
  match p with xI q | xO q => S (bits q) | xH => 1 end.

Time Eval vm_compute in Nat.eqb (bits (fact 1500)) (Nat.mul 1366 10 + 9).
