(** * The operations on logical arrays against Rocq's primitive arrays

    [Spec/ArrOps.v]'s operations on a list and a default compute what
    [PArray]'s primitives compute on concrete arrays, read back as a list
    and a default ([of_parray]) after being built from one ([to_parray]):
    in and out of bounds, and [make] beyond [max_length]. The indices
    stay small: [int_nat] of a large index is a unary number too large
    to compute. *)

From Stdlib Require Import List ZArith.
From Corelib Require Import PrimInt63 PrimArray.
From Stdlib Require Uint63 PArray.
From VMC.Spec Require Import ArrOps.
Import ListNotations.

Open Scope uint63_scope.

Definition to_parray {A} (l : list A) (d : A) : array A :=
  let fix go (a : array A) (n : int) (l : list A) :=
    match l with [] => a | x :: l => go (PArray.set a n x) (Uint63.add n 1) l end in
  go (PArray.make (Uint63.of_Z (Z.of_nat (List.length l))) d) 0 l.

Definition of_parray {A} (a : array A) : list A * A :=
  (map (fun k => PArray.get a (Uint63.of_Z (Z.of_nat k))) (seq 0 (int_nat (PArray.length a))),
   PArray.default a).

Definition l0 : list nat := [3; 1; 4; 1; 5]%nat.
Definition d0 : nat := 9%nat.

Example to_of_parray : of_parray (to_parray l0 d0) = (l0, d0).
Proof. vm_compute. reflexivity. Qed.

Example get_in : arr_get l0 d0 2 = PArray.get (to_parray l0 d0) 2.
Proof. vm_compute. reflexivity. Qed.

Example get_out : arr_get l0 d0 5 = PArray.get (to_parray l0 d0) 5.
Proof. vm_compute. reflexivity. Qed.

Example default_eq : d0 = PArray.default (to_parray l0 d0).
Proof. vm_compute. reflexivity. Qed.

Example length_eq : arr_length l0 = PArray.length (to_parray l0 d0).
Proof. vm_compute. reflexivity. Qed.

Example set_in : (arr_set l0 4 7%nat, d0) = of_parray (PArray.set (to_parray l0 d0) 4 7%nat).
Proof. vm_compute. reflexivity. Qed.

Example set_out : (arr_set l0 5 7%nat, d0) = of_parray (PArray.set (to_parray l0 d0) 5 7%nat).
Proof. vm_compute. reflexivity. Qed.

Example copy_eq : (l0, d0) = of_parray (PArray.copy (to_parray l0 d0)).
Proof. vm_compute. reflexivity. Qed.

Example make_eq : (arr_make 3 d0, d0) = of_parray (PArray.make 3 d0).
Proof. vm_compute. reflexivity. Qed.

Example make_empty : (arr_make 0 d0, d0) = of_parray (PArray.make 0 d0).
Proof. vm_compute. reflexivity. Qed.

(** Beyond [max_length], [make] truncates its size to [max_length]. *)
Example max_length_eq : max_length = PArray.max_length.
Proof. reflexivity. Qed.

Example make_big : PArray.length (PArray.make 9223372036854775807 d0) = max_length.
Proof. vm_compute. reflexivity. Qed.

Example trunc_big : Nat.eqb (trunc_size 9223372036854775807) max_length_nat = true.
Proof. vm_compute. reflexivity. Qed.
