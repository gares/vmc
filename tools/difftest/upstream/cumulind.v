(** Rocq's VM conversion and the kernel's default (lazy) conversion
    disagree on cumulative universe-polymorphic inductive types, with
    [a < b] (README.md of this directory). Each [vm_cast_no_check] is
    accepted (VM conversion), each [exact_no_check] is rejected (lazy
    conversion): the file compiles when the disagreement is present.
    cumulind_eq.v is the same file with [a = b]: both are accepted. *)
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Universes.
Inductive box@{u} (A : Type@{u}) : Type@{u} := Box : A -> box A.
Inductive bb@{u} (F : Type@{u} -> Type@{u}) : Set := BB : bb F.
Inductive inv@{u} : Type@{u+1} := Inv : Type@{u} -> inv.
Print bb.
Unset Universe Polymorphism.
Universes a b.
Constraint a < b.
(* B: partially applied cumulative inductive, irrelevant universe *)
Definition T1 : Set := bb@{a} box@{a}.
Definition T2 : Set := bb@{b} box@{b}.
Definition b_vm : T1 -> T2.
Proof. vm_cast_no_check (fun y : T1 => y). Defined.
Definition b_lazy : T1 -> T2.
Proof. exact_no_check (fun y : T1 => y). Fail Defined. Abort.
(* A: case instance, covariant universe *)
Axiom x : inv@{a}.
Definition xb : inv@{b} := x.
Definition ma : nat := match x return nat with Inv _ => 0 end.
Definition mb : nat := match xb return nat with Inv _ => 0 end.
Definition a_vm : ma = mb.
Proof. vm_cast_no_check (eq_refl ma). Defined.
Definition a_lazy : ma = mb.
Proof. exact_no_check (eq_refl ma). Fail Defined. Abort.
Definition a_native : ma = mb.
Proof. native_cast_no_check (eq_refl ma). Defined.
Print Assumptions a_vm.
