(** Control for cumulind.v: the same terms with [a = b]; the VM and the
    lazy conversion both accept them. *)
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Universes.
Inductive box@{u} (A : Type@{u}) : Type@{u} := Box : A -> box A.
Inductive bb@{u} (F : Type@{u} -> Type@{u}) : Set := BB : bb F.
Inductive inv@{u} : Type@{u+1} := Inv : Type@{u} -> inv.
Print bb.
Unset Universe Polymorphism.
Universes a b.
Constraint a = b.
(* B: partially applied cumulative inductive, irrelevant universe *)
Definition T1 : Set := bb@{a} box@{a}.
Definition T2 : Set := bb@{b} box@{b}.
Definition b_vm : T1 -> T2.
Proof. vm_cast_no_check (fun y : T1 => y). Defined.
Definition b_lazy : T1 -> T2.
Proof. exact_no_check (fun y : T1 => y). Defined.
(* A: case instance, covariant universe *)
Axiom x : inv@{a}.
Definition xb : inv@{b} := x.
Definition ma : nat := match x return nat with Inv _ => 0 end.
Definition mb : nat := match xb return nat with Inv _ => 0 end.
Definition a_vm : ma = mb.
Proof. vm_cast_no_check (eq_refl ma). Defined.
Definition a_lazy : ma = mb.
Proof. exact_no_check (eq_refl ma). Defined.
Definition a_native : ma = mb.
Proof. native_cast_no_check (eq_refl ma). Defined.
Print Assumptions a_vm.
