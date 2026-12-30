(** Primitive arrays whose universes or element types differ, under
    Rocq's VM conversion ([vm_cast_no_check]) and the kernel's lazy
    conversion ([exact_no_check]), with universes [a < b]. The file
    compiles when the outcomes are those written: [Defined] for an
    accepted conversion, [Fail Defined] for a rejected one. *)
From Stdlib Require Import PArray Uint63.
Universes a b c.
Constraint a < b.
Constraint b < c.
Definition la := [| 0 | 0 : nat |]@{a}.
Definition lb := [| 0 | 0 : nat |]@{b}.

(* Two literals that differ only by their universe: both accept. *)
Definition lit_vm : la = lb.
Proof. vm_cast_no_check (eq_refl la). Defined.
Definition lit_lazy : la = lb.
Proof. exact_no_check (eq_refl la). Defined.
Axiom Q : array@{b} nat -> Prop.
Axiom qa : Q la.
Definition q_vm : Q lb.
Proof. vm_cast_no_check qa. Defined.
Definition q_lazy : Q lb.
Proof. exact_no_check qa. Defined.

(* The array type at two universes: the lazy conversion accepts, the VM
   rejects. *)
Definition ty_vm : array@{b} nat.
Proof. vm_cast_no_check la. Fail Defined. Abort.
Definition ty_lazy : array@{b} nat.
Proof. exact_no_check la. Defined.
Axiom P : forall A : Type@{c}, A -> Prop.
Axiom pa : P (array@{a} nat) la.
Definition p_vm : P (array@{b} nat) lb.
Proof. vm_cast_no_check pa. Fail Defined. Abort.
Definition p_lazy : P (array@{b} nat) lb.
Proof. exact_no_check pa. Defined.

(* Two literals whose element types are convertible but distinct: both
   accept. *)
Definition ln := [| 0; 1 | 2 : nat |].
Definition lf := [| 0; 1 | 2 : (fun T : Set => T) nat |].
Definition elt_vm : ln = lf.
Proof. vm_cast_no_check (eq_refl ln). Defined.
Definition elt_lazy : ln = lf.
Proof. exact_no_check (eq_refl ln). Defined.
