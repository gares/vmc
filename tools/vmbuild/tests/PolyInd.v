(** Universe-polymorphic inductive types through the VM: non-cumulative ones
    (compiled by the extracted compiler) and cumulative ones (Rocq's
    compiler), as values, in matches, in polymorphic bodies with the
    identity, permuted and closed instances, and as types compared by
    [vm_cast]. *)

Set Printing Universes.
Universe g w.
Constraint g < w.

Set Universe Polymorphism.
Unset Polymorphic Inductive Cumulativity.
Inductive pbox@{u} (A : Type@{u}) : Type@{u} := PBox : A -> pbox A.
Inductive ppair@{u v} (A : Type@{u}) (B : Type@{v}) : Type@{max(u,v)} :=
  PPair : A -> B -> ppair A B.
Inductive ptree@{u} (A : Type@{u}) : Type@{u} :=
| PLeaf : ptree A
| PNode : ptree A -> A -> ptree A -> ptree A.
Inductive pty@{u} : Type@{u+1} := PTy : Type@{u} -> pty.

Definition unbox@{u} (A : Type@{u}) (b : pbox@{u} A) : A := match b with PBox _ a => a end.
Definition swap@{u v} (A : Type@{u}) (B : Type@{v}) (p : ppair@{u v} A B) : ppair@{v u} B A :=
  match p with PPair _ _ a b => PPair@{v u} B A b a end.
Definition boxT@{u v | u < v} : Type@{v} := pbox@{v} Type@{u}.
Fixpoint tsize@{u} (A : Type@{u}) (t : ptree@{u} A) : nat :=
  match t with PLeaf _ => 0 | PNode _ l _ r => S (tsize A l + tsize A r) end.
Fixpoint tbuild@{u} (A : Type@{u}) (n : nat) (a : A) : ptree@{u} A :=
  match n with 0 => PLeaf A | S k => PNode A (tbuild A k a) a (tbuild A k a) end.
Definition closed_box@{u} (A : Type@{u}) (a : A) : pbox@{Set} nat := PBox@{Set} nat 3.
Definition tyof@{u} (A : Type@{u}) : pty@{u} := PTy@{u} A.

Set Polymorphic Inductive Cumulativity.
Inductive cbox@{u} (A : Type@{u}) : Type@{u} := CBox : A -> cbox A.
Definition cunbox@{u} (A : Type@{u}) (b : cbox@{u} A) : A := match b with CBox _ a => a end.
Unset Universe Polymorphism.

Eval vm_compute in unbox@{Set} nat (PBox@{Set} nat 4).
Eval vm_compute in swap@{Set g} nat Type@{Set} (PPair@{Set g} nat Type@{Set} 1 bool).
Eval vm_compute in tsize@{Set} nat (tbuild@{Set} nat 5 0).
Eval vm_compute in closed_box@{g} Type@{Set} nat.
Eval vm_compute in tyof@{g} Type@{Set}.
Eval vm_compute in boxT@{g w}.
Eval vm_compute in pbox@{w} Type@{g}.
Eval vm_compute in cunbox@{Set} nat (CBox@{Set} nat 6).
Eval vm_compute in cbox@{w} Type@{g}.

Definition e1 : tsize@{Set} nat (tbuild@{Set} nat 4 1) = 15 := ltac:(vm_cast_no_check (eq_refl 15)).
Definition e2 : unbox@{g} Type@{Set} (PBox@{g} Type@{Set} nat) = nat :=
  ltac:(vm_cast_no_check (eq_refl nat)).
Definition e3 : pbox@{g} nat -> pbox@{g} nat := ltac:(vm_cast_no_check (fun x : pbox@{g} nat => x)).
Definition e4 : swap@{g g} nat bool (PPair@{g g} nat bool 2 true) = PPair@{g g} bool nat true 2 :=
  ltac:(vm_cast_no_check (eq_refl (PPair@{g g} bool nat true 2))).
Definition e5 : cunbox@{g} nat (CBox@{g} nat 7) = 7 := ltac:(vm_cast_no_check (eq_refl 7)).
