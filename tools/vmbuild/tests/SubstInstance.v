(** Universe instances through the VM: calls of universe-polymorphic
    constants from polymorphic bodies with the identity instance (no
    SUBSTINSTANCE), permuted and mixed instances (SUBSTINSTANCE: the
    callee's instance computed from the caller's), closed instances (a
    global constant), in fixpoints, matches and inner closures; sorts
    instantiated by the instance; checked with [vm_compute] and [vm_cast]. *)

Set Printing Universes.
Universe g w.
Constraint g < w.

Polymorphic Definition pid@{u} (A : Type@{u}) (x : A) : A := x.
Polymorphic Definition pfst@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A := a.
Polymorphic Definition psnd@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : B := b.

Polymorphic Definition c_id@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A :=
  pfst@{u v} A B a b.
Polymorphic Definition c_perm@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : B :=
  pfst@{v u} B A b a.
Polymorphic Definition c_dup@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A :=
  pfst@{u u} A A (psnd@{v u} B A b a) a.
Polymorphic Definition c_closed@{u} (A : Type@{u}) (a : A) : nat := pfst@{Set Set} nat nat 7 0.
Polymorphic Definition c_mixed@{u} (A : Type@{u}) (a : A) : A := pfst@{u Set} A nat a 0.
Polymorphic Definition c_mixed_g@{u} (A : Type@{u}) (a : A) : nat := psnd@{u g} A nat a 5.
Polymorphic Definition c_chain@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : B :=
  c_perm@{u v} A B (c_perm@{v u} B A b (c_mixed@{u} A a)) b.

Polymorphic Fixpoint c_fix@{u v} (A : Type@{u}) (B : Type@{v}) (f : B -> B) (n : nat) (a : A) (b : B)
  : B :=
  match n with
  | 0 => pfst@{v u} B A b a
  | S m => f (c_fix A B f m a (psnd@{u v} A B a b))
  end.
Polymorphic Definition c_match@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) (c : bool) : B :=
  match c with true => pfst@{v u} B A b a | false => psnd@{u v} A B a b end.
Polymorphic Definition c_inner@{u v} (A : Type@{u}) (B : Type@{v}) (b : B) : A -> nat -> B :=
  fun a => fix f (n : nat) : B := match n with 0 => pfst@{v Set} B nat b n | S m => f m end.

Polymorphic Definition s_perm@{u v w | u < w, v < w} (b : bool) : Type@{w} :=
  if b then Type@{u} else Type@{v}.
Polymorphic Definition s_perm_use@{u v w | u < w, v < w} (b : bool) : Type@{w} :=
  s_perm@{v u w} b.

Example e_id := @eq_refl nat 1 <: c_id@{Set g} nat bool 1 true = 1.
Example e_perm := @eq_refl bool true <: c_perm@{Set g} nat bool 1 true = true.
Example e_dup := @eq_refl bool true <: c_dup@{g Set} bool nat true 3 = true.
Example e_closed := @eq_refl nat 7 <: c_closed@{g} bool true = 7.
Example e_mixed := @eq_refl bool false <: c_mixed@{g} bool false = false.
Example e_mixed_g := @eq_refl nat 5 <: c_mixed_g@{Set} nat 0 = 5.
Example e_chain := @eq_refl bool true <: c_chain@{Set g} nat bool 0 true = true.
Example e_fix := @eq_refl nat 13 <: c_fix@{Set g} nat nat S 3 0 10 = 13.
Example e_match := @eq_refl nat 4 <: c_match@{g Set} bool nat true 4 false = 4.
Example e_inner := @eq_refl nat 9 <: c_inner@{g Set} bool nat 9 true 4 = 9.
Example e_sort := @eq_refl Type@{w} Type@{g} <: s_perm_use@{Set g w} true = Type@{g}.

Eval vm_compute in c_perm@{Set g} nat bool 1 true.
Eval vm_compute in c_dup@{g Set} bool nat true 3.
Eval vm_compute in c_chain@{Set g} nat bool 0 true.
Eval vm_compute in c_fix@{Set g} nat nat S 3 0 10.
Eval vm_compute in c_match@{g Set} bool nat true 4 true.
Eval vm_compute in c_inner@{g Set} bool nat 9 true.
Eval vm_compute in s_perm_use@{Set g w}.
Eval vm_compute in s_perm_use@{Set g w} false.
Eval vm_compute in fun n : nat => c_perm@{Set Set} nat nat n (S n).

Lemma l_fix (n : nat) : c_fix@{Set Set} nat nat S 2 n 0 = 2.
Proof. vm_compute. reflexivity. Qed.
