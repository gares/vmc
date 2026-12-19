(** * A marker naming the machine-state struct of the current function

    [vm_state_ptr p] holds trivially; it lets the specification of a runtime
    function that does not receive the struct as an argument
    ([caml_alloc_shr]) refer to it: Lithium finds [p] by looking up the
    marker (a typing of a fixed dummy location), then the struct at [p]. *)
From refinedc.typing Require Import typing.
Set Default Proof Using "Type".

(** A location that is never accessed. *)
Definition vm_marker_loc : loc := (ProvAlloc None, 0).

Section state_ptr.
  Context `{!typeG Σ}.

  Program Definition state_marker_type (p : loc) : type := {|
    ty_own β l := True%I;
    ty_has_op_type _ _ := False;
    ty_own_val _ := True%I;
  |}.
  Solve Obligations with try done.
  Next Obligation. by iIntros (????) "_". Qed.

  Definition state_marker : rtype loc := RType state_marker_type.

  Lemma subsume_state_marker A M l β p1 (p2 : A → loc) T :
    (∃ x, ⌜p1 = p2 x⌝ ∗ T x) ⊢ subsume (l ◁ₗ{β} p1 @ state_marker) M (λ x, l ◁ₗ{β} (p2 x) @ state_marker) T.
  Proof. iIntros "(%x & -> & HT) Hp !>". iExists x. iFrame. Qed.
  Definition subsume_state_marker_inst := [instance subsume_state_marker].
  Global Existing Instance subsume_state_marker_inst.
End state_ptr.
Global Typeclasses Opaque state_marker_type state_marker.

Abbreviation vm_state_ptr p := (vm_marker_loc ◁ₗ p @ state_marker)%I.
