(** Differential test of the conversion test (scripts/convdiff.sh) on
    global constants. A defined constant is its value in the global data
    (the value of its compiled body, computed by the linker); an axiom or
    an opaque constant is the accumulator of the atom [Aid (ConstKey kn)],
    compared by name ([Vconv.conv_atom], vconv.ml:153-169) and then by
    stack. Every pair is well typed and the two terms have the same
    type. *)

Declare ML Module "vmc.difftest-plugin".

Definition two : nat := 2.
Definition add2 (n : nat) : nat := S (S n).
Definition twice (f : nat -> nat) (n : nat) : nat := f (f n).
Definition alias_add2 := add2.
Axiom ax : nat.
Axiom axf : nat -> nat.
Axiom axg : nat -> nat.
Lemma opq : nat. Proof. exact 0. Qed.
Definition first (a b : nat) : nat := a.

(** * Convertible *)

VMCConv "const_value" two with 2.
VMCConv "const_fun" add2 with (fun n : nat => S (S n)).
VMCConv "const_app" (add2 1) with 3.
VMCConv "const_higher" (twice add2 0) with 4.
VMCConv "const_alias" alias_add2 with add2.
VMCConv "const_axiom" ax with ax.
VMCConv "const_axiom_app" (axf ax) with (axf ax).
VMCConv "const_axiom_under" (fun n : nat => axf (add2 n)) with (fun n : nat => axf (S (S n))).
VMCConv "const_opaque" opq with opq.
VMCConv "const_mask" (fun n : nat => first n (S n)) with (fun n : nat => n).
VMCConv "const_eta" axf with (fun n : nat => axf n).

(** * Not convertible *)

VMCConv "const_axioms_diff" axf with axg.
VMCConv "const_axiom_args" (axf 0) with (axf 1).
VMCConv "const_axiom_value" ax with 0.
VMCConv "const_opaque_value" opq with 0.
VMCConv "const_value_diff" two with 3.

VMCConvSummary.
