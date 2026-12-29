(** * Instruction starts and good entries of a code with literals

    The specification of [ProgCheck.code_bounds]: the instruction starts
    [lit_bounds c] of the sequential decoding form a chain, each followed by
    the end of its instruction ([bound_next]), and two of them that end at
    the same position are equal ([bound_next_inj]). [linv c s]: the [pc] of
    the L2 state [s] is such a start (or past the end of the code), and every
    code pointer of its values is good ([ProgCheck.lit_good]). It holds along
    the runs ([linv_init], [linv_step]), and a step either falls through to
    the end of the instruction or jumps to a good position. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import base gmap.
From VMC.Machine Require Import Opcodes Values Machine CodeBound.
From VMC.Refine Require Import ProgCheck.
Import ListNotations.
Local Open Scope Z_scope.

Section lit_bound.
Context (c : code).

Lemma bound_next q i p' :
  q ∈ lit_bounds c → decode c (Cpos q) = Some (i, p') → (∀ nc nb, i ≠ Iswitch nc nb) →
  p' ∈ lit_bounds c ∨ Z.of_nat (length c) ≤ p'.
Proof. Admitted. (* INTERFACE: to prove *)

Lemma bound_next_inj q1 q2 i1 i2 p' :
  q1 ∈ lit_bounds c → q2 ∈ lit_bounds c →
  decode c (Cpos q1) = Some (i1, p') → decode c (Cpos q2) = Some (i2, p') →
  (∀ nc nb, i1 ≠ Iswitch nc nb) → (∀ nc nb, i2 ≠ Iswitch nc nb) → q1 = q2.
Proof. Admitted. (* INTERFACE: to prove *)

(** [pc] is an instruction start or past the end; the code pointers of the
    values are good. *)
Record linv (s : state) : Prop := {
  li_pc : ∀ q, st_pc s = Cpos q → q ∈ lit_bounds c ∨ Z.of_nat (length c) ≤ q;
  li_vals : binv (lit_good c (lit_bounds c))
              (mkState Caccumulate (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s)) }.

Lemma linv_init gd (B : Z → bool) s :
  lit_check c gd = true → clit c ≠ [] → (∀ q, B q = true → lit_goodB c q = true) →
  binv B s → linv s.
Proof. Admitted. (* INTERFACE: to prove *)

Lemma linv_step gd s s' :
  lit_check c gd = true → clit c ≠ [] → linv s → step c gd s = Some (Continue s') →
  linv s' ∧
  ∀ q', st_pc s' = Cpos q' → lit_good c (lit_bounds c) q' = true ∨
    ∃ q i, st_pc s = Cpos q ∧ q ∈ lit_bounds c ∧ decode c (Cpos q) = Some (i, q') ∧
           ∀ nc nb, i ≠ Iswitch nc nb.
Proof. Admitted. (* INTERFACE: to prove *)
End lit_bound.
