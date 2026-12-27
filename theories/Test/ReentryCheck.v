(** * The checks of the code for the re-entries, on real programs

    [ProgCheck.reentry_check] computed on the programs of TopApplicable.v,
    with the instruction boundaries of their images. Operand words may
    decode as MAKEACCU: the atom table is taken one entry longer than the
    largest operand of these positions ([makeaccu_max]), and at least
    [ge_makeaccu] long. *)
(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Utils Require Import utils.
From VMC.Compile Require Import Emit FastEmit Bytegen SimEmit SimProgram Static.
From VMC.Refine Require Import ProgCheck.
From VMC.Test Require TopApplicable.
From Stdlib Require Import ssreflect.
Set Warnings "already-declared-rewrite-hint-db".

Definition atoms (c : Machine.code) (ge : glob_env) : nat := Nat.max (S (makeaccu_max c)) (ge_makeaccu ge).

Module Ring.
Import TopApplicable.Ring.

Lemma na1 : atoms (pg_code P1) ge1 = 38.
Proof. vm_cast_no_check (@eq_refl _ 38). Qed.

Lemma reentry1 : reentry_check (pg_code P1) (image_bounds ge1 lam1) 38 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma na2 : atoms (pg_code P2) ge2 = 6.
Proof. vm_cast_no_check (@eq_refl _ 6). Qed.

Lemma reentry2 : reentry_check (pg_code P2) (image_bounds ge2 lam2) 6 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.
End Ring.

Module Fix.
Import TopApplicable.Fix.

Lemma na1 : atoms (pg_code P1) ge1 = 40.
Proof. vm_cast_no_check (@eq_refl _ 40). Qed.

Lemma reentry1 : reentry_check (pg_code P1) (image_bounds ge1 lam1) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma na2 : atoms (pg_code P2) ge2 = 40.
Proof. vm_cast_no_check (@eq_refl _ 40). Qed.

Lemma reentry2 : reentry_check (pg_code P2) (image_bounds ge2 lam2) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.
End Fix.

Module FourColor.
Import TopApplicable.FourColor.

(** The code, the boundaries and the two halves of the check are computed
    apart: together they take more than 2 s. *)
Lemma na1 : atoms (pg_code P1) ge1 = 34.
Proof. vm_cast_no_check (@eq_refl _ 34). Qed.

Definition code1 := Eval vm_compute in pg_code P1.

Lemma code1_eq : pg_code P1 = code1.
Proof. vm_cast_no_check (@eq_refl _ code1). Qed.

Definition wins1 := Eval vm_compute in starts 0 (prog_wins ge1 lam1).

Definition statics1 := Eval vm_compute in
  static_starts (isize (prog_items ge1 lam1)) (prog_saved ge1 lam1) (ge_makeaccu ge1).

Lemma image1_eq : image_bounds ge1 lam1 = wins1 ++ statics1.
Proof.
rw /image_bounds.
have -> : starts 0 (prog_wins ge1 lam1) = wins1 by vm_cast_no_check (@eq_refl _ wins1).
have -> : static_starts (isize (prog_items ge1 lam1)) (prog_saved ge1 lam1) (ge_makeaccu ge1) = statics1.
  vm_cast_no_check (@eq_refl _ statics1).
by [].
Qed.

Lemma bounds1 : reentry_bounds code1 (image_bounds ge1 lam1) = true.
Proof. rw image1_eq. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma makeaccu1 : reentry_makeaccu code1 34 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma reentry1 : reentry_check (pg_code P1) (image_bounds ge1 lam1) 34 = true.
Proof. by rw code1_eq /reentry_check bounds1 makeaccu1. Qed.

Lemma na2 : atoms (pg_code P2) ge2 = 40.
Proof. vm_cast_no_check (@eq_refl _ 40). Qed.

Definition code2 := Eval vm_compute in pg_code P2.

Lemma code2_eq : pg_code P2 = code2.
Proof. vm_cast_no_check (@eq_refl _ code2). Qed.

Definition wins2 := Eval vm_compute in starts 0 (prog_wins ge2 lam2).

Definition statics2 := Eval vm_compute in
  static_starts (isize (prog_items ge2 lam2)) (prog_saved ge2 lam2) (ge_makeaccu ge2).

Lemma image2_eq : image_bounds ge2 lam2 = wins2 ++ statics2.
Proof.
rw /image_bounds.
have -> : starts 0 (prog_wins ge2 lam2) = wins2 by vm_cast_no_check (@eq_refl _ wins2).
have -> : static_starts (isize (prog_items ge2 lam2)) (prog_saved ge2 lam2) (ge_makeaccu ge2) = statics2.
  vm_cast_no_check (@eq_refl _ statics2).
by [].
Qed.

Lemma bounds2 : reentry_bounds code2 (image_bounds ge2 lam2) = true.
Proof. rw image2_eq. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma makeaccu2 : reentry_makeaccu code2 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma reentry2 : reentry_check (pg_code P2) (image_bounds ge2 lam2) 40 = true.
Proof. by rw code2_eq /reentry_check bounds2 makeaccu2. Qed.
End FourColor.
