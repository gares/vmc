(** The specifications of [Parray_proof] restated with the operations of
    theories/Spec/ArrOps.v: an index or a size [i : int] of the VM is
    passed to the OCaml code as the integer [Uint63.to_Z i] (adaptation A2
    of Parray.ml). *)

Set Implicit Arguments.
From CFML Require Import WPLib Stdlib.
From TLC Require Import LibListZ LibMap LibSet.
From Stdlib Require Import List ZArith Lia.
From Corelib Require Import PrimInt63.
From Stdlib Require Uint63.
From EXAMPLES Require Import ArrOps Parray_proof.
From EXAMPLES Require Parray_ml.

Section Bridge.
Context {A : Type} {IA : Inhab A}.
Implicit Types (l : list A) (d e : A).

Lemma tlc_length l : LibList.length l = List.length l.
Proof.
  induction l as [|x l IH]; [apply LibList.length_nil|]. rewrite LibList.length_cons, IH. reflexivity.
Qed.

Lemma llength_eq l : LibListZ.length l = Z.of_nat (List.length l).
Proof. unfold LibListZ.length. rewrite tlc_length. reflexivity. Qed.

Lemma read_nth l (n : Z) (b : A) :
  0 <= n < LibListZ.length l -> LibContainer.read l n = List.nth (Z.to_nat n) l b.
Proof.
  revert n; induction l as [|x l IH]; intros n Hn; rewrite llength_eq in Hn; cbn [List.length] in Hn; rewrite ?Nat2Z.inj_succ in Hn.
  { math. }
  rewrite read_cons_case. case_if as C.
  { subst n. reflexivity. }
  { rewrite (IH (n - 1)%Z); [|rewrite llength_eq; math].
    replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by math. reflexivity. }
Qed.

Lemma update_list_set l (n : Z) e :
  0 <= n < LibListZ.length l -> LibContainer.update l n e = list_set l (Z.to_nat n) e.
Proof.
  revert n; induction l as [|x l IH]; intros n Hn; rewrite llength_eq in Hn; cbn [List.length] in Hn; rewrite ?Nat2Z.inj_succ in Hn.
  { math. }
  rewrite update_cons_case; [|rewrite index_eq_inbound, llength_eq; cbn [List.length]; rewrite Nat2Z.inj_succ; math].
  case_if as C.
  { subst n. reflexivity. }
  { rewrite (IH (n - 1)%Z); [|rewrite llength_eq; math].
    replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by math. reflexivity. }
Qed.

Lemma make_repeat (k : nat) e : LibListZ.make (Z.of_nat k) e = List.repeat e k.
Proof.
  induction k as [|k IH].
  { apply make_zero. }
  { rewrite Nat2Z.inj_succ, <- Z.add_1_r, make_succ_l; [|math]. rewrite IH. reflexivity. }
Qed.

Lemma list_set_overflow k e l : (List.length l <= k)%nat -> list_set l k e = l.
Proof.
  revert k; induction l as [|x l IH]; intros [|k] Hk; simpl in *; auto; try math.
  f_equal. apply IH. math.
Qed.

Lemma to_Z_nonneg (i : PrimInt63.int) : (0 <= Uint63.to_Z i)%Z.
Proof. destruct (Uint63.to_Z_bounded i); math. Qed.

Lemma out_of_bounds_ge l (x : Z) : (0 <= x)%Z -> ~ (0 <= x < LibListZ.length l) ->
  (Z.of_nat (List.length l) <= x)%Z.
Proof.
  intros Hx C. rewrite llength_eq in C.
  destruct (Z_lt_le_dec x (Z.of_nat (List.length l))) as [h|h]; [|exact h].
  false C. split; math.
Qed.

Lemma lget_arr_get l d (i : PrimInt63.int) : lget l d (Uint63.to_Z i) = arr_get l d i.
Proof.
  pose proof (to_Z_nonneg i) as Hi. pose proof (int_nat_Z i) as Hn.
  unfold lget, arr_get. case_if as C.
  { rewrite (read_nth _ d C). reflexivity. }
  { pose proof (out_of_bounds_ge l Hi C) as Hge. rewrite nth_overflow; auto.
    apply Nat2Z.inj_le. rewrite Hn. exact Hge. }
Qed.

Lemma lset_arr_set l (i : PrimInt63.int) e : lset l (Uint63.to_Z i) e = arr_set l i e.
Proof.
  pose proof (to_Z_nonneg i) as Hi. pose proof (int_nat_Z i) as Hn.
  unfold lset, arr_set. case_if as C.
  { rewrite (update_list_set _ _ C). reflexivity. }
  { pose proof (out_of_bounds_ge l Hi C) as Hge. rewrite list_set_overflow; auto.
    apply Nat2Z.inj_le. rewrite Hn. exact Hge. }
Qed.

Lemma lmake_arr_make (n : PrimInt63.int) d : lmake (Uint63.to_Z n) d = arr_make n d.
Proof.
  pose proof (to_Z_nonneg n) as Hn. pose proof (int_nat_Z n) as Hn'.
  pose proof max_length_Z as Hm.
  unfold lmake, ltrunc, arr_make, trunc_size.
  destruct (leb n max_length) eqn:E.
  { apply Uint63.leb_spec in E. rewrite Hm in E. case_if as C.
    { rewrite <- Hn', make_repeat. reflexivity. }
    { assert (Ex : Uint63.to_Z n = 4194303%Z).
      { destruct (Z_lt_le_dec (Uint63.to_Z n) 4194303) as [h|h]; [|lia].
        false C. split; math. }
      rewrite <- Ex, <- Hn', make_repeat. reflexivity. } }
  { case_if as C.
    { assert (Uint63.to_Z n <= Uint63.to_Z max_length)%Z as h.
      { rewrite Hm. destruct C as [_ C]. math. }
      apply Uint63.leb_spec in h. congruence. }
    { rewrite <- max_length_nat_Z, make_repeat. reflexivity. } }
Qed.

Lemma llength_arr_length l : (List.length l <= max_length_nat)%nat ->
  LibListZ.length l = Uint63.to_Z (arr_length l).
Proof. intros H. rewrite llength_eq, arr_length_spec; auto. Qed.

End Bridge.

Import Parray_ml.

Section Specs.
Context {A : Type} {EA : Enc A} {IA : Inhab A}.
Implicit Types (D : loc -> list A) (d e : A).

Theorem get_arrops : forall S D d (p : loc) (i : PrimInt63.int),
  p \in S ->
  SPEC (Parray_ml.get p (Uint63.to_Z i))
    PRE (Fam S D d)
    POST (fun (x : A) => \[x = arr_get (D p) d i] \* Fam S D d).
Proof. introv Hp. rewrite <- lget_arr_get. exact (get_spec _ _ Hp). Qed.

Theorem set_arrops : forall S D d (p : loc) (i : PrimInt63.int) e,
  p \in S ->
  SPEC (Parray_ml.set p (Uint63.to_Z i) e)
    PRE (Fam S D d)
    POST (fun (t : loc) => \exists S' D', Fam S' D' d \*
      \[S \c S' /\ t \in S' /\ (forall q, q \in S -> D' q = D q) /\ D' t = arr_set (D p) i e]).
Proof. introv Hp. rewrite <- lset_arr_set. exact (set_spec _ _ _ Hp). Qed.

Theorem make_arrops : forall (n : PrimInt63.int) d,
  SPEC (Parray_ml.make (Uint63.to_Z n) d)
    PRE \[]
    POST (fun (p : loc) => Fam '{p} (fun _ => arr_make n d) d).
Proof. intros. rewrite <- lmake_arr_make. apply make_spec. Qed.

Theorem length_arrops : forall S D d (p : loc),
  p \in S -> (List.length (D p) <= max_length_nat)%nat ->
  SPEC (Parray_ml.length p)
    PRE (Fam S D d)
    POST (fun (m : int) => \[m = Uint63.to_Z (arr_length (D p))] \* Fam S D d).
Proof. introv Hp Hl. rewrite <- llength_arr_length; auto. apply length_spec. exact Hp. Qed.

End Specs.
