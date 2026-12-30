(** * The primitive arrays and their semantics

    Rocq's primitive arrays ([PArray], kernel/parray.ml) as logical
    values: a handle is a list of elements and a default, [(l, d)]. The
    six operations of [CPrimitives] on arrays ([Arraymake], [Arrayget],
    [Arraydefault], [Arrayset], [Arraycopy], [Arraylength],
    cPrimitives.ml:67-72) compute on those values as [Parray] does on the
    logical value of its handles (parray.ml:104-167): reading out of
    bounds gives the default, writing out of bounds changes nothing, and
    [make] truncates its size to [max_length] (parray.ml:71-80).
    Indices are unsigned 63-bit integers.

    The semantics is shared by every layer: each layer gives its view of
    an integer and of an array ([arr_eval]'s [as_int], [as_arr]) and
    builds the result from [arr_res]. That [Parray] implements these
    functions is trusted (README.theorems.md); the lemmas at the end
    restate Rocq's [ArrayAxioms] on them, as a check of the definitions. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List ZArith Lia.
From Corelib Require Import PrimInt63.
From Stdlib Require Uint63.
Import ListNotations.

(** The operations, [CPrimitives.t] restricted to arrays, in the order of
    [Vmsymtable.eval_caml_prim]'s table index (vmsymtable.ml:213-219). *)
Inductive arr_op : Set :=
| Arraymake | Arrayget | Arraydefault | Arrayset | Arraycopy | Arraylength.

Definition arr_op_eqb (a b : arr_op) : bool :=
  match a, b with
  | Arraymake, Arraymake | Arrayget, Arrayget | Arraydefault, Arraydefault
  | Arrayset, Arrayset | Arraycopy, Arraycopy | Arraylength, Arraylength => true
  | _, _ => false
  end.

Lemma arr_op_eqb_spec a b : reflect (a = b) (arr_op_eqb a b).
Proof. by case: a; case: b; constructor. Qed.

(** The number of real arguments ([CPrimitives.arity] minus the one type
    parameter, cPrimitives.ml:373-384, 461-466). *)
Definition arr_nargs (op : arr_op) : nat :=
  match op with
  | Arraymake | Arrayget => 2
  | Arrayset => 3
  | Arraydefault | Arraycopy | Arraylength => 1
  end.

(** The index of the operation in the table of OCaml closures
    ([Vmsymtable.eval_caml_prim]). *)
Definition arr_index (op : arr_op) : nat :=
  match op with
  | Arraymake => 0 | Arrayget => 1 | Arraydefault => 2
  | Arrayset => 3 | Arraycopy => 4 | Arraylength => 5
  end.

Definition max_length : int := 4194303%uint63.
Definition max_length_nat : nat := Z.to_nat 4194303%Z.

Definition int_nat (i : int) : nat := Z.to_nat (Uint63.to_Z i).

(** The size of [make n]: [n], or [max_length] beyond it (parray.ml:77-80;
    [ArrayAxioms.length_make]). *)
Definition trunc_size (n : int) : nat :=
  if leb n max_length then int_nat n else max_length_nat.

Section Ops.
Context {A : Type}.
Implicit Types (l : list A) (d e : A).

Definition arr_get l d (i : int) : A := nth (int_nat i) l d.

Fixpoint list_set l (n : nat) e : list A :=
  match l, n with
  | [], _ => []
  | _ :: l, 0 => e :: l
  | x :: l, S n => x :: list_set l n e
  end.

Definition arr_set l (i : int) e : list A := list_set l (int_nat i) e.

Definition arr_make (n : int) d : list A := repeat d (trunc_size n).

Definition arr_length l : int := Uint63.of_Z (Z.of_nat (length l)).

(** The result of an operation: an element (get, default), an integer
    (length) or the value of an array (make, set, copy). *)
Inductive arr_res : Type :=
| ARval (v : A)
| ARint (i : int)
| ARarr (l : list A) (d : A).

(** An operation on its real arguments, in order, seen through a layer's
    views of integers and arrays. The element arguments of [make] and
    [set] are not looked at. *)
Definition arr_eval (as_int : A -> option int) (as_arr : A -> option (list A * A))
    (op : arr_op) (args : list A) : option arr_res :=
  match op, args with
  | Arraymake, [n; v] =>
      match as_int n with Some n => Some (ARarr (arr_make n v) v) | None => None end
  | Arrayget, [t; i] =>
      match as_arr t, as_int i with
      | Some (l, d), Some i => Some (ARval (arr_get l d i))
      | _, _ => None
      end
  | Arraydefault, [t] =>
      match as_arr t with Some (_, d) => Some (ARval d) | None => None end
  | Arrayset, [t; i; v] =>
      match as_arr t, as_int i with
      | Some (l, d), Some i => Some (ARarr (arr_set l i v) d)
      | _, _ => None
      end
  | Arraycopy, [t] =>
      match as_arr t with Some (l, d) => Some (ARarr l d) | None => None end
  | Arraylength, [t] =>
      match as_arr t with Some (l, _) => Some (ARint (arr_length l)) | None => None end
  | _, _ => None
  end.

End Ops.
Arguments arr_res : clear implicits.

Lemma arr_eval_nargs {A} as_int as_arr op (args : list A) r :
  arr_eval as_int as_arr op args = Some r -> length args = arr_nargs op.
Proof.
  case: op; case: args => [|a [|b [|c [|? ?]]]] //=;
    repeat match goal with |- context [match ?x with _ => _ end] => case: x => // end.
Qed.

(** ** [ArrayAxioms] on the logical arrays *)

Section Axioms.
Context {A : Type}.
Implicit Types (l : list A) (d e : A).

Definition in_bounds (i : int) l : bool := ltb i (arr_length l).

Lemma max_length_nat_Z : Z.of_nat max_length_nat = 4194303%Z.
Proof. by rw /max_length_nat Z2Nat.id. Qed.

Lemma max_length_Z : Uint63.to_Z max_length = 4194303%Z.
Proof. by vm_compute. Qed.

Lemma max_length_wB : (4194303 < Uint63.wB)%Z.
Proof. by vm_compute. Qed.

Lemma int_nat_Z i : Z.of_nat (int_nat i) = Uint63.to_Z i.
Proof. by rw /int_nat Z2Nat.id //; case: (Uint63.to_Z_bounded i). Qed.

Lemma int_nat_inj i j : int_nat i = int_nat j -> i = j.
Proof. by move=> h; apply: Uint63.to_Z_inj; rw -!int_nat_Z h. Qed.

Lemma int_nat_of_nat n : (Z.of_nat n <= 4194303)%Z ->
  int_nat (Uint63.of_Z (Z.of_nat n)) = n.
Proof.
  move=> h; rw /int_nat Uint63.of_Z_spec Z.mod_small ?Nat2Z.id //.
  have := max_length_wB; lia.
Qed.

Lemma arr_length_spec l : length l <= max_length_nat ->
  Uint63.to_Z (arr_length l) = Z.of_nat (length l).
Proof.
  move=> h; rw /arr_length Uint63.of_Z_spec Z.mod_small //.
  have := max_length_wB; have := max_length_nat_Z; lia.
Qed.

Lemma list_set_length l n e : length (list_set l n e) = length l.
Proof. by elim: l n => [|x l IH] [|n] //=; rw IH. Qed.

Lemma nth_list_set_same l n e d : n < length l -> nth n (list_set l n e) d = e.
Proof. elim: l n => [|x l IH] [|n] /= h //; try lia; apply: IH; lia. Qed.

Lemma nth_list_set_other l n m e d : n <> m -> nth m (list_set l n e) d = nth m l d.
Proof. elim: l n m => [|x l IH] [|n] [|m] //= h; apply: IH; lia. Qed.

Lemma arr_get_out_of_bounds l d i : length l <= max_length_nat ->
  in_bounds i l = false -> arr_get l d i = d.
Proof.
  move=> h hb; rw /arr_get nth_overflow //.
  have : ~ (Uint63.to_Z i < Uint63.to_Z (arr_length l))%Z
    by move/Uint63.ltb_spec; rw /in_bounds in hb; rw hb.
  rw arr_length_spec // -int_nat_Z; lia.
Qed.

Lemma arr_get_set_same l d i e : length l <= max_length_nat ->
  in_bounds i l = true -> arr_get (arr_set l i e) d i = e.
Proof.
  move=> h /Uint63.ltb_spec; rw arr_length_spec // -int_nat_Z => hi.
  apply: nth_list_set_same; lia.
Qed.

Lemma arr_get_set_other l d i j e : i <> j -> arr_get (arr_set l i e) d j = arr_get l d j.
Proof. by move=> hij; apply: nth_list_set_other => /int_nat_inj. Qed.

Lemma arr_get_make n d i : arr_get (arr_make n d) d i = d.
Proof. exact: nth_repeat. Qed.

Lemma arr_length_make n d :
  arr_length (arr_make n d) = if leb n max_length then n else max_length.
Proof.
  rw /arr_length /arr_make repeat_length /trunc_size.
  case: leb.
  - by rw int_nat_Z Uint63.of_to_Z.
  - by rw max_length_nat_Z.
Qed.

Lemma arr_length_set l i e : arr_length (arr_set l i e) = arr_length l.
Proof. by rw /arr_length /arr_set list_set_length. Qed.

Lemma arr_make_length n d : length (arr_make n d) <= max_length_nat.
Proof.
  rw /arr_make repeat_length /trunc_size.
  case E: leb => //; move/Uint63.leb_spec: E; rw max_length_Z -int_nat_Z.
  have := max_length_nat_Z; lia.
Qed.

Lemma arr_set_length l i e : length (arr_set l i e) = length l.
Proof. exact: list_set_length. Qed.

Lemma arr_ext l1 l2 d : length l1 <= max_length_nat -> length l2 <= max_length_nat ->
  arr_length l1 = arr_length l2 ->
  (forall i, in_bounds i l1 = true -> arr_get l1 d i = arr_get l2 d i) -> l1 = l2.
Proof.
  move=> h1 h2 hl hg.
  have e : length l1 = length l2.
    by apply: Nat2Z.inj; rw -!arr_length_spec // hl.
  apply: (nth_ext _ _ d d e) => n hn.
  have hn' : (Z.of_nat n <= 4194303)%Z by have := max_length_nat_Z; lia.
  have := hg (Uint63.of_Z (Z.of_nat n)); rw /arr_get int_nat_of_nat //; apply.
  apply/Uint63.ltb_spec; rw arr_length_spec // -int_nat_Z int_nat_of_nat //; lia.
Qed.

End Axioms.
