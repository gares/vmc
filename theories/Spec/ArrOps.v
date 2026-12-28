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
From Stdlib Require Import List ZArith.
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

(* lot A *)
Lemma arr_get_out_of_bounds l d i : length l <= max_length_nat ->
  in_bounds i l = false -> arr_get l d i = d.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_get_set_same l d i e : length l <= max_length_nat ->
  in_bounds i l = true -> arr_get (arr_set l i e) d i = e.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_get_set_other l d i j e : i <> j -> arr_get (arr_set l i e) d j = arr_get l d j.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_get_make n d i : arr_get (arr_make n d) d i = d.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_length_make n d :
  arr_length (arr_make n d) = if leb n max_length then n else max_length.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_length_set l i e : arr_length (arr_set l i e) = arr_length l.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_make_length n d : length (arr_make n d) <= max_length_nat.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_set_length l i e : length (arr_set l i e) = length l.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_ext l1 l2 d : length l1 <= max_length_nat -> length l2 <= max_length_nat ->
  arr_length l1 = arr_length l2 ->
  (forall i, in_bounds i l1 = true -> arr_get l1 d i = arr_get l2 d i) -> l1 = l2.
Admitted. (* INTERFACE: to prove *)

End Axioms.
