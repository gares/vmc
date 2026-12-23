(** * Write-once arrays

    An array that is filled from the first cell to the last, each cell
    being written exactly once. It is a primitive array ([PArray]) paired
    with a primitive integer, the number of the cells written so far.

    - [push] writes the next cell; there is no other way to write.
    - [get] asks for a proof that the cell is written. The value given to
      [make] to fill the array can never be read through it.
    - [to_array] copies the written cells to a primitive array. It is meant
      to be called once, at the end.

    Primitive arrays are persistent: each [PArray.set] allocates, so that
    the old version of the array can still be read. Here it is not needed: a
    cell that is written never changes, so the old versions can share one
    mutable array with the new one. The extraction can therefore replace this
    module by a mutable array ([tools/writeonce/], which also measures it).
    The module type [WRITE_ONCE] is what such an implementation is trusted to
    satisfy; [WriteOnce] proves it for the pair.

    One case needs care: two [push]es on the same version, which write the same
    cell twice. The specification allows it (the results are two different
    arrays), so a mutable implementation must detect it and copy, or its
    users must be known not to do it. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith Lia List.
From Stdlib Require Import Uint63.
From Stdlib Require PArray.

Local Open Scope uint63_scope.

Module Type WRITE_ONCE.
  Parameter t : Type -> Type.

  (** [make n d]: no cell is written, there is room for [n] cells (at most
      [PArray.max_length]). [d] fills the cells and is the default value of
      the result of [to_array]. *)
  Parameter make : forall {A}, int -> A -> t A.
  Parameter default : forall {A}, t A -> A.
  Parameter capacity : forall {A}, t A -> int.
  (** The number of the cells written. *)
  Parameter length : forall {A}, t A -> int.
  (** Writes the next cell. As [PArray.set], it does nothing out of bounds,
      i.e. if the array is full. *)
  Parameter push : forall {A}, t A -> A -> t A.
  Parameter get : forall {A} (b : t A) (i : int), (i <? length b) = true -> A.
  Parameter to_array : forall {A}, t A -> PArray.array A.

  Section Specs.
  Context {A : Type}.
  Implicit Types (b : t A) (x d : A) (i n : int).

  Axiom length_capacity : forall b, (length b <=? capacity b) = true.
  Axiom capacity_max : forall b, (capacity b <=? PArray.max_length) = true.

  Axiom default_make : forall n d, default (make n d) = d.
  Axiom length_make : forall n d, length (make n d) = 0.
  Axiom capacity_make : forall n d,
    capacity (make n d) = if n <=? PArray.max_length then n else PArray.max_length.

  Axiom default_push : forall b x, default (push b x) = default b.
  Axiom capacity_push : forall b x, capacity (push b x) = capacity b.
  Axiom push_full : forall b x, (length b <? capacity b) = false -> push b x = b.
  Axiom length_push : forall b x,
    (length b <? capacity b) = true -> length (push b x) = length b + 1.

  (** The cell just written, and the older ones, which do not change. *)
  Axiom get_push_new : forall b x H, (length b <? capacity b) = true ->
    get (push b x) (length b) H = x.
  Axiom get_push_old : forall b x i H H', get (push b x) i H = get b i H'.

  Axiom default_to_array : forall b, PArray.default (to_array b) = default b.
  Axiom length_to_array : forall b, PArray.length (to_array b) = length b.
  Axiom get_to_array : forall b i H, PArray.get (to_array b) i = get b i H.
  End Specs.
End WRITE_ONCE.

(** ** The implementation on primitive arrays *)

Module WriteOnce <: WRITE_ONCE.

  Record buffer (A : Type) := Buffer { cells : PArray.array A; written : int }.
  Arguments Buffer {A}.
  Arguments cells {A}.
  Arguments written {A}.
  Definition t := buffer.

  Definition make {A} (n : int) (d : A) : t A := Buffer (PArray.make n d) 0.
  Definition default {A} (b : t A) : A := PArray.default (cells b).
  Definition capacity {A} (b : t A) : int := PArray.length (cells b).

  (** [written b] is never above the capacity. The test avoids a proof of
      it in the record, which [vm_compute] would build at each [push]. *)
  Definition length {A} (b : t A) : int :=
    if written b <=? capacity b then written b else capacity b.

  Definition push {A} (b : t A) (x : A) : t A :=
    let n := length b in
    if n <? capacity b then Buffer (PArray.set (cells b) n x) (n + 1) else b.

  Definition get {A} (b : t A) (i : int) (_ : (i <? length b) = true) : A :=
    PArray.get (cells b) i.

  (** Copies [k] cells, from cell [i]. *)
  Fixpoint copy_cells {A} (k : nat) (i : int) (src dst : PArray.array A) : PArray.array A :=
    match k with
    | O => dst
    | S k => copy_cells k (i + 1) src (PArray.set dst i (PArray.get src i))
    end.

  Definition to_array {A} (b : t A) : PArray.array A :=
    copy_cells (Z.to_nat (to_Z (length b))) 0 (cells b)
      (PArray.make (length b) (default b)).

  Section Specs.
  Context {A : Type}.
  Implicit Types (b : t A) (x d : A) (i n : int).

  Lemma length_capacity b : (length b <=? capacity b) = true.
  Proof.
  rw /length; case E: (written b <=? capacity b) => //.
  by apply/leb_spec; lia.
  Qed.

  Lemma capacity_max b : (capacity b <=? PArray.max_length) = true.
  Proof. exact: PArray.leb_length. Qed.

  Lemma default_make n d : default (make n d) = d.
  Proof. exact: PArray.default_make. Qed.

  Lemma length_make n d : length (make n d) = 0.
  Proof.
  rw /length /=; have -> // : (0 <=? capacity (make n d)) = true.
  by apply/leb_spec; case: (to_Z_bounded (capacity (make n d))).
  Qed.

  Lemma capacity_make n d :
    capacity (make n d) = if n <=? PArray.max_length then n else PArray.max_length.
  Proof. exact: PArray.length_make. Qed.

  Lemma default_push b x : default (push b x) = default b.
  Proof. by rw /push; case: ifP => // _; exact: PArray.default_set. Qed.

  Lemma capacity_push b x : capacity (push b x) = capacity b.
  Proof. by rw /push; case: ifP => // _; exact: PArray.length_set. Qed.

  Lemma push_full b x : (length b <? capacity b) = false -> push b x = b.
  Proof. by rw /push => ->. Qed.

  Lemma succ_spec i n : (i <? n) = true -> to_Z (i + 1) = (to_Z i + 1)%Z.
  Proof.
  move=> /ltb_spec H; rw add_spec to_Z_1 Z.mod_small //.
  by have := to_Z_bounded i; have := to_Z_bounded n; lia.
  Qed.

  Lemma length_push b x :
    (length b <? capacity b) = true -> length (push b x) = length b + 1.
  Proof.
  move=> H; rw {1}/length capacity_push /push H /=.
  have -> // : (length b + 1 <=? capacity b) = true.
  by apply/leb_spec; rw (succ_spec _ _ H); move/ltb_spec: H; lia.
  Qed.

  Lemma get_push_new b x H :
    (length b <? capacity b) = true -> get (push b x) (length b) H = x.
  Proof. by move=> Hb; rw /get /push Hb /= PArray.get_set_same. Qed.

  Lemma get_push_old b x i H H' : get (push b x) i H = get b i H'.
  Proof.
  rw /get /push; case: ifP => //= _; apply: PArray.get_set_other => E.
  by move/ltb_spec: H'; rw E; lia.
  Qed.

  Lemma copy_cells_length k i (src dst : PArray.array A) :
    PArray.length (copy_cells k i src dst) = PArray.length dst.
  Proof. by elim: k i dst => //= k IH i dst; rw IH PArray.length_set. Qed.

  Lemma copy_cells_default k i (src dst : PArray.array A) :
    PArray.default (copy_cells k i src dst) = PArray.default dst.
  Proof. by elim: k i dst => //= k IH i dst; rw IH PArray.default_set. Qed.

  Lemma copy_cells_get k i (src dst : PArray.array A) j :
    (to_Z i + Z.of_nat k = to_Z (PArray.length dst))%Z ->
    (to_Z j < to_Z (PArray.length dst))%Z ->
    PArray.get (copy_cells k i src dst) j =
    if (to_Z i <=? to_Z j)%Z then PArray.get src j else PArray.get dst j.
  Proof.
  elim: k i dst => [|k IH] i dst Hk Hj /=.
    by case: Z.leb_spec => //; lia.
  have Hi : (i <? PArray.length dst) = true by apply/ltb_spec; lia.
  have Hs := succ_spec _ _ Hi.
  rw IH ?PArray.length_set ?Hs //; first lia.
  case: (Z.leb_spec (to_Z i) (to_Z j)) => H1; case: Z.leb_spec => H2 //; try lia.
  - have -> : j = i by apply: to_Z_inj; lia.
    exact: PArray.get_set_same.
  - by apply: PArray.get_set_other => E; move: H1; rw E; lia.
  Qed.

  Lemma length_cells b d : PArray.length (PArray.make (length b) d) = length b.
  Proof.
  rw PArray.length_make; have -> // : (length b <=? PArray.max_length) = true.
  apply/leb_spec; move/leb_spec: (length_capacity b); move/leb_spec: (capacity_max b); lia.
  Qed.

  Lemma default_to_array b : PArray.default (to_array b) = default b.
  Proof. by rw /to_array copy_cells_default PArray.default_make. Qed.

  Lemma length_to_array b : PArray.length (to_array b) = length b.
  Proof. by rw /to_array copy_cells_length length_cells. Qed.

  Lemma get_to_array b i H : PArray.get (to_array b) i = get b i H.
  Proof.
  have B := to_Z_bounded (length b); have Bi := to_Z_bounded i.
  rw /to_array copy_cells_get ?length_cells ?to_Z_0; first by rw Z2Nat.id; lia.
    exact/ltb_spec.
  by case: Z.leb_spec => //; lia.
  Qed.
  End Specs.
End WriteOnce.

(** ** Writing a list

    Only from the specification, so for any implementation. *)

Module WriteList (W : WRITE_ONCE).

  Fixpoint push_list {A} (l : list A) (b : W.t A) : W.t A :=
    match l with
    | nil => b
    | x :: l => push_list l (W.push b x)
    end.

  Section Specs.
  Context {A : Type}.
  Implicit Types (b : W.t A) (l : list A).

  Definition has_room b l : Prop :=
    (to_Z (W.length b) + Z.of_nat (List.length l) <= to_Z (W.capacity b))%Z.

  Lemma has_room_cons b x l : has_room b (x :: l) ->
    (W.length b <? W.capacity b) = true /\
    to_Z (W.length (W.push b x)) = (to_Z (W.length b) + 1)%Z /\
    has_room (W.push b x) l.
  Proof.
  rw /has_room /= => H.
  have Hb : (W.length b <? W.capacity b) = true by apply/ltb_spec; lia.
  have E : to_Z (W.length (W.push b x)) = (to_Z (W.length b) + 1)%Z.
    rw W.length_push // add_spec to_Z_1 Z.mod_small //.
    by have := to_Z_bounded (W.length b); have := to_Z_bounded (W.capacity b); lia.
  by rw E W.capacity_push; split=> //; split=> //; lia.
  Qed.

  Lemma length_push_list l b : has_room b l ->
    to_Z (W.length (push_list l b)) = (to_Z (W.length b) + Z.of_nat (List.length l))%Z.
  Proof.
  elim: l b => [|x l IH] b /=; first by lia.
  by move=> /has_room_cons [_ [E H]]; rw IH // E; lia.
  Qed.

  Lemma get_push_list_old l b i H H' : W.get (push_list l b) i H = W.get b i H'.
  Proof.
  elim: l b H H' => [|x l IH] b /= H H'.
    by rw (Eqdep_dec.UIP_dec Bool.bool_dec H H').
  have H1 : (i <? W.length (W.push b x)) = true.
    case E: (W.length b <? W.capacity b); last by rw W.push_full.
    rw W.length_push //; apply/ltb_spec; rw add_spec to_Z_1.
    move/ltb_spec: H'; move/ltb_spec: E.
    have := to_Z_bounded (W.capacity b); have := to_Z_bounded (W.length b) => ? ? ? ?.
    by rw Z.mod_small; lia.
  by rw (IH _ H H1); exact: W.get_push_old.
  Qed.

  Lemma get_push_list l b i d H : has_room b l ->
    (to_Z (W.length b) <= to_Z i)%Z ->
    W.get (push_list l b) i H = List.nth (Z.to_nat (to_Z i - to_Z (W.length b))) l d.
  Proof.
  elim: l b H => [|x l IH] b /= H Hr Hi.
    by move/ltb_spec: (H); lia.
  have [Hb [E Hr']] := has_room_cons _ _ _ Hr.
  case: (Z.eq_dec (to_Z i) (to_Z (W.length b))) => Hi'.
  - rw Hi' Z.sub_diag /=; have Ei : i = W.length b by apply: to_Z_inj.
    move: H; rw Ei => H.
    have H1 : (W.length b <? W.length (W.push b x)) = true by apply/ltb_spec; lia.
    by rw (get_push_list_old _ _ _ H H1) W.get_push_new.
  - have Hi1 : (to_Z (W.length (W.push b x)) <= to_Z i)%Z by rw E; lia.
    rw (IH _ H Hr' Hi1) E.
    by have -> : Z.to_nat (to_Z i - to_Z (W.length b)) =
      S (Z.to_nat (to_Z i - (to_Z (W.length b) + 1))) by lia.
  Qed.

  (** The array built from a list that fits in it has the elements of the
      list, in order. *)
  Definition of_list (n : int) (d : A) (l : list A) : PArray.array A :=
    W.to_array (push_list l (W.make n d)).

  Theorem of_list_ok n d l :
    (to_Z n <= to_Z PArray.max_length)%Z -> (Z.of_nat (List.length l) <= to_Z n)%Z ->
    to_Z (PArray.length (of_list n d l)) = Z.of_nat (List.length l) /\
    forall i, (to_Z i < Z.of_nat (List.length l))%Z ->
      PArray.get (of_list n d l) i = List.nth (Z.to_nat (to_Z i)) l d.
  Proof.
  move=> Hn Hl.
  have Hr : has_room (W.make n d) l.
    rw /has_room W.length_make W.capacity_make to_Z_0.
    by have -> : (n <=? PArray.max_length) = true by apply/leb_spec.
  have E := length_push_list _ _ Hr; rw W.length_make to_Z_0 Z.add_0_l in E.
  split=> [|i Hi]; first by rw W.length_to_array.
  have H : (i <? W.length (push_list l (W.make n d))) = true by apply/ltb_spec; lia.
  rw (W.get_to_array _ _ H) (get_push_list _ _ _ d) // W.length_make to_Z_0 ?Z.sub_0_r //.
  by have := to_Z_bounded i; lia.
  Qed.
  End Specs.
End WriteList.
