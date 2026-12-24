(** * Write-once arrays

    An array that is filled from the first cell to the last, each cell being
    written exactly once: a primitive array ([PArray]) paired with a
    primitive integer, the number of the cells written so far.

    The interface is a monad, [WRITER]. A program of type [M E A] writes
    elements of type [E] and returns a value of type [A]:
    - [push] writes the next cell; there is no other way to write;
    - [read] gives [None] for a cell that is not written, so the value that
      fills the array at its creation cannot be read;
    - [run] creates the array, runs a program on it, and copies the cells
      written to a primitive array, at the very end.

    The array itself is never a value of the program, and [M] is abstract
    outside the module [Writer]. So the array is used linearly: no program
    can keep an old version and write to it again. The extraction can
    therefore replace the persistent array by a mutable one
    ([tools/writeonce/], which also measures it): it replaces the module
    [Cells] below, which only [Writer] may use. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith Lia List.
From Stdlib Require Import Uint63.
From Stdlib Require PArray.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** Arrays as lists *)

Definition nat_of (i : int) : nat := Z.to_nat (to_Z i).
Definition int_of (k : nat) : int := of_Z (Z.of_nat k).

(** The first [n] cells, and all the cells, of a primitive array. *)
Definition cells_upto {E} (a : PArray.array E) (n : nat) : list E :=
  map (fun k => PArray.get a (int_of k)) (seq 0 n).
Definition elements {E} (a : PArray.array E) : list E :=
  cells_upto a (nat_of (PArray.length a)).

(** The number of cells of [PArray.make n d]. *)
Definition room (n : int) : nat :=
  nat_of (if n <=? PArray.max_length then n else PArray.max_length).

(** ** The interface *)

Module Type WRITER.
  (** Programs that write elements of type [E] and return an [A]. *)
  Parameter M : Type -> Type -> Type.

  Parameter ret : forall {E A}, A -> M E A.
  Parameter bind : forall {E A B}, M E A -> (A -> M E B) -> M E B.
  (** Writes the next cell. As [PArray.set], it does nothing out of bounds,
      i.e. if the array is full. *)
  Parameter push : forall {E}, E -> M E unit.
  (** The number of the cells written. *)
  Parameter length : forall {E}, M E int.
  Parameter read : forall {E}, int -> M E (option E).
  (** [run n d m] runs [m] on a new array with room for [n] cells (at most
      [PArray.max_length]). [d] is the default value of the result. *)
  Parameter run : forall {E A}, int -> E -> M E A -> A * PArray.array E.

  (** [implements m g]: on an array with room for [c] cells where the list
      [l] is written, [m] returns the value and leaves the list [g c l]. *)
  Parameter implements : forall {E A}, M E A -> (nat -> list E -> A * list E) -> Prop.

  Section Specs.
  Context {E A B : Type}.

  Axiom implements_ext : forall (m : M E A) g h,
    (forall c l, g c l = h c l) -> implements m g -> implements m h.
  Axiom implements_ret : forall a : A,
    implements (ret (E := E) a) (fun _ l => (a, l)).
  (** [f] only matters on the values that [m] can return. *)
  Axiom implements_bind : forall (m : M E A) (f : A -> M E B) g h,
    implements m g -> (forall a, (exists c l, fst (g c l) = a) -> implements (f a) (h a)) ->
    implements (bind m f) (fun c l => let (a, l') := g c l in h a c l').
  Axiom implements_push : forall x : E,
    implements (push x) (fun c l => (tt, if (List.length l <? c)%nat then l ++ [x] else l)).
  Axiom implements_length :
    implements (E := E) length (fun _ l => (int_of (List.length l), l)).
  Axiom implements_read : forall i,
    implements (E := E) (read i) (fun _ l => (nth_error l (nat_of i), l)).

  Axiom run_ok : forall n d (m : M E A) g, implements m g ->
    fst (run n d m) = fst (g (room n) []) /\
    elements (snd (run n d m)) = snd (g (room n) []) /\
    PArray.default (snd (run n d m)) = d.
  End Specs.
End WRITER.

(** ** The array

    Only for [Writer], and for the extraction, which replaces [t], [make],
    [push], [length], [read] and [to_array] by operations on a mutable array.

    [length] and [read] also return the array. In Rocq this is useless, but
    the extraction may move a pure computation after the next one; since the
    next operation takes the array that they return, it cannot be a [push]
    that runs before the reading. *)

Module Cells.
  Record buffer (E : Type) := Cells { cells : PArray.array E; written : int }.
  Arguments Cells {E}.
  Arguments cells {E}.
  Arguments written {E}.
  (* a definition, so that the extraction can replace it *)
  Definition t := buffer.

  Definition make {E} (n : int) (d : E) : t E := Cells (PArray.make n d) 0.
  Definition push {E} (b : t E) (x : E) : t E :=
    if written b <? PArray.length (cells b)
    then Cells (PArray.set (cells b) (written b) x) (written b + 1) else b.
  Definition length {E} (b : t E) : int * t E := (written b, b).
  Definition read {E} (b : t E) (i : int) : option E * t E :=
    (if i <? written b then Some (PArray.get (cells b) i) else None, b).

  (** Copies [k] cells, from cell [i]. *)
  Fixpoint copy {E} (k : nat) (i : int) (src dst : PArray.array E) : PArray.array E :=
    match k with
    | O => dst
    | S k => copy k (i + 1) src (PArray.set dst i (PArray.get src i))
    end.
  Definition to_array {E} (b : t E) : PArray.array E :=
    copy (nat_of (written b)) 0 (cells b)
      (PArray.make (written b) (PArray.default (cells b))).

  Section Proofs.
  Context {E : Type}.
  Implicit Types (b : t E) (a src dst : PArray.array E) (x d : E) (i n : int).

  Definition ok b : Prop := (to_Z (written b) <= to_Z (PArray.length (cells b)))%Z.
  Definition contents b : list E := cells_upto (cells b) (nat_of (written b)).
  Definition capacity b : nat := nat_of (PArray.length (cells b)).

  Lemma nat_ofK i : Z.of_nat (nat_of i) = to_Z i.
  Proof. by rw /nat_of Z2Nat.id //; case: (to_Z_bounded i). Qed.

  Lemma int_of_spec k n : (Z.of_nat k <= to_Z n)%Z -> to_Z (int_of k) = Z.of_nat k.
  Proof. by move=> H; rw /int_of of_Z_spec Z.mod_small //; have := to_Z_bounded n; lia. Qed.

  Lemma int_ofK i : int_of (nat_of i) = i.
  Proof. by apply: to_Z_inj; rw (int_of_spec _ i) nat_ofK //; lia. Qed.

  Lemma succ_spec i n : (to_Z i < to_Z n)%Z -> to_Z (i + 1) = (to_Z i + 1)%Z.
  Proof.
  move=> H; rw add_spec to_Z_1 Z.mod_small //.
  by have := to_Z_bounded i; have := to_Z_bounded n; lia.
  Qed.

  Lemma length_contents b : List.length (contents b) = nat_of (written b).
  Proof. by rw /contents /cells_upto length_map length_seq. Qed.

  Lemma cells_upto_ext a a' n :
    (forall i, (to_Z i < to_Z n)%Z -> PArray.get a i = PArray.get a' i) ->
    cells_upto a (nat_of n) = cells_upto a' (nat_of n).
  Proof.
  move=> H; apply: map_ext_in => k /in_seq Hk; apply: H.
  by have := nat_ofK n => Hn; rw (int_of_spec _ n); lia.
  Qed.

  Lemma make_ok n d : ok (make n d).
  Proof. by rw /ok /make to_Z_0; case: (to_Z_bounded (PArray.length (PArray.make n d))). Qed.

  Lemma capacity_make n d : capacity (make n d) = room n.
  Proof. by rw /capacity /make PArray.length_make. Qed.

  Lemma push_spec b x : ok b ->
    ok (push b x) /\ capacity (push b x) = capacity b /\
    PArray.default (cells (push b x)) = PArray.default (cells b) /\
    contents (push b x) =
      if (List.length (contents b) <? capacity b)%nat then contents b ++ [x] else contents b.
  Proof.
  move=> Hb; rw length_contents /capacity /push.
  have Hw := nat_ofK (written b); have Hl := nat_ofK (PArray.length (cells b)).
  case E1: (written b <? PArray.length (cells b)); move/ltbP: E1 => E1; last first.
    by have -> : (nat_of (written b) <? nat_of (PArray.length (cells b)))%nat = false
      by apply/Nat.ltb_ge; lia.
  have -> : (nat_of (written b) <? nat_of (PArray.length (cells b)))%nat = true
    by apply/Nat.ltb_lt; lia.
  have Hs := succ_spec _ _ E1.
  rw /ok /contents /= PArray.length_set PArray.default_set; split; first by rw Hs; lia.
  split=> //; split=> //.
  have -> : nat_of (written b + 1) = S (nat_of (written b)).
    by have := nat_ofK (written b + 1); lia.
  rw {1}/cells_upto seq_S map_app /= int_ofK PArray.get_set_same; first by apply/ltb_spec.
  congr (_ ++ _); apply: cells_upto_ext => i Hi.
  by apply: PArray.get_set_other => H; move: Hi; rw H; lia.
  Qed.

  Lemma read_spec b i : fst (read b i) = nth_error (contents b) (nat_of i).
  Proof.
  have Hw := nat_ofK (written b); have Hi := nat_ofK i.
  rw /read /contents /cells_upto nth_error_map nth_error_seq /=.
  case E1: (i <? written b); move/ltbP: E1 => E1.
  - have -> : (nat_of i <? nat_of (written b))%nat = true by apply/Nat.ltb_lt; lia.
    by rw /= int_ofK.
  - by have -> : (nat_of i <? nat_of (written b))%nat = false by apply/Nat.ltb_ge; lia.
  Qed.

  Lemma copy_length k i src dst : PArray.length (copy k i src dst) = PArray.length dst.
  Proof. by elim: k i dst => //= k IH i dst; rw IH PArray.length_set. Qed.

  Lemma copy_default k i src dst : PArray.default (copy k i src dst) = PArray.default dst.
  Proof. by elim: k i dst => //= k IH i dst; rw IH PArray.default_set. Qed.

  Lemma copy_get k i src dst j :
    (to_Z i + Z.of_nat k = to_Z (PArray.length dst))%Z ->
    (to_Z j < to_Z (PArray.length dst))%Z ->
    PArray.get (copy k i src dst) j =
    if (to_Z i <=? to_Z j)%Z then PArray.get src j else PArray.get dst j.
  Proof.
  elim: k i dst => [|k IH] i dst Hk Hj /=.
    by case: Z.leb_spec => //; lia.
  have Hi : (to_Z i < to_Z (PArray.length dst))%Z by lia.
  have Hs := succ_spec _ _ Hi.
  rw IH ?PArray.length_set ?Hs //; first lia.
  case: (Z.leb_spec (to_Z i) (to_Z j)) => H1; case: Z.leb_spec => H2 //; try lia.
  - have -> : j = i by apply: to_Z_inj; lia.
    by apply: PArray.get_set_same; apply/ltb_spec.
  - by apply: PArray.get_set_other => H; move: H1; rw H; lia.
  Qed.

  Lemma to_array_spec b : ok b ->
    elements (to_array b) = contents b /\
    PArray.default (to_array b) = PArray.default (cells b).
  Proof.
  move=> Hb; rw /to_array copy_default PArray.default_make; split=> //.
  have L : PArray.length (PArray.make (written b) (PArray.default (cells b))) = written b.
    rw PArray.length_make; have -> // : (written b <=? PArray.max_length) = true.
    apply/leb_spec; move/leb_spec: (PArray.leb_length _ (cells b)); move: Hb; rw /ok; lia.
  rw /elements copy_length L; apply: cells_upto_ext => i Hi.
  rw copy_get ?L ?nat_ofK ?to_Z_0 //.
  by case: Z.leb_spec => //; have := to_Z_bounded i; lia.
  Qed.
  End Proofs.
End Cells.

(** ** The monad *)

Module Writer : WRITER.
  Definition M (E A : Type) : Type := Cells.t E -> A * Cells.t E.

  Definition ret {E A} (a : A) : M E A := fun b => (a, b).
  Definition bind {E A B} (m : M E A) (f : A -> M E B) : M E B :=
    fun b => let (a, b) := m b in f a b.
  Definition push {E} (x : E) : M E unit := fun b => (tt, Cells.push b x).
  Definition length {E} : M E int := fun b => Cells.length b.
  Definition read {E} (i : int) : M E (option E) := fun b => Cells.read b i.
  Definition run {E A} (n : int) (d : E) (m : M E A) : A * PArray.array E :=
    let (a, b) := m (Cells.make n d) in (a, Cells.to_array b).

  Definition implements {E A} (m : M E A) (g : nat -> list E -> A * list E) : Prop :=
    forall b, Cells.ok b ->
      Cells.ok (snd (m b)) /\ Cells.capacity (snd (m b)) = Cells.capacity b /\
      PArray.default (Cells.cells (snd (m b))) = PArray.default (Cells.cells b) /\
      g (Cells.capacity b) (Cells.contents b) = (fst (m b), Cells.contents (snd (m b))).

  Section Specs.
  Context {E A B : Type}.

  Lemma implements_ext (m : M E A) g h :
    (forall c l, g c l = h c l) -> implements m g -> implements m h.
  Proof. by move=> H Hm b /Hm; rw H. Qed.

  Lemma implements_ret (a : A) : implements (ret (E := E) a) (fun _ l => (a, l)).
  Proof. by []. Qed.

  Lemma implements_bind (m : M E A) (f : A -> M E B) g h :
    implements m g -> (forall a, (exists c l, fst (g c l) = a) -> implements (f a) (h a)) ->
    implements (bind m f) (fun c l => let (a, l') := g c l in h a c l').
  Proof.
  move=> Hm Hf b /Hm; rw /bind; case: (m b) => a b' /= [Hb' [Hc [Hd Eg]]].
  have Ha : exists c l, fst (g c l) = a by exists (Cells.capacity b), (Cells.contents b); rw Eg.
  by have [H1 [H2 [H3 H4]]] := Hf a Ha b' Hb'; rw Eg -Hc -Hd.
  Qed.

  Lemma implements_push (x : E) :
    implements (push x) (fun c l => (tt, if (List.length l <? c)%nat then l ++ [x] else l)).
  Proof. by move=> b /(Cells.push_spec b x) [H1 [H2 [H3 H4]]]; rw /= H4. Qed.

  Lemma implements_length :
    implements (E := E) length (fun _ l => (int_of (List.length l), l)).
  Proof. by move=> b Hb; rw Cells.length_contents Cells.int_ofK. Qed.

  Lemma implements_read i :
    implements (E := E) (read i) (fun _ l => (nth_error l (nat_of i), l)).
  Proof. by move=> b Hb; rw -Cells.read_spec. Qed.

  Lemma run_ok n d (m : M E A) g : implements m g ->
    fst (run n d m) = fst (g (room n) []) /\
    elements (snd (run n d m)) = snd (g (room n) []) /\
    PArray.default (snd (run n d m)) = d.
  Proof.
  move=> /(_ _ (Cells.make_ok n d)); rw Cells.capacity_make /run.
  have -> : Cells.contents (Cells.make n d) = [] by [].
  case: (m _) => a b /= [Hb [_ [Hd ->]]] /=.
  have [-> ->] := Cells.to_array_spec b Hb.
  by rw Hd PArray.default_make.
  Qed.
  End Specs.
End Writer.

(** ** Programs that append

    [appends m a w]: [m] returns [a] and writes the elements [w], as many
    as there is room for, whatever is written before. *)

Definition appends {E A} (m : Writer.M E A) (a : A) (w : list E) : Prop :=
  Writer.implements m (fun c l => (a, l ++ firstn (c - List.length l)%nat w)).

Section Appends.
Context {E A B : Type}.

Lemma appends_ret (a : A) : appends (E := E) (Writer.ret a) a [].
Proof.
apply: Writer.implements_ext (Writer.implements_ret a) => c l.
by rw firstn_nil app_nil_r.
Qed.

Lemma appends_bind (m : Writer.M E A) (f : A -> Writer.M E B) a w b w' :
  appends m a w -> appends (f a) b w' -> appends (Writer.bind m f) b (w ++ w').
Proof.
move=> Hm Hf.
have Hf' x : (exists c l, fst ((fun c l => (a, l ++ firstn (c - List.length l)%nat w)) c l) = x) ->
    appends (f x) b w' by move=> [c [l /= <-]].
apply: Writer.implements_ext (Writer.implements_bind _ _ _ _ Hm Hf') => c l /=.
rw -app_assoc firstn_app length_app length_firstn.
by have -> : (c - (List.length l + Nat.min (c - List.length l) (List.length w)) =
  c - List.length l - List.length w)%nat by lia.
Qed.

Lemma appends_push (x : E) : appends (Writer.push x) tt [x].
Proof.
apply: Writer.implements_ext (Writer.implements_push x) => c l.
case: Nat.ltb_spec => H.
- case Ec: (c - List.length l)%nat => [|k]; first lia.
  by rw /= firstn_nil.
- have -> : (c - List.length l = 0)%nat by lia.
  by rw app_nil_r.
Qed.

(** The result of [run]; the elements are those written if there is room for
    them. *)
Lemma run_appends n d (m : Writer.M E A) a w : appends m a w ->
  fst (Writer.run n d m) = a /\
  ((List.length w <= room n)%nat -> elements (snd (Writer.run n d m)) = w).
Proof.
move=> /(Writer.run_ok n d) [-> [-> _]]; split=> // H.
by rw /= Nat.sub_0_r firstn_all2.
Qed.
End Appends.

(** ** Writing a list *)

Fixpoint write_list {E} (l : list E) : Writer.M E unit :=
  match l with
  | [] => Writer.ret tt
  | x :: l => Writer.bind (Writer.push x) (fun _ => write_list l)
  end.

Lemma write_list_appends E (l : list E) : appends (write_list l) tt l.
Proof.
elim: l => [|x l IH] /=; first exact: appends_ret.
exact: appends_bind (appends_push x) IH.
Qed.

(** The array written from a list that fits in it has the elements of the
    list, in order. *)
Theorem run_write_list E n (d : E) (l : list E) : (List.length l <= room n)%nat ->
  elements (snd (Writer.run n d (write_list l))) = l.
Proof. by have [_] := run_appends n d _ _ _ (write_list_appends _ l). Qed.

(** ** Changing cells of the result *)

(** The list [l] with [x] in place of its [k]-th element. *)
Definition replace {E} (k : nat) (x : E) (l : list E) : list E :=
  firstn k l ++ x :: skipn (S k) l.

Lemma elements_set E (a : PArray.array E) i x : (to_Z i < to_Z (PArray.length a))%Z ->
  elements (PArray.set a i x) = replace (nat_of i) x (elements a).
Proof.
move=> Hi; rw /elements PArray.length_set.
have Hl := Cells.nat_ofK (PArray.length a); have Hk := Cells.nat_ofK i.
set n := nat_of (PArray.length a) in Hl *; set k := nat_of i in Hk *.
have Hs : seq 0 n = seq 0 k ++ k :: seq (S k) (n - S k).
  have E' : n = (k + S (n - S k))%nat by lia.
  by rw {1}E' seq_app.
have Hlen (f : nat -> E) : List.length (map f (seq 0 k)) = k by rw length_map length_seq.
rw /replace /cells_upto Hs !map_app; cbn [map].
rw firstn_app Hlen Nat.sub_diag firstn_O app_nil_r firstn_all2 ?Hlen //.
rw skipn_app Hlen skipn_all2 ?Hlen; first by lia.
have -> : (S k - k = 1)%nat by lia.
rw /= /k Cells.int_ofK PArray.get_set_same; first by apply/ltb_spec.
congr (_ ++ _ :: _); apply: map_ext_in => j /in_seq Hj; apply: PArray.get_set_other => H;
  have : to_Z (int_of j) = Z.of_nat j by [apply: (Cells.int_of_spec _ (PArray.length a)); lia];
  rw -H; lia.
Qed.
