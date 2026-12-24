(** Extraction of the write-once arrays (theories/Util/WriteOnceArray.v) and
    of the programs of the microbenchmark, three times:
    - [wo_pure.ml]: the array of the proofs, Rocq's persistent primitive
      array (the kernel's [Parray]);
    - [wo_mut.ml]: the operations of [Cells] are mapped to the OCaml module
      [Wobuf], a mutable array. This mapping is trusted;
    - [wo_noinline.ml]: as [wo_mut.ml], but the operations of the monad are not
      inlined, to measure what the inlining gains. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOCamlInt63 ExtrOCamlPArray.
From Stdlib Require Import List Uint63.
From Stdlib Require PArray.
From VMC.Util Require Import WriteOnceArray.
Import ListNotations.
Import Writer.

Local Open Scope uint63_scope.

(** ** Writing [n] elements, computed on the fly: [x], [x + 1], ... *)

Fixpoint fill (n : nat) (x : int) : M int unit :=
  match n with O => ret tt | S n => bind (push x) (fun _ => fill n (x + 1)) end.
Definition ints_wo (n : nat) (size : int) : PArray.array int := snd (run size 0 (fill n 0)).

(** The same with elements that are allocated. *)
Fixpoint fillb (n : nat) (x : int) : M (option int) unit :=
  match n with O => ret tt | S n => bind (push (Some x)) (fun _ => fillb n (x + 1)) end.
Definition boxed_wo (n : nat) (size : int) : PArray.array (option int) :=
  snd (run size None (fillb n 0)).

(** [n] elements, each written after asking for the position, as an emitter
    does. *)
Fixpoint fill_pos (n : nat) : M int unit :=
  match n with
  | O => ret tt
  | S n => bind length (fun p => bind (push p) (fun _ => fill_pos n))
  end.
Definition pos_wo (n : nat) (size : int) : PArray.array int := snd (run size 0 (fill_pos n)).

(** Writes [n] elements, then reads them: the sum. *)
Fixpoint sum (n : nat) (i acc : int) : M int int :=
  match n with
  | O => ret acc
  | S n => bind (read i) (fun o =>
      sum n (i + 1) (match o with Some x => acc + x | None => acc end))
  end.
Definition fill_sum (n : nat) (size : int) : int :=
  fst (run size 0 (bind (fill n 0) (fun _ => sum n 0 0))).

(** ** Without the write-once arrays *)

(** Rocq's arrays used directly. *)
Fixpoint fill_pa (n : nat) (x : int) (a : PArray.array int) : PArray.array int :=
  match n with O => a | S n => fill_pa n (x + 1) (PArray.set a x x) end.
Definition ints_pa (n : nat) (size : int) : PArray.array int :=
  fill_pa n 0 (PArray.make size 0).
Fixpoint fillb_pa (n : nat) (x : int) (a : PArray.array (option int)) : PArray.array (option int) :=
  match n with O => a | S n => fillb_pa n (x + 1) (PArray.set a x (Some x)) end.
Definition boxed_pa (n : nat) (size : int) : PArray.array (option int) :=
  fillb_pa n 0 (PArray.make size None).

(** A list built in reverse, then reversed. *)
Fixpoint fill_list (n : nat) (x : int) (l : list int) : list int :=
  match n with O => l | S n => fill_list n (x + 1) (x :: l) end.
Definition ints_list (n : nat) : list int := rev_append (fill_list n 0 []) [].
Fixpoint fillb_list (n : nat) (x : int) (l : list (option int)) : list (option int) :=
  match n with O => l | S n => fillb_list n (x + 1) (Some x :: l) end.
Definition boxed_list (n : nat) : list (option int) := rev_append (fillb_list n 0 []) [].

(** ** For the test *)

(** Runs a list of operations, and returns what each one read. [order]
    reads the length and a cell before and after a [push], and returns
    them at the end: it fails if the extraction moves a reading. *)
Inductive op := Push (x : int) | Length | Read (i : int).
Fixpoint exec (ops : list op) (acc : list (option int)) : M int (list (option int)) :=
  match ops with
  | [] => ret acc
  | Push x :: ops => bind (push x) (fun _ => exec ops acc)
  | Length :: ops => bind length (fun n => exec ops (Some n :: acc))
  | Read i :: ops => bind (read i) (fun o => exec ops (o :: acc))
  end.
Definition run_ops (size d : int) (ops : list op) := run size d (exec ops []).
Definition order (size x : int) :=
  run size 0 (bind length (fun n => bind (read n) (fun o => bind (push x) (fun _ =>
    bind length (fun n' => bind (read n) (fun o' => ret (n, o, (n', o')))))))).

Extraction Language OCaml.
(* [ExtrOCamlPArray] inlines the type, which gives an ill-formed ['a1 'a Parray.t]. *)
Extraction NoInline PrimArray.array.

(** The monad: [Cells.t] becomes one more argument of the programs. *)
Extraction Inline Writer.ret Writer.bind Writer.push Writer.length Writer.read Writer.run.

Extraction "wo_pure.ml" ints_wo boxed_wo pos_wo fill_sum ints_pa boxed_pa ints_list boxed_list
  run_ops order.

Extract Constant Cells.t "'a" => "'a Wobuf.t".
Extract Constant Cells.make => "Wobuf.make".
Extract Constant Cells.push => "Wobuf.push".
Extract Constant Cells.length => "Wobuf.length".
Extract Constant Cells.read => "Wobuf.read".
Extract Constant Cells.to_array => "Wobuf.to_array".

Extraction "wo_mut.ml" ints_wo boxed_wo pos_wo fill_sum run_ops order.

Extraction NoInline Writer.ret Writer.bind Writer.push Writer.length Writer.read Writer.run.

Extraction "wo_noinline.ml" ints_wo boxed_wo pos_wo fill_sum run_ops order.
