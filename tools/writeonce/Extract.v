(** Extraction of the write-once arrays (theories/Util/WriteOnceArray.v) and of
    the loops of the microbenchmark, twice:
    - [wo_pure.ml]: the proved implementation, on Rocq's persistent
      primitive arrays (the kernel's [Parray]);
    - [wo_mut.ml]: the operations of [WriteOnce] are mapped to the OCaml
      module [Wobuf], a mutable array. This mapping is trusted.
      [versioned/wobuf.ml] and [linear/wobuf.ml] are two such modules. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOCamlInt63 ExtrOCamlPArray.
From Stdlib Require Import List Uint63.
From Stdlib Require PArray.
From VMC.Util Require Import WriteOnceArray.
Import ListNotations.

Local Open Scope uint63_scope.

Module WL := WriteList WriteOnce.

(** ** Writing [n] elements, computed on the fly: [x], [x + 1], ... *)

Fixpoint fill_wo (n : nat) (x : int) (b : WriteOnce.t int) : WriteOnce.t int :=
  match n with O => b | S n => fill_wo n (x + 1) (WriteOnce.push b x) end.
Definition ints_wo (n : nat) (size : int) : PArray.array int :=
  WriteOnce.to_array (fill_wo n 0 (WriteOnce.make size 0)).

(** Rocq's arrays used directly. *)
Fixpoint fill_pa (n : nat) (x : int) (a : PArray.array int) : PArray.array int :=
  match n with O => a | S n => fill_pa n (x + 1) (PArray.set a x x) end.
Definition ints_pa (n : nat) (size : int) : PArray.array int :=
  fill_pa n 0 (PArray.make size 0).

(** A list built in reverse, then reversed. *)
Fixpoint fill_list (n : nat) (x : int) (l : list int) : list int :=
  match n with O => l | S n => fill_list n (x + 1) (x :: l) end.
Definition ints_list (n : nat) : list int := rev_append (fill_list n 0 []) [].

(** ** The same with elements that are allocated *)

Fixpoint fillb_wo (n : nat) (x : int) (b : WriteOnce.t (option int)) : WriteOnce.t (option int) :=
  match n with O => b | S n => fillb_wo n (x + 1) (WriteOnce.push b (Some x)) end.
Definition boxed_wo (n : nat) (size : int) : PArray.array (option int) :=
  WriteOnce.to_array (fillb_wo n 0 (WriteOnce.make size None)).

Fixpoint fillb_pa (n : nat) (x : int) (a : PArray.array (option int)) : PArray.array (option int) :=
  match n with O => a | S n => fillb_pa n (x + 1) (PArray.set a x (Some x)) end.
Definition boxed_pa (n : nat) (size : int) : PArray.array (option int) :=
  fillb_pa n 0 (PArray.make size None).

Fixpoint fillb_list (n : nat) (x : int) (l : list (option int)) : list (option int) :=
  match n with O => l | S n => fillb_list n (x + 1) (Some x :: l) end.
Definition boxed_list (n : nat) : list (option int) := rev_append (fillb_list n 0 []) [].

(** ** Reading: the sum of the first [n] cells *)

Definition get_or {A} (b : WriteOnce.t A) (i : int) (d : A) : A :=
  match i <? WriteOnce.length b as c return (i <? WriteOnce.length b) = c -> A with
  | true => fun H => WriteOnce.get b i H
  | false => fun _ => d
  end eq_refl.
Fixpoint sum_wo (n : nat) (i : int) (b : WriteOnce.t int) (acc : int) : int :=
  match n with O => acc | S n => sum_wo n (i + 1) b (acc + get_or b i 0) end.
Fixpoint sum_pa (n : nat) (i : int) (a : PArray.array int) (acc : int) : int :=
  match n with O => acc | S n => sum_pa n (i + 1) a (acc + PArray.get a i) end.

Extraction Language OCaml.
(* [ExtrOCamlPArray] inlines the type, which gives an ill-formed ['a1 'a Parray.t]. *)
Extraction NoInline PrimArray.array.

Extraction "wo_pure.ml" WriteOnce WL.of_list ints_wo ints_pa ints_list boxed_wo boxed_pa boxed_list
  fill_wo get_or sum_wo sum_pa.

Extract Constant WriteOnce.t "'a" => "'a Wobuf.t".
Extract Constant WriteOnce.make => "Wobuf.make".
Extract Constant WriteOnce.default => "Wobuf.default".
Extract Constant WriteOnce.capacity => "Wobuf.capacity".
Extract Constant WriteOnce.length => "Wobuf.length".
Extract Constant WriteOnce.push => "Wobuf.push".
Extract Constant WriteOnce.get => "Wobuf.get".
Extract Constant WriteOnce.to_array => "Wobuf.to_array".

Extraction "wo_mut.ml" WriteOnce.make WriteOnce.default WriteOnce.capacity WriteOnce.length
  WriteOnce.push WriteOnce.get WriteOnce.to_array WL.of_list ints_wo boxed_wo fill_wo get_or sum_wo.
