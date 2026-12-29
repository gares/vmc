(** * L3: the words of primitive arrays

    The pure part of [ModelParray.v] (see there): the pseudo-tags, the
    reading of the arguments of the OCaml functions on arrays
    ([arr_words_ok]) and their result ([arr_call_result]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith.
From Stdlib Require Uint63.
From stdpp Require Import base list gmap.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import PrimInt.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.

Definition parray_tag : Z := 256.
Definition camlprim_tag : Z := 257.

(** The OCaml closure of [op]. *)
Definition ocaml_prim_word (h : gmap blk block) (wf : word) (op : arr_op) : Prop :=
  ∃ b, wf = WPtr b ∧ h !! b = Some (Block camlprim_tag [WInt (Z.of_nat (arr_index op))]).

(** An immediate as OCaml's [Uint63.t]. *)
Definition word_int (w : word) : option PrimInt63.int :=
  match w with WInt z => Some (Uint63.of_Z z) | _ => None end.

(** The logical value of a handle. *)
Definition arr_handle (h : gmap blk block) (w : word) : option (list word * word) :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block t (d :: l)) => if bool_decide (t = parray_tag) then Some (l, d) else None
      | _ => None
      end
  | _ => None
  end.

(** The elements of the block of the elements of a literal: a block of
    tag 0, or [Atom(0)]. *)
Definition arr_elems (h : gmap blk block) (w : word) : option (list word) :=
  match w with
  | WAtom 0 => Some []
  | WPtr b =>
      match h !! b with
      | Some (Block 0 l) => Some l
      | _ => None
      end
  | _ => None
  end.

(** The logical value of the plain blocks of a literal. *)
Definition arr_plain (h : gmap blk block) (w : word) : option (list word * word) :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block 0 [WPtr k]) =>
          match h !! k with
          | Some (Block 0 [war; d]) => (λ l, (l, d)) <$> arr_elems h war
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition arr_ro (h : gmap blk block) (w : word) : option (list word * word) :=
  match arr_handle h w with Some r => Some r | None => arr_plain h w end.

(** The array view of the arguments of [op]: [set] writes, and needs a
    handle. *)
Definition arr_view (op : arr_op) (h : gmap blk block) : word → option (list word * word) :=
  match op with Arrayset => arr_handle h | _ => arr_ro h end.

Definition arr_eval_words (op : arr_op) (h : gmap blk block) (ws : list word) : option (arr_res word) :=
  arr_eval word_int (arr_view op h) op ws.

Definition arr_words_ok_def (h : gmap blk block) (op : arr_op) (ws : list word) : Prop :=
  is_Some (arr_eval_words op h ws).

(** [set] out of range returns its argument (parray.ml:128). *)
Definition arr_set_out (op : arr_op) (h : gmap blk block) (ws : list word) : Prop :=
  match op, ws with
  | Arrayset, [t; i; _] =>
      ∃ l d n, arr_handle h t = Some (l, d) ∧ word_int i = Some n ∧ (length l ≤ int_nat n)%nat
  | _, _ => False
  end.

Definition head_or (ws : list word) : word := match ws with w :: _ => w | [] => WInt 0 end.

Definition arr_call_result_def (op : arr_op) (h1 : gmap blk block) (ws : list word) (w : word)
    (h2 : gmap blk block) : Prop :=
  match arr_eval_words op h1 ws with
  | Some (ARval v) => w = v ∧ h2 = h1
  | Some (ARint i) => w = WInt (imm_of_int i) ∧ h2 = h1
  | Some (ARarr l d) =>
      (arr_set_out op h1 ws ∧ w = head_or ws ∧ h2 = h1) ∨
      (¬ arr_set_out op h1 ws ∧
       ∃ b, h1 !! b = None ∧ w = WPtr b ∧ h2 = <[b := Block parray_tag (d :: l)]> h1)
  | None => False
  end.

(* Sealed: the automation of the C proofs keeps them folded. *)
Definition arr_words_ok_aux : seal (@arr_words_ok_def). Proof. by eexists. Qed.
Definition arr_words_ok := arr_words_ok_aux.(unseal).
Lemma arr_words_ok_unseal : @arr_words_ok = @arr_words_ok_def.
Proof. exact: arr_words_ok_aux.(seal_eq). Qed.
Definition arr_call_result_aux : seal (@arr_call_result_def). Proof. by eexists. Qed.
Definition arr_call_result := arr_call_result_aux.(unseal).
Lemma arr_call_result_unseal : @arr_call_result = @arr_call_result_def.
Proof. exact: arr_call_result_aux.(seal_eq). Qed.
Global Arguments ocaml_prim_word : simpl never.

