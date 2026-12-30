(** * The OCaml calls on primitive arrays (layer L2)

    The four handlers [CHECKCAMLCALL1], [CHECKCAMLCALL2],
    [CHECKCAMLCALL2_1] and [CHECKCAMLCALL3_1] (rocq_interp.c:1990-2079)
    call the OCaml function of an operation on arrays ([Vmvalues.parray_*],
    i.e. [Parray]'s functions) on the accumulator and the top of the
    stack, unless one of the arguments they test is a block of
    [Closure_tag] ([Is_accu]). [CHECKCAMLCALL3] serves only the operations
    on strings, which are not modelled.

    [Parray] is not modelled: an OCaml call computes the logical result of
    the operation ([ArrOps.arr_eval]) on the values of its arguments
    ([arr_exec]). An array argument is a handle [Varray es d], or, for the
    operations that only read it (get, default, length, copy), the plain
    blocks [Vblock 0 [Vblock 0 [blob; d]]] of a constant literal, which
    the copy that follows it reads (vmbytegen.ml:810-816; [blob] is the
    block of the elements, or [Atom(0)] when there is none). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values.
Import ListNotations.

(** The handler of an OCaml call. *)
Inductive camlcall : Set := CC1 | CC2 | CC2_1 | CC3_1.

(** [Vmemitcodes.check_caml_prim_op] on arrays. *)
Definition camlcall_of_arr_op (op : arr_op) : camlcall :=
  match op with
  | Arraymake => CC2_1
  | Arrayget => CC2
  | Arrayset => CC3_1
  | Arraydefault | Arraycopy | Arraylength => CC1
  end.

Definition opcode_of_camlcall (k : camlcall) : opcode :=
  match k with
  | CC1 => CHECKCAMLCALL1
  | CC2 => CHECKCAMLCALL2
  | CC2_1 => CHECKCAMLCALL2_1
  | CC3_1 => CHECKCAMLCALL3_1
  end.

Definition opcode_of_arr_op (op : arr_op) : opcode :=
  opcode_of_camlcall (camlcall_of_arr_op op).

Definition camlcall_of_opcode (o : opcode) : option camlcall :=
  match o with
  | CHECKCAMLCALL1 => Some CC1
  | CHECKCAMLCALL2 => Some CC2
  | CHECKCAMLCALL2_1 => Some CC2_1
  | CHECKCAMLCALL3_1 => Some CC3_1
  | _ => None
  end.

Lemma camlcall_of_opcode_of k : camlcall_of_opcode (opcode_of_camlcall k) = Some k.
Proof. by case: k. Qed.

(** The number of arguments of the call (the accumulator, then
    [camlcall_nargs k - 1] stack words) and the number of them that the
    handler tests with [Is_accu]. *)
Definition camlcall_nargs (k : camlcall) : nat :=
  match k with CC1 => 1 | CC2 | CC2_1 => 2 | CC3_1 => 3 end.

Definition camlcall_ntested (k : camlcall) : nat :=
  match k with CC1 | CC2_1 => 1 | CC2 | CC3_1 => 2 end.

Lemma camlcall_nargs_op op : camlcall_nargs (camlcall_of_arr_op op) = arr_nargs op.
Proof. by case: op. Qed.

(** ** The logical semantics of the calls *)

Definition val_int (v : value) : option int :=
  match v with Vint i => Some i | _ => None end.

(** A handle. *)
Definition val_handle (v : value) : option (list value * value) :=
  match v with Varray es d => Some (es, d) | _ => None end.

(** A handle, or the plain blocks of a literal. *)
Definition val_arr_ro (v : value) : option (list value * value) :=
  match v with
  | Varray es d => Some (es, d)
  | Vblock 0 [Vblock 0 [Vblock 0 es; d]] => Some (es, d)
  | _ => None
  end.

Definition value_of_arr_res (r : arr_res value) : value :=
  match r with
  | ARval v => v
  | ARint i => Vint i
  | ARarr es d => Varray es d
  end.

(** The result of the OCaml function of [op] on its arguments [args]
    (accumulator first): out of bounds, [get] returns the default and
    [set] the same array; [make] truncates its size to [max_length]
    (ArrOps.v). [set] needs a handle. *)
Definition arr_exec (op : arr_op) (args : list value) : option value :=
  let view := match op with Arrayset => val_handle | _ => val_arr_ro end in
  option_map value_of_arr_res (arr_eval val_int view op args).

(** A property of values that holds of integers, of a handle exactly when
    it holds of its elements and default, and of the fields of a block of
    tag 0 when it holds of the block, holds of the result of a call whose
    arguments have it. *)
Lemma arr_exec_pres (P : value -> Prop) op args r :
  (forall es d, Forall P es -> P d -> P (Varray es d)) ->
  (forall es d, P (Varray es d) -> Forall P es /\ P d) ->
  (forall i, P (Vint i)) ->
  (forall fs, P (Vblock 0 fs) -> Forall P fs) ->
  Forall P args -> arr_exec op args = Some r -> P r.
Proof.
move=> Ha Ha' Hi Hb Hargs.
have Hro : forall v es d, P v -> val_arr_ro v = Some (es, d) -> Forall P es /\ P d.
{ move=> v es d Hv; rw /val_arr_ro.
  case: v Hv => //; last by move=> es' d' Hv [<- <-]; exact: Ha'.
  move=> [|?|?] fs Hv //.
  case: fs Hv => [|k [|? ?]] // Hv.
  - move: (Hb _ Hv) => /Forall_cons_iff [Hk _]. clear Hv.
    case: k Hk => // - [|?|?] // [|ar [|d0 [|? ?]]] // Hk; case: ar Hk => // - [|?|?] // es0 Hk;
      move: (Hb _ Hk) => /Forall_cons_iff [Har /Forall_cons_iff [Hd0 _]] [<- <-].
    by split; [exact: Hb|].
  - clear Hv; repeat (match goal with |- context [match ?x with _ => _ end] => destruct x end); done. }
have Hh : forall v es d, P v -> val_handle v = Some (es, d) -> Forall P es /\ P d.
{ by move=> [] // es' d' es d Hv [<- <-]; exact: Ha'. }
rw /arr_exec.
case: op; case: args Hargs => [|a [|b [|c [|? ?]]]] Hargs //=;
  repeat match goal with |- context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E end;
  move=> //= [<-] /=.
all: move: Hargs => /Forall_cons_iff [Pa Hargs]; try move: Hargs => /Forall_cons_iff [Pb Hargs];
  try move: Hargs => /Forall_cons_iff [Pc Hargs].
- by apply: Ha => //; rw /arr_make; elim: (trunc_size i) => //= n IH; constructor.
- have [Hl Hv] := Hro _ _ _ Pa E. rw /arr_get. clear E0 E.
  by elim: l Hl (int_nat i) => [|x l IH] Hl [|n] //=; inversion Hl; auto.
- by have [] := Hro _ _ _ Pa E.
- have [Hl Hv] := Hh _ _ _ Pa E. apply: Ha => //. rw /arr_set. clear E0 E.
  by elim: l Hl (int_nat i) => [|x l IH] Hl [|n] //=; inversion Hl; constructor => //; apply: IH.
- by have [Hl Hv] := Hro _ _ _ Pa E; apply: Ha.
- exact: Hi.
Qed.
