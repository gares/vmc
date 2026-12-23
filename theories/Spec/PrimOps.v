(** * The primitive operations on 63-bit integers and their semantics

    The operations of Rocq's [CPrimitives.t] (rocq/kernel/cPrimitives.ml)
    that the development covers, and what each one computes. The
    semantics is shared by every layer: the reduction rules of the
    specification ([PrimRed.v]), the evaluation of the lambda language
    ([Lambda/Eval.v]) and, through the refinement proofs, the machine and
    the C handlers.

    ** Scope

    The 30 operations of [CPrimitives] on 63-bit integers, each of which
    the VM compiles to one [CHECK<OP>INT63] instruction
    (rocq_interp.c:1423-1765):
    - the 20 binary operations whose result is an immediate (an integer,
      a boolean or a comparison: [prim_imm2]): [add sub mul div mod divs
      mods lxor lor land lsl lsr asr eq lt le lts les compare compares];
    - the binary operations whose result is a block that the handler
      allocates: [addc subc addcarryc subcarryc] (a [carry int]) and
      [mulc diveucl] (an [int * int]); the ternary [diveucl_21] (an
      [int * int]);
    - [head0], [tail0] (unary) and [addmuldiv] (ternary), whose result is
      an integer.
    Floats, strings and arrays are left out. Only the 64-bit VM is
    modelled (unboxed [uint63] values, rocq_uint63_native.h).

    ** Semantics: the kernel's own

    [prim_op_eval op args] is what the kernel's reduction of primitives
    computes ([CPrimitivesRed]/[primred.ml]: [Int63add] is [Uint63.add],
    ...). It is written with the primitives of Rocq itself
    ([PrimInt63.add], ...), which the kernel evaluates with the same
    [Uint63] functions (uint63_63.ml): division and remainder by zero give
    [0] and the dividend ([Uint63.div], [Uint63.rem]; [divs], [rems] for
    the signed ones), logical shifts by 63 or more give [0], the
    arithmetic shift by 63 or more gives [0] or [-1] by the sign
    ([Uint63.a_sr]), and [divs min_int (-1)] is [min_int]. Their logical
    specification is Rocq's [Uint63Axioms]/[Sint63Axioms], part of the
    trusted base (README.theorems.md). The C handlers must compute the
    same function on tagged words; that is proved per handler
    (Refine/SimInt63.v).

    The constructors mirror [CPrimitives.t] (same names); the boolean and
    comparison results are the logical [bool] and [comparison] here; how
    they become terms (the registered inductive types) is the table of
    PrimRed.v, and how they become VM values ([Val_int] of the constructor
    index, rocq_values.h:34-41) is [Lambda/Eval.v]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From Corelib Require Import PrimInt63.
Import ListNotations.

(** The operations, [CPrimitives.t] restricted to the operations on
    63-bit integers. The first twenty are the binary operations whose
    result is an immediate (an integer, a boolean or a comparison:
    [prim_imm2]); then the operations whose result is a block ([carry] or
    [prod], allocated by the VM) and those of arity 1 or 3. The order of
    the constructors is not [CPrimitives.t]'s; only the names are. *)
Inductive prim_op : Set :=
| Int63add | Int63sub | Int63mul | Int63div | Int63mod
| Int63divs | Int63mods
| Int63lxor | Int63lor | Int63land
| Int63lsl | Int63lsr | Int63asr
| Int63eq | Int63lt | Int63le | Int63lts | Int63les
| Int63compare | Int63compares
(* results in [carry int] *)
| Int63addc | Int63subc | Int63addCarryC | Int63subCarryC
(* results in [int * int] *)
| Int63mulc | Int63diveucl | Int63div21
(* unary, and the ternary [addmuldiv] *)
| Int63head0 | Int63tail0 | Int63addMulDiv.

(** ** The one trusted fact on [diveucl_21] beyond Rocq's axioms

    Rocq specifies [diveucl_21 xh xl y] only when [xh < y] (unsigned):
    [Uint63Axioms.diveucl_21_spec]. In the other case every implementation
    returns [(0, 0)]: the kernel's [Uint63.div21], 63-bit
    (kernel/uint63_63.ml:145-148) and 31-bit (kernel/uint63_31.ml:134-135),
    and the VM's [uint63_div21] (rocq_uint63_native.h:163-170). The VM's
    result agrees with the specification only if [diveucl_21] does the same,
    so this is an axiom of the trusted base, consistent with Rocq's axioms
    since the kernel realises both (user decision, 2026-12-20). *)
Axiom diveucl_21_ge : forall xh xl y : int,
  PrimInt63.leb y xh = true -> PrimInt63.diveucl_21 xh xl y = (0%uint63, 0%uint63).

Scheme Equality for prim_op.

Definition prim_op_eqb (o1 o2 : prim_op) : bool := prim_op_beq o1 o2.

Lemma prim_op_eqbP o1 o2 : reflect (o1 = o2) (prim_op_eqb o1 o2).
Proof.
  apply: (iffP idP) => [/internal_prim_op_dec_bl //|->].
  exact: internal_prim_op_dec_lb.
Qed.

(** [CPrimitives.arity]: the number of arguments. *)
Definition prim_arity (op : prim_op) : nat :=
  match op with
  | Int63head0 | Int63tail0 => 1
  | Int63div21 | Int63addMulDiv => 3
  | _ => 2
  end.

(** The kind of result: [CPrimitives.types]'s codomain. *)
Inductive prim_res_kind : Set := PKint | PKbool | PKcmp | PKcarry | PKpair.

Definition prim_res_kind_of (op : prim_op) : prim_res_kind :=
  match op with
  | Int63add | Int63sub | Int63mul | Int63div | Int63mod | Int63divs | Int63mods
  | Int63lxor | Int63lor | Int63land | Int63lsl | Int63lsr | Int63asr
  | Int63head0 | Int63tail0 | Int63addMulDiv => PKint
  | Int63eq | Int63lt | Int63le | Int63lts | Int63les => PKbool
  | Int63compare | Int63compares => PKcmp
  | Int63addc | Int63subc | Int63addCarryC | Int63subCarryC => PKcarry
  | Int63mulc | Int63diveucl | Int63div21 => PKpair
  end.

(** The binary operations whose result is an immediate: one
    [CHECK<OP>INT63] handler of the same shape for all twenty
    ([CheckInt2()], no allocation). The other operations take one or
    three arguments, or allocate their result. *)
Definition prim_imm2 (op : prim_op) : bool :=
  Nat.eqb (prim_arity op) 2 &&
  match prim_res_kind_of op with PKint | PKbool | PKcmp => true | _ => false end.

(** A result: an integer, a boolean, a comparison, an integer with a
    carry ([PrimInt63.addc] ...: Corelib's [carry int], [C0 i] or
    [C1 i]) or a pair of integers ([mulc], [diveucl], [diveucl_21]). *)
Inductive prim_res : Set :=
| PRint (i : int)
| PRbool (b : bool)
| PRcmp (c : comparison)
| PRcarry (c : carry int)
| PRpair (p : int * int).

Definition prim_res_has_kind (r : prim_res) (k : prim_res_kind) : bool :=
  match r, k with
  | PRint _, PKint | PRbool _, PKbool | PRcmp _, PKcmp
  | PRcarry _, PKcarry | PRpair _, PKpair => true
  | _, _ => false
  end.

(** The semantics of one operation (primred.ml:233-320), by arity. The
    kernel's [Int63addMulDiv] is [l_or (l_sl i p) (l_sr j (uint_size -
    p))], [Uint63.addmuldiv]; [Int63div21] is [Uint63.div21]; the carry
    and pair results are [E.mkCarry], [E.mkIntPair]. They are written
    here with Rocq's own primitives ([PrimInt63.addc], [mulc],
    [diveucl], [diveucl_21], [addmuldiv], [head0], [tail0]), which the
    kernel evaluates with these functions. An operation of another arity
    gives a placeholder ([PRint x]); [prim_op_eval] never uses it. *)
Definition prim_op_eval1 (op : prim_op) (x : int) : prim_res :=
  match op with
  | Int63head0 => PRint (head0 x)
  | Int63tail0 => PRint (tail0 x)
  | _ => PRint x
  end.

Definition prim_op_eval2 (op : prim_op) (x y : int) : prim_res :=
  match op with
  | Int63add => PRint (add x y)
  | Int63sub => PRint (sub x y)
  | Int63mul => PRint (mul x y)
  | Int63div => PRint (div x y)
  | Int63mod => PRint (mod x y)
  | Int63divs => PRint (divs x y)
  | Int63mods => PRint (mods x y)
  | Int63lxor => PRint (lxor x y)
  | Int63lor => PRint (lor x y)
  | Int63land => PRint (land x y)
  | Int63lsl => PRint (lsl x y)
  | Int63lsr => PRint (lsr x y)
  | Int63asr => PRint (asr x y)
  | Int63eq => PRbool (eqb x y)
  | Int63lt => PRbool (ltb x y)
  | Int63le => PRbool (leb x y)
  | Int63lts => PRbool (ltsb x y)
  | Int63les => PRbool (lesb x y)
  | Int63compare => PRcmp (compare x y)
  | Int63compares => PRcmp (compares x y)
  | Int63addc => PRcarry (addc x y)
  | Int63subc => PRcarry (subc x y)
  | Int63addCarryC => PRcarry (addcarryc x y)
  | Int63subCarryC => PRcarry (subcarryc x y)
  | Int63mulc => PRpair (mulc x y)
  | Int63diveucl => PRpair (diveucl x y)
  | _ => PRint x
  end.

Definition prim_op_eval3 (op : prim_op) (x y z : int) : prim_res :=
  match op with
  | Int63div21 => PRpair (diveucl_21 x y z)
  | Int63addMulDiv => PRint (addmuldiv x y z)
  | _ => PRint x
  end.

(** [prim_op_eval op args]: the result of [op] on the integers [args],
    [None] when there are not [prim_arity op] of them. The arguments are
    in the order of the application, which is also the VM's: the first
    one in [accu], the next ones in [sp[0]], [sp[1]]. *)
Definition prim_op_eval (op : prim_op) (args : list int) : option prim_res :=
  match args with
  | [x] => if Nat.eqb (prim_arity op) 1 then Some (prim_op_eval1 op x) else None
  | [x; y] => if Nat.eqb (prim_arity op) 2 then Some (prim_op_eval2 op x y) else None
  | [x; y; z] => if Nat.eqb (prim_arity op) 3 then Some (prim_op_eval3 op x y z) else None
  | _ => None
  end.

Lemma prim_op_eval_arity op args r :
  prim_op_eval op args = Some r -> length args = prim_arity op.
Proof.
  by case: args => [|x [|y [|z [|w l]]]] //=; case: op.
Qed.

Lemma prim_op_eval_total op args :
  length args = prim_arity op -> exists r, prim_op_eval op args = Some r.
Proof.
  by case: args => [|x [|y [|z [|w l]]]] /=; case: op => //= _; eexists.
Qed.

Lemma prim_op_eval_kind op args r :
  prim_op_eval op args = Some r -> prim_res_has_kind r (prim_res_kind_of op).
Proof.
  case: args => [|x [|y [|z [|w l]]]] //=; case: op => //= -[<-] //=.
  all: match goal with |- context [match ?c with _ => _ end] => by case: c end.
Qed.

(** The binary operations with an immediate result compute
    [prim_op_eval2]. *)
Lemma prim_imm2_arity op : prim_imm2 op -> prim_arity op = 2.
Proof. by case: op. Qed.

Lemma prim_arity_pos op : 0 < prim_arity op.
Proof. case: op => /=; repeat constructor. Qed.

Lemma prim_op_eval_imm2 op x y :
  prim_imm2 op -> prim_op_eval op [x; y] = Some (prim_op_eval2 op x y).
Proof. by case: op. Qed.

(** The operations of [prim_imm2] give an integer, a boolean or a
    comparison. *)
Lemma prim_op_eval2_imm2 op x y : prim_imm2 op ->
  match prim_op_eval2 op x y with PRcarry _ | PRpair _ => False | _ => True end.
Proof. by case: op. Qed.
