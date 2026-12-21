(** * Primitive integers as immediates of the machine (64-bit VM)

    On a 64-bit machine the VM stores a primitive integer [i] unboxed, as
    the OCaml immediate whose 63 bits above the tag bit are those of [i]
    ([Vmvalues.val_of_uint i] is [Obj.magic i]; OCaml's [Uint63] on 64
    bits is an [int]). The machine's immediate is [Vint i] (Values.v), [i]
    a [PrimInt63.int]: the integer of an immediate is the immediate itself.

    The C reads an immediate in two ways, which this file names:
    [imm_of_int i] is [Long_val]/[Int_val] of the word, the signed reading
    of the 63 bits, in [[-2^62, 2^62 - 1]] ([Model.tagged_min],
    [tagged_max]); [int_of_imm n] is [Val_long n]/[Val_int n], [n] modulo
    [2^63] ([int_of_nat] on natural numbers). They relate the machine
    (L2) to the memory model (L3), whose word [WInt n] is the signed
    reading [n] ([Refine/Repr.v]), and the operands of the code, which are
    [Z] words, to immediates ([CONSTINT], Machine.v).

    [CHECK<OP>INT63] computes, when both arguments are immediates, on
    their words (rocq_uint63_native.h); its effect on [Vint x] and
    [Vint y] is [prim_exec op x y]: the operation of
    [PrimOps.prim_op_eval2] on [x] and [y], whose result is an immediate
    ([int_of_res]; a boolean or a comparison is the [Val_int] of
    [rocq_true], [rocq_false], [rocq_Eq], [rocq_Lt], [rocq_Gt],
    rocq_values.h:34-41). The same on the signed readings, [prim_exec2]
    on [Z], is what the memory-level model of the handlers computes
    (Repr/ModelInt63.v; [prim_exec2_exec] relates the two). That the C
    computes this on the words is proved per handler at the memory level
    (Refine/SimInt63.v). The machine computes on any pair of immediates,
    as the C: it does not know whether an immediate is an integer or a
    constant constructor (Lambda/Eval.v).

    [opcode_of_prim_op] is [Vmemitcodes.check_prim_op] (vmemitcodes.ml:
    380-420) on the operations of [PrimOps.prim_op]; [prim_op_of_opcode]
    is its inverse on the twenty binary operations with an immediate
    result ([PrimOps.prim_imm2]; the machine's [Icheckint63]), and
    [prim_op_of_opcode_g] on the ten others (carries, pairs, one or three
    arguments; the machine's [Icheckint63g], whose result is
    [Machine.prim_value]); [decode] uses both. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith.
From Corelib Require Import PrimInt63 Uint63Axioms.
From Stdlib Require Uint63.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes.
Open Scope Z_scope.

(** The literals of [int] ([PrimInt63]'s notation), available to the
    files that import this one (through Values.v): [Vint 3] is the
    immediate [3]. *)
Delimit Scope uint63_scope with uint63.
Number Notation int PrimInt63.parser PrimInt63.printer : uint63_scope.

(** [Long_val] (and [Int_val]) of the immediate holding [i]: the signed
    reading of its 63 bits. *)
Definition imm_of_int (i : int) : Z :=
  let z := to_Z i in if z <? 2 ^ 62 then z else z - 2 ^ 63.

(** [Val_long n] (and [Val_int n]): [n] modulo [2^63]. *)
Definition int_of_imm (n : Z) : int := of_Z n.

(** [Val_long n] for a natural number [n]. *)
Definition int_of_nat (n : nat) : int := of_Z (Z.of_nat n).

(** The immediate of the result of an operation of [prim_imm2]; a carry
    or a pair is a block ([Machine.prim_value]): [0] here, never used. *)
Definition int_of_res (r : prim_res) : int :=
  match r with
  | PRint i => i
  | PRbool true => 0%uint63
  | PRbool false => 1%uint63
  | PRcmp Eq => 0%uint63
  | PRcmp Lt => 1%uint63
  | PRcmp Gt => 2%uint63
  | PRcarry _ | PRpair _ => 0%uint63
  end.

(** [CHECK<OP>INT63] on two immediates. *)
Definition prim_exec (op : prim_op) (x y : int) : int :=
  int_of_res (prim_op_eval2 op x y).

(** The same on the signed readings of the immediates (the memory-level
    model, Repr/ModelInt63.v). *)
Definition imm_of_res (r : prim_res) : Z :=
  match r with
  | PRint i => imm_of_int i
  | PRbool true => 0
  | PRbool false => 1
  | PRcmp Eq => 0
  | PRcmp Lt => 1
  | PRcmp Gt => 2
  | PRcarry _ | PRpair _ => 0
  end.

Definition prim_exec2 (op : prim_op) (x y : Z) : Z :=
  imm_of_res (prim_op_eval2 op (int_of_imm x) (int_of_imm y)).

(** [Vmemitcodes.check_prim_op] *)
Definition opcode_of_prim_op (op : prim_op) : opcode :=
  match op with
  | Int63add => CHECKADDINT63
  | Int63sub => CHECKSUBINT63
  | Int63mul => CHECKMULINT63
  | Int63div => CHECKDIVINT63
  | Int63mod => CHECKMODINT63
  | Int63divs => CHECKDIVSINT63
  | Int63mods => CHECKMODSINT63
  | Int63lxor => CHECKLXORINT63
  | Int63lor => CHECKLORINT63
  | Int63land => CHECKLANDINT63
  | Int63lsl => CHECKLSLINT63
  | Int63lsr => CHECKLSRINT63
  | Int63asr => CHECKASRINT63
  | Int63eq => CHECKEQINT63
  | Int63lt => CHECKLTINT63
  | Int63le => CHECKLEINT63
  | Int63lts => CHECKLTSINT63
  | Int63les => CHECKLESINT63
  | Int63compare => CHECKCOMPAREINT63
  | Int63compares => CHECKCOMPARESINT63
  | Int63addc => CHECKADDCINT63
  | Int63subc => CHECKSUBCINT63
  | Int63addCarryC => CHECKADDCARRYCINT63
  | Int63subCarryC => CHECKSUBCARRYCINT63
  | Int63mulc => CHECKMULCINT63
  | Int63diveucl => CHECKDIVEUCLINT63
  | Int63div21 => CHECKDIV21INT63
  | Int63head0 => CHECKHEAD0INT63
  | Int63tail0 => CHECKTAIL0INT63
  | Int63addMulDiv => CHECKADDMULDIVINT63
  end.

(** The opcodes of the twenty operations of [prim_imm2] (the machine's
    [Icheckint63]). *)
Definition prim_op_of_opcode (o : opcode) : option prim_op :=
  match o with
  | CHECKADDINT63 => Some Int63add
  | CHECKSUBINT63 => Some Int63sub
  | CHECKMULINT63 => Some Int63mul
  | CHECKDIVINT63 => Some Int63div
  | CHECKMODINT63 => Some Int63mod
  | CHECKDIVSINT63 => Some Int63divs
  | CHECKMODSINT63 => Some Int63mods
  | CHECKLXORINT63 => Some Int63lxor
  | CHECKLORINT63 => Some Int63lor
  | CHECKLANDINT63 => Some Int63land
  | CHECKLSLINT63 => Some Int63lsl
  | CHECKLSRINT63 => Some Int63lsr
  | CHECKASRINT63 => Some Int63asr
  | CHECKEQINT63 => Some Int63eq
  | CHECKLTINT63 => Some Int63lt
  | CHECKLEINT63 => Some Int63le
  | CHECKLTSINT63 => Some Int63lts
  | CHECKLESINT63 => Some Int63les
  | CHECKCOMPAREINT63 => Some Int63compare
  | CHECKCOMPARESINT63 => Some Int63compares
  | _ => None
  end.

(** The opcodes of the other ten operations (the machine's
    [Icheckint63g]). *)
Definition prim_op_of_opcode_g (o : opcode) : option prim_op :=
  match o with
  | CHECKADDCINT63 => Some Int63addc
  | CHECKSUBCINT63 => Some Int63subc
  | CHECKADDCARRYCINT63 => Some Int63addCarryC
  | CHECKSUBCARRYCINT63 => Some Int63subCarryC
  | CHECKMULCINT63 => Some Int63mulc
  | CHECKDIVEUCLINT63 => Some Int63diveucl
  | CHECKDIV21INT63 => Some Int63div21
  | CHECKHEAD0INT63 => Some Int63head0
  | CHECKTAIL0INT63 => Some Int63tail0
  | CHECKADDMULDIVINT63 => Some Int63addMulDiv
  | _ => None
  end.

Lemma prim_op_of_opcodeK op :
  prim_imm2 op -> prim_op_of_opcode (opcode_of_prim_op op) = Some op.
Proof. by case: op. Qed.

Lemma prim_op_of_opcode_gK op :
  ~~ prim_imm2 op -> prim_op_of_opcode_g (opcode_of_prim_op op) = Some op.
Proof. by case: op. Qed.

Lemma opcode_of_prim_opK o op : prim_op_of_opcode o = Some op -> opcode_of_prim_op op = o.
Proof. by case: o => //= -[<-]. Qed.

Lemma opcode_of_prim_op_gK o op : prim_op_of_opcode_g o = Some op -> opcode_of_prim_op op = o.
Proof. by case: o => //= -[<-]. Qed.

Lemma prim_op_of_opcode_imm2 o op : prim_op_of_opcode o = Some op -> prim_imm2 op.
Proof. by case: o => //= -[<-]. Qed.

Lemma prim_op_of_opcode_g_imm2 o op : prim_op_of_opcode_g o = Some op -> ~~ prim_imm2 op.
Proof. by case: o => //= -[<-]. Qed.

(** An opcode is decoded by at most one of the two. *)
Lemma prim_op_of_opcode_disj o op : prim_op_of_opcode o = Some op -> prim_op_of_opcode_g o = None.
Proof. by case: o. Qed.

(** ** Facts on the immediates of integers *)

Lemma int_of_immK i : int_of_imm (imm_of_int i) = i.
Proof.
  rw /int_of_imm /imm_of_int; case: (_ <? _); first exact: of_to_Z.
  apply: Uint63.to_Z_inj; rw Uint63.of_Z_spec.
  have hw : wB = 2 ^ 63 by [].
  have -> : to_Z i - 2 ^ 63 = to_Z i + (-1) * 2 ^ 63 by Lia.lia.
  rw hw Z_mod_plus_full Z.mod_small //.
  by have := Uint63.to_Z_bounded i; rw hw.
Qed.

Lemma imm_of_int_range i : - 2 ^ 62 <= imm_of_int i <= 2 ^ 62 - 1.
Proof.
  rw /imm_of_int; have [h0 h1] := Uint63.to_Z_bounded i.
  have hw : wB = 2 ^ 63 by [].
  rw hw in h1; case: Z.ltb_spec => h; Lia.lia.
Qed.

Lemma imm_of_int_inj i j : imm_of_int i = imm_of_int j -> i = j.
Proof. by move=> h; rw -(int_of_immK i) h int_of_immK. Qed.

(** The round trip, in the range of [Long_val]. *)
Lemma imm_of_intK n : - 2 ^ 62 <= n <= 2 ^ 62 - 1 -> imm_of_int (int_of_imm n) = n.
Proof.
  move=> hn; rw /imm_of_int /int_of_imm Uint63.of_Z_spec.
  have hw : Uint63.wB = 2 ^ 63 by [].
  rw hw; case: (Z.leb_spec 0 n) => h0.
  - rw Z.mod_small; first Lia.lia.
    case: Z.ltb_spec => //; Lia.lia.
  - have -> : n mod 2 ^ 63 = n + 2 ^ 63.
    { have -> : n = (n + 2 ^ 63) + (-1) * 2 ^ 63 by Lia.lia.
      rw Z_mod_plus_full Z.mod_small; Lia.lia. }
    case: Z.ltb_spec => //; Lia.lia.
Qed.

Lemma imm_of_int_nat n : Z.of_nat n <= 2 ^ 62 - 1 -> imm_of_int (int_of_nat n) = Z.of_nat n.
Proof. move=> h; apply: imm_of_intK; Lia.lia. Qed.

Lemma imm_of_res_int r : imm_of_res r = imm_of_int (int_of_res r).
Proof. by case: r => [i|[]|[]|c|p]. Qed.

(** ** The machine computes the kernel's operations

    [CHECK<OP>INT63]'s computing rule is the kernel's [prim_op_eval]
    (PrimOps.v), for each of the 20 operations. On the signed readings,
    it is [prim_exec2], what the memory-level model computes. *)
Lemma prim_exec_eval op i j r :
  prim_op_eval op (i :: j :: nil) = Some r -> prim_exec op i j = int_of_res r.
Proof. by rw /=; case: ifP => // _ [<-]. Qed.

Lemma prim_exec2_exec op i j :
  prim_exec2 op (imm_of_int i) (imm_of_int j) = imm_of_int (prim_exec op i j).
Proof. by rw /prim_exec2 /prim_exec !int_of_immK imm_of_res_int. Qed.

Lemma prim_exec2_imm op i j :
  prim_exec2 op (imm_of_int i) (imm_of_int j) = imm_of_res (prim_op_eval2 op i j).
Proof. by rw /prim_exec2 !int_of_immK. Qed.

Lemma prim_exec2_eval op i j r :
  prim_op_eval op (i :: j :: nil) = Some r ->
  prim_exec2 op (imm_of_int i) (imm_of_int j) = imm_of_res r.
Proof. by rw /=; case: ifP => // _ [<-]; exact: prim_exec2_imm. Qed.
