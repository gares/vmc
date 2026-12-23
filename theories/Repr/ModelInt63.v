(** * L3: the handlers of the operations on primitive integers

    The handlers [CHECK<OP>INT63] of the twenty binary operations
    [Int63add] .. [Int63compares] (Spec/PrimOps.v), as rocq_interp.c runs
    them (rocq_interp.c:1423-1750) with the macros of rocq_uint63_native.h,
    on a 64-bit machine. A fifth inductive, [handler_i], so that
    [handler_co] (ModelCofix.v) and every relation built on it stay as they
    are; [handler_pi], [step_pi] and [vm_step_pi] cover all five.

    ** Representation

    A primitive integer is an immediate ([Is_uint63 = Is_long]): the word
    [WInt n] whose C value is [Val_long n], the 64-bit pattern
    [2 * n + 1 mod 2^64] ([val_long]). The handlers compute on these patterns
    as the C macros do ([uint63_word], one clause per macro, with the
    [(uint64_t)] / [(int64_t)] casts as [w64] / [s64]), and the result
    pattern, an odd word, is read back as [WInt (long_val r)]
    ([Long_val], an arithmetic shift).

    ** The check ([CheckPrimArgs], rocq_interp.c:224-234)

    Each handler starts with [CheckInt2()]: if [accu] and [sp[0]] are both
    immediates, it skips the operand ([pc++]) and computes; otherwise it
    pushes [accu], loads [Field(rocq_global_data, *pc++)] (the constant of
    the operation, whose global value is its compiled body) and jumps to
    [apply2] (rocq_interp.c:551-566), which applies it to [accu] and
    [sp[0]]: the frame [StoreRA(pc) | env | Val_long(extra)] below the two
    arguments, [rocq_extra_args = 1], [pc = Code_val(accu)]; then the stack
    check of APPLY ([goto check_stack]), counted by [check_bump]
    (Machine/Capacity.v) since the stack grows.

    Deviations from the C code: none in the relation; the verified
    handlers (c/src/vm_int63.c) call the APPLY2 handler where the C code
    jumps to [apply2] (c/DISCREPANCIES.md row 228). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63 Sint63.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes Capacity PrimInt.
From VMC.Repr Require Import Model ModelSlice Loop ModelCofix.
From VMC.Repr Require Types LoopCofix.
Local Open Scope Z_scope.

(** ** The words of the C code *)

(** [(uint64_t) z]. *)
Definition w64 (z : Z) : Z := z mod 2 ^ 64.

(** [(int64_t) z], two's complement. *)
Definition s64 (z : Z) : Z := if w64 z <? 2 ^ 63 then w64 z else w64 z - 2 ^ 64.

(** [Val_long n] as a 64-bit pattern. *)
Definition val_long (n : Z) : Z := w64 (2 * n + 1).

(** [Long_val v]: the arithmetic shift of the signed word. *)
Definition long_val (v : Z) : Z := Z.shiftr (s64 v) 1.

(** [uint63_of_value v] and [int63_of_value v] (rocq_uint63_native.h:12-13). *)
Definition uint63_of_value (v : Z) : Z := Z.shiftr (w64 v) 1.
Definition int63_of_value (v : Z) : Z := Z.shiftr (s64 v) 1.

(** [uint63_zero ()] and [Val_long(-1)] as patterns ([(value)(int64_t)(-1)]). *)
Definition uint63_zero : Z := 1.
Definition uint63_m1 : Z := w64 (-1).

(** ** The macros of rocq_uint63_native.h

    [uint63_word op x y]: the value of [accu] after the handler of [op],
    given the patterns [x] of [accu] and [y] of [sp[0]], both odd. One
    clause per handler of rocq_interp.c; the comparisons return
    [rocq_true = Val_int(0)], [rocq_false = Val_int(1)], [rocq_Eq],
    [rocq_Lt], [rocq_Gt] = [Val_int(0)], [Val_int(1)], [Val_int(2)]
    (rocq_values.h:37-41). *)
Definition uint63_word (op : prim_op) (x y : Z) : Z :=
  let b2v (b : bool) := if b then val_long 0 else val_long 1 in
  match op with
  (* Uint63_add: (uint64_t)x + (uint64_t)y - 1 *)
  | Int63add => w64 (x + y - 1)
  (* Uint63_sub: (uint64_t)x - (uint64_t)y + 1 *)
  | Int63sub => w64 (x - y + 1)
  (* Uint63_mul: Val_long(uint63_of_value(x) * uint63_of_value(y)) *)
  | Int63mul => val_long (w64 (uint63_of_value x * uint63_of_value y))
  (* CHECKDIVINT63: if y = Val_int(0) then accu = y else Uint63_div *)
  | Int63div => if y =? uint63_zero then y
                else val_long (uint63_of_value x / uint63_of_value y)
  (* CHECKMODINT63: if y = Val_int(0) then accu unchanged else Uint63_mod *)
  | Int63mod => if y =? uint63_zero then x
                else val_long (uint63_of_value x mod uint63_of_value y)
  (* CHECKDIVSINT63: y = 0: accu = y; y = -1: Uint63_neg (2 - x);
     else Uint63_divs, C's truncated division *)
  | Int63divs => if y =? uint63_zero then y
                 else if y =? uint63_m1 then w64 (2 - x)
                 else val_long (Z.quot (int63_of_value x) (int63_of_value y))
  (* CHECKMODSINT63: y = 0: accu unchanged; else Uint63_mods, C's [%] *)
  | Int63mods => if y =? uint63_zero then x
                 else val_long (Z.rem (int63_of_value x) (int63_of_value y))
  (* Uint63_lxor, Uint63_lor, Uint63_land *)
  | Int63lxor => Z.lor (Z.lxor x y) 1
  | Int63lor => Z.lor x y
  | Int63land => Z.land x y
  (* Uint63_lsl: y < 127 (the shift is below 63) *)
  | Int63lsl => if y <? 127 then Z.lor (w64 (Z.shiftl (x - 1) (uint63_of_value y))) 1
                else uint63_zero
  (* Uint63_lsr *)
  | Int63lsr => if y <? 127 then Z.lor (Z.shiftr x (uint63_of_value y)) 1
                else uint63_zero
  (* Uint63_asr *)
  | Int63asr => if y <? 127 then w64 (Z.lor (Z.shiftr (s64 x) (uint63_of_value y)) 1)
                else if (0 <=? s64 x) || (s64 y <? 0) then uint63_zero
                else uint63_m1
  (* Uint63_eq, Uint63_lt, Uint63_leq (unsigned), Uint63_lts, Uint63_les *)
  | Int63eq => b2v (x =? y)
  | Int63lt => b2v (x <? y)
  | Int63le => b2v (x <=? y)
  | Int63lts => b2v (s64 x <? s64 y)
  | Int63les => b2v (s64 x <=? s64 y)
  (* CHECKCOMPAREINT63, CHECKCOMPARESINT63 *)
  | Int63compare => if x =? y then val_long 0 else if x <? y then val_long 1 else val_long 2
  | Int63compares => if x =? y then val_long 0 else if s64 x <? s64 y then val_long 1
                     else val_long 2
  (* the other operations have their own handlers ([int63_word_g]) *)
  | _ => x
  end.

(** The handler on the integers of two immediates [WInt a], [WInt b]. *)
Definition int63_exec (op : prim_op) (a b : Z) : Z :=
  long_val (uint63_word op (val_long a) (val_long b)).

(** ** Proof of [int63_exec_prim]

    Notation: [U] is the unsigned reading of an integer
    ([Uint63Axioms.to_Z], in [[0, 2^63)]), [S] its signed reading
    ([Sint63Axioms.to_Z], in [[-2^62, 2^62)]). The pattern of the
    immediate of [x] is [2 * U x + 1]: each handler is proved, one lemma
    per operation, to compute on these patterns the pattern of the result
    of the operation ([w_<op>]); the specifications of the operations are
    [Uint63Axioms] and [Sint63Axioms] (the trusted base) and the lemmas
    Stdlib derives from them. *)

Section int63_exec_prim.
Local Abbreviation U := Uint63Axioms.to_Z.
Local Abbreviation S := Sint63Axioms.to_Z.

Lemma wB_eq : Uint63Axioms.wB = 2 ^ 63.
Proof. reflexivity. Qed.

Lemma U_bounded x : 0 <= U x < 2 ^ 63.
Proof. rw -wB_eq. exact: Uint63.to_Z_bounded. Qed.

(** [Long_val] of an odd pattern. *)
Lemma shiftr_odd k : Z.shiftr (2 * k + 1) 1 = k.
Proof. rw Z.shiftr_div_pow2 // Z.pow_1_r (Z.mul_comm 2) Z.div_add_l //=. lia. Qed.

(** [(uint64_t)(2k + 1)] is the pattern of [k mod 2^63]. *)
Lemma w64_odd k : w64 (2 * k + 1) = 2 * (k mod 2 ^ 63) + 1.
Proof.
  rw /w64. symmetry. apply: (Z.mod_unique _ _ (k / 2 ^ 63)).
  - have := Z.mod_pos_bound k (2 ^ 63). lia.
  - have := Z.div_mod k (2 ^ 63). lia.
Qed.

Lemma w64_small z : 0 <= z < 2 ^ 64 → w64 z = z.
Proof. move=> H. exact: Z.mod_small. Qed.

(** The signed reading is the immediate of the integer. *)
Lemma S_imm x : S x = imm_of_int x.
Proof.
  rw Sint63.to_Z_cmodwB /Sint63.cmod /imm_of_int wB_eq.
  have -> : 2 ^ 63 / 2 = 2 ^ 62 by [].
  have := U_bounded x. case: Z.ltb_spec => H Hb.
  - rw Z.mod_small; lia.
  - rw -(Z.mod_unique (U x + 2 ^ 62) (2 ^ 63) 1 (U x - 2 ^ 63 + 2 ^ 62)); lia.
Qed.

Lemma S_bounded x : - 2 ^ 62 <= S x < 2 ^ 62.
Proof. rw S_imm /imm_of_int. have := U_bounded x. case: Z.ltb_spec; lia. Qed.

Lemma U_of_S x : U x = S x mod 2 ^ 63.
Proof. by rw -wB_eq Sint63.to_Z_mod_Uint63to_Z. Qed.

Lemma pat_U x : val_long (U x) = 2 * U x + 1.
Proof. rw /val_long w64_odd Z.mod_small //. exact: U_bounded. Qed.

(** The pattern of an integer from its signed reading. *)
Lemma pat_S x v : S x = v → val_long v = 2 * U x + 1.
Proof. move=> <-. by rw /val_long w64_odd -U_of_S. Qed.

Lemma pat_S' x v : S x = v → w64 (2 * v + 1) = 2 * U x + 1.
Proof. exact: pat_S. Qed.

Lemma w64_pat x : w64 (2 * U x + 1) = 2 * U x + 1.
Proof. have := U_bounded x. move=> ?. apply: w64_small. lia. Qed.

Lemma s64_pat x : s64 (2 * U x + 1) = 2 * S x + 1.
Proof.
  rw /s64 w64_pat S_imm /imm_of_int.
  case: Z.ltb_spec => H1; case: Z.ltb_spec => H2; lia.
Qed.

Lemma uint63_of_value_pat x : uint63_of_value (2 * U x + 1) = U x.
Proof. by rw /uint63_of_value w64_pat shiftr_odd. Qed.

Lemma int63_of_value_pat x : int63_of_value (2 * U x + 1) = S x.
Proof. by rw /int63_of_value s64_pat shiftr_odd. Qed.

Lemma long_val_pat x : long_val (2 * U x + 1) = imm_of_int x.
Proof. by rw /long_val s64_pat shiftr_odd S_imm. Qed.

Lemma zero_pat x : (2 * U x + 1 =? uint63_zero) = (U x =? 0).
Proof. rw /uint63_zero. do 2 case: Z.eqb_spec; lia. Qed.

(** Bits of an odd pattern. *)
Lemma testbit_pat k n : 0 <= n →
  Z.testbit (2 * k + 1) n = if n =? 0 then true else Z.testbit k (n - 1).
Proof.
  move=> Hn. case: Z.eqb_spec => [->|H]; first exact: Z.testbit_odd_0.
  have E : n = Z.succ (n - 1) by lia.
  rw {1}E Z.testbit_odd_succ //. lia.
Qed.

(** *** One lemma per operation *)

Lemma w_add x y : uint63_word Int63add (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.add x y) + 1.
Proof.
  rw /= Uint63Axioms.add_spec wB_eq -w64_odd. f_equal. lia.
Qed.

Lemma w_sub x y : uint63_word Int63sub (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.sub x y) + 1.
Proof.
  rw /= Uint63Axioms.sub_spec wB_eq -w64_odd. f_equal. lia.
Qed.

Lemma w_mul x y : uint63_word Int63mul (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.mul x y) + 1.
Proof.
  rw /= !uint63_of_value_pat Uint63Axioms.mul_spec wB_eq /val_long w64_odd /w64.
  rw Z.mod_mod_divide //. by exists 2.
Qed.

Lemma w_div x y : uint63_word Int63div (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.div x y) + 1.
Proof.
  rw /= zero_pat !uint63_of_value_pat -Uint63Axioms.div_spec. case: Z.eqb_spec => H.
  - by rw Uint63Axioms.div_spec H Z.div_0_r.
  - exact: pat_U.
Qed.

Lemma w_mod x y : uint63_word Int63mod (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.mod x y) + 1.
Proof.
  rw /= zero_pat !uint63_of_value_pat -Uint63Axioms.mod_spec. case: Z.eqb_spec => H.
  - by rw Uint63Axioms.mod_spec H Z.mod_0_r.
  - exact: pat_U.
Qed.

Lemma m1_pat y : (2 * U y + 1 =? uint63_m1) = (S y =? -1).
Proof.
  have -> : uint63_m1 = 2 ^ 64 - 1 by [].
  rw S_imm /imm_of_int. have := U_bounded y.
  case: Z.ltb_spec => ? ?; do 2 case: Z.eqb_spec; lia.
Qed.

Definition min_int63 : PrimInt63.int := Sint63Axioms.min_int.

Lemma divs_min_m1 : PrimInt63.divs min_int63 (Uint63Axioms.of_Z (-1)) = min_int63.
Proof. vm_compute. reflexivity. Qed.

Lemma S_of_U0 y : U y = 0 → S y = 0.
Proof. move=> H. by rw S_imm /imm_of_int H. Qed.

Lemma w_divs x y : uint63_word Int63divs (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.divs x y) + 1.
Proof.
  rw /= zero_pat m1_pat !int63_of_value_pat. case: Z.eqb_spec => H0.
  { (* division by zero *)
    have Hy := S_of_U0 _ H0. rw H0 -(pat_S (PrimInt63.divs x y) 0) //.
    rw Sint63Axioms.div_spec; last by right; rw Hy.
    rw Hy. by case: (S x). }
  case: Z.eqb_spec => Hm1.
  - (* [divs x (-1)]: [Uint63_neg] *)
    case: (Z.eq_dec (S x) (- 2 ^ 62)) => Hx.
    + have -> : x = min_int63 by apply: Sint63.to_Z_inj; rw Hx.
      have -> : y = Uint63Axioms.of_Z (-1) by apply: Sint63.to_Z_inj; rw Hm1; vm_compute.
      rw divs_min_m1 /min_int63. vm_compute. reflexivity.
    + have -> : 2 - (2 * U x + 1) = 2 * (- U x) + 1 by lia.
      rw w64_odd (U_of_S x) -(Z.sub_0_l (S x mod 2 ^ 63)) Zminus_mod_idemp_r Z.sub_0_l.
      rw -/(w64 _) -w64_odd. apply: pat_S'.
      rw Sint63Axioms.div_spec; last by left; rw Sint63.to_Z_min wB_eq; lia.
      by rw Hm1 (Z.quot_opp_r (S x) 1) // Z.quot_1_r.
  - apply: pat_S. rw Sint63Axioms.div_spec //. by right.
Qed.

Lemma w_mods x y : uint63_word Int63mods (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.mods x y) + 1.
Proof.
  rw /= zero_pat !int63_of_value_pat. case: Z.eqb_spec => H0.
  - have -> // : PrimInt63.mods x y = x.
    apply: Sint63.to_Z_inj. rw Sint63Axioms.mod_spec (S_of_U0 _ H0). by case: (S x).
  - apply: pat_S. exact: Sint63Axioms.mod_spec.
Qed.

Lemma testbit_even k n : 0 <= n →
  Z.testbit (2 * k) n = if n =? 0 then false else Z.testbit k (n - 1).
Proof.
  move=> Hn. case: Z.eqb_spec => [->|H]; first exact: Z.testbit_even_0.
  have E : n = Z.succ (n - 1) by lia.
  rw {1}E Z.testbit_even_succ //. lia.
Qed.

Lemma testbit_one n : 0 <= n → Z.testbit 1 n = (n =? 0).
Proof. move=> Hn. have := testbit_pat 0 n Hn. rw Z.testbit_0_l /=. by case: (n =? 0). Qed.

Lemma lor_even_1 k : Z.lor (2 * k) 1 = 2 * k + 1.
Proof.
  apply: Z.bits_inj' => n Hn. rw Z.lor_spec testbit_even // testbit_one // testbit_pat //.
  case: (n =? 0) => //=. exact: orb_false_r.
Qed.

(** [(x >> s) | 1] on the pattern of [k], for [Uint63_lsr] and [Uint63_asr]. *)
Lemma shiftr_or1 k s : 0 <= s → Z.lor (Z.shiftr (2 * k + 1) s) 1 = 2 * Z.shiftr k s + 1.
Proof.
  move=> Hs. apply: Z.bits_inj' => n Hn.
  rw Z.lor_spec Z.shiftr_spec // testbit_one // (testbit_pat _ n) //.
  case: (Z.eqb_spec n 0) => [_|Hn0]; first exact: orb_true_r.
  have h1 : 0 <= n + s by lia. have h2 : 0 <= n - 1 by lia.
  rw orb_false_r testbit_pat // Z.shiftr_spec //=.
  case: Z.eqb_spec => [?|_]; first lia. f_equal; lia.
Qed.

Lemma w_lxor x y : uint63_word Int63lxor (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.lxor x y) + 1.
Proof.
  rw /= Uint63.lxor_spec'. apply: Z.bits_inj' => n Hn.
  rw Z.lor_spec Z.lxor_spec !testbit_pat // testbit_one // Z.lxor_spec.
  case: (n =? 0) => //=. exact: orb_false_r.
Qed.

Lemma w_lor x y : uint63_word Int63lor (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.lor x y) + 1.
Proof.
  rw /= Uint63.lor_spec'. apply: Z.bits_inj' => n Hn.
  rw Z.lor_spec !testbit_pat // Z.lor_spec. by case: (n =? 0).
Qed.

Lemma w_land x y : uint63_word Int63land (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.land x y) + 1.
Proof.
  rw /= Uint63.land_spec'. apply: Z.bits_inj' => n Hn.
  rw Z.land_spec !testbit_pat // Z.land_spec. by case: (n =? 0).
Qed.

Lemma shift_pat y : (2 * U y + 1 <? 127) = (U y <? 63).
Proof. by do 2 case: Z.ltb_spec; lia. Qed.

Lemma pow_ge63 s : 63 <= s → 2 ^ 63 <= 2 ^ s.
Proof. move=> H. apply: Z.pow_le_mono_r; lia. Qed.

Lemma w_lsl x y : uint63_word Int63lsl (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.lsl x y) + 1.
Proof.
  rw /= shift_pat Uint63Axioms.lsl_spec wB_eq. have := U_bounded y => Hy.
  case: Z.ltb_spec => H.
  - have -> : 2 * U x + 1 - 1 = 2 * U x by lia.
    have E64 : 2 ^ 64 = 2 * 2 ^ 63 by [].
    have Hy0 : 0 <= U y by lia.
    rw uint63_of_value_pat Z.shiftl_mul_pow2 // /w64 -Z.mul_assoc E64.
    rw Z.mul_mod_distr_l //.
    exact: lor_even_1.
  - have -> : U x * 2 ^ U y = U x * 2 ^ (U y - 63) * 2 ^ 63.
    { rw -Z.mul_assoc -Z.pow_add_r; try lia. do 3 f_equal. lia. }
    by rw /uint63_zero Z.mod_mul.
Qed.

Lemma w_lsr x y : uint63_word Int63lsr (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.lsr x y) + 1.
Proof.
  rw /= shift_pat Uint63Axioms.lsr_spec. have := U_bounded y => Hy. have := U_bounded x => Hx.
  have Hy0 : 0 <= U y by lia.
  case: Z.ltb_spec => H.
  - by rw uint63_of_value_pat shiftr_or1 // Z.shiftr_div_pow2.
  - rw /uint63_zero Z.div_small //. have := pow_ge63 _ H. lia.
Qed.

Lemma S_small y : U y < 2 ^ 62 → S y = U y.
Proof. move=> H. rw S_imm /imm_of_int. by case: Z.ltb_spec; lia. Qed.

Lemma w_asr x y : uint63_word Int63asr (2 * U x + 1) (2 * U y + 1) = 2 * U (PrimInt63.asr x y) + 1.
Proof.
  rw /= shift_pat !s64_pat. have := U_bounded y => Hy. have := S_bounded x => Hx.
  have Hy0 : 0 <= U y by lia.
  case: Z.ltb_spec => H.
  - rw uint63_of_value_pat shiftr_or1 //. apply: pat_S'.
    have HS : U y < 2 ^ 62 by lia.
    by rw Sint63Axioms.asr_spec (S_small y) // Z.shiftr_div_pow2.
  - have Hw : (if (0 <=? 2 * S x + 1) || (2 * S y + 1 <? 0) then uint63_zero else uint63_m1)
              = val_long (if (0 <=? 2 * S x + 1) || (2 * S y + 1 <? 0) then 0 else -1).
    { by case: (_ || _). }
    rw Hw. apply: pat_S. rw Sint63Axioms.asr_spec.
    have HSy : S y < 0 ∨ (63 <= S y ∧ S y = U y).
    { rw S_imm /imm_of_int. case: Z.ltb_spec; lia. }
    case: (Z.leb_spec 0 (2 * S x + 1)) => H1 /=; case: (Z.ltb_spec (2 * S y + 1) 0) => H2 /=.
    + have -> : 2 ^ S y = 0 by apply: Z.pow_neg_r; lia.
      exact: Z.div_0_r.
    + case: HSy => [?|[Hs _]]; first lia. have := pow_ge63 _ Hs => ?.
      apply: Z.div_small. lia.
    + have -> : 2 ^ S y = 0 by apply: Z.pow_neg_r; lia.
      exact: Z.div_0_r.
    + case: HSy => [?|[Hs _]]; first lia. have := pow_ge63 _ Hs => ?.
      symmetry. apply: (Z.div_unique _ _ _ (S x + 2 ^ S y)); [left|]; lia.
Qed.

(** The results of the comparisons. *)
Lemma w_eq x y : uint63_word Int63eq (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRbool (PrimInt63.eqb x y))).
Proof. rw /=. by case: Z.eqb_spec => H; case: Uint63.eqbP => H' //; lia. Qed.

Lemma w_lt x y : uint63_word Int63lt (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRbool (PrimInt63.ltb x y))).
Proof. rw /=. by case: Z.ltb_spec => H; case: Uint63.ltbP => H' //; lia. Qed.

Lemma w_le x y : uint63_word Int63le (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRbool (PrimInt63.leb x y))).
Proof. rw /=. by case: Z.leb_spec => H; case: Uint63.lebP => H' //; lia. Qed.

Lemma w_lts x y : uint63_word Int63lts (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRbool (PrimInt63.ltsb x y))).
Proof. rw /= !s64_pat. by case: Z.ltb_spec => H; case: Sint63.ltbP => H' //; lia. Qed.

Lemma w_les x y : uint63_word Int63les (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRbool (PrimInt63.lesb x y))).
Proof. rw /= !s64_pat. by case: Z.leb_spec => H; case: Sint63.lebP => H' //; lia. Qed.

Lemma w_compare x y : uint63_word Int63compare (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRcmp (PrimInt63.compare x y))).
Proof.
  rw /= Uint63.compare_spec.
  case: (Z.eqb_spec (2 * U x + 1) (2 * U y + 1)) => H1;
    [|case: (Z.ltb_spec (2 * U x + 1) (2 * U y + 1)) => H2];
    case: (Z.compare_spec (U x) (U y)) => H3 //; lia.
Qed.

Lemma w_compares x y : uint63_word Int63compares (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (PRcmp (PrimInt63.compares x y))).
Proof.
  have E : (2 * U x + 1 =? 2 * U y + 1) = (S x =? S y).
  { case: Z.eqb_spec => H; case: Z.eqb_spec => H' //; exfalso.
    - apply: H'. have -> // : x = y. apply: Uint63.to_Z_inj. lia.
    - apply: H. have -> // : x = y. exact: Sint63.to_Z_inj. }
  rw /= !s64_pat Sint63Axioms.compare_spec E.
  case: (Z.eqb_spec (S x) (S y)) => H1;
    [|case: (Z.ltb_spec (2 * S x + 1) (2 * S y + 1)) => H2];
    case: (Z.compare_spec (S x) (S y)) => H3 //; lia.
Qed.

(** *** All the operations *)

Lemma val_long_imm r : val_long (imm_of_int r) = 2 * U r + 1.
Proof. apply: pat_S. exact: S_imm. Qed.

Lemma w_prim op x y : prim_imm2 op = true → uint63_word op (2 * U x + 1) (2 * U y + 1) =
  val_long (imm_of_res (prim_op_eval2 op x y)).
Proof.
  case: op => // _; rw /prim_op_eval2 ?val_long_imm.
  exact: w_add. exact: w_sub. exact: w_mul. exact: w_div. exact: w_mod. exact: w_divs.
  exact: w_mods. exact: w_lxor. exact: w_lor. exact: w_land. exact: w_lsl. exact: w_lsr.
  exact: w_asr. exact: w_eq. exact: w_lt. exact: w_le. exact: w_lts. exact: w_les.
  exact: w_compare. exact: w_compares.
Qed.

Lemma of_Z_tagged a : tagged_min ≤ a ≤ tagged_max →
  val_long a = 2 * U (Uint63Axioms.of_Z a) + 1 ∧ S (Uint63Axioms.of_Z a) = a.
Proof.
  rw /tagged_min /tagged_max => Ha.
  have HS : S (Uint63Axioms.of_Z a) = a.
  { rw Sint63.of_Z_spec Sint63.cmod_small // wB_eq. have -> : 2 ^ 63 / 2 = 2 ^ 62 by []. lia. }
  split=> //. exact: pat_S.
Qed.

Lemma long_val_val_long v : tagged_min ≤ v ≤ tagged_max → long_val (val_long v) = v.
Proof.
  move=> /of_Z_tagged [-> HS]. by rw long_val_pat -S_imm.
Qed.

Lemma imm_of_res_range r : tagged_min ≤ imm_of_res r ≤ tagged_max.
Proof.
  rw /tagged_min /tagged_max. case: r => [i|[]|[]|c|p] /=; try lia.
  rw -S_imm. have := S_bounded i. lia.
Qed.

(** The handlers compute what L2 computes ([prim_exec2], Machine/PrimInt.v:
    the operation of Spec/PrimOps.v on the integers read from the
    immediates), on immediates in the range of [Val_long]. *)
Lemma int63_exec_prim op a b : prim_imm2 op = true →
  tagged_min ≤ a ≤ tagged_max → tagged_min ≤ b ≤ tagged_max →
  int63_exec op a b = prim_exec2 op a b.
Proof.
  move=> Hop /of_Z_tagged [Ha _] /of_Z_tagged [Hb _].
  rw /int63_exec /prim_exec2 /int_of_imm Ha Hb (w_prim _ _ _ Hop) long_val_val_long //.
  exact: imm_of_res_range.
Qed.
End int63_exec_prim.

(** ** The other ten operations: words

    The handlers of [addc], [subc], [addcarryc], [subcarryc], [mulc],
    [diveucl], [diveucl_21], [head0], [tail0] and [addmuldiv]
    (rocq_interp.c:1432-1500, 1543-1620, 1662-1668, 1751-1763) with the
    functions of rocq_uint63_native.h they call ([uint63_mulc],
    [uint63_div21], [uint63_head0], [uint63_tail0], [uint63_addmuldiv]),
    on the patterns of their arguments, one clause per handler, each
    [uint64_t] operation reduced modulo [2^64] ([w64]). The result
    ([wres]) is an immediate pattern, or the tag and the field patterns
    of the block the handler allocates: [AllocCarry(c)] (tag
    [rocq_tag_C1 = 2] if [c], [rocq_tag_C0 = 1] otherwise, one field) or
    [AllocPair()] (tag [rocq_tag_pair = 1], two fields)
    (rocq_interp.c:240-241, rocq_values.h:34-36). That they compute
    [PrimOps.prim_op_eval] is [Int63Words.int63_exec_g_prim].
    The model follows the VM's portable C as it is (a design decision):
    [uint63_mulc] multiplies by 32-bit halves and [uint63_div21] divides
    by a 63-step loop, on 64-bit words only; no [__int128] version is
    modelled. *)

Inductive wres := WRimm (v : Z) | WRblock (tag : Z) (fs : list Z).

(** [uint63_mulc(x, y, &h)] (rocq_uint63_native.h:118-142): the patterns
    [(Val_int(hr), Val_int(lr))] of the high and low halves. *)
Definition uint63_mulc_word (x y : Z) : Z * Z :=
  let x := uint63_of_value x in
  let y := uint63_of_value y in
  let lx := Z.land x (2 ^ 32 - 1) in
  let ly := Z.land y (2 ^ 32 - 1) in
  let hx := Z.shiftr x 32 in
  let hy := Z.shiftr y 32 in
  let hr := w64 (hx * hy) in
  let lr := w64 (lx * ly) in
  let lx := w64 (lx * hy) in
  let ly := w64 (ly * hx) in
  let hr := w64 (hr + Z.shiftr lx 32 + Z.shiftr ly 32) in
  let lx := w64 (Z.shiftl lx 32) in
  let lr := w64 (lr + lx) in
  let hr := if lr <? lx then w64 (hr + 1) else hr in
  let ly := w64 (Z.shiftl ly 32) in
  let lr := w64 (lr + ly) in
  let hr := if lr <? ly then w64 (hr + 1) else hr in
  let hr := w64 (Z.lor (Z.shiftl hr 1) (Z.shiftr lr 63)) in
  (val_long hr, val_long lr).

(** The loop of [uint63_div21_aux] (rocq_uint63_native.h:148-162), [k]
    iterations left, on [nh], [nl], [q] ([uint64_t]) and the divisor [y]:
    [nl <<= 1; nh = (nh << 1) | (nl >> 63); q <<= 1;
    if (nh >= y) { q |= 1; nh -= y; }]. *)
Fixpoint div21_loop (k : nat) (y nh nl q : Z) : Z * Z :=
  match k with
  | O => (q, nh)
  | S k =>
      let nl := w64 (Z.shiftl nl 1) in
      let nh := w64 (Z.lor (Z.shiftl nh 1) (Z.shiftr nl 63)) in
      let q := w64 (Z.shiftl q 1) in
      if y <=? nh then div21_loop k y (w64 (nh - y)) nl (Z.lor q 1)
      else div21_loop k y nh nl q
  end.

(** [uint63_div21(xh, xl, y, &ql)] (rocq_uint63_native.h:163-170): the
    patterns of the quotient and of the remainder ([(0, 0)] when
    [y <= xh], unsigned). *)
Definition uint63_div21_word (xh xl y : Z) : Z * Z :=
  if w64 y <=? w64 xh then (val_long 0, val_long 0)
  else
    let '(q, r) := div21_loop 63 (uint63_of_value y) (uint63_of_value xh) (uint63_of_value xl) 0 in
    (val_long q, val_long r).

(** One step of [uint63_head0] (rocq_uint63_native.h:86-95): if the bits
    of [mask] are clear, shift left by [k] and count [k]. *)
Definition head0_step (mask : Z) (k : Z) (xr : Z * Z) : Z * Z :=
  let '(x, r) := xr in
  if Z.land x mask =? 0 then (w64 (Z.shiftl x k), r + k) else (x, r).

(** [uint63_head0(x)] on the word itself (the macro passes [accu], the
    pattern [2 * i + 1]). *)
Definition uint63_head0_word (x : Z) : Z :=
  let xr := (w64 x, 0) in
  let xr := head0_step (2 ^ 64 - 2 ^ 32) 32 xr in
  let xr := head0_step (2 ^ 64 - 2 ^ 48) 16 xr in
  let xr := head0_step (2 ^ 64 - 2 ^ 56) 8 xr in
  let xr := head0_step (2 ^ 64 - 2 ^ 60) 4 xr in
  let xr := head0_step (2 ^ 64 - 2 ^ 62) 2 xr in
  let xr := head0_step (2 ^ 63) 1 xr in
  val_long xr.2.

(** One step of [uint63_tail0] (rocq_uint63_native.h:98-108): if the bits
    of [mask] are clear, shift right by [k] and count [k]. *)
Definition tail0_step (mask : Z) (k : Z) (xr : Z * Z) : Z * Z :=
  let '(x, r) := xr in
  if Z.land x mask =? 0 then (Z.shiftr x k, r + k) else (x, r).

Definition uint63_tail0_word (x : Z) : Z :=
  let xr := (uint63_of_value x, 0) in
  let xr := tail0_step (2 ^ 32 - 1) 32 xr in
  let xr := tail0_step (2 ^ 16 - 1) 16 xr in
  let xr := tail0_step (2 ^ 8 - 1) 8 xr in
  let xr := tail0_step (2 ^ 4 - 1) 4 xr in
  let xr := tail0_step (2 ^ 2 - 1) 2 xr in
  let xr := tail0_step 1 1 xr in
  val_long xr.2.

(** [uint63_addmuldiv(p, x, y)] (rocq_uint63_native.h:76-83). *)
Definition uint63_addmuldiv_word (p x y : Z) : Z :=
  let shiftby := uint63_of_value p in
  if 64 <=? shiftby then uint63_zero
  else Z.lor (w64 (Z.shiftl (w64 x - 1) shiftby)) (Z.lor (Z.shiftr (w64 y) (63 - shiftby)) 1).

(** [AllocCarry(c)] with the field [s]. *)
Definition carry_block (c : bool) (s : Z) : wres := WRblock (if c then 2 else 1) [s].

(** The handlers of the ten operations on the patterns of their
    arguments: [accu] first, then [sp[0]], [sp[1]]. *)
Definition int63_word_g (op : prim_op) (args : list Z) : wres :=
  match op, args with
  (* CHECKADDCINT63: Uint63_add(accu, *sp); Uint63_lt(c, accu, *sp) *)
  | Int63addc, [x; y] => let s := w64 (x + y - 1) in carry_block (s <? w64 y) s
  (* CHECKADDCARRYCINT63: Uint63_addcarry(accu, *sp); Uint63_leq(c, accu, *sp) *)
  | Int63addCarryC, [x; y] => let s := w64 (x + y + 1) in carry_block (s <=? w64 y) s
  (* CHECKSUBCINT63: Uint63_lt(c, accu, *sp); Uint63_sub(accu, *sp) *)
  | Int63subc, [x; y] => carry_block (w64 x <? w64 y) (w64 (x - y + 1))
  (* CHECKSUBCARRYCINT63: Uint63_leq(c, accu, *sp); Uint63_subcarry(accu, *sp) *)
  | Int63subCarryC, [x; y] => carry_block (w64 x <=? w64 y) (w64 (x - y - 1))
  (* CHECKMULCINT63: the pair (high, low) *)
  | Int63mulc, [x; y] => let '(h, l) := uint63_mulc_word x y in WRblock 1 [h; l]
  (* CHECKDIVEUCLINT63: by zero, the pair (y, x); else (x / y, x mod y) *)
  | Int63diveucl, [x; y] =>
      if w64 y =? uint63_zero then WRblock 1 [y; x]
      else WRblock 1 [val_long (uint63_of_value x / uint63_of_value y);
                      val_long (uint63_of_value x mod uint63_of_value y)]
  (* CHECKDIV21INT63: the pair (quotient, remainder) *)
  | Int63div21, [xh; xl; y] => let '(q, r) := uint63_div21_word xh xl y in WRblock 1 [q; r]
  (* CHECKHEAD0INT63, CHECKTAIL0INT63, CHECKADDMULDIVINT63 *)
  | Int63head0, [x] => WRimm (uint63_head0_word x)
  | Int63tail0, [x] => WRimm (uint63_tail0_word x)
  | Int63addMulDiv, [p; x; y] => WRimm (uint63_addmuldiv_word p x y)
  | _, _ => WRimm uint63_zero
  end.

(** The same on the integers [Long_val] of immediates, read back. *)
Definition wres_long (r : wres) : wres :=
  match r with
  | WRimm v => WRimm (long_val v)
  | WRblock t fs => WRblock t (map long_val fs)
  end.

Definition int63_exec_g (op : prim_op) (args : list Z) : wres :=
  wres_long (int63_word_g op (map val_long args)).

(** What L2 computes ([Machine.prim_value] of [PrimOps.prim_op_eval] on
    the integers read from the immediates), on the signed readings. *)
Definition res_wres (r : prim_res) : wres :=
  match r with
  | PRcarry (CarryType.C0 i) => WRblock 1 [imm_of_int i]
  | PRcarry (CarryType.C1 i) => WRblock 2 [imm_of_int i]
  | PRpair (i, j) => WRblock 1 [imm_of_int i; imm_of_int j]
  | r => WRimm (imm_of_res r)
  end.

Definition prim_exec_g (op : prim_op) (args : list Z) : option wres :=
  option_map res_wres (prim_op_eval op (map int_of_imm args)).

(** ** The handlers *)

(** [Is_uint63] ([Is_long], rocq_uint63_native.h:10). *)
Definition is_long (w : word) : bool := if w is WInt _ then true else false.

Inductive handler_i (prog : list Z) (acc : Z) (gdp : iroots) : opcode → state → state → Prop :=
(* CHECK<OP>INT63 on two immediates: [CheckInt2() -> pc++], then the macro
   of the operation, which pops [sp[0]] ([*sp++]) *)
| hi_int op pop pc stk env x h a b rest :
    prim_op_of_opcode op = Some pop →
    stk = WInt b :: rest →
    handler_i prog acc gdp op (St pc stk (WInt a) env x h)
      (St (pc + 1) rest (WInt (int63_exec pop a b)) env x h)
(* CHECK<OP>INT63 when [accu] or [sp[0]] is not an immediate:
   [*--sp = accu; accu = Field(rocq_global_data, *pc++); goto apply2]
   (rocq_interp.c:224-231, 551-566) *)
| hi_apply op pop pc stk accu env x h n bg gbl g c y rest :
    prim_op_of_opcode op = Some pop →
    stk = y :: rest → ¬ (is_long accu ∧ is_long y) →
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
    closure_code (St pc stk accu env x h) g = Some c →
    handler_i prog acc gdp op (St pc stk accu env x h)
      (St c (accu :: y :: WRet (pc + 1) :: env :: WInt x :: rest) g g 1 h)
(* CHECK<OP>INT63 of the ten other operations, of arity [k + 1], on
   immediates: [CheckInt1()], [CheckInt2()] or [CheckInt3()] -> pc++, then
   the macro, which pops the [k] stack arguments; the result is an
   immediate ([head0], [tail0], [addmuldiv]) ... *)
| hi_int_g op pop pc stk env x h a bs rest n :
    prim_op_of_opcode_g op = Some pop →
    length bs = (prim_arity pop - 1)%nat → stk = map WInt bs ++ rest →
    int63_exec_g pop (a :: bs) = WRimm n →
    handler_i prog acc gdp op (St pc stk (WInt a) env x h)
      (St (pc + 1) rest (WInt n) env x h)
(* ... or a fresh block of immediates ([AllocCarry], [AllocPair]:
   [Rocq_alloc_small]). As for MAKEBLOCK (Model.v), the allocation is
   atomic, and a collection it may run is a separate step before the
   handler ([gc_step_full]): the words the C holds across the allocation
   beyond the roots of that earlier collection are immediates (the
   integers of the result, in [accu] or on the stack), so the collection
   keeps the same blocks. *)
| hi_alloc_g op pop pc stk env x h a bs rest t ns b :
    prim_op_of_opcode_g op = Some pop →
    length bs = (prim_arity pop - 1)%nat → stk = map WInt bs ++ rest →
    int63_exec_g pop (a :: bs) = WRblock t ns →
    h !! b = None →
    handler_i prog acc gdp op (St pc stk (WInt a) env x h)
      (St (pc + 1) rest (WPtr b) env x (<[b := Block t (map WInt ns)]> h))
(* the fallback when some argument is not an immediate: [*--sp = accu;
   accu = Field(rocq_global_data, *pc++); goto apply1/2/3]
   (rocq_interp.c:224-236, 527-587), [rocq_extra_args = k] *)
| hi_apply_g op pop pc stk accu env x h n bg gbl g c ys rest :
    prim_op_of_opcode_g op = Some pop →
    length ys = (prim_arity pop - 1)%nat → stk = ys ++ rest →
    ¬ (is_long accu && forallb is_long ys) →
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
    closure_code (St pc stk accu env x h) g = Some c →
    handler_i prog acc gdp op (St pc stk accu env x h)
      (St c (accu :: ys ++ WRet (pc + 1) :: env :: WInt x :: rest) g g
         (Z.of_nat (prim_arity pop - 1)) h).

(** ** The machine with primitive integers *)

Definition handler_pi (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ' : state)
    : Prop :=
  handler_co prog acc gdp op σ σ' ∨ handler_i prog acc gdp op σ σ'.

Definition step_pi (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler_pi prog acc gdp op (fetched σ) σ'.

Definition vm_step_pi (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  step_pi prog acc gdp σ σ' ∨ gc_step_full gdp σ σ'.

Lemma vm_step_co_pi prog acc gdp σ σ' :
  vm_step_co prog acc gdp σ σ' → vm_step_pi prog acc gdp σ σ'.
Proof. case=> [[op [Hop Hh]]|H]; [left; exists op; split=> //; by left|by right]. Qed.

Lemma rtc_vm_step_co_pi prog acc gdp σ σ' :
  rtc (vm_step_co prog acc gdp) σ σ' → rtc (vm_step_pi prog acc gdp) σ σ'.
Proof. apply: rtc_subrel => ? ?. exact: vm_step_co_pi. Qed.

(** ** Conditions of the C code beyond the handler relation

    As [c_ok] for APPLY2: the call pushes [Val_long(rocq_extra_args)], so
    [extra] is a tagged integer; the operand, an index into the global
    data, is a non-negative [int]. Stated for the state after the opcode
    fetch.

    Neither [accu] nor [sp[0]] is a return address. The C tests
    [Is_uint63 = Is_long], the low bit of the word, and a return address
    on the stack ([StoreRA(p)], an odd word) passes it: the C would compute
    on the address. [is_long] is false on [WRet] and the relation takes
    the fallback [hi_apply] there, so the two agree only when no argument
    is a return address. This is an assumption of the VM made explicit, as
    the foreign-value assumption of L2 (Machine/Machine.v, header):
    compiled code never passes a return address to a primitive
    operation, its arguments are values of terms, and return addresses
    are frames, not values. It is discharged by the simulations: the L1
    values never denote an L2 return address [Vretaddr]
    (Compile/Sim.v, [vrel_not_retaddr], carried by [Dyn.dyn] on the
    runs of compiled code), L2's check is stuck on a foreign value, and an
    L3 return address represents nothing else
    (Refine/SimInt63Ret.v, [check_args_not_ret]). *)
Definition c_ok_i (prog : list Z) (op : opcode) (σ : state) : Prop :=
  is_Some (prim_op_of_opcode op) →
  (∃ n, operand prog σ.(st_pc) = Some n ∧ 0 ≤ n < 2 ^ 31) ∧
  0 ≤ σ.(st_extra) ≤ tagged_max ∧ σ.(st_stack) ≠ [] ∧
  (∀ c, σ.(st_accu) ≠ WRet c) ∧ (∀ c rest, σ.(st_stack) ≠ WRet c :: rest).

(** The same for the ten other operations: the operand, [extra] for the
    frame of APPLY1/2/3, the [k = prim_arity pop - 1] stack arguments,
    none of the arguments a return address; the allocating handlers also
    need the two words of [Setup_for_gc] (and [mulc] one more for its
    [*--sp = accu]), within the six free words of [vm_safe_pi]. *)
Definition c_ok_ig (prog : list Z) (op : opcode) (σ : state) : Prop :=
  ∀ pop, prim_op_of_opcode_g op = Some pop →
  (∃ n, operand prog σ.(st_pc) = Some n ∧ 0 ≤ n < 2 ^ 31) ∧
  0 ≤ σ.(st_extra) ≤ tagged_max ∧ (prim_arity pop - 1 ≤ length σ.(st_stack))%nat ∧
  (∀ c, σ.(st_accu) ≠ WRet c) ∧
  (∀ c, WRet c ∉ take (prim_arity pop - 1) σ.(st_stack)).

Definition c_ok_pi (prog : list Z) (op : opcode) (σ : state) : Prop :=
  c_ok_co prog op σ ∧ c_ok_i prog op σ ∧ c_ok_ig prog op σ.

(** ** The ghost stack capacity *)
Inductive cap_step_pi (prog : list Z) (acc : Z) (gdp : iroots) : state * nat → state * nat → Prop :=
| cappi_handler σ σ' op c :
    operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) →
    handler_pi prog acc gdp op (fetched σ) σ' →
    cap_step_pi prog acc gdp (σ, c)
      (σ', check_bump op (default 0 (operand prog (σ.(st_pc) + 1)))
             (length σ.(st_stack)) (length σ'.(st_stack)) c)
| cappi_gc σ σ' c : gc_step_full gdp σ σ' → cap_step_pi prog acc gdp (σ, c) (σ', c).

Lemma cap_step_pi_vm_step prog acc gdp x y :
  cap_step_pi prog acc gdp x y → vm_step_pi prog acc gdp x.1 y.1.
Proof. case=> [σ σ' op c Hop Hh|σ σ' c Hgc]; [left; by exists op|by right]. Qed.

Lemma cap_step_co_pi prog acc gdp x y :
  cap_step_co prog acc gdp x y → cap_step_pi prog acc gdp x y.
Proof. case=> [σ σ' op c Hop Hh|σ σ' c Hgc]; [apply: cappi_handler Hop _; by left|exact: cappi_gc]. Qed.

(** The fallback of a check grows the stack by four words (the
    accumulator and the frame); the computation pops its stack arguments
    (none for [head0] and [tail0]). *)
Lemma handler_i_length prog acc gdp op σ σ' :
  handler_i prog acc gdp op σ σ' →
  length σ'.(st_stack) = (length σ.(st_stack) + 4)%nat ∨
  (length σ'.(st_stack) ≤ length σ.(st_stack))%nat.
Proof. case=> * /=; subst; rw ?length_app ?length_map /=; lia. Qed.

(** ** The hypothesis of a loop with the handlers of primitive integers

    As [LoopCofix.vm_safe_co], on the runs of [cap_step_pi]: the opcodes
    are those of [loop_ops_pi]; a step that calls the constant of an
    operation (the fallback of a check) pushes the accumulator and a
    frame, four words within the six free words, then checks the stack
    ([goto check_stack] of APPLY2): as a forcing step, the six free words
    are not required of the state after it. *)
(** The opcodes of the ten other operations ([hi_int_g], [hi_alloc_g],
    [hi_apply_g]). *)
Definition int63_ops_g : list opcode :=
  [CHECKADDCINT63; CHECKSUBCINT63; CHECKADDCARRYCINT63; CHECKSUBCARRYCINT63;
   CHECKMULCINT63; CHECKDIVEUCLINT63; CHECKDIV21INT63;
   CHECKHEAD0INT63; CHECKTAIL0INT63; CHECKADDMULDIVINT63].

(** The opcodes of the checks: the twenty binary operations with an
    immediate result ([hi_int], [hi_apply]), then [int63_ops_g]. *)
Definition int63_ops : list opcode :=
  [CHECKADDINT63; CHECKSUBINT63; CHECKMULINT63; CHECKDIVINT63; CHECKMODINT63;
   CHECKDIVSINT63; CHECKMODSINT63; CHECKLXORINT63; CHECKLORINT63; CHECKLANDINT63;
   CHECKLSLINT63; CHECKLSRINT63; CHECKASRINT63; CHECKEQINT63; CHECKLTINT63;
   CHECKLEINT63; CHECKLTSINT63; CHECKLESINT63; CHECKCOMPAREINT63; CHECKCOMPARESINT63;
   CHECKADDCINT63; CHECKSUBCINT63; CHECKADDCARRYCINT63; CHECKSUBCARRYCINT63;
   CHECKMULCINT63; CHECKDIVEUCLINT63; CHECKDIV21INT63;
   CHECKHEAD0INT63; CHECKTAIL0INT63; CHECKADDMULDIVINT63].

Definition loop_ops_pi : list opcode := LoopCofix.loop_ops_co ++ int63_ops.

(** A step that grows the stack and ends with the stack check of APPLY:
    forcing a cofixpoint, or calling the constant of an operation. *)
Definition grows (op : opcode) (σ σ' : state) : Prop :=
  LoopCofix.forces op σ σ' ∨
  (op ∈ int63_ops ∧ (length σ.(st_stack) < length σ'.(st_stack))%nat).

Definition vm_safe_pi_def (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : Prop :=
  ∀ σ c, rtc (cap_step_pi prog acc gdp) (σ0, cap) (σ, c) → Z.of_nat c < Types.stack_max →
    (length σ.(st_stack) + 6 ≤ c)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops_pi ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_pi prog acc gdp op (fetched σ) σ' ∧ c_ok_pi prog op (fetched σ) ∧
              (op = CLOSURECOFIX → ∀ nf, operand prog (σ.(st_pc) + 1) = Some nf →
                 (length σ.(st_stack) + (Z.to_nat nf + 2) + 6 ≤ c)%nat) ∧
              (op ≠ RESTART → ∀ σ'', handler_pi prog acc gdp op (fetched σ) σ'' →
                 ¬ grows op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat) ∧
              (∀ σ'', handler_pi prog acc gdp op (fetched σ) σ'' →
                 0 ≤ σ''.(st_pc) ∧ (Z.to_nat σ''.(st_pc) < length prog)%nat)).
(* Sealed, as [vm_safe_co]. *)
Definition vm_safe_pi_aux : seal (@vm_safe_pi_def). Proof. by eexists. Qed.
Definition vm_safe_pi := vm_safe_pi_aux.(unseal).
Lemma vm_safe_pi_unseal : @vm_safe_pi = @vm_safe_pi_def.
Proof. exact: vm_safe_pi_aux.(seal_eq). Qed.
