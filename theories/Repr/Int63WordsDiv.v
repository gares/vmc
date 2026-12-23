(** * [uint63_div21], a 63-step loop, computes [PrimInt63.diveucl_21]

    [ModelInt63.div21_loop] transcribes the loop of [uint63_div21_aux]
    (rocq_uint63_native.h:148-162): each step shifts the next bit of [xl]
    into the partial remainder [nh] and one bit into the quotient [q].
    [div21_loop_spec] is the invariant of the C comment
    ([0 <= nh < y], [nl = (xl * 2^i) mod 2^64],
    [(q * y + nh) * 2^(63-i) + xl mod 2^(63-i) = (xh mod y) * 2^63 + xl]),
    stated for the [k = 63 - i] steps left: they divide
    [nh * 2^k + X] by [y], where [X] is the next [k] bits of [nl]. After the
    63 steps, the quotient and remainder of [xh * 2^63 + xl] by [y]
    ([w_div21_lt], against [Uint63Axioms.diveucl_21_spec], which specifies
    [diveucl_21] only when [xh < y]). *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63.
From VMC.Util Require Import Arith.
From VMC.Repr Require Import ModelInt63.
Local Open Scope Z_scope.

Local Abbreviation U := Uint63Axioms.to_Z.

Lemma div21_loop_spec k y nh nl q :
  (k <= 63)%nat -> 0 < y < 2 ^ 63 -> 0 <= nh < y -> 0 <= nl < 2 ^ 64 ->
  0 <= q < 2 ^ (63 - Z.of_nat k) ->
  div21_loop k y nh nl q =
    (q * 2 ^ Z.of_nat k + (nh * 2 ^ Z.of_nat k + (nl mod 2 ^ 63) / 2 ^ (63 - Z.of_nat k)) / y,
     (nh * 2 ^ Z.of_nat k + (nl mod 2 ^ 63) / 2 ^ (63 - Z.of_nat k)) mod y).
Proof.
  elim: k nh nl q => [|k IH] nh nl q Hk Hy Hnh Hnl Hq.
  { have -> : nl mod 2 ^ 63 / 2 ^ (63 - Z.of_nat 0) = 0
      by apply: Z.div_small; exact: Z.mod_pos_bound.
    rw /= !Z.mul_1_r Z.add_0_r Z.div_small // Z.mod_small //. f_equal. lia. }
  (* [nl = c * 2^63 + b * 2^62 + r]: [b] is the bit shifted into [nh] *)
  have E1 := Z.div_mod nl (2 ^ 63) ltac:(lia).
  have Hn := Z.mod_pos_bound nl (2 ^ 63) ltac:(lia).
  have E2 := Z.div_mod (nl mod 2 ^ 63) (2 ^ 62) ltac:(lia).
  have Hr := Z.mod_pos_bound (nl mod 2 ^ 63) (2 ^ 62) ltac:(lia).
  move: E1 Hn E2 Hr. move: (nl / 2 ^ 63) (nl mod 2 ^ 63) => c n E1 Hn E2.
  move: (n / 2 ^ 62) (n mod 2 ^ 62) E2 => b r E2 Hr.
  have Hb : 0 <= b <= 1 by lia.
  have Hc : 0 <= c <= 1 by lia.
  rw /=.
  have Enl1 : w64 (Z.shiftl nl 1) = 2 ^ 63 * b + 2 * r.
  { rw Z.shiftl_mul_pow2 // Z.pow_1_r /w64. symmetry. apply: (Z.mod_unique _ _ c); lia. }
  have Eb : Z.shiftr (2 ^ 63 * b + 2 * r) 63 = b.
  { rw Z.shiftr_div_pow2 //. symmetry. apply: (Z.div_unique _ _ _ (2 * r)); lia. }
  have Elor : forall z, Z.lor (2 * z) b = 2 * z + b.
  { move=> z. case: (Z.eq_dec b 0) => [->|?]; first by rw Z.lor_0_r Z.add_0_r.
    have -> : b = 1 by lia. exact: lor_even_1. }
  have Eq1 : w64 (Z.shiftl q 1) = 2 * q.
  { rw Z.shiftl_mul_pow2 // Z.pow_1_r Z.mul_comm. apply: w64_small.
    have : 2 ^ (63 - Z.of_nat (S k)) <= 2 ^ 63 by apply: Z.pow_le_mono_r; lia.
    lia. }
  rw Enl1 Eb Z.shiftl_mul_pow2 // Z.pow_1_r (Z.mul_comm nh) Elor Eq1
    (w64_small (2 * nh + b)); last lia.
  (* the next bits: [X = b * 2^k + X'] *)
  have HK : Z.of_nat (S k) = Z.of_nat k + 1 by lia.
  rw HK.
  have HP2 : 2 ^ (Z.of_nat k + 1) = 2 * 2 ^ Z.of_nat k by rw Z.pow_add_r; lia.
  have Hp : 63 - (Z.of_nat k + 1) = 62 - Z.of_nat k by lia.
  have Hp1 : 63 - Z.of_nat k = 1 + (62 - Z.of_nat k) by lia.
  have E62 : 2 ^ 62 = 2 ^ Z.of_nat k * 2 ^ (62 - Z.of_nat k)
    by rw -Z.pow_add_r; [f_equal|..]; lia.
  have Hpos : 0 < 2 ^ (62 - Z.of_nat k) by apply: Z.pow_pos_nonneg; lia.
  have EX : n / 2 ^ (62 - Z.of_nat k) = b * 2 ^ Z.of_nat k + r / 2 ^ (62 - Z.of_nat k).
  { have -> : n = b * 2 ^ Z.of_nat k * 2 ^ (62 - Z.of_nat k) + r by rw E2 E62; ring.
    rw Z.div_add_l //; lia. }
  have EX' : (2 ^ 63 * b + 2 * r) mod 2 ^ 63 / 2 ^ (63 - Z.of_nat k) =
             r / 2 ^ (62 - Z.of_nat k).
  { rw Hp1 Z.pow_add_r; try lia.
    have -> : (2 ^ 63 * b + 2 * r) mod 2 ^ 63 = 2 * r
      by symmetry; apply: (Z.mod_unique _ _ b); lia.
    rw Z.div_mul_cancel_l //; lia. }
  rw HP2 Hp EX.
  have Hq' : 0 <= q < 2 ^ (62 - Z.of_nat k) by rw -Hp -HK.
  have HkS : (k <= 63)%nat by lia.
  have HPp : 0 < 2 ^ Z.of_nat k by apply: Z.pow_pos_nonneg; lia.
  have Hnl1 : 0 <= 2 ^ 63 * b + 2 * r < 2 ^ 64 by lia.
  case: Z.leb_spec => Hc1.
  - (* [nh >= y]: [q |= 1; nh -= y] *)
    rw (w64_small (2 * nh + b - y)); last lia.
    have Hq2 : 0 <= 2 * q + 1 < 2 ^ (63 - Z.of_nat k) by rw Hp1 Z.pow_add_r; lia.
    have Hnh2 : 0 <= 2 * nh + b - y < y by lia.
    rw lor_even_1 (IH _ _ _ HkS Hy Hnh2 Hnl1 Hq2) EX'.
    move: (r / _) (2 ^ Z.of_nat k) HPp => R P HPp.
    have -> : nh * (2 * P) + (b * P + R) = (2 * nh + b - y) * P + R + P * y by ring.
    rw Z.div_add ?Z.mod_add; try lia. f_equal. ring.
  - have Hq2 : 0 <= 2 * q < 2 ^ (63 - Z.of_nat k) by rw Hp1 Z.pow_add_r; lia.
    have Hnh2 : 0 <= 2 * nh + b < y by lia.
    rw (IH _ _ _ HkS Hy Hnh2 Hnl1 Hq2) EX'.
    move: (r / _) (2 ^ Z.of_nat k) HPp => R P HPp.
    have -> : nh * (2 * P) + (b * P + R) = (2 * nh + b) * P + R by ring.
    f_equal. ring.
Qed.

(** [uint63_div21] when [xh < y], the case [Uint63Axioms.diveucl_21_spec]
    specifies. *)
Lemma w_div21_lt xh xl y : U xh < U y ->
  uint63_div21_word (2 * U xh + 1) (2 * U xl + 1) (2 * U y + 1) =
  (2 * U (fst (PrimInt63.diveucl_21 xh xl y)) + 1,
   2 * U (snd (PrimInt63.diveucl_21 xh xl y)) + 1).
Proof.
  move=> Hlt. have Hs := Uint63Axioms.diveucl_21_spec xh xl y. rw wB_eq in Hs.
  have Hxh := uint63_bounded xh. have Hxl := uint63_bounded xl. have Hy := uint63_bounded y.
  rw /uint63_div21_word !w64_pat. case: Z.leb_spec => H0; first lia.
  rw !uint63_of_value_pat div21_loop_spec; try lia.
  have -> : Z.of_nat 63 = 63 by [].
  rw Z.mul_0_l Z.add_0_l Z.sub_diag Z.div_1_r Z.mod_small //.
  have E : IntDef.Z.div_eucl (U xh * 2 ^ 63 + U xl) (U y) =
           ((U xh * 2 ^ 63 + U xl) / U y, (U xh * 2 ^ 63 + U xl) mod U y)
    by rw /Z.div /Z.modulo; case: IntDef.Z.div_eucl.
  rw E in Hs. move: Hs.
  case: (PrimInt63.diveucl_21 xh xl y) => q r /(_ Hlt) [-> ->] /=.
  have Hpos : 0 < U y by lia.
  have := Z.mod_pos_bound (U xh * 2 ^ 63 + U xl) (U y) Hpos.
  have : 0 <= (U xh * 2 ^ 63 + U xl) / U y < 2 ^ 63
    by split; [apply: Z.div_pos|apply: Z.div_lt_upper_bound]; nia.
  move=> ? ?. rw /val_long !w64_odd (Z.mod_small (_ / _)) // (Z.mod_small (_ mod _)) //.
  lia.
Qed.
