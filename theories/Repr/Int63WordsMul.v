(** * [uint63_mulc] by 32-bit halves computes [PrimInt63.mulc]

    [ModelInt63.uint63_mulc_word] transcribes [uint63_mulc]
    (rocq_uint63_native.h:118-142): the two 63-bit operands are split into
    32-bit halves [x = hx * 2^32 + lx], the four partial products are
    added with the carries detected as the C does ([lr < lx]), giving the
    128-bit product [hr * 2^64 + lr]; the result is the pair
    [(2 * hr + lr / 2^63, lr mod 2^63)]. [w_mulc]: these are the patterns
    of [PrimInt63.mulc] ([Uint63Axioms.mulc_spec]). *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63.
From VMC.Util Require Import Arith.
From VMC.Repr Require Import ModelInt63.
Local Open Scope Z_scope.

Local Abbreviation U := Uint63Axioms.to_Z.

(** An addition modulo [2^64] and its carry, detected by [s < b]. *)
Lemma add_carry a b : 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  a + b = w64 (a + b) + (if w64 (a + b) <? b then 2 ^ 64 else 0) /\ 0 <= w64 (a + b) < 2 ^ 64.
Proof.
  move=> Ha Hb. rw /w64. case: (Z.ltb_spec (a + b) (2 ^ 64)) => H.
  - rw Z.mod_small; last lia. case: Z.ltb_spec; lia.
  - have E : (a + b) mod 2 ^ 64 = a + b - 2 ^ 64.
    { symmetry. apply: (Z.mod_unique _ _ 1); lia. }
    rw E. case: Z.ltb_spec; lia.
Qed.

(** [(z << 32)] on 64 bits: the low half of [z] moved up. *)
Lemma shl32 z : 0 <= z -> w64 (Z.shiftl z 32) = (z mod 2 ^ 32) * 2 ^ 32.
Proof.
  move=> Hz. rw Z.shiftl_mul_pow2 // /w64.
  have -> : (2 ^ 64 = 2 ^ 32 * 2 ^ 32) by [].
  exact: Z.mul_mod_distr_r.
Qed.

(** The result: from the product [T * 2^64 + lr], the two halves
    [(hr << 1) | (lr >> 63)] and [lr], as patterns. *)
Lemma mulc_fin T lr H L : 0 <= T -> 0 <= lr < 2 ^ 64 -> 0 <= H < 2 ^ 63 -> 0 <= L < 2 ^ 63 ->
  H * 2 ^ 63 + L = T * 2 ^ 64 + lr ->
  (val_long (w64 (Z.lor (Z.shiftl T 1) (lr / 2 ^ 63))), val_long lr) = (2 * H + 1, 2 * L + 1).
Proof.
  move=> HT Hlr HH HL E.
  have Ed := Z.div_mod lr (2 ^ 63) ltac:(lia).
  have Hm := Z.mod_pos_bound lr (2 ^ 63) ltac:(lia).
  move: Ed Hm. move: (lr / 2 ^ 63) (lr mod 2 ^ 63) => d m Ed Hm.
  have Hd : 0 <= d <= 1 by lia.
  have EH : H = 2 * T + d by lia.
  have EL : L = m by lia.
  have -> : Z.lor (Z.shiftl T 1) d = H.
  { rw Z.shiftl_mul_pow2 // Z.pow_1_r EH (Z.mul_comm T).
    case: (Z.eq_dec d 0) => [->|?]; first by rw Z.lor_0_r Z.add_0_r.
    have -> : d = 1 by lia.
    exact: lor_even_1. }
  rw (w64_small H); last lia.
  rw /val_long !w64_odd (Z.mod_small H) //.
  have -> // : lr mod 2 ^ 63 = L by symmetry; apply: (Z.mod_unique _ _ d); lia.
Qed.

Lemma w_mulc x y: uint63_mulc_word (2 * U x + 1) (2 * U y + 1) =
  (2 * U (fst (PrimInt63.mulc x y)) + 1, 2 * U (snd (PrimInt63.mulc x y)) + 1).
Proof.
  have Hm := Uint63Axioms.mulc_spec x y. rw wB_eq in Hm.
  have := uint63_bounded (fst (PrimInt63.mulc x y)). have := uint63_bounded (snd (PrimInt63.mulc x y)).
  have := uint63_bounded x. have := uint63_bounded y. move: Hm.
  rw /uint63_mulc_word !uint63_of_value_pat.
  move: (U (fst _)) (U (snd _)) (U x) (U y) => H L a b Hm Hb Ha HL HH.
  (* the 32-bit halves [x = hx * 2^32 + lx] *)
  have E32 : 2 ^ 32 - 1 = Z.ones 32 by [].
  rw E32 !Z.land_ones // !Z.shiftr_div_pow2 //.
  have Ea := Z.div_mod a (2 ^ 32) ltac:(lia). have Eb := Z.div_mod b (2 ^ 32) ltac:(lia).
  move: Ea Eb.
  set lx := a mod 2 ^ 32. set hx := a / 2 ^ 32. set ly := b mod 2 ^ 32. set hy := b / 2 ^ 32.
  move=> Ea Eb.
  have Hlx : 0 <= lx < 2 ^ 32 by apply: Z.mod_pos_bound.
  have Hly : 0 <= ly < 2 ^ 32 by apply: Z.mod_pos_bound.
  have Hhx : 0 <= hx < 2 ^ 31 by split; [apply: Z.div_pos|apply: Z.div_lt_upper_bound]; lia.
  have Hhy : 0 <= hy < 2 ^ 31 by split; [apply: Z.div_pos|apply: Z.div_lt_upper_bound]; lia.
  clearbody lx hx ly hy. subst a b.
  (* the partial products do not overflow *)
  have B1 : 0 <= lx * ly <= (2 ^ 32 - 1) * (2 ^ 32 - 1)
    by split; [lia|apply: Z.mul_le_mono_nonneg; lia].
  have B2 : 0 <= lx * hy <= (2 ^ 32 - 1) * (2 ^ 31 - 1)
    by split; [lia|apply: Z.mul_le_mono_nonneg; lia].
  have B3 : 0 <= ly * hx <= (2 ^ 32 - 1) * (2 ^ 31 - 1)
    by split; [lia|apply: Z.mul_le_mono_nonneg; lia].
  have B4 : 0 <= hx * hy <= (2 ^ 31 - 1) * (2 ^ 31 - 1)
    by split; [lia|apply: Z.mul_le_mono_nonneg; lia].
  have -> : w64 (lx * ly) = lx * ly by apply: w64_small; lia.
  have -> : w64 (lx * hy) = lx * hy by apply: w64_small; lia.
  have -> : w64 (ly * hx) = ly * hx by apply: w64_small; lia.
  have -> : w64 (hx * hy) = hx * hy by apply: w64_small; lia.
  rw !shl32; try lia.
  (* the middle products split in halves *)
  have EB := Z.div_mod (lx * hy) (2 ^ 32) ltac:(lia).
  have EC := Z.div_mod (ly * hx) (2 ^ 32) ltac:(lia).
  have HBl := Z.mod_pos_bound (lx * hy) (2 ^ 32) ltac:(lia).
  have HCl := Z.mod_pos_bound (ly * hx) (2 ^ 32) ltac:(lia).
  have HBh : 0 <= lx * hy / 2 ^ 32 < 2 ^ 31
    by split; [apply: Z.div_pos|apply: Z.div_lt_upper_bound]; lia.
  have HCh : 0 <= ly * hx / 2 ^ 32 < 2 ^ 31
    by split; [apply: Z.div_pos|apply: Z.div_lt_upper_bound]; lia.
  move: EB EC HBl HCl HBh HCh.
  move: (lx * hy / 2 ^ 32) ((lx * hy) mod 2 ^ 32) (ly * hx / 2 ^ 32) ((ly * hx) mod 2 ^ 32)
    => Bh Bl Ch Cl EB EC HBl HCl HBh HCh.
  (* the two additions to [lr] and their carries *)
  have [E1 R1] := add_carry (lx * ly) (Bl * 2 ^ 32) ltac:(lia) ltac:(lia).
  move: E1 R1. move: (w64 (lx * ly + Bl * 2 ^ 32)) => lr1 E1 R1.
  have [E2 R2] := add_carry lr1 (Cl * 2 ^ 32) ltac:(lia) ltac:(lia).
  move: E2 R2. move: (w64 (lr1 + Cl * 2 ^ 32)) => lr2 E2 R2.
  have -> : w64 (hx * hy + Bh + Ch) = hx * hy + Bh + Ch by apply: w64_small; lia.
  have Ep : (2 ^ 32 * hx + lx) * (2 ^ 32 * hy + ly) =
    2 ^ 64 * (hx * hy) + 2 ^ 32 * (lx * hy) + 2 ^ 32 * (ly * hx) + lx * ly by ring.
  rw Ep in Hm. move: E1 E2.
  case: (lr1 <? Bl * 2 ^ 32); case: (lr2 <? Cl * 2 ^ 32) => E2 E1;
    rw ?(w64_small (_ + 1)); try lia; apply: mulc_fin => //; lia.
Qed.
