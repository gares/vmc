(** * Generic arithmetic lemmas on Stdlib only

    Bits of [Z] ([Z.testbit], [Z.lor], [Z.land], [Z.shiftr] on the patterns
    [2 * k + 1] of immediates), division and remainder bounds, and the
    ranges of the unsigned and signed readings of primitive integers
    ([Uint63Axioms.to_Z], [Sint63Axioms.to_Z]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63 Sint63.

Local Open Scope Z_scope.

(** ** Bits *)

Lemma shiftr_odd k : Z.shiftr (2 * k + 1) 1 = k.
Proof. rw Z.shiftr_div_pow2 // Z.pow_1_r. symmetry. apply: (Z.div_unique _ _ _ 1); lia. Qed.

Lemma testbit_pat k n : 0 <= n ->
  Z.testbit (2 * k + 1) n = if n =? 0 then true else Z.testbit k (n - 1).
Proof.
move=> Hn. case: Z.eqb_spec => [->|H]; first exact: Z.testbit_odd_0.
have E : n = Z.succ (n - 1) by lia.
rw {1}E Z.testbit_odd_succ //. lia.
Qed.

Lemma testbit_even k n : 0 <= n ->
  Z.testbit (2 * k) n = if n =? 0 then false else Z.testbit k (n - 1).
Proof.
move=> Hn. case: Z.eqb_spec => [->|H]; first exact: Z.testbit_even_0.
have E : n = Z.succ (n - 1) by lia.
rw {1}E Z.testbit_even_succ //. lia.
Qed.

Lemma testbit_one n : 0 <= n -> Z.testbit 1 n = (n =? 0).
Proof. move=> Hn. have := testbit_pat 0 n Hn. rw Z.testbit_0_l /=. by case: (n =? 0). Qed.

Lemma lor_even_1 k : Z.lor (2 * k) 1 = 2 * k + 1.
Proof.
apply: Z.bits_inj' => n Hn. rw Z.lor_spec testbit_even // testbit_one // testbit_pat //.
case: (n =? 0) => //=. exact: Bool.orb_false_r.
Qed.

Lemma lor_pat a b : Z.lor (2 * a) (2 * b + 1) = 2 * Z.lor a b + 1.
Proof.
apply: Z.bits_inj' => n Hn.
rw Z.lor_spec testbit_even // !testbit_pat // Z.lor_spec.
by case: (n =? 0).
Qed.

Lemma shiftr_or1 k s : 0 <= s -> Z.lor (Z.shiftr (2 * k + 1) s) 1 = 2 * Z.shiftr k s + 1.
Proof.
move=> Hs. apply: Z.bits_inj' => n Hn.
rw Z.lor_spec Z.shiftr_spec // testbit_one // (testbit_pat _ n) //.
case: (Z.eqb_spec n 0) => [_|Hn0]; first exact: Bool.orb_true_r.
have h1 : 0 <= n + s by lia. have h2 : 0 <= n - 1 by lia.
rw Bool.orb_false_r testbit_pat // Z.shiftr_spec //=.
case: Z.eqb_spec => [?|_]; first lia. f_equal; lia.
Qed.

Lemma odd_lor1 z : Z.odd (Z.lor z 1) = true.
Proof. by rw -!Z.bit0_odd Z.lor_spec Bool.orb_true_r. Qed.

Lemma odd_lor_r a b : Z.odd b = true -> Z.odd (Z.lor a b) = true.
Proof. move=> H. by rw -Z.bit0_odd Z.lor_spec !Z.bit0_odd H Bool.orb_true_r. Qed.

Lemma odd_shiftr1 z : Z.odd z = true -> 2 * Z.shiftr z 1 + 1 = z.
Proof.
move=> H. rw Z.shiftr_div_pow2 // Z.pow_1_r Zodd_mod in H *.
move/Z.eqb_eq: H => H. have := Z.div_mod z 2. lia.
Qed.

Lemma int63_lor1 x : Z.lor x 1 = x + 1 - x mod 2.
Proof.
have -> : x + 1 - x mod 2 = 2 * (x / 2) + 1 by have := Z.div_mod x 2; lia.
apply: Z.bits_inj' => n Hn. rw Z.lor_spec.
case: (Z.eq_dec n 0) => [->|Hn0].
- rw Z.testbit_odd_0 /=. by rw Bool.orb_true_r.
- have -> : Z.testbit 1 n = false by rw Z.bits_above_log2 // Z.log2_1; lia.
  rw Bool.orb_false_r.
  have Hp : 0 <= n - 1 by lia.
  have E : n = Z.succ (n - 1) by lia.
  rw E Z.testbit_odd_succ //.
  have -> : x / 2 = Z.shiftr x 1 by rw Z.shiftr_div_pow2.
  rw Z.shiftr_spec //.
Qed.

Lemma Z_land_1 (z : Z) : Z.land z 1 = z mod 2.
Proof. change 1 with (Z.ones 1). by rw Z.land_ones. Qed.

Lemma land_low63 z : Z.land z 9223372036854775807 = z mod 9223372036854775808.
Proof. change 9223372036854775807 with (Z.ones 63). by rw Z.land_ones. Qed.

Lemma aligned8_land1 (a : Z) : (8 | a) -> Z.land a 1 = 0.
Proof.
move=> [k ->]. rw (Z.land_ones _ 1) //. change (2 ^ 1) with 2.
have -> : k * 8 = (k * 4) * 2 by lia. by rw Z_mod_mult.
Qed.

Lemma land_hi_mask x j : 0 <= x < 2 ^ 64 -> 0 <= j ->
  2 ^ 64 - 2 ^ j = Z.ldiff (Z.ones 64) (Z.ones j) ->
  (Z.land x (2 ^ 64 - 2 ^ j) =? 0) = (x <? 2 ^ j).
Proof.
move=> Hx Hj ->.
have -> : Z.land x (Z.ldiff (Z.ones 64) (Z.ones j)) =
          Z.ldiff (Z.land x (Z.ones 64)) (Z.ones j).
{ apply: Z.bits_inj' => n Hn. rw Z.land_spec !Z.ldiff_spec Z.land_spec.
  by case: (Z.testbit x n); case: (Z.testbit (Z.ones 64) n). }
rw Z.land_ones // Z.mod_small // Z.ldiff_ones_r // Z.shiftl_mul_pow2 // Z.shiftr_div_pow2 //.
have Hp : 0 < 2 ^ j by apply: Z.pow_pos_nonneg; lia.
case: Z.ltb_spec => H.
- by rw Z.div_small; lia.
- have : 1 <= x / 2 ^ j by apply: Z.div_le_lower_bound; lia.
  case: Z.eqb_spec => //; nia.
Qed.

Lemma shiftl_mod_idemp a s : 0 <= s -> (Z.shiftl (a mod 2 ^ 64) s) mod 2 ^ 64 = (Z.shiftl a s) mod 2 ^ 64.
Proof. move=> Hs. rw !Z.shiftl_mul_pow2 //. by rw Zmult_mod_idemp_l. Qed.

(** ** Powers, division, remainder *)

Lemma pow_ge63 s : 63 <= s -> 2 ^ 63 <= 2 ^ s.
Proof. move=> H. apply: Z.pow_le_mono_r; lia. Qed.

Lemma odd_pow2_unique a b r t : 0 <= r -> 0 <= t -> a mod 2 <> 0 -> b mod 2 <> 0 ->
  a * 2 ^ r = b * 2 ^ t -> r = t.
Proof.
have Hsub : forall a b r t, 0 <= r -> r < t -> a * 2 ^ r = b * 2 ^ t -> a mod 2 = 0.
{ move=> a' b' r' t' Hr Hrt E.
  have Et : 2 ^ t' = 2 ^ (Z.succ (t' - r' - 1) + r') by f_equal; lia.
  rw Et Z.pow_add_r ?Z.pow_succ_r in E; try lia.
  rw (Z.mul_comm 2) Z.mul_assoc in E.
  apply Z.mul_cancel_r in E; last by apply: Z.pow_nonzero; lia.
  rw E Z.mul_assoc Z.mod_mul //. }
move=> Hr Ht Ha Hb E. case: (Z.lt_total r t) => [H|[//|H]].
- by have := Hsub _ _ _ _ Hr H E.
- by have := Hsub _ _ _ _ Ht H (eq_sym E).
Qed.

Lemma eqb_0_r x : 0 = x -> (x =? 0) = true.
Proof. by move=> <-. Qed.

Lemma eqb_0_r_false x : 0 <> x -> (x =? 0) = false.
Proof. move=> H. apply/Z.eqb_neq. by move=> E; apply: H. Qed.

Lemma int63_half x : (2 * x + 1) / 2 = x.
Proof. rw Z.add_comm Z.mul_comm Z.div_add //. Qed.

Lemma int63_div_range a b : 0 <= a -> 0 < b -> 0 <= a / b <= a.
Proof.
move=> Ha Hb. split; first exact: Z.div_pos. apply: Z.div_le_upper_bound => //. nia.
Qed.

Lemma int63_quot_range a b : b <> 0 -> Z.abs (Z.quot a b) <= Z.abs a.
Proof.
move=> Hb. rw -Z.quot_abs //. rw Z.quot_div_nonneg; [lia|lia|].
have := int63_div_range (Z.abs a) (Z.abs b). lia.
Qed.

Lemma int63_rem_range a b : b <> 0 -> Z.abs (Z.rem a b) < Z.abs b /\ Z.abs (Z.rem a b) <= Z.abs a.
Proof.
move=> Hb. split; first exact: Z.rem_bound_abs.
rw -Z.rem_abs //. rw Z.rem_mod_nonneg; [lia|lia|].
have := Z.mod_le (Z.abs a) (Z.abs b). have := Z.mod_pos_bound (Z.abs a) (Z.abs b). lia.
Qed.

Lemma int63_odd_pred n : ((2 * n + 1) mod 2 ^ 64 - 1) mod 2 ^ 64 = (2 * n + 1) mod 2 ^ 64 - 1.
Proof.
apply: Z.mod_small. have := Z.mod_pos_bound (2 * n + 1) (2 ^ 64).
have : (2 * n + 1) mod 2 ^ 64 <> 0; last lia.
move=> E. have := Z.div_mod (2 * n + 1) (2 ^ 64). rw E. lia.
Qed.

Lemma int63_quot_u x y :
  Z.quot ((x mod 2 ^ 64) / 2) ((y mod 2 ^ 64) / 2) = ((x mod 2 ^ 64) / 2) / ((y mod 2 ^ 64) / 2).
Proof.
have := Z.mod_pos_bound x (2 ^ 64). have := Z.mod_pos_bound y (2 ^ 64). move=> Hy Hx.
have [->|Hb] : (y mod 2 ^ 64) / 2 = 0 \/ 0 < (y mod 2 ^ 64) / 2.
{ have := Z.div_pos (y mod 2 ^ 64) 2. lia. }
- by rw Z.div_0_r; case: (_ / 2).
- apply: Z.quot_div_nonneg => //. apply: Z.div_pos; lia.
Qed.

Lemma int63_rem_u x y :
  Z.rem ((x mod 2 ^ 64) / 2) ((y mod 2 ^ 64) / 2) = ((x mod 2 ^ 64) / 2) mod ((y mod 2 ^ 64) / 2).
Proof.
have := Z.mod_pos_bound x (2 ^ 64). have := Z.mod_pos_bound y (2 ^ 64). move=> Hy Hx.
have [->|Hb] : (y mod 2 ^ 64) / 2 = 0 \/ 0 < (y mod 2 ^ 64) / 2.
{ have := Z.div_pos (y mod 2 ^ 64) 2. lia. }
- by rw Z.mod_0_r; case: (_ / 2).
- apply: Z.rem_mod_nonneg => //. apply: Z.div_pos; lia.
Qed.

Lemma mod63_cases z : - 2 ^ 63 <= z < 2 ^ 64 ->
  (0 <= z < 2 ^ 63 /\ z mod 2 ^ 63 = z) \/
  (2 ^ 63 <= z /\ z mod 2 ^ 63 = z - 2 ^ 63) \/
  (z < 0 /\ z mod 2 ^ 63 = z + 2 ^ 63).
Proof.
move=> Hz. case: (Z.ltb_spec z 0) => H0; [|case: (Z.ltb_spec z (2 ^ 63)) => H1].
- right; right. split=> //. symmetry. apply: (Z.mod_unique _ _ (-1)); lia.
- left. split; first lia. exact: Z.mod_small.
- right; left. split=> //. symmetry. apply: (Z.mod_unique _ _ 1); lia.
Qed.

Lemma shift_pat u : (2 * u + 1 <? 127) = (u <? 63).
Proof. by do 2 case: Z.ltb_spec; lia. Qed.

(** ** Readings of primitive integers *)

Lemma wB_eq : Uint63Axioms.wB = 2 ^ 63.
Proof. reflexivity. Qed.

Lemma lt_2_62_wB t : Z.of_nat t < 2 ^ 62 -> Z.of_nat t < Uint63.wB.
Proof. by move=> h; apply: (Z.lt_trans _ _ _ h); vm_compute. Qed.

Lemma uint63_bounded x : 0 <= Uint63Axioms.to_Z x < 2 ^ 63.
Proof. rw -wB_eq. exact: Uint63.to_Z_bounded. Qed.

Lemma sint63_uint63 x :
  Sint63Axioms.to_Z x =
  if Uint63Axioms.to_Z x <? 2 ^ 62 then Uint63Axioms.to_Z x else Uint63Axioms.to_Z x - 2 ^ 63.
Proof.
rw Sint63.to_Z_cmodwB /Sint63.cmod wB_eq.
have -> : 2 ^ 63 / 2 = 2 ^ 62 by [].
have := uint63_bounded x. case: Z.ltb_spec => H Hb.
- rw Z.mod_small; lia.
- rw -(Z.mod_unique (Uint63Axioms.to_Z x + 2 ^ 62) (2 ^ 63) 1
        (Uint63Axioms.to_Z x - 2 ^ 63 + 2 ^ 62)); lia.
Qed.

Lemma sint63_bounded x : - 2 ^ 62 <= Sint63Axioms.to_Z x < 2 ^ 62.
Proof. rw sint63_uint63. have := uint63_bounded x. case: Z.ltb_spec; lia. Qed.

Lemma uint63_sint63_mod x : Uint63Axioms.to_Z x = Sint63Axioms.to_Z x mod 2 ^ 63.
Proof. by rw -wB_eq Sint63.to_Z_mod_Uint63to_Z. Qed.

Lemma sint63_uint63_0 y : Uint63Axioms.to_Z y = 0 -> Sint63Axioms.to_Z y = 0.
Proof. move=> H. by rw sint63_uint63 H. Qed.

Lemma sint63_small y : Uint63Axioms.to_Z y < 2 ^ 62 -> Sint63Axioms.to_Z y = Uint63Axioms.to_Z y.
Proof. move=> H. rw sint63_uint63. by case: Z.ltb_spec; lia. Qed.
