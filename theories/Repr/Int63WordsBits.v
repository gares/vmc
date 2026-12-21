(** * [uint63_head0], [uint63_tail0] and [uint63_addmuldiv] compute
      [PrimInt63.head0], [tail0] and [addmuldiv]

    [ModelInt63.uint63_head0_word] and [uint63_tail0_word] transcribe the
    halving searches of rocq_uint63_native.h:86-108: six steps, each one
    testing a mask of [k] bits ([k = 32, 16, ..., 1]) and shifting by [k]
    when they are clear. Invariant of [head0] ([head0_step_spec]): the
    word is [w * 2^r] and its top bit is among the top [2k] bits before
    the step of [k], hence the top bit itself at the end: [r] is
    [63 - log2 w]. Invariant of [tail0] ([tail0_step_spec]): the word is
    [u / 2^r] and has a bit set among its low [2k] bits before the step
    of [k], hence is odd at the end. The results agree with
    [Uint63Axioms.head0_spec] and [tail0_spec], which determine them for
    a non-zero argument; for zero the words compute [63], as
    [PrimInt63.head0 0] and [tail0 0]. [uint63_addmuldiv]
    (rocq_uint63_native.h:76-83) is [Uint63Axioms.addmuldiv_def_spec] on
    the patterns ([w_addmuldiv]). *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63.
From VMC.Repr Require Import ModelInt63.
Local Open Scope Z_scope.

Local Abbreviation U := Uint63Axioms.to_Z.

(** ** [head0] *)

(** The mask of the top [64 - j] bits of a 64-bit word. *)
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

(** The step of [k]: [if (!(x & mask)) { x <<= k; r += k; }]. *)
Lemma head0_step_spec m w k x r : 1 <= k -> 2 * k <= 64 ->
  m = 2 ^ 64 - 2 ^ (64 - k) -> m = Z.ldiff (Z.ones 64) (Z.ones (64 - k)) ->
  2 ^ (64 - 2 * k) <= x < 2 ^ 64 -> x = w * 2 ^ r -> 0 <= r ->
  let xr := head0_step m k (x, r) in
  2 ^ (64 - k) <= fst xr < 2 ^ 64 /\ fst xr = w * 2 ^ snd xr /\ 0 <= snd xr.
Proof.
  move=> Hk1 Hk2 -> Hm Hx Ew Hr /=.
  rw land_hi_mask //; try lia.
  have Hpk : 0 < 2 ^ k by apply: Z.pow_pos_nonneg; lia.
  have E1 : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 by rw -Z.pow_add_r; [f_equal|..]; lia.
  have E2 : 2 ^ (64 - 2 * k) * 2 ^ k = 2 ^ (64 - k) by rw -Z.pow_add_r; [f_equal|..]; lia.
  case: Z.ltb_spec => H /=.
  - have Hp0 : 0 < 2 ^ (64 - 2 * k) by apply: Z.pow_pos_nonneg; lia.
    rw Z.shiftl_mul_pow2; last lia. rw w64_small; last nia.
    split; first nia. split; last lia.
    rw Ew Z.pow_add_r //; lia.
  - lia.
Qed.

(** The six steps: the top bit of [w * 2^r] is bit 63. *)
Lemma head0_word_spec w : 0 < w < 2 ^ 64 ->
  exists r, uint63_head0_word w = val_long r /\ 2 ^ 63 <= w * 2 ^ r < 2 ^ 64 /\ 0 <= r.
Proof.
  move=> Hw. rw /uint63_head0_word (w64_small w); last lia.
  have := head0_step_spec (2 ^ 64 - 2 ^ 32) w 32 w 0 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(simpl; lia) ltac:(lia) ltac:(lia).
  case: (head0_step _ 32 (w, 0)) => x1 r1 [B1 [E1 R1]]. rw /= in B1 E1 R1.
  have := head0_step_spec (2 ^ 64 - 2 ^ 48) w 16 x1 r1 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(lia) E1 R1.
  case: (head0_step _ 16 (x1, r1)) => x2 r2 [B2 [E2 R2]]. rw /= in B2 E2 R2.
  have := head0_step_spec (2 ^ 64 - 2 ^ 56) w 8 x2 r2 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(lia) E2 R2.
  case: (head0_step _ 8 (x2, r2)) => x3 r3 [B3 [E3 R3]]. rw /= in B3 E3 R3.
  have := head0_step_spec (2 ^ 64 - 2 ^ 60) w 4 x3 r3 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(lia) E3 R3.
  case: (head0_step _ 4 (x3, r3)) => x4 r4 [B4 [E4 R4]]. rw /= in B4 E4 R4.
  have := head0_step_spec (2 ^ 64 - 2 ^ 62) w 2 x4 r4 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(lia) E4 R4.
  case: (head0_step _ 2 (x4, r4)) => x5 r5 [B5 [E5 R5]]. rw /= in B5 E5 R5.
  have := head0_step_spec (2 ^ 63) w 1 x5 r5 ltac:(lia) ltac:(lia) ltac:(by [])
    ltac:(by []) ltac:(lia) E5 R5.
  case: (head0_step _ 1 (x5, r5)) => x6 r6 [B6 [E6 R6]]. rw /= in B6 E6 R6.
  exists r6. split=> //. lia.
Qed.

Lemma w_head0 x : uint63_head0_word (2 * U x + 1) = 2 * U (PrimInt63.head0 x) + 1.
Proof.
  have Hx := U_bounded x.
  have [r [-> [B R]]] := head0_word_spec (2 * U x + 1) ltac:(lia).
  (* [r = 63 - log2 (2 * U x + 1)] *)
  have L : Z.log2 ((2 * U x + 1) * 2 ^ r) = 63
    by apply: Z.log2_unique; [lia|rw /Z.succ /=; lia].
  rw Z.log2_mul_pow2 in L; try lia.
  have Hh := U_bounded (PrimInt63.head0 x).
  case: (Z.eq_dec (U x) 0) => H0.
  - have Ex : x = Uint63Axioms.of_Z 0 by apply: Uint63.to_Z_inj; rw H0.
    rw Ex. have -> : U (PrimInt63.head0 (Uint63Axioms.of_Z 0)) = 63 by vm_compute.
    rw H0 /= in L. have -> // : r = 63 by lia.
  - have Hs := Uint63Axioms.head0_spec x ltac:(lia). rw wB_eq in Hs.
    have L2 : Z.log2 (U x * 2 ^ U (PrimInt63.head0 x)) = 62
      by apply: Z.log2_unique; [lia|rw /Z.succ /=; lia].
    rw Z.log2_mul_pow2 in L2; try lia.
    have E : 2 * U x + 1 = Z.succ (Z.double (U x)) by rw Z.double_spec; lia.
    rw E Z.log2_succ_double in L; last lia.
    have -> : r = U (PrimInt63.head0 x) by lia.
    exact: pat_U.
Qed.

(** ** [tail0] *)

(** The step of [k]: [if (!(x & mask)) { x >>= k; r += k; }]. *)
Lemma tail0_step_spec m u k x r : 1 <= k -> m = Z.ones k ->
  0 <= x -> u = x * 2 ^ r -> 0 <= r -> x mod 2 ^ (2 * k) <> 0 ->
  let xr := tail0_step m k (x, r) in
  u = fst xr * 2 ^ snd xr /\ fst xr mod 2 ^ k <> 0 /\ 0 <= fst xr /\ 0 <= snd xr.
Proof.
  move=> Hk -> Hx Eu Hr Hm /=.
  rw Z.land_ones; last lia.
  have Hp : 0 < 2 ^ k by apply: Z.pow_pos_nonneg; lia.
  have E2 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k by rw -Z.pow_add_r; [f_equal|..]; lia.
  rw E2 Z.rem_mul_r in Hm; try lia.
  case: Z.eqb_spec => H /=.
  - rw Z.shiftr_div_pow2; last lia.
    have Ex := Z.div_mod x (2 ^ k) ltac:(lia).
    split.
    + rw Eu Z.pow_add_r; try lia. rw {1}Ex H. ring.
    + split.
      * move=> H'. apply: Hm. rw H H'. ring.
      * split; last lia. apply: Z.div_pos; lia.
  - lia.
Qed.

(** An odd number times [2^r]: [r] is determined. *)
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

Lemma w_tail0 x : uint63_tail0_word (2 * U x + 1) = 2 * U (PrimInt63.tail0 x) + 1.
Proof.
  have Hx := U_bounded x. rw /uint63_tail0_word uint63_of_value_pat.
  case: (Z.eq_dec (U x) 0) => H0.
  - (* [tail0 0 = 63] *)
    have Ex : x = Uint63Axioms.of_Z 0 by apply: Uint63.to_Z_inj; rw H0.
    rw H0 Ex. by vm_compute.
  - have := tail0_step_spec (2 ^ 32 - 1) (U x) 32 (U x) 0 ltac:(lia) ltac:(by []) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(rw Z.mod_small; lia).
    case: (tail0_step _ 32 _) => x1 r1 [E1 [B1 [P1 R1]]]. rw /= in E1 B1 P1 R1.
    have := tail0_step_spec (2 ^ 16 - 1) (U x) 16 x1 r1 ltac:(lia) ltac:(by []) P1 E1 R1 B1.
    case: (tail0_step _ 16 _) => x2 r2 [E2 [B2 [P2 R2]]]. rw /= in E2 B2 P2 R2.
    have := tail0_step_spec (2 ^ 8 - 1) (U x) 8 x2 r2 ltac:(lia) ltac:(by []) P2 E2 R2 B2.
    case: (tail0_step _ 8 _) => x3 r3 [E3 [B3 [P3 R3]]]. rw /= in E3 B3 P3 R3.
    have := tail0_step_spec (2 ^ 4 - 1) (U x) 4 x3 r3 ltac:(lia) ltac:(by []) P3 E3 R3 B3.
    case: (tail0_step _ 4 _) => x4 r4 [E4 [B4 [P4 R4]]]. rw /= in E4 B4 P4 R4.
    have := tail0_step_spec (2 ^ 2 - 1) (U x) 2 x4 r4 ltac:(lia) ltac:(by []) P4 E4 R4 B4.
    case: (tail0_step _ 2 _) => x5 r5 [E5 [B5 [P5 R5]]]. rw /= in E5 B5 P5 R5.
    have := tail0_step_spec 1 (U x) 1 x5 r5 ltac:(lia) ltac:(by []) P5 E5 R5 B5.
    case: (tail0_step _ 1 _) => x6 r6 [E6 [B6 [P6 R6]]]. rw /= in E6 B6 P6 R6.
    (* [U x = x6 * 2^r6] with [x6] odd *)
    have [y [Hy Ey]] := Uint63Axioms.tail0_spec x ltac:(lia).
    have Ht := U_bounded (PrimInt63.tail0 x).
    have -> : r6 = U (PrimInt63.tail0 x)
      by apply: (odd_pow2_unique x6 (2 * y + 1)) => //; lia.
    exact: pat_U.
Qed.

(** ** [addmuldiv] *)

Lemma lor_pat a b : Z.lor (2 * a) (2 * b + 1) = 2 * Z.lor a b + 1.
Proof.
  apply: Z.bits_inj' => n Hn.
  rw Z.lor_spec testbit_even // !testbit_pat // Z.lor_spec.
  by case: (n =? 0).
Qed.

Lemma w_addmuldiv p x y : uint63_addmuldiv_word (2 * U p + 1) (2 * U x + 1) (2 * U y + 1) =
  2 * U (PrimInt63.addmuldiv p x y) + 1.
Proof.
  have Hp := U_bounded p. have Hx := U_bounded x. have Hy := U_bounded y.
  rw Uint63Axioms.addmuldiv_def_spec /Uint63Axioms.addmuldiv_def Uint63.lor_spec'
    Uint63Axioms.lsl_spec Uint63Axioms.lsr_spec Uint63Axioms.sub_spec wB_eq.
  have -> : U Uint63Axioms.digits = 63 by [].
  rw /uint63_addmuldiv_word uint63_of_value_pat !w64_pat.
  case: Z.leb_spec => H.
  - (* [shiftby >= 64]: both shifts give 0 *)
    have -> : U x * 2 ^ U p = U x * 2 ^ (U p - 63) * 2 ^ 63
      by rw -Z.mul_assoc -Z.pow_add_r; [do 2 f_equal|..]; lia.
    rw Z.mod_mul //.
    have -> : (63 - U p) mod 2 ^ 63 = 63 - U p + 2 ^ 63
      by symmetry; apply: (Z.mod_unique _ _ (-1)); lia.
    rw Z.div_small //. split; first lia.
    have := pow_ge63 (63 - U p + 2 ^ 63) ltac:(lia). lia.
  - rw (Z.mod_small (63 - U p)); last lia.
    rw shiftr_or1; last lia.
    have -> : 2 * U x + 1 - 1 = 2 * U x by lia.
    rw Z.shiftl_mul_pow2; last lia.
    rw /w64 -Z.mul_assoc (_ : 2 ^ 64 = 2 * 2 ^ 63) // Z.mul_mod_distr_l // lor_pat
      Z.shiftr_div_pow2 //.
    lia.
Qed.
