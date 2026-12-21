(** * The ten other operations on primitive integers: the words of the C
      handlers compute the primitives

    [ModelInt63.int63_word_g] mirrors, on 64-bit words, the handlers of
    [addc], [subc], [addcarryc], [subcarryc], [mulc], [diveucl],
    [diveucl_21], [head0], [tail0] and [addmuldiv] (rocq_interp.c and
    rocq_uint63_native.h): [uint63_mulc] multiplies by 32-bit halves,
    [uint63_div21] divides by a 63-step loop, [uint63_head0] and
    [uint63_tail0] count by halving masks. [int63_exec_g_prim] states that
    they compute what L2 computes ([PrimOps.prim_op_eval], Rocq's
    primitives, read back as [Machine.prim_value]): on the signed
    readings of immediates, the same immediate, or a block of the same tag
    and fields.

    As for the twenty binary operations ([ModelInt63.w_prim]), each
    handler is proved, one lemma per operation, to compute on the patterns
    [2 * U x + 1] of the arguments the patterns of the result
    ([res_pat]): [w_addc], [w_addcarryc], [w_subc], [w_subcarryc],
    [w_diveucl] here, [Int63WordsMul.w_mulc], [Int63WordsDiv.w_div21_lt],
    [Int63WordsBits.w_head0], [w_tail0], [w_addmuldiv].

    When [y <= xh] (unsigned) the C returns the pair [(0, 0)]
    (rocq_uint63_native.h:163-170); Rocq's axioms on [PrimInt63.diveucl_21]
    ([Uint63Axioms.diveucl_21_spec]) only specify the case [xh < y], so this
    case rests on the trusted axiom [PrimOps.diveucl_21_ge]
    ([diveucl_21_ge] here restates it on [Z]). *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63.
From stdpp Require Import base list.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import PrimInt.
From VMC.Repr Require Import Model ModelInt63 Int63WordsMul Int63WordsDiv Int63WordsBits.
Local Open Scope Z_scope.

Local Abbreviation U := Uint63Axioms.to_Z.

(** The patterns of a result: [res_wres] before [Long_val]. *)
Definition res_pat (r : prim_res) : wres :=
  match r with
  | PRint i => WRimm (2 * U i + 1)
  | PRcarry (CarryType.C0 i) => WRblock 1 [2 * U i + 1]
  | PRcarry (CarryType.C1 i) => WRblock 2 [2 * U i + 1]
  | PRpair (i, j) => WRblock 1 [2 * U i + 1; 2 * U j + 1]
  | r => WRimm (val_long (imm_of_res r))
  end.

Lemma res_pat_long r : wres_long (res_pat r) = res_wres r.
Proof.
  case: r => [i|b|c|[i|i]|[i j]] /=; rw ?long_val_pat //.
  - by rw long_val_val_long //; exact: (imm_of_res_range (PRbool b)).
  - by rw long_val_val_long //; exact: (imm_of_res_range (PRcmp c)).
Qed.

(** ** The carries *)

(** The value modulo [2^63] of a sum or difference of two integers. *)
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

Lemma w_addc x y : int63_word_g Int63addc [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRcarry (PrimInt63.addc x y)).
Proof.
  have Hx := U_bounded x. have Hy := U_bounded y.
  rw /int63_word_g Uint63Axioms.addc_def_spec /Uint63Axioms.addc_def w64_pat.
  have -> : w64 (2 * U x + 1 + (2 * U y + 1) - 1) = 2 * U (PrimInt63.add x y) + 1
    by rw Uint63Axioms.add_spec wB_eq -w64_odd; f_equal; lia.
  have := mod63_cases (U x + U y) ltac:(lia).
  rw -wB_eq -Uint63Axioms.add_spec wB_eq => Hc.
  rw /carry_block. case: Uint63.ltbP => H; case: Z.ltb_spec => H' //=; lia.
Qed.

Lemma w_addcarryc x y : int63_word_g Int63addCarryC [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRcarry (PrimInt63.addcarryc x y)).
Proof.
  have Hx := U_bounded x. have Hy := U_bounded y.
  rw /int63_word_g Uint63Axioms.addcarryc_def_spec /Uint63Axioms.addcarryc_def w64_pat.
  have Er : U (Uint63Axioms.addcarry x y) = (U x + U y + 1) mod 2 ^ 63
    by rw /Uint63Axioms.addcarry !Uint63Axioms.add_spec wB_eq Zplus_mod_idemp_l.
  have -> : w64 (2 * U x + 1 + (2 * U y + 1) + 1) = 2 * U (Uint63Axioms.addcarry x y) + 1
    by rw Er -w64_odd; f_equal; lia.
  have := mod63_cases (U x + U y + 1) ltac:(lia). rw -Er => Hc.
  rw /carry_block. case: Uint63.lebP => H; case: Z.leb_spec => H' //=; lia.
Qed.

Lemma w_subc x y : int63_word_g Int63subc [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRcarry (PrimInt63.subc x y)).
Proof.
  have Hx := U_bounded x. have Hy := U_bounded y.
  rw /int63_word_g Uint63Axioms.subc_def_spec /Uint63Axioms.subc_def !w64_pat.
  have -> : w64 (2 * U x + 1 - (2 * U y + 1) + 1) = 2 * U (PrimInt63.sub x y) + 1
    by rw Uint63Axioms.sub_spec wB_eq -w64_odd; f_equal; lia.
  rw /carry_block. case: Uint63.lebP => H; case: Z.ltb_spec => H' //=; lia.
Qed.

Lemma w_subcarryc x y : int63_word_g Int63subCarryC [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRcarry (PrimInt63.subcarryc x y)).
Proof.
  have Hx := U_bounded x. have Hy := U_bounded y.
  rw /int63_word_g Uint63Axioms.subcarryc_def_spec /Uint63Axioms.subcarryc_def !w64_pat.
  have Er : U (PrimInt63.sub (PrimInt63.sub x y) 1) = (U x - U y - 1) mod 2 ^ 63
    by rw !Uint63Axioms.sub_spec wB_eq Zminus_mod_idemp_l.
  have -> : w64 (2 * U x + 1 - (2 * U y + 1) - 1) =
            2 * U (PrimInt63.sub (PrimInt63.sub x y) 1) + 1
    by rw Er -w64_odd; f_equal; lia.
  rw /carry_block. case: Uint63.ltbP => H; case: Z.leb_spec => H' //=; lia.
Qed.

(** ** [diveucl] *)

Lemma w_diveucl x y : int63_word_g Int63diveucl [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRpair (PrimInt63.diveucl x y)).
Proof.
  rw /int63_word_g Uint63Axioms.diveucl_def_spec /Uint63Axioms.diveucl_def w64_pat zero_pat
    !uint63_of_value_pat /=.
  case: Z.eqb_spec => H0.
  - (* by zero: the pair [(y, x)], i.e. [(0, x)] *)
    by rw Uint63Axioms.div_spec Uint63Axioms.mod_spec H0 Z.div_0_r Z.mod_0_r.
  - by rw -Uint63Axioms.div_spec -Uint63Axioms.mod_spec !pat_U.
Qed.

(** ** [mulc], [diveucl_21] *)

Lemma w_mulc_g x y : int63_word_g Int63mulc [2 * U x + 1; 2 * U y + 1] =
  res_pat (PRpair (PrimInt63.mulc x y)).
Proof. rw /int63_word_g w_mulc. by case: (PrimInt63.mulc x y). Qed.

(** The trusted axiom [PrimOps.diveucl_21_ge], on [Z]: see the header. *)
Lemma diveucl_21_ge xh xl y : U y <= U xh ->
  PrimInt63.diveucl_21 xh xl y = (Uint63Axioms.of_Z 0, Uint63Axioms.of_Z 0).
Proof.
  move=> H. rw PrimOps.diveucl_21_ge; last exact/Uint63Axioms.leb_spec. done.
Qed.

Lemma w_div21 xh xl y : int63_word_g Int63div21 [2 * U xh + 1; 2 * U xl + 1; 2 * U y + 1] =
  res_pat (PRpair (PrimInt63.diveucl_21 xh xl y)).
Proof.
  rw /int63_word_g. case: (Z.ltb_spec (U xh) (U y)) => H.
  - rw w_div21_lt //. by case: (PrimInt63.diveucl_21 xh xl y).
  - (* [y <= xh]: the pair [(0, 0)] *)
    rw diveucl_21_ge // /uint63_div21_word !w64_pat.
    by case: Z.leb_spec => H'; last lia.
Qed.

(** ** All the operations *)

Lemma w_prim_g1 op x : prim_arity op = 1%nat ->
  int63_word_g op [2 * U x + 1] = res_pat (prim_op_eval1 op x).
Proof.
  case: op => //= _; rw ?w_head0 ?w_tail0 //.
Qed.

Lemma w_prim_g2 op x y : prim_arity op = 2%nat -> prim_imm2 op = false ->
  int63_word_g op [2 * U x + 1; 2 * U y + 1] = res_pat (prim_op_eval2 op x y).
Proof.
  case: op => //= _ _.
  exact: w_addc. exact: w_subc. exact: w_addcarryc. exact: w_subcarryc.
  exact: w_mulc_g. exact: w_diveucl.
Qed.

Lemma w_prim_g3 op x y z : prim_arity op = 3%nat ->
  int63_word_g op [2 * U x + 1; 2 * U y + 1; 2 * U z + 1] = res_pat (prim_op_eval3 op x y z).
Proof.
  case: op => //= _. exact: w_div21. by rw w_addmuldiv.
Qed.

Lemma int63_exec_g_prim op args :
  prim_imm2 op = false → length args = prim_arity op →
  Forall (λ a, tagged_min ≤ a ≤ tagged_max) args →
  prim_exec_g op args = Some (int63_exec_g op args).
Proof.
  move=> Hop Hlen Hf. rw /prim_exec_g /int63_exec_g.
  case: args Hlen Hf => [|a [|b [|c [|d rest]]]] /= Hlen Hf.
  - have := prim_arity_pos op. lia.
  - move: Hf => /Forall_cons [/of_Z_tagged [Ea _] _].
    by rw Ea -Hlen /= /int_of_imm w_prim_g1 // res_pat_long.
  - move: Hf => /Forall_cons [/of_Z_tagged [Ea _] /Forall_cons [/of_Z_tagged [Eb _] _]].
    by rw Ea Eb -Hlen /= /int_of_imm w_prim_g2 // res_pat_long.
  - move: Hf => /Forall_cons [/of_Z_tagged [Ea _]
                 /Forall_cons [/of_Z_tagged [Eb _] /Forall_cons [/of_Z_tagged [Ec _] _]]].
    by rw Ea Eb Ec -Hlen /= /int_of_imm w_prim_g3 // res_pat_long.
  - by case: op Hop Hlen.
Qed.
