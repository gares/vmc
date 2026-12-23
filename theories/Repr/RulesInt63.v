(** * Lithium rules and tactics for the handlers of primitive integers (c/src/vm_int63.c)

    Imported by vm_int63.c for its proofs.

    - [type_and_vmword_low]: [w & 1] on a word of any shape is
      [word_low w], 1 for the immediates and the return addresses (odd)
      and 0 for the pointers (aligned, [vm_aligned]): [Is_long(w)] without
      a case analysis on [w].
    - [type_arithop_u64_wrap]: the unsigned arithmetic of 64 bits wraps
      around (Caesium's semantics of [+], [-], [*], [<<] on [uint64_t]);
      RefinedC's own rules require the result in range.
    - [subsume_vmword_int_val]: an immediate passed where an [int<i64>] is
      expected ([rocq_u64_of_value(accu)]).
    - The arithmetic of [uint63_word] (ModelInt63.v) against the C:
      [s64_long_val], the lemmas [int63_*], and the tactics of the
      specifications of vm_int63.h ([int63_conv_side], [int63_body_side],
      [int63_step_side], [int63_apply_side]). *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect Utf8.
From stdpp Require Import relations.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes PrimInt.
From VMC.Repr Require Import Model ModelSlice ModelFix ModelInt63 RulesInt63Spec Types Rules RulesSlice
  RulesClosure.
Local Open Scope Z_scope.
Set Default Proof Using "Type".

(** ** [Is_long] *)

(** [w & 1]. *)
Definition word_low (w : word) : Z := if c_long w then 1 else 0.

(** The C value [2 * n + 1] of an immediate [WInt n] is an [int64_t]; the
    test [w & 1] records it for the specifications of the parts of the
    handlers (vm_int63.h). *)
Definition word_range (w : word) : Prop :=
  ∀ n, w = WInt n → min_int i64 ≤ 2 * n + 1 ≤ max_int i64.

Lemma Z_land_1 (z : Z) : Z.land z 1 = z `mod` 2.
Proof. change 1 with (Z.ones 1). by rw Z.land_ones. Qed.

Section low.
  Context `{!typeG Σ}.

  Lemma word_val_low L w v z :
    vm_aligned L → val_to_Z v i64 = Some z → word_val L w v ⊢ ⌜Z.land z 1 = word_low w⌝.
  Proof.
    move=> [Hc [Ha [Hm _]]] Hz. rw Z_land_1. case: w => [n|b|t|c|c|b k] /=.
    - iIntros "%Hv". iPureIntro. rw Hz in Hv. case: Hv => ->.
      rw /word_low /=. have -> : 2 * n + 1 = 1 + n * 2 by lia. by rw Z_mod_plus_full.
    - iIntros "[%Hb Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->.
      have Hal : (addr_of L b).2 `mod` 8 = 0.
      { move: Hb => /elem_of_dom [l Hl]. rw /addr_of (lookup_total_correct _ _ _ Hl). exact: Hm Hl. }
      rw /word_low /=. lia.
    - iIntros "Hv". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->. rw /offset_loc /shift_loc /= value_ly_size /word_low /=. lia.
    - iIntros "[_ Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->. rw /offset_loc /shift_loc /= code_ly_size /word_low /=. lia.
    - iIntros "[_ %Hv]". iPureIntro. rw Hz in Hv. case: Hv => ->.
      rw /offset_loc /shift_loc /= code_ly_size /word_low /=. lia.
    - iIntros "[%Hb Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->.
      have Hal : (addr_of L b).2 `mod` 8 = 0.
      { move: Hb => /elem_of_dom [l Hl]. rw /addr_of (lookup_total_correct _ _ _ Hl). exact: Hm Hl. }
      rw /offset_loc /shift_loc /= value_ly_size /word_low /=. lia.
  Qed.

  Lemma word_val_range L w v : word_val L w v ⊢ ⌜word_range w⌝.
  Proof.
    case: w => [n|b|t|c|c|b k] /=; try by iIntros "_ !%" => ? ?.
    iIntros "%Hv !%" => m [<-]. exact: val_to_Z_in_range Hv.
  Qed.

  Lemma type_and_vmword_low v1 L w v2 n T :
    (⌜vm_aligned L⌝ ∗ ⌜n = 1⌝ ∗ (⌜word_range w⌝ -∗ T (i2v (word_low w) i64) (word_low w @ int i64)))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 (v2 ◁ᵥ n @ int i64) AndOp (IntOp i64) (IntOp i64) T.
  Proof.
    iIntros "(%Hal & -> & HT) Hv1 Hv2". unfold vmword; simpl_type.
    iDestruct (word_val_Z with "Hv1") as %[z Hz].
    iDestruct (word_val_range with "Hv1") as %Hr.
    iSpecialize ("HT" with "[//]").
    iDestruct (word_val_low with "Hv1") as %Hl; [done|done|].
    iApply (type_arithop_int_int z 1 (Z.land z 1) AndOp i64 with "[HT] [] Hv2"); [done| |].
    - iIntros "_ _". iSplit; [done|]. by rw Hl.
    - unfold int; simpl_type. by iPureIntro.
  Qed.
  Definition type_and_vmword_low_inst := [instance type_and_vmword_low].
  Global Existing Instance type_and_vmword_low_inst | 1.
End low.

(** ** Unsigned arithmetic *)

Section wrap.
  Context `{!typeG Σ}.

  Definition op_wraps (op : bin_op) : bool :=
    match op with AddOp | SubOp | MulOp | ShlOp => true | _ => false end.
  Definition u64_ok (op : bin_op) (n1 n2 : Z) : Prop :=
    match op with ShlOp => 0 ≤ n1 ∧ 0 ≤ n2 < 64 | _ => True end.

  Lemma eval_u64_wrap op n1 n2 n v1 v2 v σ v' :
    op_wraps op = true → u64_ok op n1 n2 → val_to_Z v1 u64 = Some n1 → val_to_Z v2 u64 = Some n2 →
    int_arithop_result u64 n1 n2 op = Some n → val_of_Z (n `mod` 2 ^ 64) u64 None = Some v →
    (eval_bin_op op (IntOp u64) (IntOp u64) σ v1 v2 v' ↔ v' = v).
  Proof.
    move=> Hk Hsc H1 H2 Hop Hv. have E : int_modulus u64 = 2 ^ 64 by done.
    split.
    - move=> Hev. inversion Hev; simplify_eq; destruct op => //; simplify_eq/=;
      repeat match goal with H : context [bool_decide ?P] |- _ =>
        rw bool_decide_true in H; [|by move: Hsc; rw (_ : bits_per_int u64 = 64)] end;
      simplify_eq/=; rw -E in Hv; congruence.
    - move=> ->. apply: (ArithOpII _ _ _ _ n1 n2 _ n) => //.
      move: Hop Hsc Hk. destruct op => //= -[<-] // [? ?] _. by rw bool_decide_true.
  Qed.

  Lemma type_arithop_u64_wrap n1 n2 n op v1 v2
    (Hop : int_arithop_result u64 n1 n2 op = Some n) (Hk : op_wraps op = true) T :
    (⌜n1 ∈ u64⌝ -∗ ⌜n2 ∈ u64⌝ -∗ ⌜u64_ok op n1 n2⌝ ∗ T (i2v (n `mod` 2 ^ 64) u64) ((n `mod` 2 ^ 64) @ int u64))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ n1 @ int u64) v2 (v2 ◁ᵥ n2 @ int u64) op (IntOp u64) (IntOp u64) T.
  Proof.
    iIntros "HT Hv1 Hv2". unfold int; simpl_type.
    iDestruct "Hv1" as %Hv1. iDestruct "Hv2" as %Hv2. iIntros (Φ) "HΦ".
    iDestruct ("HT" with "[] []") as (Hsc) "HT".
    1-2: iPureIntro; by apply: val_to_Z_in_range.
    have Hr : (n `mod` 2 ^ 64) ∈ u64.
    { rw /elem_of /int_elem_of_it. have -> : min_int u64 = 0 by done.
      have -> : max_int u64 = 2 ^ 64 - 1 by done. have := Z.mod_pos_bound n (2 ^ 64). lia. }
    have [v Hv] := val_of_Z_is_Some None u64 _ Hr.
    iApply (wp_binop_det_pure v with "[HΦ HT]").
    - move=> σ v'. exact: eval_u64_wrap.
    - have Hi : i2v (n `mod` 2 ^ 64) u64 = v by rw /i2v Hv.
      iNext. rw -{1}Hi. iApply ("HΦ" with "[] HT"). unfold int; simpl_type. iPureIntro.
      rw Hi. by apply: val_to_of_Z.
  Qed.
  Definition type_add_u64_wrap_inst n1 n2 := [instance type_arithop_u64_wrap n1 n2 (n1 + n2) AddOp].
  Global Existing Instance type_add_u64_wrap_inst | 0.
  Definition type_sub_u64_wrap_inst n1 n2 := [instance type_arithop_u64_wrap n1 n2 (n1 - n2) SubOp].
  Global Existing Instance type_sub_u64_wrap_inst | 0.
  Definition type_mul_u64_wrap_inst n1 n2 := [instance type_arithop_u64_wrap n1 n2 (n1 * n2) MulOp].
  Global Existing Instance type_mul_u64_wrap_inst | 0.
  Definition type_shl_u64_wrap_inst n1 n2 := [instance type_arithop_u64_wrap n1 n2 (n1 ≪ n2) ShlOp].
  Global Existing Instance type_shl_u64_wrap_inst | 0.

  (** An immediate where an [int<i64>] is expected. *)
  Lemma subsume_vmword_int_val A M v (n : Z) (L : vmlay) (m : A → Z) T :
    (∃ x, ⌜(m x = 2 * n + 1)%Z⌝ ∗ T x)
    ⊢ subsume (v ◁ᵥ (WInt n) @ vmword L) M (λ x, v ◁ᵥ (m x) @ int i64) T.
  Proof. iIntros "(%x & %Hm & HT) Hv !>". iExists x. iFrame "HT". rw Hm. by rw vmword_int_val. Qed.
  Definition subsume_vmword_int_val_inst := [instance subsume_vmword_int_val].
  Global Existing Instance subsume_vmword_int_val_inst.

  (** An immediate as the right operand ([accu == *sp]), as
      [Rules.type_bin_op_vmword_int_l] for the left one. *)
  Lemma type_bin_op_vmword_int_r v1 P v2 L n op ot T :
    typed_bin_op v1 P v2 (v2 ◁ᵥ (2 * n + 1) @ int i64) op ot (IntOp i64) T
    ⊢ typed_bin_op v1 P v2 (v2 ◁ᵥ (WInt n) @ vmword L) op ot (IntOp i64) T.
  Proof.
    iIntros "HT". iApply (typed_bin_op_wand with "HT"); first by iIntros "$".
    iIntros "Hv". by rw vmword_int_val.
  Qed.
  Definition type_bin_op_vmword_int_r_inst := [instance type_bin_op_vmword_int_r].
  Global Existing Instance type_bin_op_vmword_int_r_inst | 10.
End wrap.

(** ** Arithmetic *)

Lemma land_low63 z : Z.land z 9223372036854775807 = z `mod` 9223372036854775808.
Proof. change 9223372036854775807 with (Z.ones 63). by rw Z.land_ones. Qed.

(** The bounds of the integer types and the powers of 2 as numbers. *)
Ltac int63_consts :=
  try change (min_int i64) with (-9223372036854775808) in *;
  try change (max_int i64) with 9223372036854775807 in *;
  try change (min_int u64) with 0 in *;
  try change (max_int u64) with 18446744073709551615 in *;
  try change (min_int i32) with (-2147483648) in *;
  try change (max_int i32) with 2147483647 in *;
  try change (2 ^ 64) with 18446744073709551616 in *;
  try change (2 ^ 63) with 9223372036854775808 in *.

Ltac int63_rw_land :=
  repeat match goal with H : context [Z.land _ 9223372036854775807] |- _ => rw land_low63 in H end;
  rw ?land_low63.

(** Case analyses on the comparisons of [s64]. *)
Ltac int63_cases :=
  repeat match goal with
  | |- context [Z.ltb ?a ?b] => case: (Z.ltb_spec a b) => ?
  | H : context [Z.ltb ?a ?b] |- _ => revert H; case: (Z.ltb_spec a b) => ? H
  end.

(** The conversions [rocq_u64_of_value], [rocq_value_of_u64]. *)
Ltac int63_conv_side :=
  vm_compare_to_inequalities; unfold s64, w64 in *; int63_consts; int63_rw_land; int63_cases; lia.

(** The stack of [step_APPLY2] after the push of [accu] on [y :: rest]
    (as [RulesMsb.simpl_and_pushk1_stack]). *)
Global Instance simpl_and_int63_push_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (length stk) - 1)%nat = (c - length ws)%nat)
    (∃ w1 w2, ws = w1 :: w2 :: stk).
Proof. split => -[w1 [w2 ->]] /=. lia. Qed.

(** The precondition of the fallback, unfolded when the context is
    refined (the cast of [rocq_global_data] in [rocq_prim_apply2]). *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic vm_refine _)) =>
  progress (unfold apply2_pre in *; vm_refine_destruct); try vm_refine;
  eapply vm_refine_tac; shelve : li_entails.

(** ** The result of a handler

    [int63_exec_val]: the C value of the result, [2 * r + 1], is the
    signed reading of the 64-bit pattern [uint63_word], which is odd. *)
Lemma odd_mod2 z : Z.odd z = (z mod 2 =? 1).
Proof.
  rw Zmod_odd. by case: (Z.odd z).
Qed.

Lemma odd_w64 z : Z.odd (w64 z) = Z.odd z.
Proof. rw !odd_mod2 /w64. f_equal. lia. Qed.

Lemma odd_lor1 z : Z.odd (Z.lor z 1) = true.
Proof. by rw -!Z.bit0_odd Z.lor_spec Bool.orb_true_r. Qed.

Lemma odd_val_long n : Z.odd (val_long n) = true.
Proof. rw /val_long odd_w64 !odd_mod2. apply/Z.eqb_eq. lia. Qed.

Lemma uint63_word_odd op x y : Z.odd x = true → Z.odd y = true → Z.odd (uint63_word op x y) = true.
Proof.
  move=> Hx Hy. have Hx' := Hx. have Hy' := Hy. rw odd_mod2 in Hx'. rw odd_mod2 in Hy'.
  move/Z.eqb_eq: Hx' => Hx'. move/Z.eqb_eq: Hy' => Hy'.
  case: op => /=; rw ?odd_w64 ?odd_val_long ?odd_lor1 //.
  all: repeat match goal with |- context [if ?c then _ else _] => case: c end; rw ?odd_w64 ?odd_val_long ?odd_lor1 //.
  all: try (rw odd_mod2; apply/Z.eqb_eq; lia).
  all: rw -!Z.bit0_odd ?Z.lor_spec ?Z.lxor_spec ?Z.land_spec ?Bool.orb_true_r // !Z.bit0_odd Hx ?Hy //.
Qed.

Lemma odd_s64 z : Z.odd (s64 z) = Z.odd z.
Proof.
  rw /s64. case: (_ <? _); rw ?odd_w64 //. rw !odd_mod2 /w64. f_equal. lia.
Qed.

Lemma odd_shiftr1 z : Z.odd z = true → 2 * Z.shiftr z 1 + 1 = z.
Proof.
  move=> H. rw Z.shiftr_div_pow2 // odd_mod2 in H *. move/Z.eqb_eq: H. lia.
Qed.

Lemma int63_exec_val op a b :
  2 * int63_exec op a b + 1 = s64 (uint63_word op (val_long a) (val_long b)).
Proof.
  rw /int63_exec /long_val. apply: odd_shiftr1. rw odd_s64. apply: uint63_word_odd; exact: odd_val_long.
Qed.

(** ** Tactics *)

(** The test of [CheckInt2()], [word_low w ≠ 0], reaches the side
    conditions as [c_long w = true] or [c_long w = false]. *)
Lemma c_long_wint w : c_long w = true → (∀ c, w ≠ WRet c) → ∃ n, w = WInt n.
Proof.
  case: w => [n|b|t|c|c|b k] /= H Hr //.
  - by exists n.
  - by case: (Hr c).
Qed.

Lemma c_long_false w : c_long w = false → ¬ is_long w.
Proof. case: w => [n|b|t|c|c|b k] /= H //; by move=> ?. Qed.

(** The words of [accu] and [sp[0]] after the test of [CheckInt2()]. *)
Ltac int63_words :=
  repeat match goal with
  | H : word_range (WInt ?n) |- _ => have := H n eq_refl; clear H; move=> ?
  | H : c_long ?w = true, Hr : ∀ c, ?w ≠ WRet c |- _ =>
      is_var w; let n := fresh "n" in let E := fresh "E" in
      case: (c_long_wint w H Hr) => n E; subst w; clear H
  | H : c_long ?w = false |- _ => move/c_long_false: H => H
  end.

(** Arithmetic on the 64-bit patterns. The C values and the model are
    unfolded into [mod 2 ^ 64], [/ 2 ^ n] and [* 2 ^ n]; then each [s64 t]
    is replaced by a variable congruent to [t] modulo [2 ^ 64] in the
    signed range, and each division, remainder or power with a
    non-constant operand by a variable with its bounds, so that [lia]
    works on linear arithmetic modulo constants. *)
Lemma s64_bounds x : - 2 ^ 63 ≤ s64 x < 2 ^ 63.
Proof. rw /s64 /w64. case: Z.ltb_spec => ?; have := Z.mod_pos_bound x (2 ^ 64); lia. Qed.

Lemma s64_mod x : s64 x mod 2 ^ 64 = x mod 2 ^ 64.
Proof.
  rw /s64 /w64. case: Z.ltb_spec => ?; first by rw Z.mod_mod.
  rw -Zminus_mod_idemp_r Z_mod_same_full Z.sub_0_r. by rw Z.mod_mod.
Qed.

Lemma s64_small x : - 2 ^ 63 ≤ x < 2 ^ 63 → s64 (x mod 2 ^ 64) = x.
Proof.
  move=> Hx. have : s64 (x mod 2 ^ 64) mod 2 ^ 64 = x mod 2 ^ 64 by rw s64_mod Z.mod_mod.
  have := s64_bounds (x mod 2 ^ 64). move: Hx. clear. move=> *. lia.
Qed.

Lemma s64_small' x : - 2 ^ 63 ≤ x < 2 ^ 63 → s64 x = x.
Proof.
  move=> Hx. have <- : s64 (x mod 2 ^ 64) = s64 x by rw /s64 /w64 Z.mod_mod.
  exact: s64_small.
Qed.

Lemma int63_odd_pred n : ((2 * n + 1) mod 2 ^ 64 - 1) mod 2 ^ 64 = (2 * n + 1) mod 2 ^ 64 - 1.
Proof.
  apply: Z.mod_small. have := Z.mod_pos_bound (2 * n + 1) (2 ^ 64).
  have : (2 * n + 1) mod 2 ^ 64 ≠ 0; last lia.
  move=> E. have := Z.div_mod (2 * n + 1) (2 ^ 64). rw E. lia.
Qed.

Lemma int63_s64_odd n : - 2 ^ 63 ≤ 2 * n + 1 < 2 ^ 63 → s64 ((2 * n + 1) mod 2 ^ 64) = 2 * n + 1.
Proof. exact: s64_small. Qed.

Lemma int63_quot_u x y :
  Z.quot ((x mod 2 ^ 64) / 2) ((y mod 2 ^ 64) / 2) = ((x mod 2 ^ 64) / 2) / ((y mod 2 ^ 64) / 2).
Proof.
  have := Z.mod_pos_bound x (2 ^ 64). have := Z.mod_pos_bound y (2 ^ 64). move=> Hy Hx.
  have [->|Hb] : (y mod 2 ^ 64) / 2 = 0 ∨ 0 < (y mod 2 ^ 64) / 2.
  { have := Z.div_pos (y mod 2 ^ 64) 2. lia. }
  - by rw Zdiv_0_r; case: (_ / 2).
  - apply: Z.quot_div_nonneg => //. apply: Z.div_pos; lia.
Qed.

Lemma int63_rem_u x y :
  Z.rem ((x mod 2 ^ 64) / 2) ((y mod 2 ^ 64) / 2) = ((x mod 2 ^ 64) / 2) mod ((y mod 2 ^ 64) / 2).
Proof.
  have := Z.mod_pos_bound x (2 ^ 64). have := Z.mod_pos_bound y (2 ^ 64). move=> Hy Hx.
  have [->|Hb] : (y mod 2 ^ 64) / 2 = 0 ∨ 0 < (y mod 2 ^ 64) / 2.
  { have := Z.div_pos (y mod 2 ^ 64) 2. lia. }
  - by rw Z.mod_0_r; case: (_ / 2).
  - apply: Z.rem_mod_nonneg => //. apply: Z.div_pos; lia.
Qed.

Lemma int63_div_range a b : 0 ≤ a → 0 < b → 0 ≤ a / b ≤ a.
Proof.
  move=> Ha Hb. split; first exact: Z.div_pos. apply: Z.div_le_upper_bound => //. nia.
Qed.

Lemma int63_quot_range a b : b ≠ 0 → Z.abs (Z.quot a b) ≤ Z.abs a.
Proof.
  move=> Hb. rw -Z.quot_abs //. rw Z.quot_div_nonneg; [|lia|lia].
  have := int63_div_range (Z.abs a) (Z.abs b). lia.
Qed.

Lemma int63_rem_range a b : b ≠ 0 → Z.abs (Z.rem a b) < Z.abs b ∧ Z.abs (Z.rem a b) ≤ Z.abs a.
Proof.
  move=> Hb. split; first exact: Z.rem_bound_abs.
  rw -Z.rem_abs //. rw Z.rem_mod_nonneg; [|lia|lia].
  have := Z.mod_le (Z.abs a) (Z.abs b). have := Z.mod_pos_bound (Z.abs a) (Z.abs b). lia.
Qed.

Lemma int63_half x : (2 * x + 1) / 2 = x.
Proof. rw Z.add_comm Z.mul_comm Z.div_add //. Qed.

Ltac int63_is_num t := lazymatch t with Zpos _ => idtac | Zneg _ => idtac | Z0 => idtac end.

Lemma int63_lor1 x : Z.lor x 1 = x + 1 - x mod 2.
Proof.
  have -> : x + 1 - x mod 2 = 2 * (x / 2) + 1 by have := Z.div_mod x 2; lia.
  apply: Z.bits_inj' => n Hn. rw Z.lor_spec.
  case: (Z.eq_dec n 0) => [->|Hn0].
  - rw Z.testbit_odd_0 /=. by rw Bool.orb_true_r.
  - have -> : Z.testbit 1 n = false by rw Z.bits_above_log2 // Z.log2_1; lia.
    rw Bool.orb_false_r.
    have Hp : 0 ≤ n - 1 by lia.
    have E : n = Z.succ (n - 1) by lia.
    rw E Z.testbit_odd_succ //.
    have -> : x / 2 = Z.shiftr x 1 by rw Z.shiftr_div_pow2.
    rw Z.shiftr_spec //.
Qed.

(** The arithmetic hypotheses, put back into the goal for the unconditional
    rewrites. *)
Ltac int63_revert :=
  repeat match goal with
  | H : context [s64 _] |- _ => revert H
  | H : context [w64 _] |- _ => revert H
  | H : context [Z.shiftr _ _] |- _ => revert H
  | H : context [Z.shiftl _ _] |- _ => revert H
  | H : context [Z.lnot _] |- _ => revert H
  end.

Ltac int63_bools :=
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  end;
  cbn [orb].

(** [0 ≤ n] for the shift count [w64 y ≫ 1] of [asr]. *)
Ltac int63_nonneg :=
  first [ lia
        | match goal with
          | |- 0 ≤ Z.shiftr (?x mod ?m) _ =>
              apply Z.shiftr_nonneg; have := Z.mod_pos_bound x m ltac:(lia); lia
          end ].

Ltac int63_norm :=
  vm_compare_to_inequalities;
  unfold word_int, uint63_word, val_long, long_val, uint63_of_value, int63_of_value,
    uint63_zero, uint63_m1 in *;
  int63_revert;
  cbv beta iota zeta;
  unfold w64;
  int63_bools;
  repeat match goal with
  | |- context [Z.lnot (Z.shiftr (Z.lnot ?x) ?n)] =>
      rw (Z.lnot_shiftr (Z.lnot x) n); [rw Z.lnot_involutive|int63_nonneg]
  end;
  repeat match goal with
  | |- context [Z.lnot ?x] => rw (Z.lnot_eq_pred_opp x)
  end;
  repeat match goal with
  | |- context [Z.lor ?x 1] => rw (int63_lor1 x)
  end;
  repeat match goal with
  | |- context [Z.shiftl ?x ?n] => rw (Z.shiftl_mul_pow2 x n); [|lia]
  | |- context [Z.shiftr ?x ?n] => rw (Z.shiftr_div_pow2 x n); [|lia]
  end;
  try change (2 ^ 1) with 2;
  repeat match goal with
  | |- context [(?x mod ?m) mod ?m] => rw (Zmod_mod x m)
  end;
  repeat match goal with
  | |- context [s64 ((2 * ?n + 1) mod 2 ^ 64)] => is_var n; rw (int63_s64_odd n); [|int63_consts; lia]
  end;
  repeat match goal with
  | |- context [(2 * ?x + 1) / 2] => rw (int63_half x)
  end;
  repeat match goal with
  | |- context [((2 * ?n + 1) mod 2 ^ 64 - 1) mod 2 ^ 64] => rw (int63_odd_pred n)
  | |- context [Z.quot ((?x mod 2 ^ 64) / 2) ((?y mod 2 ^ 64) / 2)] => rw (int63_quot_u x y)
  | |- context [Z.rem ((?x mod 2 ^ 64) / 2) ((?y mod 2 ^ 64) / 2)] => rw (int63_rem_u x y)
  end;
  intros;
  int63_consts;
  try change (bits_per_int i64) with 64 in *; try change (bits_per_int u64) with 64 in *.

Ltac int63_gen_nonlin :=
  repeat match goal with
  | |- context [Z.div ?a ?b] =>
      tryif int63_is_num b then fail else
      (try (let H := fresh "Hq" in have H := int63_div_range a b ltac:(lia) ltac:(lia)); let x := fresh "q" in set (x := Z.div a b) in *; clearbody x)
  | |- context [Z.modulo ?a ?b] =>
      tryif int63_is_num b then fail else
      (try (let H := fresh "Hq" in have H := Z.mod_pos_bound a b ltac:(lia)); let x := fresh "q" in set (x := Z.modulo a b) in *; clearbody x)
  | |- context [Z.quot ?a ?b] =>
      tryif int63_is_num b then fail else
      (try (let H := fresh "Hq" in have H := int63_quot_range a b ltac:(lia)); let x := fresh "q" in set (x := Z.quot a b) in *; clearbody x)
  | |- context [Z.rem ?a ?b] =>
      tryif int63_is_num b then fail else
      (try (let H := fresh "Hq" in have H := int63_rem_range a b ltac:(lia)); let x := fresh "q" in set (x := Z.rem a b) in *; clearbody x)
  | |- context [Z.pow 2 ?n] =>
      tryif int63_is_num n then fail else
      (try (let H := fresh "Hq" in have H := Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)); let x := fresh "p" in set (x := Z.pow 2 n) in *; clearbody x)
  end.

Ltac int63_gen_s64 :=
  repeat match goal with
  | |- context [s64 ?t] =>
      let Hb := fresh "Hs" in let Hm := fresh "Hs" in let x := fresh "s" in
      have Hb := s64_bounds t; have Hm := s64_mod t;
      set (x := s64 t) in *; clearbody x
  | H : context [s64 ?t] |- _ =>
      let Hb := fresh "Hs" in let Hm := fresh "Hs" in let x := fresh "s" in
      have Hb := s64_bounds t; have Hm := s64_mod t;
      set (x := s64 t) in *; clearbody x
  end.

(** The case splits of [int63_norm] leave contradictory branches
    ([x ≠ 1] and [x = 1]): [congruence] closes them before [lia]. *)
Ltac int63_arith :=
  int63_norm;
  try change (- (1)) with (-1) in *;
  try (exfalso; congruence);
  int63_gen_nonlin; int63_gen_s64; int63_consts; lia.

(** The side conditions of the parts of the handlers after [CheckInt2()]. *)
Ltac int63_body_side :=
  unfold word_int in *;
  try (match goal with |- WInt _ = WInt _ => f_equal end);
  try (match goal with |- ?n = int63_exec ?op ?a ?b =>
         enough (2 * n + 1 = 2 * int63_exec op a b + 1) by lia end);
  try match goal with |- _ = 2 * int63_exec ?op ?a ?b + 1 => rw (int63_exec_val op a b) end;
  int63_arith.

(** The side conditions of [step_CHECK<OP>INT63]. *)
Ltac int63_step_side :=
  int63_words;
  first
  [ match goal with H : ¬ _ → ?P |- ?P => apply: H; simpl; tauto end
  | (do 2 eexists; split_and!; first [reflexivity | lia])
  | by (try move=> ?; eexists; split; [apply: hi_int; reflexivity|apply: rtc_refl])
  | match goal with H : prim_apply2 _ _ _ ?σ', H2 : rtc _ ?σ' _ |- _ =>
      try move=> ?; exists σ'; split; [|exact: H2];
      apply: prim_apply2_handler; [reflexivity|exact: H|move=> ? ? /= [<- _]; simpl; tauto] end
  | simpl; lia ].

(** The postcondition of [rocq_prim_apply2] from those of [step_APPLY2]
    and [rocq_check_stack]. *)
Lemma prim_apply2_post prog gdp pc y rest a e x h n bg gbl g c H2 :
  0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg →
  h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
  handler prog APPLY2 (St (pc + 1) (a :: y :: rest) g e x h)
    (St c (a :: y :: WRet (pc + 1) :: e :: WInt x :: rest) g g 1 h) →
  collect (g :: g :: a :: y :: WRet (pc + 1) :: e :: WInt x :: rest ++ ir_list gdp) h H2 →
  ∃ σ', prim_apply2 prog gdp (St pc (y :: rest) a e x h) σ' ∧
    rtc (gc_step_full gdp) σ' (St c (a :: y :: WRet (pc + 1) :: e :: WInt x :: rest) g g 1 H2).
Proof.
  move=> Hpc Hn Hn0 Hg Hgbl Hf Hh Hc.
  have Hcc : closure_code (St pc (y :: rest) a e x h) g = Some c.
  { inversion Hh; subst; try done;
    match goal with
    | H : closure_code _ _ = Some _ |- closure_code _ _ = Some _ => exact H
    | H : (_, _) ∈ _ |- _ => exfalso; move: H; rw !elem_of_cons elem_of_nil; naive_solver
    end. }
  eexists. split.
  - apply: (pa2 prog gdp pc y rest a e x h n bg gbl g c) => //. exact: operand_lookup.
  - apply: rtc_once. by split.
Qed.

Ltac int63_same_lookups :=
  repeat match goal with
  | H1 : ?l !! ?i = Some ?u, H2 : ?l !! ?i = Some ?v |- _ =>
      tryif constr_eq H1 H2 then fail else idtac;
      let E := fresh "E" in
      (have E : u = v by rw H1 in H2; by injection H2);
      clear H2; try subst
  end.

Ltac int63_apply_side :=
  unfold apply2_pre in *; vm_refine_destruct; int63_same_lookups;
  first
  [ by vm_normalize_lia
  | match goal with H : ?l !! ?i = Some _ |- context [length ?l] =>
      have := lookup_lt_Some _ _ _ H; lia end
  | (do 7 eexists; split_and!; [reflexivity|reflexivity|eassumption..]); done
  | match goal with
    | Hh : handler _ APPLY2 _ _, Hc : collect _ _ _ |- _ =>
        apply: prim_apply2_post; [| | |eassumption..]; done
    end ].
