(** * APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY ([handler_x] of [Repr/Model.v]):
    handler lemmas in the shape of the C specifications of c/src/vm_ext.c, and
    the preconditions of those specifications derived from the handler
    relation and [c_ok]. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt.
Local Open Scope Z_scope.

(** ** The stack after PUSHACCMANY ([pushaccmany_stk], Model.v) *)
Section pushaccmany.
  Implicit Types (ws stk : list word) (a : word).

  Lemma length_pushaccmany_fill f k ws : length (pushaccmany_fill f k ws) = (k + length ws)%nat.
  Proof. elim: k => [|k IH] //=. by rw IH. Qed.

  Lemma drop_pushaccmany_fill f k ws : drop k (pushaccmany_fill f k ws) = ws.
  Proof. by elim: k => [|k IH] //=. Qed.

  (** The slots written by the loop: [sp[p] = sp[p + first + 1]]. *)
  Lemma pushaccmany_fill_lookup f k ws p :
    (f < length ws)%nat → (p < k)%nat →
    pushaccmany_fill f k ws !! p = pushaccmany_fill f k ws !! (p + f + 1)%nat.
  Proof.
    move=> Hf. elim: k p => [|k IH] p Hp /=; first lia.
    case: p Hp => [|p] Hp /=.
    - have Hl : (f < length (pushaccmany_fill f k ws))%nat by rw length_pushaccmany_fill; lia.
      by rw Nat.add_1_r /= (list_lookup_lookup_total_lt _ _ Hl).
    - apply: IH; lia.
  Qed.

  Lemma length_pushaccmany_stk first size a stk :
    1 ≤ size → length (pushaccmany_stk first size a stk) = (Z.to_nat size + length stk)%nat.
  Proof. move=> ?. rw /pushaccmany_stk length_pushaccmany_fill /=. lia. Qed.

  Lemma drop_pushaccmany_stk first size a stk :
    drop (Z.to_nat size - 1) (pushaccmany_stk first size a stk) = a :: stk.
  Proof. exact: drop_pushaccmany_fill. Qed.

  Lemma pushaccmany_stk_lookup_ge first size a stk i :
    1 ≤ size → (Z.to_nat size ≤ i)%nat →
    pushaccmany_stk first size a stk !! i = stk !! (i - Z.to_nat size)%nat.
  Proof.
    move=> ? ?. have -> : i = (Z.to_nat size - 1 + S (i - Z.to_nat size))%nat by lia.
    rw -lookup_drop drop_pushaccmany_stk /=. f_equal. lia.
  Qed.

  Lemma pushaccmany_stk_lookup_last first size a stk :
    1 ≤ size → pushaccmany_stk first size a stk !! (Z.to_nat size - 1)%nat = Some a.
  Proof.
    move=> ?. rw -(Nat.add_0_r (Z.to_nat size - 1)) -lookup_drop drop_pushaccmany_stk. done.
  Qed.

  Lemma pushaccmany_stk_lookup_lt first size a stk p :
    0 ≤ first → (Z.to_nat first ≤ length stk)%nat → (p < Z.to_nat size - 1)%nat →
    pushaccmany_stk first size a stk !! p = pushaccmany_stk first size a stk !! (p + Z.to_nat first + 1)%nat.
  Proof. move=> ? ? ?. apply: pushaccmany_fill_lookup => //=. lia. Qed.
End pushaccmany.

Section handlers.
  Context (prog : list Z).

  Lemma hx_appterm_lookup pc stk b j e x x' h nargs slot bl c :
    0 ≤ pc → prog !! Z.to_nat pc = Some nargs → prog !! Z.to_nat (pc + 1) = Some slot →
    0 ≤ nargs ≤ slot → (Z.to_nat slot ≤ length stk)%nat →
    0 ≤ j → h !! b = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat j = Some (WCode c) → x' = x + nargs - 1 →
    handler_x prog APPTERM (St pc stk (ptr_word b j) e x h)
      (St c (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) (ptr_word b j) (ptr_word b j) x' h).
  Proof.
    move=> ? ? ? ? ? ? Hb Ho Hf ->. apply: hx_appterm => //; try (apply operand_lookup => //; lia).
    by apply: (closure_code_ptr_word (St pc stk (ptr_word b j) e x h) b j bl c).
  Qed.

  Lemma hx_pushfields_lookup pc stk b e x h n bl :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → h !! b = Some bl → ordinary_block bl →
    (Z.to_nat n ≤ length bl.(blk_fields))%nat →
    handler_x prog PUSHFIELDS (St pc stk (WPtr b) e x h)
      (St (pc + 1) (take (Z.to_nat n) (env_fields h (WPtr b)) ++ stk) (WPtr b) e x h).
  Proof.
    move=> ? ? ? Hb ? ?. rw /env_fields /= Hb /=. apply: hx_pushfields => //. by apply operand_lookup.
  Qed.

  Lemma hx_restart_env pc stk a be x x' h bl e' :
    h !! be = Some bl → ordinary_block bl → (3 ≤ length bl.(blk_fields))%nat → bl.(blk_fields) !! 2%nat = Some e' →
    x' = x + (Z.of_nat (length bl.(blk_fields)) - 3) →
    handler_x prog RESTART (St pc stk a (WPtr be) x h)
      (St pc (drop 3 (env_fields h (WPtr be)) ++ stk) a e' x' h).
  Proof.
    move=> Hb Ho Hl He ->. rw /env_fields /= Hb /=. destruct bl as [tag fs]; simpl in *.
    destruct fs as [|f0 [|f1 [|e2 args]]]; simpl in *; try lia. case: He => <-.
    have -> : x + (Z.of_nat (S (S (S (length args)))) - 3) = x + Z.of_nat (length args) by lia.
    by apply: hx_restart.
  Qed.

  Lemma hx_pushaccmany_lookup pc stk a e x h first size w :
    0 ≤ pc → prog !! Z.to_nat pc = Some first → prog !! Z.to_nat (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size → (Z.to_nat first ≤ length stk)%nat →
    pushaccmany_stk first size a stk !! Z.to_nat first = Some w →
    handler_x prog PUSHACCMANY (St pc stk a e x h)
      (St (pc + 2) (pushaccmany_stk first size a stk) w e x h).
  Proof. move=> ? ? ? ? ? ? ?. apply: hx_pushaccmany => //; apply operand_lookup => //; lia. Qed.
End handlers.

(** ** Preconditions of the C specifications (c/src/vm_ext.h) *)
Section pre_lemmas.
  Context (prog : list Z).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_APPTERM pc stk a e x h σ' :
    handler_x prog APPTERM (St pc stk a e x h) σ' → c_ok prog APPTERM (St pc stk a e x h) →
    ∃ nargs slot b k bl c, operand prog pc = Some nargs ∧
      operand prog (pc + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
      0 ≤ x ≤ tagged_max.
  Proof. move=> Hh Hc. pre_inv. do 6 eexists; split_and!; try operand_done; lia. Qed.

  Lemma pre_PUSHFIELDS pc stk a e x h σ' :
    handler_x prog PUSHFIELDS (St pc stk a e x h) σ' → c_ok prog PUSHFIELDS (St pc stk a e x h) →
    ∃ n b bl, operand prog pc = Some n ∧ 0 ≤ n ∧
      a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (Z.to_nat n ≤ length bl.(blk_fields))%nat.
  Proof. move=> Hh _. pre_inv. do 3 eexists; split_and!; operand_done. Qed.

  Lemma pre_RESTART pc stk a e x h σ' :
    handler_x prog RESTART (St pc stk a e x h) σ' → c_ok prog RESTART (St pc stk a e x h) →
    ∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧
      Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh [Hx Hc]. pre_inv. do 2 eexists; split_and!; try done; try lia.
    - simpl. lia.
    - by apply: Hc.
  Qed.

  Lemma pre_PUSHACCMANY pc stk a e x h σ' :
    handler_x prog PUSHACCMANY (St pc stk a e x h) σ' → c_ok prog PUSHACCMANY (St pc stk a e x h) →
    ∃ first size, operand prog pc = Some first ∧ operand prog (pc + 1) = Some size ∧
      0 ≤ first ∧ 1 ≤ size ∧ (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31.
  Proof.
    move=> Hh Hc. inversion Hh; subst; clear Hh;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with H1 : operand _ ?p1 = Some ?f |- _ =>
      match goal with H2 : operand _ (p1 + 1) = Some ?s |- _ =>
        have ? := Hc _ _ H1 H2; case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ?;
        exists f, s end end.
    split_and!; try operand_done; lia.
  Qed.
End pre_lemmas.
