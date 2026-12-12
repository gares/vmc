(** * APPTERM, PUSHFIELDS, RESTART, PUSHACCMANY ([handler_x] of [Repr/Model.v]):
    handler lemmas in the shape of the C specifications of c/src/vm_ext.c, and
    the preconditions of those specifications derived from the handler
    relation and [c_ok]. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt.
Local Open Scope Z_scope.

Section handlers.
  Context (prog : list Z).

  Lemma hx_appterm_lookup pc stk b e x x' h nargs slot tg c fs :
    0 ≤ pc → prog !! Z.to_nat pc = Some nargs → prog !! Z.to_nat (pc + 1) = Some slot →
    0 ≤ nargs ≤ slot → (Z.to_nat slot ≤ length stk)%nat →
    h !! b = Some (Block tg (WCode c :: fs)) → x' = x + nargs - 1 →
    handler_x prog APPTERM (St pc stk (WPtr b) e x h)
      (St c (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) (WPtr b) (WPtr b) x' h).
  Proof.
    move=> ? ? ? ? ? Hb ->. apply: hx_appterm => //; try (apply operand_lookup => //; lia).
    by rw /closure_code /= Hb.
  Qed.

  Lemma hx_pushfields_lookup pc stk b e x h n bl :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → h !! b = Some bl →
    (Z.to_nat n ≤ length bl.(blk_fields))%nat →
    handler_x prog PUSHFIELDS (St pc stk (WPtr b) e x h)
      (St (pc + 1) (take (Z.to_nat n) (env_fields h (WPtr b)) ++ stk) (WPtr b) e x h).
  Proof.
    move=> ? ? ? Hb ?. rw /env_fields /= Hb /=. apply: hx_pushfields => //. by apply operand_lookup.
  Qed.

  Lemma hx_restart_env pc stk a be x x' h bl e' :
    h !! be = Some bl → (3 ≤ length bl.(blk_fields))%nat → bl.(blk_fields) !! 2%nat = Some e' →
    x' = x + (Z.of_nat (length bl.(blk_fields)) - 3) →
    handler_x prog RESTART (St pc stk a (WPtr be) x h)
      (St pc (drop 3 (env_fields h (WPtr be)) ++ stk) a e' x' h).
  Proof.
    move=> Hb Hl He ->. rw /env_fields /= Hb /=. destruct bl as [tag fs]; simpl in *.
    destruct fs as [|f0 [|f1 [|e2 args]]]; simpl in *; try lia. case: He => <-.
    have -> : x + (Z.of_nat (S (S (S (length args)))) - 3) = x + Z.of_nat (length args) by lia.
    by apply: hx_restart.
  Qed.

  (** The stack after [PUSHACCMANY first size]. *)
  Definition pushaccmany_stk (first size : Z) (a : word) (stk : list word) : list word :=
    take (Z.to_nat size - 1) (drop (Z.to_nat (first + 1 - size)) stk) ++ a :: stk.
  Global Arguments pushaccmany_stk : simpl never.

  Lemma hx_pushaccmany_lookup pc stk a e x h first size w :
    0 ≤ pc → prog !! Z.to_nat pc = Some first → prog !! Z.to_nat (pc + 1) = Some size →
    1 ≤ size ≤ first + 1 → (Z.to_nat first ≤ length stk)%nat →
    pushaccmany_stk first size a stk !! Z.to_nat first = Some w →
    handler_x prog PUSHACCMANY (St pc stk a e x h)
      (St (pc + 2) (take (Z.to_nat size - 1) (drop (Z.to_nat (first + 1 - size)) stk) ++ a :: stk) w e x h).
  Proof. move=> ? ? ? ? ? ?. apply: hx_pushaccmany => //; apply operand_lookup => //; lia. Qed.
End handlers.

(** ** Preconditions of the C specifications (c/src/vm_ext.h) *)
Section pre_lemmas.
  Context (prog : list Z).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_APPTERM pc stk a e x h σ' :
    handler_x prog APPTERM (St pc stk a e x h) σ' → c_ok prog APPTERM (St pc stk a e x h) →
    ∃ nargs slot b tg c fs, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some nargs ∧
      prog !! Z.to_nat (pc + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧
      a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max.
  Proof. move=> Hh Hc. pre_inv. do 6 eexists; split_and!; try done; lia. Qed.

  Lemma pre_PUSHFIELDS pc stk a e x h σ' :
    handler_x prog PUSHFIELDS (St pc stk a e x h) σ' → c_ok prog PUSHFIELDS (St pc stk a e x h) →
    ∃ n b bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n ≤ length bl.(blk_fields))%nat.
  Proof. move=> Hh _. pre_inv. do 3 eexists; split_and!; done. Qed.

  Lemma pre_RESTART pc stk a e x h σ' :
    handler_x prog RESTART (St pc stk a e x h) σ' → c_ok prog RESTART (St pc stk a e x h) →
    ∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧
      Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh [Hx Hc]. pre_inv. do 2 eexists; split_and!; try done; try lia.
    - simpl. lia.
    - by apply: Hc.
  Qed.

  Lemma pre_PUSHACCMANY pc stk a e x h σ' :
    handler_x prog PUSHACCMANY (St pc stk a e x h) σ' → c_ok prog PUSHACCMANY (St pc stk a e x h) →
    ∃ first size, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some first ∧ prog !! Z.to_nat (pc + 1) = Some size ∧
      1 ≤ size ≤ first + 1 ∧ (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31.
  Proof.
    move=> Hh Hc. inversion Hh; subst; clear Hh;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with H1 : operand _ ?p1 = Some ?f |- _ =>
      match goal with H2 : operand _ (p1 + 1) = Some ?s |- _ =>
        have ? := Hc _ _ H1 H2; case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ?;
        exists f, s end end.
    split_and!; try done; lia.
  Qed.
End pre_lemmas.
