(** * Lithium rules and tactics for the stack saving of MAKESWITCHBLOCK (c/src/vm_ext.c, rocq_makeswitchblock_save) *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelExt2 ModelY ModelSwitch Types Rules RulesStack
  RulesSlice RulesClosure RulesExt RulesExt2.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** ** [Is_tailrec_switch(v)]: [Field(v, 1) == Val_true]

    A word compared with the integer [Val_true] = 3: only the tagged
    integer [WInt 1] is 3. Pointers to blocks and atoms are 8-aligned, code
    pointers 4-aligned, return addresses 1 modulo 4 ([vm_aligned]). *)
Global Instance word_eq_dec_save : EqDecision word.
Proof. solve_decision. Defined.

Section tailrec.
  Context `{!typeG Σ}.

  Lemma word_val_eq_3 L w v z :
    vm_aligned L → val_to_Z v i64 = Some z → word_val L w v ⊢ ⌜z = 3 ↔ w = WInt 1⌝.
  Proof.
    move=> [Hc [Ha [Hm _]]] Hz. case: w => [n|b|t|c|c|b k] /=.
    - iIntros "%Hv". iPureIntro. rw Hz in Hv. case: Hv => ->.
      split => [?|[->]] //. f_equal. lia.
    - iIntros "[%Hb Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->.
      have Hal : (addr_of L b).2 `mod` 8 = 0.
      { move: Hb => /elem_of_dom [l Hl]. rw /addr_of (lookup_total_correct _ _ _ Hl). exact: Hm Hl. }
      split => [?|//]. lia.
    - iIntros "Hv". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->. rw /offset_loc /shift_loc /= value_ly_size.
      split => [?|//]. lia.
    - iIntros "[_ Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->. rw /offset_loc /shift_loc /= code_ly_size.
      split => [?|//]. lia.
    - iIntros "[_ %Hv]". iPureIntro. rw Hz in Hv. case: Hv => ->.
      rw /offset_loc /shift_loc /= code_ly_size. split => [?|//]. lia.
    - iIntros "[%Hb Hv]". iDestruct (intptr_wand_int with "Hv") as "Hv".
      unfold int; simpl_type. iDestruct "Hv" as %Hv. iPureIntro.
      rw Hz in Hv. case: Hv => ->.
      have Hal : (addr_of L b).2 `mod` 8 = 0.
      { move: Hb => /elem_of_dom [l Hl]. rw /addr_of (lookup_total_correct _ _ _ Hl). exact: Hm Hl. }
      rw /offset_loc /shift_loc /= value_ly_size.
      split => [?|//]. lia.
  Qed.

  Lemma type_eq_vmword_true v1 L w v2 n T :
    (⌜vm_aligned L⌝ ∗ ⌜n = 3⌝ ∗
      T (i2v (bool_to_Z (bool_decide (w = WInt 1))) i32) ((bool_decide (w = WInt 1)) @ boolean i32))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 (v2 ◁ᵥ n @ int i64) (EqOp i32) (IntOp i64) (IntOp i64) T.
  Proof.
    iIntros "(%Hal & -> & HT) Hv1 Hv2". unfold vmword; simpl_type.
    iDestruct (word_val_Z with "Hv1") as %[z Hz].
    iDestruct (word_val_eq_3 with "Hv1") as %Heq; [done|done|].
    have Hop : (Some (bool_decide (z = 3), i32) = Some (bool_decide (w = WInt 1), i32)).
    { by rw (bool_decide_ext _ _ Heq). }
    iApply (type_relop_int_int z 3 (EqOp i32) (bool_decide (w = WInt 1)) i64 v1 v2 T Hop with "[HT] [] Hv2").
    - by iIntros "_ _".
    - unfold int; simpl_type. by iPureIntro.
  Qed.
  Definition type_eq_vmword_true_inst := [instance type_eq_vmword_true].
  Global Existing Instance type_eq_vmword_true_inst | 5.
End tailrec.

Lemma saved_ofs_true f1 : f1 = WInt 1 → saved_ofs f1 = 0%nat.
Proof. by move=> ->. Qed.
Lemma saved_ofs_false f1 : f1 ≠ WInt 1 → saved_ofs f1 = 3%nat.
Proof. case: f1 => //= n Hn. case: Z.eqb_spec => // ?. subst. done. Qed.

(** ** The annotation block after the allocation

    The block of a root keeps its fields across a collection
    ([collect_root]). *)
Global Hint Extern 6 (LiEntails _ _ (li_tactic (vm_find_block ?h2 ?b) _)) =>
  match goal with
  | H : collect ?ws ?h h2, H2 : ?h !! b = Some _ |- _ =>
      eapply vm_find_block_tac;
        [rw (collect_root ws h h2 b H); [exact H2 | vm_in_opcode_table] | shelve]
  end : li_entails.

(** [Max_young_wosize < sz] or [sz ≠ 0] give [0 < sz] only with the range
    of [sz] ([min_int u64 ≤ sz] as Lithium leaves it). *)
Ltac vm_int_mins :=
  repeat match goal with
  | H : context [min_int u64] |- _ => change (min_int u64) with 0 in H
  end.
Global Hint Extern 4 (LiEntails _ _ (li_tactic vm_refine _)) =>
  vm_int_mins; vm_compare_to_inequalities; vm_refine; eapply vm_refine_tac; shelve : li_entails.

(** A side condition [P → Q] whose premise is false (an implication of the
    postcondition, in the other branch), with existentials still open. *)
Global Instance simpl_and_impl_false (P Q : Prop) `{!CanSolve (¬ P)} : SimplAndUnsafe (P → Q) True.
Proof. constructor. unfold CanSolve in *. tauto. Qed.

(** The fields of the saved block not written yet, when the words are copied
    from [drop 3 rest]. *)
Ltac vm_blk_solve_drop :=
  rw ?length_take ?length_drop ?length_fmap ?length_replicate ?length_app /=; unfold stack_free in *; lia.
#[export] Hint Rewrite @blk_tys_lookup_uninit using vm_blk_solve_drop : lithium_rewrite vmh_blk_tys_lookup_uninit_drop.

(** ** Closing the saved block *)
Section close.
  Context `{!typeG Σ}.

  (** A filled block, whose field list is still to be determined. *)
  Lemma subsume_array_blk_tys_full A M l L pre ws n (L2 : A → vmlay) (fs : A → list word) T :
    (∃ x, ⌜fs x = ws⌝ ∗ ⌜L = L2 x⌝ ∗ ⌜pre = []⌝ ∗ ⌜n = 0%nat⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (blk_tys L pre ws n)) M
        (λ x, l ◁ₗ array value_ly ((fs x) `at_type` vmword (L2 x))%I) T.
  Proof.
    iIntros "(%x & %Hfs & %HL & -> & -> & HT) Hl !>". iExists x. iFrame "HT".
    by rw Hfs -HL /blk_tys /= app_nil_r.
  Qed.
  Definition subsume_array_blk_tys_full_inst := [instance subsume_array_blk_tys_full].
  Global Existing Instance subsume_array_blk_tys_full_inst | 0.

  (** [subsume_heap_own_insert] with the fields before the header, so that
      the fields determine the field list. *)
  Lemma subsume_heap_own_insert_fields A M L1 L2 h1 h2 b tag fields T:
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜h1 !! b x = None⌝ ∗ ⌜b x ∈ dom (vl_addr L1)⌝ ∗ ⌜tag x < 256⌝ ∗
       (addr_of L1 (b x)) ◁ₗ array value_ly ((fields x `at_type` vmword L1)%I) ∗
       block_hdr (addr_of L1 (b x)) (length (fields x)) (tag x) ∗ T x)
    ⊢ subsume (heap_own L1 h1) M
        (λ x : A, heap_own (L2 x) (<[b x := Block (tag x) (fields x)]> (h2 x))) T.
  Proof.
    iIntros "(%x & -> & -> & % & % & % & Harr & Hhdr & HT) Hh !>". iExists x. iFrame "HT".
    iApply (heap_own_insert with "Hh"); [done|done|done|]. iFrame.
  Qed.
  Definition subsume_heap_own_insert_fields_inst := [instance subsume_heap_own_insert_fields].
  Global Existing Instance subsume_heap_own_insert_fields_inst | 4.
End close.

(** ** Side conditions *)

(** [saved_ofs] of the field read by [Is_tailrec_switch]. *)
Ltac vm_sv_norm :=
  vm_compare_to_inequalities; vm_same_lookups;
  repeat match goal with
  | Hf : ?f ≠ WInt 1 |- context [saved_ofs ?f] => rw (saved_ofs_false f Hf)
  | Hf : ?f = WInt 1 |- context [saved_ofs ?f] => rw (saved_ofs_true f Hf)
  | Hf : ?f ≠ WInt 1, H : context [saved_ofs ?f] |- _ => rw (saved_ofs_false f Hf) in H
  | Hf : ?f = WInt 1, H : context [saved_ofs ?f] |- _ => rw (saved_ofs_true f Hf) in H
  end.

(** Reading field 1 of the annotation block. *)
Ltac vm_sv_len :=
  match goal with H : ?l !! ?i = Some _ |- context [length ?l] =>
    have := lookup_lt_Some _ _ _ H; lia end.

(** The annotation block in the loop invariants and the postcondition. *)
Ltac vm_sv_ex :=
  vm_sv_norm; do 3 eexists; split_and!; [reflexivity|eassumption|eassumption|..];
  vm_sv_norm; try (eexists _, _; split_and!; [reflexivity|eassumption|eassumption|reflexivity]);
  first [done | lia | f_equal; lia].

(** The loop step of a copy from [drop 3 rest] ([sp[i+5]]). *)
Ltac vm_sv_step :=
  vm_acc_norm; apply: tys_le_eq;
  match goal with
  | |- <[?i := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?j ?s) ?m1) = blk_tys ?L ?pre (take ?j' ?s) ?m2 =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : j' = (j + 1)%nat) by lia;
      assert (E2 : m1 = S m2) by lia; try rw E1; try rw E2;
      apply: blk_tys_copy; [rw lookup_drop; vm_lookup_lia | rw /= ?length_fmap; lia]
  end.

Ltac save_stack_side := first [ solve [vm_sv_len] | solve [vm_sv_ex] | solve [vm_sv_step] ].
