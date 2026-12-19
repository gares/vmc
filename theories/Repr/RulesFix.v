(** * Lithium rules for pointers into a block of the heap ([ptr_word],
    Model.v): the interior pointers of the blocks of mutually recursive
    closures (CLOSUREREC, GRABREC, OFFSETCLOSURE), and the pointers to the
    start of a block seen the same way (the handlers that read the fields of
    [env] or the code pointer of [accu], which may point into such a
    block).

    - [type_cast_vmword_ptr_word]: [(value* )v] for [v] a [ptr_word b k]:
      the block [b] is taken out of [heap_own] (as [type_cast_vmword_ptr]
      does, Rules.v) and the pointer is an [array_ptr] at index [k] of its
      fields, so that [Field(v, i)] reads or writes field [k + i] through
      RefinedC's [array_ptr] rules, and pointer arithmetic moves the index.
    - [type_cast_heap_ptr_int]: [(value)p] of a pointer to field [k] of a
      block of the heap is the word [ptr_word b k]. *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model ModelFix ModelClosure Types Rules RulesClosure RulesSlice RulesExt2.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

Global Arguments ptr_word : simpl never.

Section rules.
  Context `{!typeG Σ}.

  Lemma word_val_ptr_word L b k v :
    word_val L (ptr_word b k) v ⊣⊢ ⌜b ∈ dom (vl_addr L)⌝ ∗ v ◁ᵥ (addr_of L b offset{value_ly}ₗ k) @ intptr i64.
  Proof.
    rw /ptr_word. case_bool_decide as Hk => /=; last done. subst k. by rw offset_loc_0.
  Qed.

  Lemma value_ly_has_layout_offset (l : loc) k :
    l `has_layout_loc` value_ly → (l offset{value_ly}ₗ k) `has_layout_loc` value_ly.
  Proof. move=> ?. apply: has_layout_loc_offset_loc => //. by exists 1%nat. Qed.

  (** A field of a block of the heap is aligned ([vm_aligned]): the pointer
      [&Field(v, 0)] handed to [rocq_closurerec_funs]. *)
  Lemma addr_of_has_layout L b k :
    vm_aligned L → b ∈ dom (vl_addr L) → (addr_of L b offset{value_ly}ₗ k) `has_layout_loc` value_ly.
  Proof.
    move=> [_ [_ [Hal _]]] /elem_of_dom [l Hl]. apply: value_ly_has_layout_offset.
    rw /addr_of (lookup_total_correct _ _ _ Hl) /has_layout_loc /aligned_to.
    case: caesium_config.enforce_alignment => //.
    have H := Hal _ _ Hl. simpl in H. apply Z.mod_divide; [done|]. exact H.
  Qed.

  (** The array of a block that is not in [heap_own] (being filled). *)
  Definition FindArr (l : loc) := {| fic_A := list type; fic_Prop tys := (l ◁ₗ array value_ly tys)%I; |}.
  Lemma find_in_context_arr l T :
    find_in_context (FindArr l) T :- pattern: tys, l ◁ₗ array value_ly tys; return T tys.
  Proof. iDestruct 1 as (tys) "[Hl HT]". iExists tys. iFrame. Qed.
  Definition find_in_context_arr_inst := [instance find_in_context_arr with FICSyntactic].
  Global Existing Instance find_in_context_arr_inst | 1.

  (** [(value* )v] for a pointer into a block of the heap, or into a block
      being filled (its header and array in the context). *)
  Lemma type_cast_vmword_ptr_word v L b k T :
    (⌜b ∈ dom (vl_addr L)⌝ -∗
     find_in_context (FindHeap L) (λ h,
       li_tactic (vm_find_block h b) (λ ob,
         match ob with
         | Some blk =>
             ⌜0 ≤ k ≤ length blk.(blk_fields)⌝ ∗
             (heap_own L (delete b h) -∗
              block_hdr (addr_of L b) (length blk.(blk_fields)) blk.(blk_tag) -∗
              (addr_of L b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L) -∗
              T (val_of_loc (addr_of L b offset{value_ly}ₗ k))
                ((addr_of L b offset{value_ly}ₗ k) @ frac_ptr Own
                   (array_ptr value_ly (addr_of L b) k (length blk.(blk_fields)))))
         | None =>
             heap_own L h -∗
             find_in_context (FindHdr (addr_of L b)) (λ '(n, t), block_hdr (addr_of L b) n t -∗
               find_in_context (FindArr (addr_of L b)) (λ tys,
                 ⌜0 ≤ k ≤ length tys⌝ ∗
                 ((addr_of L b) ◁ₗ array value_ly tys -∗
                  T (val_of_loc (addr_of L b offset{value_ly}ₗ k))
                    ((addr_of L b offset{value_ly}ₗ k) @ frac_ptr Own
                       (array_ptr value_ly (addr_of L b) k (length tys))))))
         end)))
    ⊢ typed_un_op v (v ◁ᵥ (ptr_word b k) @ vmword L) (CastOp PtrOp) (IntOp i64) T.
  Proof.
    iIntros "HT Hv". unfold vmword; simpl_type. rw word_val_ptr_word.
    iDestruct "Hv" as (Hb) "Hv".
    iDestruct ("HT" with "[//]") as (h) "[Hh HT]". iRevert "HT".
    rw /li_tactic /vm_find_block. case Hlk: (h !! b) => [blk|]; iIntros "HT"; last first.
    { iDestruct ("HT" with "Hh") as ([n t]) "[Hhdr HT]".
      unfold intptr; simpl_type. iDestruct "Hv" as (aid Haid Hv Hprov) "#Hlib".
      iIntros (Φ) "HΦ".
      set p := (addr_of L b offset{value_ly}ₗ k).
      have Hp : p = (ProvAlloc (Some aid), p.2) by apply injective_projections.
      iApply (wp_cast_int_ptr_alive _ _ _ _ _ _ Hv Hprov Hp with "Hlib"). iSplit.
      - iDestruct (block_hdr_alive with "Hhdr") as "Ha". iApply (alloc_alive_loc_mono with "Ha"). by rw /p.
      - iDestruct ("HT" with "Hhdr") as "HT". rw /find_in_context /=.
        iDestruct "HT" as (tys) "[Harr HT]". iDestruct "HT" as (Hk) "HT".
        rw !/(ty_own (array _ _))/=. iDestruct "Harr" as "(%Hlay & #Hbd & Harr)".
        iNext. iApply ("HΦ" $! _ (p @ frac_ptr Own (array_ptr value_ly (addr_of L b) k (length tys)))%I
                  with "[] [HT Harr]").
        + unfold frac_ptr; simpl_type. iSplit; [done|].
          rw !/(ty_own (array_ptr _ _ _ _))/=. iSplit; [done|]. iSplit.
          { iPureIntro. exact: value_ly_has_layout_offset. }
          iSplit; [iPureIntro; lia|]. done.
        + iApply "HT". rw !/(ty_own (array _ _))/=. by iFrame "∗#%". }
    iDestruct "HT" as (Hk) "HT".
    unfold heap_own, block_own.
    iDestruct (big_sepM_delete with "Hh") as "[[_ [Hhdr Harr]] Hh]"; first done.
    unfold intptr; simpl_type. iDestruct "Hv" as (aid Haid Hv Hprov) "#Hlib".
    iIntros (Φ) "HΦ".
    set p := (addr_of L b offset{value_ly}ₗ k).
    have Hp : p = (ProvAlloc (Some aid), p.2) by apply injective_projections.
    iApply (wp_cast_int_ptr_alive _ _ _ _ _ _ Hv Hprov Hp with "Hlib"). iSplit.
    - iDestruct (block_hdr_alive with "Hhdr") as "Ha". iApply (alloc_alive_loc_mono with "Ha"). by rw /p.
    - iNext. rw !/(ty_own (array _ _))/=. iDestruct "Harr" as "(%Hlay & #Hbd & Harr)".
      iApply ("HΦ" $! _ (p @ frac_ptr Own (array_ptr value_ly (addr_of L b) k (length blk.(blk_fields))))%I
                with "[] [HT Hh Hhdr Harr]").
      + unfold frac_ptr; simpl_type. iSplit; [done|].
        rw !/(ty_own (array_ptr _ _ _ _))/=. iSplit; [done|]. iSplit.
        { iPureIntro. exact: value_ly_has_layout_offset. }
        iSplit; [iPureIntro; lia|]. by rw length_fmap.
      + iApply ("HT" with "Hh Hhdr [Harr]"). rw !/(ty_own (array _ _))/=. by iFrame "∗#%".
  Qed.
  Definition type_cast_vmword_ptr_word_inst := [instance type_cast_vmword_ptr_word].
  Global Existing Instance type_cast_vmword_ptr_word_inst.

  (** [(value)p] for a pointer to field [idx] of a block of the heap: the
      word [ptr_word b idx]. Before RefinedC's generic [type_cast_ptr_intptr],
      so that the result is a word and not an integer. *)
  (** The size of a block is below [2^54]: its header is an unsigned word. *)
  Lemma block_hdr_wosize l n t : block_hdr l n t -∗ ⌜0 ≤ n < 2 ^ 54⌝ ∗ block_hdr l n t.
  Proof.
    rw /block_hdr. iIntros "[%col Hl]". iDestruct (ty_own_int_in_range with "Hl") as %Hr.
    iSplit; last by iExists col.
    iPureIntro. move: Hr. rw /elem_of /int_elem_of_it /min_int /max_int /= /header_val /int_modulus /bits_per_int /=.
    have -> : 2 ^ (bytes_per_int u64 * bits_per_byte) = 2 ^ 64 by done.
    have := Z.mod_pos_bound col 4 ltac:(lia). have := Z.mod_pos_bound t 256 ltac:(lia). lia.
  Qed.

  Lemma type_cast_heap_ptr_int (p : loc) β L b idx len T :
    (p ◁ₗ{β} array_ptr value_ly (addr_of L b) idx len -∗
      ⌜b ∈ dom (vl_addr L)⌝ ∗ ⌜vm_aligned L⌝ ∗
      find_in_context (FindHdr (addr_of L b)) (λ '(n, t),
        ⌜Z.of_nat len ≤ n⌝ ∗ (block_hdr (addr_of L b) n t -∗ ∀ v, T v ((ptr_word b idx) @ vmword L))))
    ⊢ typed_un_op p (p ◁ₗ{β} array_ptr value_ly (addr_of L b) idx len) (CastOp (IntOp i64)) PtrOp T.
  Proof.
    iIntros "HT Hp". iEval (rw /ty_own/=) in "Hp". iDestruct "Hp" as "(-> & %Hlay & %Hidx & #Hb)".
    iDestruct ("HT" with "[]") as (Hdom Hal) "HT".
    { rw /ty_own/=. by iFrame "Hb". }
    iDestruct "HT" as ([n t]) "[Hhdr [%Hlen HT]]".
    iDestruct (block_hdr_wosize with "Hhdr") as "[%Hn Hhdr]".
    iIntros (Φ) "HΦ".
    iAssert (loc_in_bounds (addr_of L b offset{value_ly}ₗ idx) (8 * (len - Z.to_nat idx))) as "#Hlib".
    { iApply (loc_in_bounds_offset with "Hb"); rw /offset_loc /shift_loc /= ?value_ly_size; [done|unfold addr in *; lia|].
      have -> : ly_size (mk_array_layout value_ly len) = (8 * len)%nat by done.
      unfold addr in *. lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hlib") as %Hr.
    iDestruct (loc_in_bounds_has_alloc_id with "Hlib") as %[aid Haid].
    have Hit : (addr_of L b offset{value_ly}ₗ idx).2 ∈ i64.
    { case: Hal => _ [_ [_ Hbd]]. move: Hdom => /elem_of_dom [l Hl].
      have := Hbd _ _ Hl. move: Hr. rw /addr_of (lookup_total_correct _ _ _ Hl).
      rw /elem_of /int_elem_of_it /min_int /max_int /offset_loc /shift_loc /= value_ly_size /=.
      rw /int_half_modulus /bits_per_int /=. have -> : 2 ^ (bytes_per_int i64 * bits_per_byte - 1) = 2 ^ 63 by done.
      unfold addr, min_alloc_start in *. lia. }
    have [v' Hv'] := val_of_Z_is_Some (Some aid) i64 _ Hit.
    iApply (wp_cast_ptr_int _ _ _ _ _ _ (val_to_of_loc _) Haid Hv'). iSplit.
    - iDestruct (block_hdr_alive with "Hhdr") as "Ha". iApply (alloc_alive_loc_mono with "Ha"). done.
    - iNext. iApply ("HΦ" $! _ ((ptr_word b idx) @ vmword L)%I with "[] [HT Hhdr]"); last by iApply ("HT" with "Hhdr").
      unfold vmword; simpl_type. rw word_val_ptr_word. iSplit; [done|].
      unfold intptr; simpl_type. iExists aid. iSplit; [done|]. iSplit.
      { iPureIntro. by apply: val_to_of_Z. }
      iSplit; [iPureIntro; by apply: val_of_Z_to_prov|].
      iApply (loc_in_bounds_shorten with "Hlib"). lia.
  Qed.
  Definition type_cast_heap_ptr_int_inst := [instance type_cast_heap_ptr_int].
  Global Existing Instance type_cast_heap_ptr_int_inst | 0.
End rules.

(** The bound of [type_cast_vmword_ptr_word] from a lookup in the block. *)
Ltac vm_pointer_bound_lia :=
  match goal with
  | H : blk_fields _ !! Z.to_nat _ = Some _ |- _ => have := lookup_lt_Some _ _ _ H; lia
  end.

(** ** The block of CLOSUREREC while it is filled

    [crec_tys L cs k fvs j nv last]: the first [k] fields of the functions
    ([rec_funs cs]) written, the other ones uninitialised, then the first
    [j] free variables [fvs] written, [nv - j] uninitialised, then the last
    field (the type vector [last]). Opaque, so that loop invariants match it
    syntactically. *)
Definition crec_tys `{!typeG Σ} (L : vmlay) (cs : list Z) (k : nat) (fvs : list word) (j nv : nat)
    (last : word) : list type :=
  ((take k (rec_funs cs)) `at_type` vmword L)%I ++ replicate (3 * length cs - 1 - k) (uninit value_ly) ++
  ((take j fvs) `at_type` vmword L)%I ++ replicate (nv - j) (uninit value_ly) ++ [(last @ vmword L)%I].
Global Typeclasses Opaque crec_tys.
Arguments crec_tys : simpl never.

Section crec.
  Context `{!typeG Σ}.

  Lemma length_crec_tys L cs k fvs j nv last :
    (k ≤ 3 * length cs - 1)%nat → (j ≤ nv)%nat → (j ≤ length fvs)%nat →
    length (crec_tys L cs k fvs j nv last) = (3 * length cs - 1 + nv + 1)%nat.
  Proof.
    move=> ? ? ?. rw /crec_tys !length_app !length_fmap !length_take !length_replicate length_rec_funs /=. lia.
  Qed.

  (** Writing field [k] of the functions. *)
  Lemma crec_tys_fun L cs k fvs j nv last i w :
    i = k → (k < 3 * length cs - 1)%nat → rec_funs cs !! k = Some w →
    <[i := (w @ vmword L)%I]> (crec_tys L cs k fvs j nv last) = crec_tys L cs (S k) fvs j nv last.
  Proof.
    move=> -> Hk Hw. rw /crec_tys.
    have Hl : length ((take k (rec_funs cs)) `at_type` vmword L)%I = k.
    { rw length_fmap length_take length_rec_funs. lia. }
    rw -{1}Hl insert_app_r_alt; try lia. rw Nat.sub_diag.
    have -> : (3 * length cs - 1 - k = S (3 * length cs - 1 - S k))%nat by lia.
    rw (take_S_r _ _ w Hw) fmap_app -app_assoc /=. done.
  Qed.

  (** Writing free variable [j]. *)
  Lemma crec_tys_fv L cs fvs j nv last i w :
    i = (3 * length cs - 1 + j)%nat → (j < nv)%nat → fvs !! j = Some w →
    <[i := (w @ vmword L)%I]> (crec_tys L cs (3 * length cs - 1) fvs j nv last) =
    crec_tys L cs (3 * length cs - 1) fvs (S j) nv last.
  Proof.
    move=> -> Hj Hw. rw /crec_tys Nat.sub_diag /=.
    have Hl : length ((take (3 * length cs - 1) (rec_funs cs)) `at_type` vmword L)%I = (3 * length cs - 1)%nat.
    { rw length_fmap length_take length_rec_funs. lia. }
    have Hfl : (j ≤ length fvs)%nat by have := lookup_lt_Some _ _ _ Hw; lia.
    have Hl2 : length ((take j fvs) `at_type` vmword L)%I = j by rw length_fmap length_take; lia.
    rw -{1}Hl insert_app_r_alt; try lia. rw Nat.add_comm Nat.add_sub.
    rw -{1}Hl2 insert_app_r_alt; try lia. rw Nat.sub_diag.
    have -> : (nv - j = S (nv - S j))%nat by lia.
    rw (take_S_r _ _ w Hw) fmap_app -app_assoc /=. done.
  Qed.

  (** Subsuming a block array into a [crec_tys] (loop invariants). *)
  Lemma subsume_array_crec_tys A M l tys1 (L : A → vmlay) cs k fvs j nv last T :
    (∃ x, ⌜tys_le tys1 (crec_tys (L x) (cs x) (k x) (fvs x) (j x) (nv x) (last x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly tys1) M
        (λ x, l ◁ₗ array value_ly (crec_tys (L x) (cs x) (k x) (fvs x) (j x) (nv x) (last x))) T.
  Proof.
    iIntros "(%x & %Hle & HT) Hl !>". iExists x. iFrame "HT". by iApply (tys_le_array with "Hl").
  Qed.
  Definition subsume_array_crec_tys_inst := [instance subsume_array_crec_tys].
  Global Existing Instance subsume_array_crec_tys_inst | 0.

  (** A block of closures handed to a function as it is
      ([rocq_closurerec_fvs]): the parameters of the specification, among
      them the type of the last field, which no other argument fixes, by
      unification. Tried before [subsume_array_crec_tys]. *)
  Lemma subsume_array_crec_tys_same A M l L cs k fvs j nv last (L2 : A → vmlay) cs2 k2 fvs2 j2 nv2 last2 T :
    (∃ x, ⌜last = last2 x⌝ ∗ ⌜L = L2 x⌝ ∗ ⌜cs = cs2 x⌝ ∗ ⌜fvs = fvs2 x⌝ ∗ ⌜k = k2 x⌝ ∗ ⌜j = j2 x⌝ ∗
          ⌜nv = nv2 x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (crec_tys L cs k fvs j nv last)) M
        (λ x, l ◁ₗ array value_ly (crec_tys (L2 x) (cs2 x) (k2 x) (fvs2 x) (j2 x) (nv2 x) (last2 x))) T.
  Proof. iIntros "(%x & -> & -> & -> & -> & -> & -> & -> & HT) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_array_crec_tys_same_inst := [instance subsume_array_crec_tys_same].
  Global Existing Instance subsume_array_crec_tys_same_inst | 0.
End crec.

(** ** [Is_accu] of GRABREC ([rocq_is_accu]) *)
Global Instance vm_not_value_infix b k : VmNotValue (WInfix b k) := I.

(** The case on the recursive argument exposes [grabrec_arg]. *)
Ltac vm_case_simpl_hyps ::=
  repeat match goal with H : switch_pre _ _ _ _ _ |- _ => rw /switch_pre /switch_idx in H end;
  repeat match goal with H : grabrec_arg _ _ |- _ => rw /grabrec_arg in H end;
  repeat match goal with
  | H : is_Some _ |- _ => destruct H
  | H : ∃ _ : block, _ |- _ => destruct H as [? [? ?]]
  end;
  repeat match goal with H : False |- _ => destruct H end;
  vm_refine_destruct.

(** The result of [rocq_is_accu]. *)
Ltac is_accu_side :=
  vm_compare_to_inequalities; vm_refine_context;
  repeat match goal with
  | H : is_Some _ |- _ => destruct H
  | H : ∃ _ : block, _ |- _ => destruct H as [? [? ?]]
  end;
  try lia;
  try (eexists; split; [eassumption|]);
  try unfold is_accu_word; simpl;
  repeat match goal with H : ?h !! ?b = Some _ |- context [?h !! ?b] => rw H; simpl end;
  repeat case_bool_decide; simplify_eq; try done; try lia;
  unfold Closure_tag in *; try lia.

(** The handler of OFFSETCLOSURE and PUSHOFFSETCLOSURE. *)
Ltac offsetclosure_step :=
  (try move=> ?);
  first [ apply: handler_offsetclosure | apply: handler_pushoffsetclosure ];
  [ apply: operand_lookup; [lia|eassumption] | done | eassumption | lia | lia | lia ].

(** [vm_block_fill_next_normalize] for a loop index that is not the copied length (the
    accumulator of GRABREC copies from field 3 with [i] from 3). *)
Ltac vm_block_fill_start_from_field3 :=
  vm_compare_to_inequalities;
  match goal with |- context [replicate (Z.to_nat ?sz) _] =>
    let E := fresh "E" in assert (E : Z.to_nat sz = S (S (S (Z.to_nat sz - 3)))) by lia; rw E end;
  vm_block_fill_start.

Ltac vm_block_fill_next_shifted :=
  vm_acc_norm; apply: tys_le_eq;
  match goal with
  | |- <[?i := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?j ?s) ?m1) = blk_tys ?L ?pre (take ?j' ?s) ?m2 =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E2 : m1 = S m2) by (unfold stack_free in *; lia);
      assert (E1 : j' = (j + 1)%nat) by (unfold stack_free in *; lia); rw E2 E1;
      apply: blk_tys_copy; [vm_lookup_lia|rw /= ?length_fmap; lia]
  end.

(** The return frame below the popped arguments: [drop n s = WRet c :: e ::
    WInt x :: drop (n + 3) s]. *)
Ltac vm_return_frame_lia :=
  vm_refine_context;
  match goal with
  | Hd : drop ?n ?s = _ :: _ :: _ :: ?r |- drop ?n' ?s = _ =>
      let E := fresh "E" in let Hr := fresh "Hr" in
      (tryif constr_eq n n' then idtac else (assert (E : n' = n) by lia; rw E));
      assert (Hr : drop (n + 3) s = r) by (rw -drop_drop Hd; done);
      rw Hd; rw ?Hr; first [reflexivity | repeat f_equal; lia]
  end.

(** ** CLOSUREREC: steps of the blocks being filled *)
Section tys_le_more.
  Context `{!typeG Σ}.

  Lemma tys_le_trans l1 l2 l3 : tys_le l1 l2 → tys_le l2 l3 → tys_le l1 l3.
  Proof.
    move=> [E1 H1] [E2 H2]. split; [lia|]. move=> i t1 t3 Ht1 Ht3 l.
    have [t2 Ht2] : is_Some (l2 !! i).
    { apply lookup_lt_is_Some_2. rw -E1. exact: lookup_lt_Some. }
    iIntros "H". iApply (H2 _ _ _ Ht2 Ht3). by iApply (H1 _ _ _ Ht1 Ht2).
  Qed.

  Lemma tys_le_insert_mono l1 l2 i t1 t2 :
    tys_le l1 l2 → (∀ l', (l' ◁ₗ t1 ⊢ l' ◁ₗ t2)) → tys_le (<[i := t1]> l1) (<[i := t2]> l2).
  Proof.
    move=> [E H] Ht. split; first by rw !length_insert.
    move=> j u1 u2. destruct (decide (i = j)) as [->|Hne].
    - destruct (decide (j < length l1)%nat).
      + rw !list_lookup_insert_eq //; last lia. move=> [<-] [<-]. exact Ht.
      + rw !list_insert_ge; [|lia|lia]. exact: H.
    - rw !list_lookup_insert_ne //. exact: H.
  Qed.

  (** One field of the functions of a CLOSUREREC block, written with a
      type that entails its word. *)
  Lemma crec_tys_fun_le L cs k fvs j nv last X i t w :
    i = k → (k < 3 * length cs - 1)%nat → rec_funs cs !! k = Some w →
    (∀ l, (l ◁ₗ t ⊢ l ◁ₗ w @ vmword L)) →
    tys_le X (crec_tys L cs k fvs j nv last) →
    tys_le (<[i := t]> X) (crec_tys L cs (S k) fvs j nv last).
  Proof.
    move=> Ei Hk Hw Ht HX. rw -(crec_tys_fun L cs k fvs j nv last i w) //.
    exact: tys_le_insert_mono.
  Qed.

  (** The block after the allocation and the store of its last field. *)
  Lemma crec_tys_init L cs fvs nv last N i :
    N = (3 * length cs - 1 + nv + 1)%nat → i = (N - 1)%nat →
    tys_le (<[i := (last @ vmword L)%I]> (replicate N (uninit value_ly))) (crec_tys L cs 0 fvs 0 nv last).
  Proof.
    move=> -> ->. apply: tys_le_eq. rw /crec_tys.
    set a := (3 * length cs - 1)%nat.
    have E : replicate (a + nv + 1) (uninit value_ly) = replicate a (uninit value_ly) ++ replicate nv (uninit value_ly) ++ [uninit value_ly].
    { change [uninit value_ly] with (replicate 1 (uninit value_ly)). rw -!replicate_add. f_equal. lia. }
    have Ei : (a + nv + 1 - 1 = length (replicate a (uninit value_ly)) + (length (replicate nv (uninit value_ly)) + 0))%nat.
    { rw !length_replicate. lia. }
    rw E Ei !take_0 Nat.sub_0_r /=.
    rw insert_app_r insert_app_r /= Nat.sub_0_r. done.
  Qed.
End tys_le_more.

Section crec_more.
  Context `{!typeG Σ}.

  (** A copy loop step whose written type entails the word. *)
  Lemma tys_le_blk_step L pre ws k m j t w :
    j = (length pre + k)%nat → ws !! k = Some w → (∀ l, (l ◁ₗ t ⊢ l ◁ₗ w @ vmword L)) →
    tys_le (<[j := t]> (blk_tys L pre (take k ws) (S m))) (blk_tys L pre (take (k + 1) ws) m).
  Proof.
    move=> Ej Hw Ht. rw -(blk_tys_copy L pre ws k m w j Hw Ej).
    apply: tys_le_insert_mono; [apply: tys_le_refl|exact Ht].
  Qed.

  (** The block of CLOSUREREC, full. *)
  Lemma crec_tys_full L cs k fvs j nv last :
    k = (3 * length cs - 1)%nat → j = nv → (nv ≤ length fvs)%nat →
    crec_tys L cs k fvs j nv last = ((rec_funs cs ++ take nv fvs ++ [last]) `at_type` vmword L)%I.
  Proof.
    move=> -> -> Hnv. rw /crec_tys !Nat.sub_diag /=.
    rw take_ge ?length_rec_funs //. by rw !fmap_app.
  Qed.

  Lemma subsume_array_crec_full A M l L cs k fvs j nv last (L2 : A → vmlay) fs T :
    (∃ x, ⌜crec_tys L cs k fvs j nv last = ((fs x) `at_type` vmword (L2 x))%I⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (crec_tys L cs k fvs j nv last)) M
        (λ x, l ◁ₗ array value_ly ((fs x) `at_type` vmword (L2 x))%I) T.
  Proof. iIntros "(%x & %E & HT) Hl !>". iExists x. iFrame "HT". by rw -E. Qed.
  Definition subsume_array_crec_full_inst := [instance subsume_array_crec_full].
  Global Existing Instance subsume_array_crec_full_inst | 0.

  (** A field written through [caml_initialize]: its location's type back
      into the array, then the subsumption into [crec_tys]. *)
  Lemma subsume_array_insert_place_crec A M l (i : nat) l' tys (L2 : A → vmlay) cs k fvs j nv last T :
    find_in_context (FindLoc l') (λ '(β, ty), ⌜β = Own⌝ ∗
      subsume (l ◁ₗ array value_ly (<[i := ty]> tys)) M
        (λ x, l ◁ₗ array value_ly (crec_tys (L2 x) (cs x) (k x) (fvs x) (j x) (nv x) (last x))) T)
    ⊢ subsume (l ◁ₗ array value_ly (<[i := place l']> tys)) M
        (λ x, l ◁ₗ array value_ly (crec_tys (L2 x) (cs x) (k x) (fvs x) (j x) (nv x) (last x))) T.
  Proof.
    iDestruct 1 as ([β ty]) "[Hl [-> HT]]". iIntros "Harr". iApply "HT".
    rw !/(ty_own (array _ _))/= !length_insert. iDestruct "Harr" as "(%Hly & #Hb & Hall)".
    iSplit; [done|]. iSplit; [done|].
    destruct (decide (i < length tys)%nat) as [Hi|Hi].
    - iDestruct (big_sepL_insert_acc _ _ i (place l') with "Hall") as "[Hp Hc]".
      { by rw list_lookup_insert_eq. }
      rw /ty_own /=. iDestruct "Hp" as %->.
      iDestruct ("Hc" $! ty with "Hl") as "Hall". by rw list_insert_insert_eq.
    - rw !list_insert_ge; [done|lia|lia].
  Qed.
  Definition subsume_array_insert_place_crec_inst := [instance subsume_array_insert_place_crec].
  Global Existing Instance subsume_array_insert_place_crec_inst | 0.
End crec_more.

(** Labels stay folded: the specifications state [lbls_at]. *)
Global Arguments lbls_at : simpl never.
Global Arguments lbl_at : simpl never.

Section crec_lookup.
  Context `{!typeG Σ}.

  Lemma crec_tys_lookup_fun_uninit L cs k fvs j nv last i :
    (k ≤ i < 3 * length cs - 1)%nat → crec_tys L cs k fvs j nv last !! i = Some (uninit value_ly).
  Proof.
    move=> Hi. rw /crec_tys lookup_app_r ?length_fmap ?length_take ?length_rec_funs; last lia.
    rw lookup_app_l ?length_replicate; last lia. apply: lookup_replicate_2. lia.
  Qed.

  Lemma crec_tys_lookup_fv_uninit L cs k fvs j nv last i :
    (k ≤ 3 * length cs - 1)%nat → (j ≤ length fvs)%nat →
    (3 * length cs - 1 + j ≤ i < 3 * length cs - 1 + nv)%nat →
    crec_tys L cs k fvs j nv last !! i = Some (uninit value_ly).
  Proof.
    move=> Hk Hj Hi. rw /crec_tys lookup_app_r ?length_fmap ?length_take ?length_rec_funs; last lia.
    rw lookup_app_r ?length_replicate; last lia.
    rw lookup_app_r ?length_fmap ?length_take; last lia.
    rw lookup_app_l ?length_replicate; last lia. apply: lookup_replicate_2. lia.
  Qed.
End crec_lookup.

Section crec_same_ins.
  Context `{!typeG Σ}.
  (** As [subsume_array_crec_tys_same], after [&Field(v, i)] took the
      uninitialised field [i] out of the block and put it back
      ([rocq_closurerec_funs]). *)
  Lemma subsume_array_crec_tys_same_ins A M l L cs k fvs j nv last i (L2 : A → vmlay) cs2 k2 fvs2 j2 nv2 last2 T :
    (∃ x, ⌜last = last2 x⌝ ∗ ⌜L = L2 x⌝ ∗ ⌜cs = cs2 x⌝ ∗ ⌜fvs = fvs2 x⌝ ∗ ⌜k = k2 x⌝ ∗ ⌜j = j2 x⌝ ∗
          ⌜nv = nv2 x⌝ ∗ ⌜(k ≤ i < 3 * length cs - 1)%nat⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (<[i := uninit value_ly]> (crec_tys L cs k fvs j nv last))) M
        (λ x, l ◁ₗ array value_ly (crec_tys (L2 x) (cs2 x) (k2 x) (fvs2 x) (j2 x) (nv2 x) (last2 x))) T.
  Proof.
    iIntros "(%x & -> & -> & -> & -> & -> & -> & -> & %Hi & HT) Hl !>". iExists x. iFrame "HT".
    by rw list_insert_id; [|apply: crec_tys_lookup_fun_uninit].
  Qed.
  Definition subsume_array_crec_tys_same_ins_inst := [instance subsume_array_crec_tys_same_ins].
  Global Existing Instance subsume_array_crec_tys_same_ins_inst | 0.
End crec_same_ins.

Ltac vm_crec_lookup_solve :=
  rw ?length_app ?length_fmap ?length_take ?length_fmap ?length_seq ?length_lbls_at ?length_replicate /=; unfold stack_free in *; lia.
#[export] Hint Rewrite @crec_tys_lookup_fun_uninit using vm_crec_lookup_solve : lithium_rewrite vmh_crec_tys_lookup_fun_uninit.
#[export] Hint Rewrite @crec_tys_lookup_fv_uninit using vm_crec_lookup_solve : lithium_rewrite vmh_crec_tys_lookup_fv_uninit.
#[export] Hint Rewrite length_lbls_at : lithium_rewrite vmh_length_lbls_at.

(** [vm_blk_solve] (RulesSlice.v) also knows the length of label tables. *)
Ltac vm_blk_solve ::=
  rw ?length_app ?length_fmap ?length_take ?length_fmap ?length_seq ?length_lbls_at ?length_replicate /=; unfold stack_free in *; lia.

Section elem.
  Context `{!typeG Σ}.

  (** The array whose field [i] was taken out at [l] (by [&Field(v, i)] or
      an argument [&own] of a function). *)
  Definition FindArrPlace (l : loc) :=
    {| fic_A := loc * nat * list type; fic_Prop '(base, i, tys) := (base ◁ₗ array value_ly (<[i := place l]> tys))%I; |}.
  Lemma find_in_context_arr_place l T :
    find_in_context (FindArrPlace l) T :- pattern: base i tys, base ◁ₗ array value_ly (<[i := place l]> tys);
    return T (base, i, tys).
  Proof. iDestruct 1 as (base i tys) "[Hl HT]". iExists (base, i, tys). iFrame. Qed.
  Definition find_in_context_arr_place_inst := [instance find_in_context_arr_place with FICSyntactic].
  Global Existing Instance find_in_context_arr_place_inst | 1.

  (** [p + n] for a pointer [p] to a field taken out of its array: the
      field goes back into the array, and the result is an [array_ptr]. *)
  Lemma type_bin_op_offset_elem l ty it v n T :
    find_in_context (FindArrPlace l) (λ '(base, i, tys),
      ⌜l = base offset{value_ly}ₗ i⌝ ∗ ⌜(i < length tys)%nat⌝ ∗ ⌜0 ≤ i + n ≤ length tys⌝ ∗
      (base ◁ₗ array value_ly (<[i := ty]> tys) -∗
       T (val_of_loc (base offset{value_ly}ₗ (i + n)))
         ((base offset{value_ly}ₗ (i + n)) @ &own (array_ptr value_ly base (i + n) (length tys)))))
    ⊢ typed_bin_op v (v ◁ᵥ n @ int it) l (l ◁ₗ ty) (PtrOffsetOp value_ly) (IntOp it) PtrOp T.
  Proof.
    iIntros "HT Hv Hl". iDestruct "HT" as ([[base i] tys]) "[Harr [%El [%Hi [%Hn HT]]]]". subst l.
    iDestruct (array_put_type with "Hl Harr") as "Harr". rw list_insert_insert_eq.
    iEval (rw !/(ty_own (array _ _))/=) in "Harr". iDestruct "Harr" as "(%Hly & #Hb & Hall)".
    iApply (type_bin_op_offset_array_ptr (base offset{value_ly}ₗ i) Own value_ly it v n i (length tys) base
              with "[HT Hall] Hv []").
    - iSplit; [iPureIntro; by apply: layout_wf_mod|]. iSplit; [iPureIntro; lia|]. iIntros "_". iApply "HT".
      iEval (rw !/(ty_own (array _ _))/=). rw ?length_insert. by iFrame "∗#%".
    - rw !/(ty_own (array_ptr _ _ _ _))/=. iSplit; [done|]. iSplit.
      { iPureIntro. exact: value_ly_has_layout_offset. }
      iSplit; [iPureIntro; lia|]. rw ?length_insert. done.
  Qed.
  Definition type_bin_op_offset_elem_inst := [instance type_bin_op_offset_elem].
  Global Existing Instance type_bin_op_offset_elem_inst | 90.
End elem.

(** ** Side conditions of CLOSUREREC *)
Lemma crec_tys_fv' `{!typeG Σ} L cs k fvs j nv last i w :
  k = (3 * length cs - 1)%nat → i = (3 * length cs - 1 + j)%nat → (j < nv)%nat → fvs !! j = Some w →
  <[i := (w @ vmword L)%I]> (crec_tys L cs k fvs j nv last) = crec_tys L cs k fvs (S j) nv last.
Proof. move=> ->. exact: crec_tys_fv. Qed.

Lemma lbl_at_val prog p k idx y :
  prog !! idx = Some y → 0 ≤ p → idx = (Z.to_nat p + k)%nat → lbl_at prog p k = p + y.
Proof.
  move=> Hy Hp Ei. rw /lbl_at. have -> : Z.to_nat (p + Z.of_nat k) = idx by lia.
  by rw list_lookup_total_alt Hy.
Qed.

Ltac vm_lens := rw ?length_app ?length_drop ?length_fmap ?length_take ?length_fmap ?length_seq ?length_lbls_at ?length_replicate /=.

(** [0 ≤ p + y ≤ length prog] for the label [p + pc[j]] read at [idx]. *)
Ltac vm_lbl_bound :=
  match goal with
  | H : ∀ j : nat, (j < ?n)%nat → 0 ≤ lbl_at ?prog ?p j ≤ _, Hy : ?prog !! ?idx = Some ?y |- _ =>
      have := H (idx - Z.to_nat p)%nat ltac:(lia);
      rw (lbl_at_val prog p (idx - Z.to_nat p)%nat idx y Hy ltac:(lia) ltac:(lia)); lia
  end.

(** The code pointer [(value)(pc + pc[k])] as the word [WCode (lbl_at prog pc k)]. *)
Ltac vm_code_le :=
  move=> ?; apply: intptr_code_le;
  [ simpl; f_equal; symmetry; (eapply lbl_at_val; [eassumption|lia|lia])
  | simpl; first [vm_lbl_bound | (match goal with Hb : ∀ j : nat, _ → 0 ≤ lbl_at _ _ j ≤ _ |- _ => eapply Hb; lia end)] ].

Ltac vm_lbls_lookup :=
  first [ (rw list_lookup_fmap lbls_at_lookup; [reflexivity|lia])
        | (rw !list_lookup_fmap lookup_seq_lt; [reflexivity|lia]) ].

(** A step of the copy loop of the type vector. *)
Ltac vm_crec_types_step :=
  rw ?fmap_take;
  match goal with
  | |- tys_le (<[?j := ?t]> (blk_tys ?L ?pre (take ?k ?ws) ?m1)) (blk_tys ?L ?pre (take ?k' ?ws) ?m2) =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : m1 = S m2) by (vm_lens; lia); rw E1;
      (tryif constr_eq k' (k + 1)%nat then idtac
       else (let E2 := fresh "E" in assert (E2 : k' = (k + 1)%nat) by lia; rw E2));
      apply: tys_le_blk_step; [simpl; lia | vm_lbls_lookup | vm_code_le]
  end.

Ltac vm_lookup_arith_fix :=
  match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
    let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end.

Ltac vm_shiftl :=
  repeat match goal with |- context [Z.shiftl ?a ?n] => rw (Z.shiftl_mul_pow2 a n ltac:(lia)) end.

(** The word [rec_word n cs a] of field [a] of the functions, entailed by
    the type written there by the C. *)
Ltac vm_rec_word :=
  rw /rec_word;
  match goal with |- context [(?a mod 3)%nat] =>
    let q := fresh "q" in let Eq := fresh "Eq" in let E := fresh "E" in
    remember (a / 3)%nat as q eqn:Eq;
    first [ assert (E : (a mod 3 = 0)%nat) by lia
          | assert (E : (a mod 3 = 1)%nat) by lia
          | assert (E : (a mod 3 = 2)%nat) by lia ];
    rw E; simpl
  end;
  first [ (move=> ?; apply: int_vmword_le; vm_shiftl; rw ?length_lbls_at; unfold infix_hdr; lia)
        | (rw lbls_at_lookup_total; [vm_code_le | lia]) ].

(** The fields of the functions written since the loop invariant. *)
Ltac vm_crec_chain :=
  match goal with
  | |- tys_le (crec_tys ?L ?cs ?K1 ?f ?j1 ?nv ?l) (crec_tys ?L ?cs ?K2 ?f ?j2 ?nv ?l) =>
      apply: tys_le_eq; f_equal; lia
  | |- tys_le (<[?i := ?t]> ?X) (crec_tys ?L ?cs ?K ?f ?j ?nv ?l) =>
      let E := fresh "E" in
      assert (E : K = S (K - 1)) by (vm_lens; lia); rw E; clear E;
      eapply crec_tys_fun_le;
      [ lia | vm_lens; lia | apply: rec_funs_lookup; vm_lens; lia | vm_rec_word | vm_crec_chain ]
  end.

(** The stacks of the callees of CLOSUREREC after its pushes. *)
Global Instance simpl_and_push_cons_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (length stk) - 1)%nat = (c - S (length ws))%nat) (∃ w, ws = w :: stk).
Proof. split => -[w ->] /=. lia. Qed.
Global Instance simpl_and_push_same_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - length stk - 1)%nat = (c - S (length ws))%nat) (ws = stk).
Proof. split => -> /=. lia. Qed.

(** The stack of [rocq_pop_frame] (vm_state.h) after [sp += n] (GRAB,
    GRABREC): the stack [ws] whose free slots end at the new [sp] is
    [drop n stk]. *)
Global Instance simpl_and_drop_stack (c n : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - length ws)%nat = (c - length stk + n)%nat)
    (ws = drop n stk ∧ (n ≤ length stk)%nat ∧ (length stk ≤ c)%nat).
Proof. split => -[-> [? ?]]. rw length_drop. lia. Qed.
Global Instance simpl_and_drop_stack2 (c n1 n2 : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - length ws)%nat = (c - length stk + n1 + n2)%nat)
    (ws = drop (n1 + n2) stk ∧ (n1 + n2 ≤ length stk)%nat ∧ (length stk ≤ c)%nat).
Proof. split => -[-> [? ?]]. rw length_drop. lia. Qed.

(** The label bounds of a callee from those of [step_CLOSUREREC]. *)
Ltac closurerec_label_bounds_lia :=
  match goal with
  | H : ∀ j : nat, _ → (0 ≤ lbl_at ?prog ?p1 j ≤ _) ∧ (0 ≤ lbl_at ?prog ?p2 j ≤ _)
    |- context [lbl_at ?prog ?q ?jj] =>
      let Hj := fresh "Hj" in let E := fresh "E" in
      have Hj := H jj ltac:(lia);
      first [ constr_eq q p1; lia | constr_eq q p2; lia
            | assert (E : q = p1) by lia; rw E; lia | assert (E : q = p2) by lia; rw E; lia ]
  end.

Ltac vm_crec_prem :=
  first [ reflexivity | eassumption
        | (apply: operand_lookup; [lia | first [eassumption | vm_lookup_arith_fix]])
        | (rw bool_decide_true; [reflexivity|lia]) | (rw bool_decide_false; [reflexivity|lia])
        | (vm_lens; lia)
        | (repeat f_equal; lia) ].

(** The postcondition of [step_CLOSUREREC]. *)
Ltac vm_crec_post :=
  vm_refine_context; repeat case_bool_decide; try (exfalso; lia);
  eexists; split;
  [ apply: rtc_once; split; [simpl|reflexivity];
    match goal with H : collect _ _ _ |- _ =>
      apply: (collect_roots_sub _ _ _ _ H); move=> ?; set_solver end
  | move=> ?; eapply handler_closurerec'; vm_crec_prem ].

Ltac vm_addr_layout := apply: addr_of_has_layout; eassumption.

Ltac closurerec_side :=
  vm_compare_to_inequalities;
  first [ vm_addr_layout
        | (apply: tys_le_eq; rw /blk_tys /=; reflexivity)
        | vm_crec_post
        | closurerec_label_bounds_lia
        | (apply: crec_tys_full; vm_lens; lia)
        | (match goal with |- stack_le _ (stack_tys ?L (drop ?j ?s)) (stack_tys ?L (drop (?j + 1) ?s)) =>
             rw -drop_drop; apply: stack_tys_drop_le; vm_lens; lia end)
        | (apply: tys_le_eq; vm_acc_norm;
           match goal with |- <[_ := _]> (crec_tys _ _ _ _ ?j0 _ _) = crec_tys _ _ _ _ ?j' _ _ =>
             let E := fresh "E" in assert (E : j' = S j0) by lia; rw E end;
           apply: crec_tys_fv'; [vm_lens; lia | vm_lens; lia | lia | first [eassumption | vm_lookup_arith_fix]])
        | vm_crec_chain
        | (f_equal; lia)
        | (match goal with |- stack_le _ (stack_tys ?L (drop ?j ?s)) (stack_tys ?L (drop ?k ?s)) =>
             let E := fresh "E" in assert (E : j = k) by lia; rw E; split; [done | move=> *; by left] end)
        | (f_equal; try reflexivity; lia)
        | (vm_shiftl; vm_bounds_lia)
        | vm_lbl_bound
        | (vm_lens; lia)
        | (rw /lbls_at; f_equal; f_equal; rw take_ge; [done | vm_lens; lia])
        | (f_equal; rw take_ge; [done | vm_lens; lia])
        | (apply: crec_tys_init; vm_lens; lia)
        | vm_crec_types_step ].
