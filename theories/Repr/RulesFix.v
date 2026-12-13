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
Ltac vm_ptr_bound :=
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
Ltac vm_accu_side :=
  vm_compares; vm_refine_all;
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
Ltac vm_offset_handler :=
  (try move=> ?);
  first [ apply: handler_offsetclosure | apply: handler_pushoffsetclosure ];
  [ apply: operand_lookup; [lia|eassumption] | done | eassumption | lia | lia | lia ].

(** [vm_blk_step2] for a loop index that is not the copied length (the
    accumulator of GRABREC copies from field 3 with [i] from 3). *)
Ltac vm_blk_entry_sz :=
  vm_compares;
  match goal with |- context [replicate (Z.to_nat ?sz) _] =>
    let E := fresh "E" in assert (E : Z.to_nat sz = S (S (S (Z.to_nat sz - 3)))) by lia; rw E end;
  vm_blk_entry.

Ltac vm_blk_step3 :=
  vm_acc_norm; apply: tys_le_eq;
  match goal with
  | |- <[?i := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?j ?s) ?m1) = blk_tys ?L ?pre (take ?j' ?s) ?m2 =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E2 : m1 = S m2) by (unfold stack_free in *; lia);
      assert (E1 : j' = (j + 1)%nat) by (unfold stack_free in *; lia); rw E2 E1;
      apply: blk_tys_copy; [vm_lookup|rw /= ?length_fmap; lia]
  end.

(** The return frame below the popped arguments: [drop n s = WRet c :: e ::
    WInt x :: drop (n + 3) s]. *)
Ltac vm_ret_eq :=
  vm_refine_all;
  match goal with
  | Hd : drop ?n ?s = _ :: _ :: _ :: ?r |- drop ?n' ?s = _ =>
      let E := fresh "E" in let Hr := fresh "Hr" in
      (tryif constr_eq n n' then idtac else (assert (E : n' = n) by lia; rw E));
      assert (Hr : drop (n + 3) s = r) by (rw -drop_drop Hd; done);
      rw Hd; rw ?Hr; first [reflexivity | repeat f_equal; lia]
  end.
