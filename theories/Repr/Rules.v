(** * Lithium rules for the VM types of [Repr/Types.v] *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** Lithium tactic: the heap block [h !! b], read off a hypothesis
    [h !! b = Some blk] or [h !! b = None] of the context. *)
Definition vm_find_block {Σ} (h : gmap blk block) (b : blk) (T : option block → iProp Σ) : iProp Σ :=
  T (h !! b).
Arguments vm_find_block : simpl never.
Global Typeclasses Opaque vm_find_block.

Lemma vm_find_block_tac {Σ} Δ M h b ob (T : option block → iProp Σ) :
  h !! b = ob → LiEntailsShelved Δ M (T ob) → LiEntails Δ M (li_tactic (vm_find_block h b) T).
Proof. rw /LiEntails /LiEntailsShelved /li_tactic /vm_find_block => -> //. Qed.

Ltac vm_find_block_solve :=
  lazymatch goal with
  | |- delete ?b ?h !! ?b = _ => exact: lookup_delete_eq
  | |- delete ?b' ?h !! ?b = _ =>
      rw lookup_delete_ne; [vm_find_block_solve|done]
  | |- ?h !! ?b = _ =>
      match goal with H : h !! b = _ |- _ => exact H end
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (vm_find_block _ _) _)) =>
  eapply vm_find_block_tac; [vm_find_block_solve|shelve] : li_entails.

Section rules.
  Context `{!typeG Σ}.

  (** Indexing from an interior array pointer: [sp[i]], [pc[i]]. Without
      this rule RefinedC first takes the pointed-to element out of the array
      ([simplify_hyp_array_ptr]), after which the index arithmetic is stuck. *)
  Lemma type_place_offset_array_ptr l β ly it v tyv base idx (len : nat) K T:
    (v ◁ᵥ tyv -∗ ∃ i, v ◁ᵥ i @ int it ∗ ⌜layout_wf ly⌝ ∗ ⌜0 ≤ idx + i ≤ len⌝ ∗
       typed_place K (base offset{ly}ₗ (idx + i)) β (array_ptr ly base (idx + i) len)
         (λ l2 β2 ty2 typ R, T l2 β2 ty2 (λ _, array_ptr ly base idx len)
             (λ ty', (base offset{ly}ₗ (idx + i)) ◁ₗ{β} typ ty' ∗ R ty')))
    ⊢ typed_place (BinOpPCtx (PtrOffsetOp ly) (IntOp it) v tyv :: K) l β (array_ptr ly base idx len) T.
  Proof.
    iIntros "HT" (Φ) "Hl HΦ" => /=. iIntros "Hv".
    iDestruct ("HT" with "Hv") as (i) "(Hi & %Hwf & %Hrange & HT)".
    unfold int; simpl_type. iDestruct "Hi" as %Hi.
    rw !/(ty_own (array_ptr _ _ _ _))/=.
    iDestruct "Hl" as "(-> & %Hlay & %Hidx & #Hb)".
    iApply wp_ptr_offset => //; [by apply val_to_of_loc | | ].
    { iApply (loc_in_bounds_offset with "Hb"); simpl; unfold addr in *; [done|..].
      all: have H1 : 0 ≤ ly_size ly * (idx + i) by apply Z.mul_nonneg_nonneg; lia.
      all: have H2 : ly_size ly * (idx + i) ≤ ly_size ly * len
             by apply Z.mul_le_mono_nonneg_l; lia.
      all: rw Z.mul_add_distr_l in H1 H2; rw ?Nat2Z.inj_mul; lia. }
    rw offset_loc_offset_loc.
    iIntros "!#". iExists _. iSplit => //.
    iApply ("HT" with "[]").
    { rw !/(ty_own (array_ptr _ _ _ _))/=. iSplit; [done|]. iSplit.
      - iPureIntro. rw -offset_loc_offset_loc. by apply has_layout_loc_offset_loc.
      - iFrame "Hb". iPureIntro. lia. }
    iIntros (l2 β2 ty2 typ R) "Hl2 Hc HT". iApply ("HΦ" with "Hl2 [Hc] HT").
    iIntros (ty') "Hl3". iMod ("Hc" with "Hl3") as "[$ $]". iModIntro.
    rw !/(ty_own (array_ptr _ _ _ _))/=. iFrame "Hb". iPureIntro. done.
  Qed.
  Definition type_place_offset_array_ptr_inst := [instance type_place_offset_array_ptr].
  Global Existing Instance type_place_offset_array_ptr_inst | 50.

  (** [vmword]s are matched by equality of the word and of the layout:
      there is deliberately no rule changing the layout of a [vmword] (see
      the rooting discipline in [Types.v]). *)
  Lemma subsume_vmword_place A M l β w1 L1 (w2 : A → word) (L2 : A → vmlay) T :
    (∃ x, ⌜w1 = w2 x⌝ ∗ ⌜L1 = L2 x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} w1 @ vmword L1) M (λ x, l ◁ₗ{β} (w2 x) @ vmword (L2 x)) T.
  Proof. iIntros "(%x & -> & -> & HT) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_vmword_place_inst := [instance subsume_vmword_place].
  Global Existing Instance subsume_vmword_place_inst.

  Lemma subsume_vmword_val A M v w1 L1 (w2 : A → word) (L2 : A → vmlay) T :
    (∃ x, ⌜w1 = w2 x⌝ ∗ ⌜L1 = L2 x⌝ ∗ T x)
    ⊢ subsume (v ◁ᵥ w1 @ vmword L1) M (λ x, v ◁ᵥ (w2 x) @ vmword (L2 x)) T.
  Proof. iIntros "(%x & -> & -> & HT) Hv !>". iExists x. iFrame. Qed.
  Definition subsume_vmword_val_inst := [instance subsume_vmword_val].
  Global Existing Instance subsume_vmword_val_inst.

  (** [stkptr] is unfolded as soon as [sp] is dereferenced... *)
  Lemma simplify_hyp_stkptr l β L ws M T :
    (l ◁ₗ{β} array_ptr value_ly (vl_stk L) (stack_free L ws) (vl_cap L) -∗ ‖M‖ T)
    ⊢ simplify_hyp (l ◁ₗ{β} stkptr L ws) M T.
  Proof. iIntros "HT Hl". by iApply "HT". Qed.
  Definition simplify_hyp_stkptr_inst := [instance simplify_hyp_stkptr with 40%N].
  Global Existing Instance simplify_hyp_stkptr_inst.

  Lemma simplify_goal_stkptr l β L ws M T :
    (l ◁ₗ{β} array_ptr value_ly (vl_stk L) (stack_free L ws) (vl_cap L) ∗ T)
    ⊢ simplify_goal M (l ◁ₗ{β} stkptr L ws) T.
  Proof. iIntros "[$ $]". done. Qed.
  Definition simplify_goal_stkptr_inst := [instance simplify_goal_stkptr with 40%N].
  Global Existing Instance simplify_goal_stkptr_inst.

  Lemma type_bin_op_offset_stkptr (l : loc) β L ws it v i T:
    typed_bin_op v (v ◁ᵥ i @ int it) l (l ◁ₗ{β} array_ptr value_ly (vl_stk L) (stack_free L ws) (vl_cap L))
      (PtrOffsetOp value_ly) (IntOp it) PtrOp T
    ⊢ typed_bin_op v (v ◁ᵥ i @ int it) l (l ◁ₗ{β} stkptr L ws) (PtrOffsetOp value_ly) (IntOp it) PtrOp T.
  Proof. done. Qed.
  Definition type_bin_op_offset_stkptr_inst := [instance type_bin_op_offset_stkptr].
  Global Existing Instance type_bin_op_offset_stkptr_inst.

  Lemma type_bin_op_neg_offset_stkptr (l : loc) β L ws it v i T:
    typed_bin_op v (v ◁ᵥ i @ int it) l (l ◁ₗ{β} array_ptr value_ly (vl_stk L) (stack_free L ws) (vl_cap L))
      (PtrNegOffsetOp value_ly) (IntOp it) PtrOp T
    ⊢ typed_bin_op v (v ◁ᵥ i @ int it) l (l ◁ₗ{β} stkptr L ws) (PtrNegOffsetOp value_ly) (IntOp it) PtrOp T.
  Proof. done. Qed.
  Definition type_bin_op_neg_offset_stkptr_inst := [instance type_bin_op_neg_offset_stkptr].
  Global Existing Instance type_bin_op_neg_offset_stkptr_inst.

  (** ... and matched by unification when it is not. *)
  Lemma subsume_stkptr A M l β L1 ws1 (L2 : A → vmlay) ws2 T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜ws1 = ws2 x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} stkptr L1 ws1) M (λ x, l ◁ₗ{β} stkptr (L2 x) (ws2 x)) T.
  Proof. iIntros "(%x & -> & -> & HT) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_stkptr_inst := [instance subsume_stkptr].
  Global Existing Instance subsume_stkptr_inst.

  Lemma subsume_array_ptr_stkptr A M l β ly base idx len (L2 : A → vmlay) ws2 T :
    (∃ x, ⌜ly = value_ly⌝ ∗ ⌜base = vl_stk (L2 x)⌝ ∗ ⌜idx = stack_free (L2 x) (ws2 x)⌝ ∗
       ⌜len = vl_cap (L2 x)⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} array_ptr ly base idx len) M (λ x, l ◁ₗ{β} stkptr (L2 x) (ws2 x)) T.
  Proof. iIntros "(%x & -> & -> & -> & -> & HT) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_array_ptr_stkptr_inst := [instance subsume_array_ptr_stkptr].
  Global Existing Instance subsume_array_ptr_stkptr_inst.

  (** A block header proves that the block's allocation is alive. *)
  Lemma block_hdr_alive l n t : block_hdr l n t -∗ alloc_alive_loc l.
  Proof.
    rw /block_hdr. iIntros "(%col & Hl)".
    iDestruct (alloc_alive_alive with "[] Hl") as "Ha"; [done|].
    by iApply (alloc_alive_loc_mono with "Ha").
  Qed.

  (** The heap of a layout, found by the layout. *)
  Definition FindHeap (L : vmlay) := {| fic_A := gmap blk block; fic_Prop h := heap_own L h; |}.
  Lemma find_in_context_heap L T :
    find_in_context (FindHeap L) T :- pattern: h, heap_own L h; return T h.
  Proof. iDestruct 1 as (h) "[Hh HT]". iExists h. iFrame. Qed.
  Definition find_in_context_heap_inst := [instance find_in_context_heap with FICSyntactic].
  Global Existing Instance find_in_context_heap_inst | 1.

  (** [(value* )v] for a [v] that points to a block. The int-to-pointer cast
      needs the allocation to be alive. A block of the heap is taken out of
      [heap_own] (its header gives liveness; [subsume_heap_own_delete] puts
      it back); a block that is not in the heap (a fresh one, or one taken
      out already) must have its header in the context. *)
  Lemma type_cast_vmword_ptr v L b T :
    (⌜b ∈ dom (vl_addr L)⌝ -∗
     find_in_context (FindHeap L) (λ h,
       li_tactic (vm_find_block h b) (λ ob,
         match ob with
         | Some blk =>
             heap_own L (delete b h) -∗
             block_hdr (addr_of L b) (length blk.(blk_fields)) blk.(blk_tag) -∗
             (addr_of L b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L) -∗
             T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b)))
         | None =>
             heap_own L h -∗
             ((∃ n t, block_hdr (addr_of L b) n t) ∗ True) ∧
             T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b)))
         end)))
    ⊢ typed_un_op v (v ◁ᵥ (WPtr b) @ vmword L) (CastOp PtrOp) (IntOp i64) T.
  Proof.
    iIntros "HT Hv". unfold vmword; simpl_type. iDestruct "Hv" as (Hb) "Hv".
    iDestruct ("HT" with "[//]") as (h) "[Hh HT]". iRevert "HT".
    rw /li_tactic /vm_find_block. case Hlk: (h !! b) => [blk|]; iIntros "HT".
    - unfold heap_own, block_own.
      iDestruct (big_sepM_delete with "Hh") as "[[_ [Hhdr Harr]] Hh]"; first done.
      iApply (type_cast_intptr_ptr with "[-Hv] Hv"). iSplit.
      + iSplitL; [by iApply block_hdr_alive|done].
      + iApply ("HT" with "Hh Hhdr Harr").
    - iDestruct ("HT" with "Hh") as "HT".
      iApply (type_cast_intptr_ptr with "[HT] Hv"). iSplit.
      + iDestruct "HT" as "[[[%n [%t Hh]] _] _]".
        iSplitL; [by iApply block_hdr_alive|done].
      + iDestruct "HT" as "[_ $]".
  Qed.
  Definition type_cast_vmword_ptr_inst := [instance type_cast_vmword_ptr].
  Global Existing Instance type_cast_vmword_ptr_inst.

  (** Putting a block taken out by [type_cast_vmword_ptr] back into the heap. *)
  Lemma subsume_heap_own_delete A M L1 h1 b (L2 : A → vmlay) h2 T :
    li_tactic (vm_find_block h1 b) (λ ob,
      match ob with
      | Some blk =>
          ⌜b ∈ dom (vl_addr L1)⌝ ∗
          block_hdr (addr_of L1 b) (length blk.(blk_fields)) blk.(blk_tag) ∗
          (addr_of L1 b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L1) ∗
          subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (h2 x)) T
      | None => False
      end)
    ⊢ subsume (heap_own L1 (delete b h1)) M (λ x : A, heap_own (L2 x) (h2 x)) T.
  Proof.
    rw /li_tactic /vm_find_block. case Hlk: (h1 !! b) => [blk|]; [|by iIntros "[]"].
    iIntros "(% & Hhdr & Harr & Hsub) Hh". iApply "Hsub".
    unfold heap_own, block_own. iApply (big_sepM_delete _ h1 b blk); first done. by iFrame.
  Qed.
  Definition subsume_heap_own_delete_inst := [instance subsume_heap_own_delete].
  Global Existing Instance subsume_heap_own_delete_inst | 3.

  (** ** Code pointers and return addresses *)

  (** The bytecode array is alive (it is not empty). *)
  Lemma code_alive L l :
    (0 < length (vl_prog L))%nat → l.1 = (vl_code L).1 →
    vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗ alloc_alive_loc l.
  Proof.
    move=> Hlen Hl. rw !/(ty_own (array _ _))/=. iIntros "(_ & _ & Harr)".
    have [n Hn] : is_Some (vl_prog L !! 0%nat) by apply lookup_lt_is_Some_2.
    iDestruct (big_sepL_lookup _ _ 0%nat with "Harr") as "H0".
    { by rw list_lookup_fmap Hn. }
    iDestruct (ty_deref _ (IntOp i32) MCNone with "H0") as (v0) "[Hm Hv0]"; [done|].
    iDestruct (ty_size_eq _ (IntOp i32) MCNone with "Hv0") as %Hsz; [done|].
    iDestruct (heap_mapsto_alive with "Hm") as "Ha". { rw Hsz. done. }
    iApply (alloc_alive_loc_mono with "Ha"). by rw Hl.
  Qed.

  Lemma code_array_ptr L c :
    0 ≤ c ≤ length (vl_prog L) →
    vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗
    vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) ∗
    (vl_code L offset{code_ly}ₗ c) ◁ₗ array_ptr code_ly (vl_code L) c (length (vl_prog L)).
  Proof.
    move=> Hc. rw !/(ty_own (array _ _))/=. iIntros "(%Hlay & #Hb & Harr)".
    iSplitL "Harr"; [iSplit; [done|]; by iFrame "Hb"|].
    rw !/(ty_own (array_ptr _ _ _ _))/=. iSplit; [done|]. iSplit.
    { iPureIntro. apply: has_layout_loc_offset_loc => //. by exists 1%nat. }
    iSplit; [done|]. rw length_fmap. iApply (loc_in_bounds_shorten with "Hb"). by rw /mk_array_layout /ly_mult.
  Qed.

  (** [(code_t)v] for a code pointer [v] (the C reads [Code_val] as an
      integer, see c/DISCREPANCIES.md). *)
  Lemma type_cast_vmword_code v L c T :
    (⌜0 ≤ c ≤ length (vl_prog L)⌝ -∗
     vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) ∗ ⌜(0 < length (vl_prog L))%nat⌝ ∗
     (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗
       T (val_of_loc (vl_code L offset{code_ly}ₗ c))
         ((vl_code L offset{code_ly}ₗ c) @ frac_ptr Own (array_ptr code_ly (vl_code L) c (length (vl_prog L))))))
    ⊢ typed_un_op v (v ◁ᵥ (WCode c) @ vmword L) (CastOp PtrOp) (IntOp i64) T.
  Proof.
    iIntros "HT Hv". unfold vmword; simpl_type. iDestruct "Hv" as (Hc) "Hv".
    iDestruct ("HT" with "[//]") as "(Harr & %Hlen & HT)".
    unfold intptr; simpl_type. iDestruct "Hv" as (aid Haid Hv Hprov) "#Hlib".
    iIntros (Φ) "HΦ".
    have Hl : (vl_code L offset{code_ly}ₗ c) = (ProvAlloc (Some aid), (vl_code L offset{code_ly}ₗ c).2).
    { by apply injective_projections. }
    iApply (wp_cast_int_ptr_alive _ _ _ _ _ _ Hv Hprov Hl with "Hlib"). iSplit.
    - iApply (code_alive with "Harr"); done.
    - iNext. iDestruct (code_array_ptr L c with "Harr") as "[Harr Hp]"; [done|].
      iApply ("HΦ" with "[Hp] [HT Harr]"); [|by iApply "HT"].
      unfold frac_ptr; simpl_type. by iFrame.
  Qed.
  Definition type_cast_vmword_code_inst := [instance type_cast_vmword_code].
  Global Existing Instance type_cast_vmword_code_inst.

  (** [(value)p] for a pointer into the bytecode. *)
  Lemma type_cast_code_ptr_int (p : loc) β L idx it T :
    (⌜0 ≤ idx ≤ length (vl_prog L)⌝ -∗
      vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) ∗ ⌜(0 < length (vl_prog L))%nat⌝ ∗
      ⌜(vl_code L offset{code_ly}ₗ idx).2 ∈ it⌝ ∗
      (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗
       p ◁ₗ{β} array_ptr code_ly (vl_code L) idx (length (vl_prog L)) -∗
       ∀ v, T v ((vl_code L offset{code_ly}ₗ idx) @ intptr it)))
    ⊢ typed_un_op p (p ◁ₗ{β} array_ptr code_ly (vl_code L) idx (length (vl_prog L))) (CastOp (IntOp it)) PtrOp T.
  Proof.
    iIntros "HT Hp". iEval (rw /ty_own/=) in "Hp". iDestruct "Hp" as "(-> & %Hlay & %Hidx & #Hb)".
    iDestruct ("HT" with "[//]") as "(Harr & %Hlen & %Hit & HT)".
    iIntros (Φ) "HΦ".
    iAssert (loc_in_bounds (vl_code L offset{code_ly}ₗ idx) 0) as "#Hlib".
    { have Hsz : ly_size code_ly = 4%nat by done.
      iApply (loc_in_bounds_offset with "Hb"); rw /offset_loc /shift_loc /= ?Hsz; [done|unfold addr in *; lia|].
      have -> : ly_size (mk_array_layout code_ly (length (vl_prog L))) = (4 * length (vl_prog L))%nat by done.
      unfold addr in *. lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hlib") as %[aid Haid].
    have [v' Hv'] := val_of_Z_is_Some (Some aid) it _ Hit.
    iApply (wp_cast_ptr_int _ _ _ _ _ _ (val_to_of_loc _) Haid Hv'). iSplit.
    - iApply (code_alive with "Harr"); done.
    - iNext. iApply ("HΦ" $! _ ((vl_code L offset{code_ly}ₗ idx) @ intptr it)%I with "[] [HT Harr]").
      + unfold intptr; simpl_type. iExists aid. iSplit; [done|]. iSplit.
        { iPureIntro. by apply: val_to_of_Z. }
        iSplit; [iPureIntro; by apply: val_of_Z_to_prov|done].
      + iApply ("HT" with "Harr [] "). rw !/(ty_own (array_ptr _ _ _ _))/=. by iFrame "Hb".
  Qed.
  Definition type_cast_code_ptr_int_inst := [instance type_cast_code_ptr_int].
  Global Existing Instance type_cast_code_ptr_int_inst | 0.

  (** A pointer into the bytecode stored as an integer is a code pointer. *)
  Lemma subsume_intptr_vmword_code_place A M l β p (L : A → vmlay) (c : A → Z) T :
    (∃ x, ⌜p = vl_code (L x) offset{code_ly}ₗ c x⌝ ∗ ⌜0 ≤ c x ≤ length (vl_prog (L x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} p @ intptr i64) M (λ x, l ◁ₗ{β} (WCode (c x)) @ vmword (L x)) T.
  Proof.
    iIntros "(%x & -> & % & HT) Hl !>". iExists x. iFrame "HT".
    rw /ty_own/=. iDestruct "Hl" as (v aid ? ? ? ?) "[#Hlib Hl]".
    iExists v. iFrame. iSplit; [done|]. iSplit; [done|]. iExists aid. by iFrame "Hlib".
  Qed.
  Definition subsume_intptr_vmword_code_place_inst := [instance subsume_intptr_vmword_code_place].
  Global Existing Instance subsume_intptr_vmword_code_place_inst.

  Lemma subsume_intptr_vmword_code_val A M v p (L : A → vmlay) (c : A → Z) T :
    (∃ x, ⌜p = vl_code (L x) offset{code_ly}ₗ c x⌝ ∗ ⌜0 ≤ c x ≤ length (vl_prog (L x))⌝ ∗ T x)
    ⊢ subsume (v ◁ᵥ p @ intptr i64) M (λ x, v ◁ᵥ (WCode (c x)) @ vmword (L x)) T.
  Proof.
    iIntros "(%x & -> & % & HT) Hv !>". iExists x. iFrame "HT".
    unfold vmword; simpl_type. by iFrame.
  Qed.
  Definition subsume_intptr_vmword_code_val_inst := [instance subsume_intptr_vmword_code_val].
  Global Existing Instance subsume_intptr_vmword_code_val_inst.

  (** Integers stored as tagged integers or as return addresses. *)
  Lemma subsume_int_vmword_int_place A M l β (n : Z) (L : A → vmlay) (m : A → Z) T :
    (∃ x, ⌜(n = 2 * m x + 1)%Z⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} n @ int i64) M (λ x, l ◁ₗ{β} (WInt (m x)) @ vmword (L x)) T.
  Proof.
    iIntros "(%x & -> & HT) Hl !>". iExists x. iFrame "HT".
    rw /ty_own/=. iDestruct "Hl" as (v ? ?) "Hl". iExists v. by iFrame.
  Qed.
  Definition subsume_int_vmword_int_place_inst := [instance subsume_int_vmword_int_place].
  Global Existing Instance subsume_int_vmword_int_place_inst.

  Lemma subsume_int_vmword_int_val A M v (n : Z) (L : A → vmlay) (m : A → Z) T :
    (∃ x, ⌜(n = 2 * m x + 1)%Z⌝ ∗ T x)
    ⊢ subsume (v ◁ᵥ n @ int i64) M (λ x, v ◁ᵥ (WInt (m x)) @ vmword (L x)) T.
  Proof. iIntros "(%x & -> & HT) Hv !>". iExists x. iFrame "HT". by rw vmword_int_val. Qed.
  Definition subsume_int_vmword_int_val_inst := [instance subsume_int_vmword_int_val].
  Global Existing Instance subsume_int_vmword_int_val_inst.

  Lemma subsume_int_vmword_ret_place A M l β (n : Z) (L : A → vmlay) (c : A → Z) T :
    (∃ x, ⌜(n = (vl_code (L x) offset{code_ly}ₗ c x).2 + 1)%Z⌝ ∗ ⌜0 ≤ c x ≤ length (vl_prog (L x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} n @ int i64) M (λ x, l ◁ₗ{β} (WRet (c x)) @ vmword (L x)) T.
  Proof.
    iIntros "(%x & -> & % & HT) Hl !>". iExists x. iFrame "HT".
    rw /ty_own/=. iDestruct "Hl" as (v ? ?) "Hl". iExists v. by iFrame.
  Qed.
  Definition subsume_int_vmword_ret_place_inst := [instance subsume_int_vmword_ret_place].
  Global Existing Instance subsume_int_vmword_ret_place_inst.

  (** [LoadRA(p)] = [copy_alloc_id((value)p - 1, pc)]: the integer part. *)
  Lemma type_sub_vmword_ret v1 v2 L c n T :
    (⌜0 ≤ c ≤ length (vl_prog L)⌝ -∗ ⌜n = 1⌝ ∗ ⌜(vl_code L offset{code_ly}ₗ c).2 ∈ i64⌝ ∗
      T (i2v (vl_code L offset{code_ly}ₗ c).2 i64) ((vl_code L offset{code_ly}ₗ c).2 @ int i64))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ (WRet c) @ vmword L) v2 (v2 ◁ᵥ n @ int i64) SubOp (IntOp i64) (IntOp i64) T.
  Proof.
    iIntros "HT Hv1 Hv2". unfold vmword; simpl_type. iDestruct "Hv1" as "[%Hc %Hv1]".
    iDestruct ("HT" with "[//]") as (-> Hin) "HT".
    set a := (vl_code L offset{code_ly}ₗ c).2.
    iApply (type_arithop_int_int (a + 1) 1 (a + 1 - 1) SubOp i64 with "[HT] [] Hv2"); [done| |].
    - iIntros (? ?). rw Z.add_simpl_r. by iFrame.
    - unfold int; simpl_type. done.
  Qed.
  Definition type_sub_vmword_ret_inst := [instance type_sub_vmword_ret].
  Global Existing Instance type_sub_vmword_ret_inst.

  Lemma code_lib base (len : nat) c :
    0 ≤ c ≤ len →
    loc_in_bounds base (ly_size (mk_array_layout code_ly len)) -∗
    loc_in_bounds (base offset{code_ly}ₗ c) 0.
  Proof.
    move=> Hc. iIntros "Hb". have Hsz : ly_size code_ly = 4%nat by done.
    iApply (loc_in_bounds_offset with "Hb"); rw /offset_loc /shift_loc /= ?Hsz; [done|unfold addr in *; lia|].
    have -> : ly_size (mk_array_layout code_ly len) = (4 * len)%nat by done.
    unfold addr in *. lia.
  Qed.

  (** [LoadRA]: [copy_alloc_id] from the code pointer [pc] to an address in
      the bytecode. *)
  Lemma type_copy_aid_code v a it l β L idx T :
    (∃ c, ⌜a = (vl_code L offset{code_ly}ₗ c).2⌝ ∗ ⌜0 ≤ c ≤ length (vl_prog L)⌝ ∗
      vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) ∗ ⌜(0 < length (vl_prog L))%nat⌝ ∗
      (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗
       l ◁ₗ{β} array_ptr code_ly (vl_code L) idx (length (vl_prog L)) -∗
        T (val_of_loc (vl_code L offset{code_ly}ₗ c))
          ((vl_code L offset{code_ly}ₗ c) @ frac_ptr Own (array_ptr code_ly (vl_code L) c (length (vl_prog L))))))
    ⊢ typed_copy_alloc_id v (v ◁ᵥ a @ int it) l (l ◁ₗ{β} array_ptr code_ly (vl_code L) idx (length (vl_prog L))) (IntOp it) T.
  Proof.
    unfold int; simpl_type.
    iIntros "HT %Hv Hl" (Φ) "HΦ". iDestruct "HT" as (c -> Hc) "(Harr & %Hlen & HT)".
    iEval (rw /ty_own/=) in "Hl". iDestruct "Hl" as "(-> & %Hlay & %Hidx & #Hb)".
    have Hl1 : ((vl_code L offset{code_ly}ₗ idx).1, (vl_code L offset{code_ly}ₗ c).2) =
               vl_code L offset{code_ly}ₗ c by done.
    iApply wp_copy_alloc_id; [done|by rw val_to_of_loc| |].
    { rw Hl1. by iApply code_lib. }
    iSplit.
    - iApply (code_alive with "Harr"); done.
    - iNext. rw Hl1. iDestruct (code_array_ptr L c with "Harr") as "[Harr Hp]"; [done|].
      iApply ("HΦ" $! _ ((vl_code L offset{code_ly}ₗ c) @ frac_ptr Own
                (array_ptr code_ly (vl_code L) c (length (vl_prog L))))%I with "[Hp] [HT Harr]").
      + unfold frac_ptr; simpl_type. by iFrame.
      + iApply ("HT" with "Harr []"). rw !/(ty_own (array_ptr _ _ _ _))/=. by iFrame "Hb".
  Qed.
  Definition type_copy_aid_code_inst := [instance type_copy_aid_code].
  Global Existing Instance type_copy_aid_code_inst.

  (** Block headers: found by location, matched by equality. *)
  Definition FindBlockHdr (l : loc) := {| fic_A := iProp Σ; fic_Prop P := P; |}.
  Global Instance related_to_block_hdr A l (n t : A → Z) :
    RelatedTo (λ x : A, block_hdr l (n x) (t x)) := {| rt_fic := FindBlockHdr l |}.

  Lemma find_in_context_block_hdr l T:
    find_in_context (FindBlockHdr l) T :-
      pattern: n t, block_hdr l n t; return T (block_hdr l n t).
  Proof. iDestruct 1 as (n t) "[Hb HT]". iExists (block_hdr _ _ _). iFrame. Qed.
  Definition find_in_context_block_hdr_inst :=
    [instance find_in_context_block_hdr with FICSyntactic].
  Global Existing Instance find_in_context_block_hdr_inst | 1.

  Lemma subsume_block_hdr A M l n1 n2 t1 t2 T:
    (∃ x, ⌜n1 = n2 x⌝ ∗ ⌜t1 = t2 x⌝ ∗ T x)
    ⊢ subsume (block_hdr l n1 t1) M (λ x : A, block_hdr l (n2 x) (t2 x)) T.
  Proof. iIntros "[% [-> [-> ?]]] ? !>". iExists _. iFrame. Qed.
  Definition subsume_block_hdr_inst := [instance subsume_block_hdr].
  Global Existing Instance subsume_block_hdr_inst.

  (** Adding a freshly initialised block to the heap. *)
  Lemma heap_own_insert L h b blk :
    h !! b = None → b ∈ dom (vl_addr L) →
    heap_own L h -∗ block_own L (addr_of L b) blk -∗ heap_own L (<[b := blk]> h).
  Proof.
    iIntros (Hb Hdom) "Hh Hblk". rw /heap_own big_sepM_insert //. by iFrame.
  Qed.

  Lemma subsume_heap_own_insert A M L1 L2 h1 h2 b tag fields T:
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜h1 !! b x = None⌝ ∗ ⌜b x ∈ dom (vl_addr L1)⌝ ∗
       block_hdr (addr_of L1 (b x)) (length (fields x)) (tag x) ∗
       (addr_of L1 (b x)) ◁ₗ array value_ly ((fields x `at_type` vmword L1)%I) ∗ T x)
    ⊢ subsume (heap_own L1 h1) M
        (λ x : A, heap_own (L2 x) (<[b x := Block (tag x) (fields x)]> (h2 x))) T.
  Proof.
    iIntros "(%x & -> & -> & % & % & Hhdr & Harr & HT) Hh !>". iExists x. iFrame "HT".
    iApply (heap_own_insert with "Hh"); [done|done|]. iFrame.
  Qed.
  Definition subsume_heap_own_insert_inst := [instance subsume_heap_own_insert].
  Global Existing Instance subsume_heap_own_insert_inst | 5.
End rules.

(** Pushing on the VM stack changes the stack array at one index only. *)
Lemma stack_tys_push `{!typeG Σ} L a stk i :
  (length stk < vl_cap L)%nat → i = (vl_cap L - length stk - 1)%nat →
  list_subequiv [i] (stack_tys L stk) (stack_tys L (a :: stk)).
Proof.
  move=> Hlt -> j. rw /stack_tys /stack_free fmap_cons /=.
  have -> : (vl_cap L - length stk = S (vl_cap L - S (length stk)))%nat by lia.
  rw replicate_S_end -app_assoc /=.
  split. { rw !length_app /= !length_replicate. lia. }
  move=> /list_elem_of_singleton Hj.
  destruct (decide (j < vl_cap L - S (length stk))%nat).
  - rw !lookup_app_l ?length_replicate //.
  - rw !lookup_app_r ?length_replicate; [|lia|lia].
    destruct (j - (vl_cap L - S (length stk)))%nat eqn:?; [lia|done].
Qed.

(** Popping [ws] off the VM stack changes the stack array only at the
    indices of the popped words. *)
Lemma stack_tys_pop `{!typeG Σ} L ws stk ixs :
  (length ws + length stk ≤ vl_cap L)%nat →
  (∀ j, (vl_cap L - length ws - length stk ≤ j < vl_cap L - length stk)%nat → j ∈ ixs) →
  list_subequiv ixs (stack_tys L (ws ++ stk)) (stack_tys L stk).
Proof.
  move=> Hle Hix j. rw /stack_tys /stack_free fmap_app length_app.
  split. { rw !length_app !length_replicate !length_fmap. lia. }
  move=> Hj.
  have {}Hj : (j < vl_cap L - length ws - length stk ∨ vl_cap L - length stk ≤ j)%nat.
  { destruct (decide (j < vl_cap L - length ws - length stk)%nat); [by left|right].
    destruct (decide (vl_cap L - length stk ≤ j)%nat); [done|]. exfalso. apply: Hj.
    apply: Hix. lia. }
  rw app_assoc. destruct Hj as [Hj|Hj].
  - rw !lookup_app_l ?length_replicate ?length_app ?length_replicate; try lia.
    rw !lookup_replicate_2 //; lia.
  - rw !lookup_app_r ?length_replicate ?length_app ?length_replicate ?length_fmap; try lia.
    f_equal. lia.
Qed.

(** Replacing the top words [ws1] of the VM stack by [ws2] changes the stack
    array only at the indices of the replaced words. *)
Lemma stack_tys_change `{!typeG Σ} L ws1 ws2 stk ixs :
  (length ws1 + length stk ≤ vl_cap L)%nat → (length ws2 + length stk ≤ vl_cap L)%nat →
  (∀ j, (vl_cap L - length ws1 - length stk ≤ j < vl_cap L - length stk ∨
         vl_cap L - length ws2 - length stk ≤ j < vl_cap L - length stk)%nat → j ∈ ixs) →
  list_subequiv ixs (stack_tys L (ws1 ++ stk)) (stack_tys L (ws2 ++ stk)).
Proof.
  move=> Hle1 Hle2 Hix j. rw /stack_tys /stack_free !fmap_app ?length_app.
  split. { rw ?length_app !length_replicate ?length_app !length_fmap. lia. }
  move=> Hj.
  have {}Hj : (j < vl_cap L - length ws1 - length stk ∧ j < vl_cap L - length ws2 - length stk ∨
               vl_cap L - length stk ≤ j)%nat.
  { destruct (decide (vl_cap L - length stk ≤ j)%nat); [by right|left].
    split; apply: not_ge => ?; apply: Hj; apply: Hix; lia. }
  rw !app_assoc. case: Hj => [ [Hj1 Hj2] | Hj ].
  - rw !lookup_app_l ?length_replicate ?length_app ?length_replicate ?length_fmap; try lia.
    rw !lookup_replicate_2 //; lia.
  - rw !lookup_app_r ?length_replicate ?length_app ?length_replicate ?length_fmap; try lia.
    f_equal. lia.
Qed.

Ltac vm_pop_ix := move=> ? ?; rw ?elem_of_cons ?elem_of_nil; simpl in *; lia.

(** Side conditions about the stack geometry, for [rc::tactics]. *)
Ltac vm_stack_solve := unfold stack_free in *; simpl in *; lia.

Lemma nat_add_sub_cancel_l (n m : nat) : (n + m - n = m)%nat.
Proof. lia. Qed.
Lemma nat_add_sub_cancel_l2 (n : nat) : (n + 1 + 1 - n = 2)%nat.
Proof. lia. Qed.
Lemma nat_add_sub_cancel_l3 (n : nat) : (n + 1 + 1 + 1 - n = 3)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite Z.add_0_r nat_add_sub_cancel_l : lithium_rewrite.
#[export] Hint Rewrite nat_add_sub_cancel_l2 nat_add_sub_cancel_l3 : lithium_rewrite.
#[export] Hint Rewrite Z2Nat.inj_add using can_solve : lithium_rewrite.
Lemma stack_free_eq L ws : stack_free L ws = (vl_cap L - length ws)%nat.
Proof. done. Qed.
#[export] Hint Rewrite stack_free_eq : lithium_rewrite.
Lemma Z2Nat_1 : Z.to_nat 1 = 1%nat. Proof. done. Qed.
Lemma nat_sub_push (c l : nat) : (l < c)%nat → (c - l - 1 - (c - S l))%nat = 0%nat.
Proof. lia. Qed.
Lemma Z2Nat_2 : Z.to_nat 2 = 2%nat. Proof. done. Qed.
Lemma Z2Nat_3 : Z.to_nat 3 = 3%nat. Proof. done. Qed.
Lemma Z2Nat_4 : Z.to_nat 4 = 4%nat. Proof. done. Qed.
#[export] Hint Rewrite Z2Nat_1 Z2Nat_2 Z2Nat_3 Z2Nat_4 : lithium_rewrite.
#[export] Hint Rewrite nat_sub_push using can_solve : lithium_rewrite.
(** [sp - 3] then [sp[k]], as in [APPLYk]: the same slot as [sp[k - 3]]. *)
Lemma Z_sub3_add4 (z : Z) : z - 3 + 4 = z + 1. Proof. lia. Qed.
Lemma Z_sub3_add5 (z : Z) : z - 3 + 5 = z + 2. Proof. lia. Qed.
Lemma Z_sub3_add6 (z : Z) : z - 3 + 6 = z + 3. Proof. lia. Qed.
#[export] Hint Rewrite Z_sub3_add4 Z_sub3_add5 Z_sub3_add6 : lithium_rewrite.
(** Offsets into the stack after pushing: [free - k + j - free'] with
    [free' = free - k]. *)
Lemma nat_idx0 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k - (c - m) = 0)%nat.
Proof. lia. Qed.
Lemma nat_idx1 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 - (c - m) = 1)%nat.
Proof. lia. Qed.
Lemma nat_idx2 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 + 1 - (c - m) = 2)%nat.
Proof. lia. Qed.
Lemma nat_idx3 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 + 1 + 1 - (c - m) = 3)%nat.
Proof. lia. Qed.
Lemma nat_idx4 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 + 1 + 1 + 1 - (c - m) = 4)%nat.
Proof. lia. Qed.
Lemma nat_idx5 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 + 1 + 1 + 1 + 1 - (c - m) = 5)%nat.
Proof. lia. Qed.
Lemma nat_idx6 (c l k m : nat) : m = (l + k)%nat → (m ≤ c)%nat → (c - l - k + 1 + 1 + 1 + 1 + 1 + 1 - (c - m) = 6)%nat.
Proof. lia. Qed.
Lemma nat_idx3p1 (c l m : nat) : m = (l + 3)%nat → (m ≤ c)%nat → (c - l + 1 - (c - m) = 4)%nat.
Proof. lia. Qed.
Lemma nat_idx3p2 (c l m : nat) : m = (l + 3)%nat → (m ≤ c)%nat → (c - l + 2 - (c - m) = 5)%nat.
Proof. lia. Qed.
Lemma nat_idx3p3 (c l m : nat) : m = (l + 3)%nat → (m ≤ c)%nat → (c - l + 3 - (c - m) = 6)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite nat_idx0 nat_idx1 nat_idx2 nat_idx3 nat_idx4 nat_idx5 nat_idx6 using lia : lithium_rewrite.
Lemma nat_idx3q2 (c l m : nat) : m = (l + 3)%nat → (m ≤ c)%nat → (c - l + 1 + 1 - (c - m) = 5)%nat.
Proof. lia. Qed.
Lemma nat_idx3q3 (c l m : nat) : m = (l + 3)%nat → (m ≤ c)%nat → (c - l + 1 + 1 + 1 - (c - m) = 6)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite nat_idx3p1 nat_idx3p2 nat_idx3p3 nat_idx3q2 nat_idx3q3 using lia : lithium_rewrite.

(** Membership in the small opcode tables of [Model.handler]. *)
Ltac vm_in := repeat (first [apply list_elem_of_here | apply list_elem_of_further]).

(** Two lookups at indices equal up to arithmetic return the same element. *)
Ltac vm_lookup_eq :=
  match goal with
  | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?j = Some ?b |- ?a = ?b =>
      let E := fresh "E" in
      assert (E : i = j) by (unfold stack_free in *; lia);
      rw E in H1; rw H1 in H2; by injection H2
  | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?j = Some ?b |- ?b = ?a =>
      let E := fresh "E" in
      assert (E : i = j) by (unfold stack_free in *; lia);
      rw E in H1; rw H1 in H2; by injection H2
  end.

Ltac vm_solve := first [vm_stack_solve | vm_lookup_eq].

(** Arithmetic side conditions about tagged integers and code addresses. *)
Lemma Z_shiftl_1 (z : Z) : z ≪ 1 = 2 * z.
Proof. rw Z.shiftl_mul_pow2 //. lia. Qed.
Lemma code_ly_size : ly_size code_ly = 4%nat.
Proof. done. Qed.
Lemma value_ly_size : ly_size value_ly = 8%nat.
Proof. done. Qed.
Create HintDb vm_arith discriminated.
#[export] Hint Rewrite Z_shiftl_1 code_ly_size value_ly_size : vm_arith.
Ltac vm_arith :=
  autorewrite with vm_arith in *;
  unfold stack_free, offset_loc, shift_loc, addr, tagged_max, tagged_min, Max_young_wosize in *;
  unfold elem_of, int_elem_of_it, min_int, max_int, int_half_modulus, int_modulus,
    bits_per_int, bytes_per_int, bits_per_byte in *;
  simpl in *; lia.

(** Solves [l !! j = Some a] from a hypothesis [l !! i = Some a] with [i = j]
    up to arithmetic. *)
Ltac vm_lookup :=
  match goal with
  | H : ?l !! ?i = Some ?a |- ?l !! ?j = Some ?a =>
      first [exact H | let E := fresh "E" in
                       assert (E : j = i) by (unfold stack_free in *; lia); rw E; exact H]
  end.
