(** * Lithium rules for the VM types of [Repr/Types.v] *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types.
(* The faster normalisation's hint databases ([vmh_*]) and tactics. *)
From VMC.Repr Require Export RcFast.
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

(** Lithium tactic: whether the block [bl] is ordinary ([true]) or of a
    pseudo-tag ([false]), proved from the context; when neither is, both
    cases are proved, each with its hypothesis. *)
Definition vm_ordinary {Σ} (bl : block) (T : bool → iProp Σ) : iProp Σ :=
  T (bool_decide (ordinary_block bl)).
Arguments vm_ordinary : simpl never.
Global Typeclasses Opaque vm_ordinary.

Lemma vm_ordinary_true {Σ} Δ M bl (T : bool → iProp Σ) :
  ordinary_block bl → LiEntailsShelved Δ M (T true) → LiEntails Δ M (li_tactic (vm_ordinary bl) T).
Proof. rw /LiEntails /LiEntailsShelved /li_tactic /vm_ordinary => Ho. by rw bool_decide_true. Qed.

Lemma vm_ordinary_false {Σ} Δ M bl (T : bool → iProp Σ) :
  ¬ ordinary_block bl → LiEntailsShelved Δ M (T false) → LiEntails Δ M (li_tactic (vm_ordinary bl) T).
Proof. rw /LiEntails /LiEntailsShelved /li_tactic /vm_ordinary => Ho. by rw bool_decide_false. Qed.

Lemma vm_ordinary_both {Σ} Δ M bl (T : bool → iProp Σ) :
  (ordinary_block bl → LiEntailsShelved Δ M (T true)) →
  (¬ ordinary_block bl → LiEntailsShelved Δ M (T false)) →
  LiEntails Δ M (li_tactic (vm_ordinary bl) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_ordinary => H1 H2.
  case: (decide (ordinary_block bl)) => Ho; [rw bool_decide_true //; exact: H1 | rw bool_decide_false //; exact: H2].
Qed.

Ltac vm_ordinary_prove :=
  first [ assumption
        | solve [unfold ordinary_block in *; simpl in *; unfold parray_tag, Closure_tag in *; lia]
        | solve [unfold ordinary_block; simpl; vm_compute; reflexivity] ].
Ltac vm_ordinary_refute :=
  first [ assumption
        | solve [unfold ordinary_block in *; simpl in *; unfold parray_tag, camlprim_tag in *; lia] ].
Global Hint Extern 10 (LiEntails _ _ (li_tactic (vm_ordinary _) _)) =>
  first [ eapply vm_ordinary_true; [vm_ordinary_prove|shelve]
        | eapply vm_ordinary_false; [vm_ordinary_refute|shelve]
        | eapply vm_ordinary_both; intro; shelve ] : li_entails.

(** The VM stack array after a handler: every slot not written ([ig]) keeps
    its type or, if it was popped, becomes uninitialised. *)
Definition stack_le `{!typeG Σ} (ig : list nat) (l1 l2 : list type) : Prop :=
  length l1 = length l2 ∧
  ∀ i, i ∉ ig → l1 !! i = l2 !! i ∨
    ∃ t, l1 !! i = Some t ∧ l2 !! i = Some (uninit value_ly) ∧ ty_has_op_type t (UntypedOp value_ly) MCNone.

Lemma big_sepL_impl2 {PROP : bi} {A B} (Φ : nat → A → PROP) (Ψ : nat → B → PROP) l1 l2 :
  length l1 = length l2 →
  ([∗ list] k↦x ∈ l1, Φ k x) -∗
  □ (∀ k x y, ⌜l1 !! k = Some x⌝ → ⌜l2 !! k = Some y⌝ → Φ k x -∗ Ψ k y) -∗
  [∗ list] k↦y ∈ l2, Ψ k y.
Proof.
  iIntros (Hlen) "H #Himp".
  iInduction l1 as [|x l1] "IH" forall (l2 Φ Ψ Hlen); destruct l2 as [|y l2]; simplify_eq/=; [done|].
  iDestruct "H" as "[Hx H]". iSplitL "Hx". { by iApply ("Himp" $! 0%nat with "[] [] Hx"). }
  iApply ("IH" $! l2 (λ k, Φ (S k)) (λ k, Ψ (S k)) with "[] [] H"); [done|].
  iIntros "!>" (k x' y' ? ?). by iApply ("Himp" $! (S k)).
Qed.

Lemma subequiv_stack_le `{!typeG Σ} ig l1 l2 : list_subequiv ig l1 l2 → stack_le ig l1 l2.
Proof. move=> H. split; [by case: (H 0%nat)|]. move=> i Hi. left. by case: (H i) => _ ->. Qed.

(** Lithium tactic: refine the hypotheses (see [vm_refine] below), then
    continue. Used when a word is needed in a more precise shape than the
    context gives it. *)
Definition vm_refine {Σ} (T : unit → iProp Σ) : iProp Σ := T tt.
Arguments vm_refine : simpl never.
Global Typeclasses Opaque vm_refine.

Lemma vm_refine_tac {Σ} Δ M (T : unit → iProp Σ) :
  LiEntailsShelved Δ M (T tt) → LiEntails Δ M (li_tactic vm_refine T).
Proof. done. Qed.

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

  (** The first field of a pseudo-tag block taken out of the heap: no
      resource, only a location from which its header is reached
      ([type_place_hdr_byte_anchor]). *)
  Program Definition hdr_anchor : type := {|
    ty_own β l := True%I;
    ty_has_op_type _ _ := False;
    ty_own_val _ := True%I;
  |}.
  Solve Obligations with try done.
  Next Obligation. by iIntros. Qed.

  (** [(value* )v] for a [v] that points to a block. The int-to-pointer cast
      needs the allocation to be alive. A block of the heap is taken out of
      [heap_own] (its header gives liveness; [subsume_heap_own_delete] puts
      it back): an ordinary block as its header and fields, a pseudo-tag
      block as the header its trusted resource shows ([pseudo_own_open]);
      a block that is not in the heap (a fresh one, or one taken out
      already) must have its header in the context. *)
  Lemma type_cast_vmword_ptr v L b T :
    (⌜b ∈ dom (vl_addr L)⌝ -∗
     find_in_context (FindHeap L) (λ h,
       li_tactic (vm_find_block h b) (λ ob,
         match ob with
         | Some blk =>
             li_tactic (vm_ordinary blk) (λ o,
               if o then
                 heap_own L (delete b h) -∗
                 block_hdr (addr_of L b) (length blk.(blk_fields)) blk.(blk_tag) -∗
                 (addr_of L b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L) -∗
                 T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b)))
               else
                 heap_own L (delete b h) -∗ ∀ n t,
                 ⌜pseudo_hdr blk t⌝ -∗
                 block_hdr (addr_of L b) n t -∗
                 pseudo_rest L (addr_of L b) blk n t -∗
                 (addr_of L b) ◁ₗ hdr_anchor -∗
                 T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b))))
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
    - unfold heap_own.
      iDestruct (big_sepM_delete with "Hh") as "[[_ Hb] Hh]"; first done.
      rw /vm_ordinary. case: (decide (ordinary_block blk)) => Ho.
      + rw bool_decide_true //. rw blk_own_ordinary //. iDestruct "Hb" as "[Hhdr Harr]".
        iApply (type_cast_intptr_ptr with "[-Hv] Hv"). iSplit.
        * iSplitL; [by iApply block_hdr_alive|done].
        * iApply ("HT" with "Hh Hhdr Harr").
      + rw bool_decide_false //. rw blk_own_pseudo //. iDestruct (pseudo_own_open with "Hb") as (n t Ht) "[Hhdr Hr]".
        iApply (type_cast_intptr_ptr with "[-Hv] Hv"). iSplit.
        * iSplitL; [by iApply block_hdr_alive|done].
        * iApply ("HT" with "Hh [//] Hhdr Hr"). by rw /ty_own /=.
    - iDestruct ("HT" with "Hh") as "HT".
      iApply (type_cast_intptr_ptr with "[HT] Hv"). iSplit.
      + iDestruct "HT" as "[[[%n [%t Hh]] _] _]".
        iSplitL; [by iApply block_hdr_alive|done].
      + iDestruct "HT" as "[_ $]".
  Qed.
  Definition type_cast_vmword_ptr_inst := [instance type_cast_vmword_ptr].
  Global Existing Instance type_cast_vmword_ptr_inst.

  (** The rest of the memory of a pseudo-tag block taken out of the heap. *)
  Definition FindPseudoRest (L : vmlay) (l : loc) (bl : block) :=
    {| fic_A := Z * Z; fic_Prop '(n, t) := pseudo_rest L l bl n t; |}.
  Lemma find_in_context_pseudo_rest L l bl T :
    find_in_context (FindPseudoRest L l bl) T :- pattern: n t, pseudo_rest L l bl n t; return T (n, t).
  Proof. iDestruct 1 as (n t) "[Hb HT]". iExists (n, t). iFrame. Qed.
  Definition find_in_context_pseudo_rest_inst := [instance find_in_context_pseudo_rest with FICSyntactic].
  Global Existing Instance find_in_context_pseudo_rest_inst | 1.

  (** Putting a block taken out by [type_cast_vmword_ptr] back into the heap. *)
  Lemma subsume_heap_own_delete A M L1 h1 b (L2 : A → vmlay) h2 T :
    li_tactic (vm_find_block h1 b) (λ ob,
      match ob with
      | Some blk =>
          ⌜b ∈ dom (vl_addr L1)⌝ ∗
          li_tactic (vm_ordinary blk) (λ o,
            if o then
              block_hdr (addr_of L1 b) (length blk.(blk_fields)) blk.(blk_tag) ∗
              (addr_of L1 b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L1) ∗
              subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (h2 x)) T
            else
              find_in_context (FindPseudoRest L1 (addr_of L1 b) blk) (λ '(n, t),
                block_hdr (addr_of L1 b) n t ∗
                subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (h2 x)) T))
      | None => False
      end)
    ⊢ subsume (heap_own L1 (delete b h1)) M (λ x : A, heap_own (L2 x) (h2 x)) T.
  Proof.
    rw /li_tactic /vm_find_block. case Hlk: (h1 !! b) => [blk|]; [|by iIntros "[]"].
    iIntros "(% & HT) Hh". rw /vm_ordinary.
    case: (decide (ordinary_block blk)) => Ho.
    - rw bool_decide_true //. iDestruct "HT" as "(Hhdr & Harr & Hsub)".
      iApply "Hsub". unfold heap_own. iApply (big_sepM_delete _ h1 b blk); first done.
      iFrame. iSplit; first done. rw blk_own_ordinary //. iFrame.
    - rw bool_decide_false //. iDestruct "HT" as ([n t]) "[Hr [Hhdr Hsub]]".
      iApply "Hsub". unfold heap_own. iApply (big_sepM_delete _ h1 b blk); first done.
      iFrame. iSplit; first done. rw blk_own_pseudo //. rw /pseudo_rest. by iApply "Hr".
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

  (** The VM stack array: popped slots become uninitialised. *)
  Lemma subsume_sep_list_stack A M id ig L (l1 : list type) (L2 : A → vmlay) (ws : A → list word) T :
    (∃ x, ⌜stack_le ig l1 (stack_tys (L2 x) (ws x))⌝ ∗ T x)
    ⊢ subsume (sep_list id type ig l1 (λ i ty, (vl_stk L offset{value_ly}ₗ i) ◁ₗ ty)) M
        (λ x, sep_list id type ig (stack_tys (L2 x) (ws x)) (λ i ty, (vl_stk L offset{value_ly}ₗ i) ◁ₗ ty)) T.
  Proof.
    iIntros "(%x & %Hle & HT)". rw /sep_list. iIntros "[%Hlen Hl] !>". iExists x. iFrame "HT".
    move: Hle. move: (stack_tys (L2 x) (ws x)) => l2 [Hlen2 Hle]. iSplit; [iPureIntro; lia|].
    iApply (big_sepL_impl2 with "Hl"); [lia|]. iIntros "!>" (k t1 t2 H1 H2) "Ht".
    case_bool_decide as Hk; [done|].
    case: (Hle k Hk) => [Heq|[t [Ht1 [Ht2 Hop]]]].
    - rw H1 H2 in Heq. by simplify_eq.
    - rw H1 in Ht1. rw H2 in Ht2. simplify_eq.
      iDestruct (ty_aligned with "Ht") as %?; [done|].
      iDestruct (ty_deref with "Ht") as (v) "[Hl Hv]"; [done|].
      iDestruct (ty_size_eq with "Hv") as %?; [done|].
      rw /ty_own/=. iExists v. iFrame. iPureIntro. split_and!; [done|done|by rw Forall_forall].
  Qed.
  Definition subsume_sep_list_stack_inst := [instance subsume_sep_list_stack].
  Global Existing Instance subsume_sep_list_stack_inst | 999.

  (** Casting a word to [value] does not change it. *)
  Lemma type_cast_vmword_id v L w T :
    (∀ v', T v' (w @ vmword L))
    ⊢ typed_un_op v (v ◁ᵥ w @ vmword L) (CastOp (IntOp i64)) (IntOp i64) T.
  Proof.
    iIntros "HT Hv" (Φ) "HΦ". unfold vmword; simpl_type.
    iDestruct (word_val_Z with "Hv") as %[z Hz].
    have [v' Hv'] := val_of_Z_is_Some (val_to_byte_prov v) i64 z (val_to_Z_in_range _ _ _ Hz).
    iApply wp_cast_int; [done|done|]. iNext. iApply ("HΦ" with "[Hv] HT").
    move: (val_to_of_Z _ _ _ _ Hv') (val_of_Z_to_prov _ _ _ _ Hv') => Hz' Hp'.
    unfold vmword; simpl_type. destruct w => /=.
    - iDestruct "Hv" as %?. iPureIntro. congruence.
    - iDestruct "Hv" as "[$ Hv]". unfold intptr; simpl_type.
      iDestruct "Hv" as (aid ? ? ?) "?". iExists aid. iFrame. iPureIntro. split_and!; congruence.
    - unfold intptr; simpl_type.
      iDestruct "Hv" as (aid ? ? ?) "?". iExists aid. iFrame. iPureIntro. split_and!; congruence.
    - iDestruct "Hv" as "[$ Hv]". unfold intptr; simpl_type.
      iDestruct "Hv" as (aid ? ? ?) "?". iExists aid. iFrame. iPureIntro. split_and!; congruence.
    - iDestruct "Hv" as "[$ %]". iPureIntro. congruence.
    - iDestruct "Hv" as "[$ Hv]". unfold intptr; simpl_type.
      iDestruct "Hv" as (aid ? ? ?) "?". iExists aid. iFrame. iPureIntro. split_and!; congruence.
  Qed.
  Definition type_cast_vmword_id_inst := [instance type_cast_vmword_id].
  Global Existing Instance type_cast_vmword_id_inst | 5.

  Lemma type_un_op_vmword_refine v L w op ot T :
    li_tactic vm_refine (λ _, typed_un_op v (v ◁ᵥ w @ vmword L) op ot T)
    ⊢ typed_un_op v (v ◁ᵥ w @ vmword L) op ot T.
  Proof. done. Qed.
  Definition type_un_op_vmword_refine_inst := [instance type_un_op_vmword_refine].
  Global Existing Instance type_un_op_vmword_refine_inst | 100.

  (** ** Words of unknown shape: refine the context first *)


  Lemma type_bin_op_vmword_refine v1 L w v2 P op ot1 ot2 T :
    li_tactic vm_refine (λ _, typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 P op ot1 ot2 T)
    ⊢ typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 P op ot1 ot2 T.
  Proof. done. Qed.
  Definition type_bin_op_vmword_refine_inst := [instance type_bin_op_vmword_refine].
  Global Existing Instance type_bin_op_vmword_refine_inst | 100.

  (** Tagged integers in arithmetic. *)
  Lemma type_bin_op_vmword_int_l v1 L n v2 P op ot T :
    typed_bin_op v1 (v1 ◁ᵥ (2 * n + 1) @ int i64) v2 P op (IntOp i64) ot T
    ⊢ typed_bin_op v1 (v1 ◁ᵥ (WInt n) @ vmword L) v2 P op (IntOp i64) ot T.
  Proof.
    iIntros "HT". iApply (typed_bin_op_wand with "HT"); last by iIntros "$".
    iIntros "Hv". by rw vmword_int_val.
  Qed.
  Definition type_bin_op_vmword_int_l_inst := [instance type_bin_op_vmword_int_l].
  Global Existing Instance type_bin_op_vmword_int_l_inst | 10.

  Lemma type_un_op_vmword_int v L n op T :
    typed_un_op v (v ◁ᵥ (2 * n + 1) @ int i64) op (IntOp i64) T
    ⊢ typed_un_op v (v ◁ᵥ (WInt n) @ vmword L) op (IntOp i64) T.
  Proof.
    iIntros "HT". iApply (typed_un_op_wand with "HT"). iIntros "Hv". by rw vmword_int_val.
  Qed.
  Definition type_un_op_vmword_int_inst := [instance type_un_op_vmword_int].
  Global Existing Instance type_un_op_vmword_int_inst | 10.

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
    h !! b = None → b ∈ dom (vl_addr L) → ordinary_block blk →
    heap_own L h -∗ block_own L (addr_of L b) blk -∗ heap_own L (<[b := blk]> h).
  Proof.
    iIntros (Hb Hdom Ho) "Hh Hblk". rw /heap_own big_sepM_insert // blk_own_ordinary //. by iFrame.
  Qed.

  Lemma subsume_heap_own_insert A M L1 L2 h1 h2 b tag fields T:
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜h1 !! b x = None⌝ ∗ ⌜b x ∈ dom (vl_addr L1)⌝ ∗
       block_hdr (addr_of L1 (b x)) (length (fields x)) (tag x) ∗
       (addr_of L1 (b x)) ◁ₗ array value_ly ((fields x `at_type` vmword L1)%I) ∗ ⌜tag x < 256⌝ ∗ T x)
    ⊢ subsume (heap_own L1 h1) M
        (λ x : A, heap_own (L2 x) (<[b x := Block (tag x) (fields x)]> (h2 x))) T.
  Proof.
    iIntros "(%x & -> & -> & % & % & Hhdr & Harr & % & HT) Hh !>". iExists x. iFrame "HT".
    iApply (heap_own_insert with "Hh"); [done|done|done|]. iFrame.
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

Ltac vm_popped_index_lia := move=> ? ?; rw ?elem_of_cons ?elem_of_nil; simpl in *; lia.

(** Side conditions about the stack geometry, for [rc::tactics]. *)
Ltac vm_stack_solve := unfold stack_free in *; simpl in *; lia.

Lemma nat_add_sub_cancel_l (n m : nat) : (n + m - n = m)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite Z.add_0_r : lithium_rewrite vmh_Z_add_0_r.
#[export] Hint Rewrite nat_add_sub_cancel_l : lithium_rewrite vmh_nat_add_sub_cancel_l.
#[export] Hint Rewrite Z2Nat.inj_add using can_solve : lithium_rewrite vmh_Z2Nat_inj_add.
Lemma stack_free_eq L ws : stack_free L ws = (vl_cap L - length ws)%nat.
Proof. done. Qed.
#[export] Hint Rewrite stack_free_eq : lithium_rewrite vmh_stack_free_eq.
Lemma Z2Nat_1 : Z.to_nat 1 = 1%nat. Proof. done. Qed.
Lemma Z2Nat_2 : Z.to_nat 2 = 2%nat. Proof. done. Qed.
Lemma Z2Nat_3 : Z.to_nat 3 = 3%nat. Proof. done. Qed.
Lemma Z2Nat_4 : Z.to_nat 4 = 4%nat. Proof. done. Qed.
#[export] Hint Rewrite Z2Nat_1 : lithium_rewrite vmh_Z2Nat_1.
#[export] Hint Rewrite Z2Nat_2 : lithium_rewrite vmh_Z2Nat_2.
#[export] Hint Rewrite Z2Nat_3 : lithium_rewrite vmh_Z2Nat_3.
#[export] Hint Rewrite Z2Nat_4 : lithium_rewrite vmh_Z2Nat_4.
(* The index arithmetic of stack accesses at constant offsets is done by the
   rules of [RulesStack.v], without rewrite hints. *)

(** Lithium's rewrite-based normalisation ([normalize_hook]) is redefined
    in [RcFast.v]: the hints of [lithium_rewrite] one by one, skipping those
    whose head symbol does not occur, and the evar of the result
    instantiated by the plain [exact] instead of ssreflect's [exact:], which
    costs about 5 ms per call on the large contexts of the handlers. Every
    [Hint Rewrite] of [Repr/] names, besides [lithium_rewrite], the [vmh_*]
    database of its own lemma. *)

(** Membership in the small opcode tables of [Model.handler]. *)
Ltac vm_in_opcode_table := repeat (first [apply list_elem_of_here | apply list_elem_of_further]).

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

Ltac vm_stack_refl :=
  match goal with |- stack_le _ ?l ?l => apply: subequiv_stack_le; by move=> ? end.
Ltac vm_stack_lia := first [vm_stack_solve | vm_lookup_eq | vm_stack_refl].

(** Arithmetic side conditions about tagged integers and code addresses. *)
Lemma Z_shiftl_1 (z : Z) : z ≪ 1 = 2 * z.
Proof. rw Z.shiftl_mul_pow2 //. lia. Qed.
Lemma code_ly_size : ly_size code_ly = 4%nat.
Proof. done. Qed.
Lemma value_ly_size : ly_size value_ly = 8%nat.
Proof. done. Qed.
(** [lia] after turning [Z.compare] equations into inequalities. *)
Ltac vm_compare_to_inequalities :=
  repeat match goal with
  | H : Z.compare ?a ?b = Datatypes.Lt |- _ => change (a < b)%Z in H
  | H : Z.compare ?a ?b = Datatypes.Gt |- _ => change (a > b)%Z in H
  | H : Z.compare ?a ?b ≠ Datatypes.Lt |- _ => change (a >= b)%Z in H
  | H : Z.compare ?a ?b ≠ Datatypes.Gt |- _ => change (a <= b)%Z in H
  end.
Ltac vm_lia := vm_compare_to_inequalities; lia.

(** [Long_val] (with the [ub-free] rewrite, c/DISCREPANCIES.md) of a tagged integer. *)
Lemma long_val_pos (n : Z) : 0 ≤ 2 * n + 1 → (2 * n + 1) ≫ 1 = n.
Proof.
  move=> ?. rw Z.shiftr_div_pow2; [lia|]. change (2 ^ 1) with 2.
  have := Z_div_mod_eq_full (2 * n + 1) 2. have := Z.mod_pos_bound (2 * n + 1) 2. lia.
Qed.
Lemma long_val_neg (n : Z) : 2 * n + 1 < 0 → Z.lnot (Z.lnot (2 * n + 1) ≫ 1) = n.
Proof.
  move=> ?. rw !Z.lnot_eq_pred_opp Z.shiftr_div_pow2; [lia|]. change (2 ^ 1) with 2.
  have := Z_div_mod_eq_full (- (2 * n + 1) - 1) 2. have := Z.mod_pos_bound (- (2 * n + 1) - 1) 2. lia.
Qed.
#[export] Hint Rewrite long_val_pos using vm_lia : lithium_rewrite vmh_long_val_pos.
#[export] Hint Rewrite long_val_neg using vm_lia : lithium_rewrite vmh_long_val_neg.

Create Rewrite HintDb vm_arith.
#[export] Hint Rewrite Z_shiftl_1 code_ly_size value_ly_size Z.lnot_eq_pred_opp : vm_arith.
Ltac vm_bounds_lia :=
  vm_compare_to_inequalities; autorewrite with vm_arith in *;
  unfold stack_free, offset_loc, shift_loc, addr, tagged_max, tagged_min, Max_young_wosize in *;
  unfold elem_of, int_elem_of_it, min_int, max_int, int_half_modulus, int_modulus,
    bits_per_int, bytes_per_int, bits_per_byte in *;
  simpl in *; vm_lia.

(** Solves [l !! j = Some a] from a hypothesis [l !! i = Some a] with [i = j]
    up to arithmetic. *)
Ltac vm_lookup_lia :=
  match goal with
  | H : ?l !! ?i = Some ?a |- ?l !! ?j = Some ?a =>
      first [exact H | let E := fresh "E" in
                       assert (E : j = i) by (unfold stack_free in *; lia); rw E; exact H]
  | |- ?l !! ?j = Some (?l !!! ?i) =>
      let E := fresh "E" in
      assert (E : j = i) by (unfold stack_free in *; lia); try rw E;
      apply: list_lookup_lookup_total_lt; unfold stack_free in *; simpl in *; lia
  end.

(** [vm_refine]: specialise the hypotheses [P → Q] whose premise holds by
    arithmetic, and compute the stack words read at an offset given by a
    hypothesis [drop m stk = ws]; then split and substitute. Fails if nothing
    changes. *)
Ltac vm_refine_destruct :=
  repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end; try subst.
(** The same pointer into a block ([Model.ptr_word]) twice. *)
Ltac vm_ptr_inj :=
  repeat match goal with
  | H : ptr_word ?b ?k = ptr_word ?b' ?k' |- _ =>
      apply ptr_word_inj in H; destruct H; subst
  end;
  repeat match goal with
  | H1 : ?h !! ?b = Some ?x, H2 : ?h !! ?b = Some ?y |- _ =>
      tryif constr_eq x y then fail else (rw H1 in H2; injection H2 as H2; subst)
  end.

Ltac vm_refine_step :=
  match goal with
  | H : ?P → _ |- _ =>
      lazymatch type of P with Prop => idtac end;
      let HP := fresh "HP" in
      assert P as HP by (first [assumption | unfold stack_free in *; lia]);
      specialize (H HP); clear HP
  | H : ?l !! ?j = Some ?w, Hd : drop ?m ?l = _ |- _ =>
      is_var w;
      let E := fresh "E" in
      first [ assert (E : j = (m + 0)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 1)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 2)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 3)%nat) by (unfold stack_free in *; lia) ];
      first [rw E -lookup_drop Hd /= in H | rw -lookup_drop Hd /= in H]; clear E; injection H as <-
  | H : ir_gdata (vl_gdp ?L) = WPtr ?b |- context [ir_gdata (vl_gdp ?L)] =>
      (* [rocq_global_data] (the struct field typed [ir_gdata (vl_gdp L)]) is a pointer *)
      rw H
  | H : ir_atoms (vl_gdp ?L) = WPtr ?b |- context [ir_atoms (vl_gdp ?L)] =>
      (* [rocq_atom_tbl] (the struct field typed [ir_atoms (vl_gdp L)]) is a pointer *)
      rw H
  | H : ptr_word ?b ?k = ptr_word ?b' ?k' |- _ =>
      (* the same pointer into a block (Model.ptr_word) *)
      apply ptr_word_inj in H; destruct H
  end.
Ltac vm_refine := progress (repeat (vm_refine_step; vm_refine_destruct)).
Global Hint Extern 10 (LiEntails _ _ (li_tactic vm_refine _)) =>
  vm_refine; eapply vm_refine_tac; shelve : li_entails.

(** Arithmetic side conditions, after refining the context and recording the
    lengths given by [drop] equations. *)
Ltac vm_drop_lengths :=
  repeat match goal with
  | H : drop ?m ?l = ?ws |- _ =>
      let Hl := fresh "Hl" in
      have Hl := f_equal length H; rw length_drop /= in Hl; clear H
  end.

(** Popping [k] words. *)
Lemma stack_tys_drop_le `{!typeG Σ} L stk k ig :
  (length stk ≤ vl_cap L)%nat → (k ≤ length stk)%nat →
  stack_le ig (stack_tys L stk) (stack_tys L (drop k stk)).
Proof.
  move=> Hle Hk. rw /stack_le /stack_tys /stack_free !length_app !length_replicate !length_fmap length_drop.
  split; [lia|]. move=> i _.
  destruct (decide (i < vl_cap L - length stk)%nat).
  - left. rw !lookup_app_l ?length_replicate; [|lia|lia]. rw !lookup_replicate_2 //; lia.
  - destruct (decide (i < vl_cap L - (length stk - k))%nat).
    + right. have [w Hw] : is_Some (stk !! (i - (vl_cap L - length stk))%nat)
        by apply lookup_lt_is_Some_2; lia.
      eexists _. split; [|split].
      * rw lookup_app_r ?length_replicate; [|lia]. by rw list_lookup_fmap Hw.
      * rw lookup_app_l ?length_replicate; [|lia]. rw lookup_replicate_2 //; lia.
      * done.
    + left. rw !lookup_app_r ?length_replicate; [|lia|lia].
      rw !list_lookup_fmap lookup_drop. f_equal. f_equal. lia.
Qed.

(** Refine the context as much as possible (no failure). *)
Ltac vm_refine_context := try vm_refine.

(** Normalise a side condition: refine the context, record [drop] lengths,
    replace total lookups by the values of the context, split on
    [bool_decide]. *)
Ltac vm_lookups :=
  repeat match goal with H : ?l !! ?i = Some _ |- context [?l !!! ?i] => rw list_lookup_total_alt H /= end.
Ltac vm_norm :=
  vm_refine_context; vm_drop_lengths; vm_lookups; repeat case_bool_decide.
Ltac vm_stack_pop_lia := vm_norm; apply: stack_tys_drop_le; vm_bounds_lia.

(** The precondition of [rocq_pop_frame] (vm_state.h): the return frame on
    top of the stack, from a hypothesis [drop n s = WRet c :: e :: WInt x ::
    r] of the handler at an index equal up to arithmetic. *)
Ltac vm_return_frame_precondition :=
  vm_refine_context;
  match goal with
  | H : drop ?n ?s = WRet ?c :: ?e :: WInt ?x :: ?r |- ∃ _ _ _ _, drop ?n' ?s = _ =>
      let E := fresh "E" in
      (tryif constr_eq n n' then idtac else (assert (E : n' = n) by (unfold stack_free in *; lia); rw E));
      exists c, e, x, r; exact H
  end.
