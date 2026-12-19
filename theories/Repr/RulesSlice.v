(** * Lithium rules for the allocating handlers with loops (GRAB, CLOSURE,
    ACCUMULATE, MAKEBLOCK) and for SWITCH *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types Rules ModelSlice.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** ** Partially initialised blocks ([blk_tys], Types.v) *)

(** Type lists related pointwise by entailment. *)
Definition tys_le `{!typeG Σ} (l1 l2 : list type) : Prop :=
  length l1 = length l2 ∧
  ∀ i t1 t2, l1 !! i = Some t1 → l2 !! i = Some t2 → ∀ l, (l ◁ₗ t1 ⊢ l ◁ₗ t2).

Section blk.
  Context `{!typeG Σ}.

  Lemma length_blk_tys L pre ws n : length (blk_tys L pre ws n) = (length pre + length ws + n)%nat.
  Proof. rw /blk_tys !length_app length_fmap length_replicate. lia. Qed.

  Lemma blk_tys_lookup_pre L pre ws n j :
    (j < length pre)%nat → blk_tys L pre ws n !! j = pre !! j.
  Proof. move=> ?. rw /blk_tys lookup_app_l //. Qed.

  Lemma blk_tys_lookup_uninit L pre ws n j :
    (length pre + length ws ≤ j < length pre + length ws + n)%nat →
    blk_tys L pre ws n !! j = Some (uninit value_ly).
  Proof.
    move=> ?. rw /blk_tys lookup_app_r; last lia. rw lookup_app_r length_fmap; last lia.
    apply lookup_replicate_2. lia.
  Qed.

  (** Copying the next word. *)
  Lemma blk_tys_insert L pre ws n w j :
    j = (length pre + length ws)%nat →
    <[j := (w @ vmword L)%I]> (blk_tys L pre ws (S n)) = blk_tys L pre (ws ++ [w]) n.
  Proof.
    move=> ->. rw /blk_tys fmap_app -!app_assoc /=.
    rw -(length_fmap (with_refinement (vmword L)) ws) insert_app_r.
    rw -{1}(Nat.add_0_r (length _)) insert_app_r. done.
  Qed.

  Lemma tys_le_refl l : tys_le l l.
  Proof. split; [done|]. move=> i t1 t2 -> [->] l'. done. Qed.

  Lemma tys_le_eq l1 l2 : l1 = l2 → tys_le l1 l2.
  Proof. move=> ->. apply tys_le_refl. Qed.

  Lemma tys_le_pointwise l1 l2 :
    length l1 = length l2 →
    (∀ i t1 t2, l1 !! i = Some t1 → l2 !! i = Some t2 → t1 = t2 ∨ ∀ l, (l ◁ₗ t1 ⊢ l ◁ₗ t2)) →
    tys_le l1 l2.
  Proof.
    move=> Hlen H. split; [done|]. move=> i t1 t2 H1 H2 l. case: (H i t1 t2 H1 H2) => [->|]; done.
  Qed.

  Lemma int_vmword_le l n m L : n = 2 * m + 1 → (l ◁ₗ n @ int i64 ⊢ l ◁ₗ (WInt m) @ vmword L).
  Proof. move=> ->. rw /ty_own/=. iIntros "(%v & % & % & Hl)". iExists v. by iFrame. Qed.

  (** Subsuming a block array into a [blk_tys] (loop invariants). *)
  Lemma subsume_array_blk_tys A M l tys1 (L : A → vmlay) pre ws n T :
    (∃ x, ⌜tys_le tys1 (blk_tys (L x) (pre x) (ws x) (n x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly tys1) M (λ x, l ◁ₗ array value_ly (blk_tys (L x) (pre x) (ws x) (n x))) T.
  Proof.
    iIntros "(%x & %Hle & HT)". rw !/(ty_own (array _ _))/=. iIntros "(%Hly & #Hb & Hl) !>".
    iExists x. iFrame "HT". rw !/(ty_own (array _ _))/=.
    move: Hle. move: (blk_tys (L x) (pre x) (ws x) (n x)) => l2 [Hlen Hle].
    rw -Hlen. iSplit; [done|]. iSplit; [done|].
    iApply (big_sepL_impl2 with "Hl"); [done|]. iIntros "!>" (k t1 t2 H1 H2) "Ht".
    by iApply (Hle k t1 t2 H1 H2).
  Qed.
  Definition subsume_array_blk_tys_inst := [instance subsume_array_blk_tys].
  Global Existing Instance subsume_array_blk_tys_inst | 0.
End blk.

Ltac vm_blk_solve :=
  rw ?length_take ?length_fmap ?length_replicate ?length_app /=; unfold stack_free in *; lia.
#[export] Hint Rewrite @length_blk_tys : lithium_rewrite vmh_length_blk_tys.
#[export] Hint Rewrite @blk_tys_lookup_uninit using vm_blk_solve : lithium_rewrite vmh_blk_tys_lookup_uninit.
#[export] Hint Rewrite @blk_tys_lookup_pre using vm_blk_solve : lithium_rewrite vmh_blk_tys_lookup_pre.

(** [vm_refine] after turning [Z.compare] hypotheses (as Lithium leaves
    [¬ (x >= y)]) into inequalities that [lia] reads. *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic vm_refine _)) =>
  vm_compare_to_inequalities; vm_refine; eapply vm_refine_tac; shelve : li_entails.
Ltac vm_normalize_lia := vm_compare_to_inequalities; vm_normalize_lia_no_compares.

(** The code a call jumps to, in the form of the specifications. *)
Ltac vm_closure_code :=
  let go := (eapply closure_code_ptr_word; [eassumption | simpl; eassumption | eassumption]) in
  first [ go | vm_refine_context; go ].

(** The registers after a call or a return, in the form of the
    specifications: the return frame on the stack, or the closure called. *)
Ltac vm_return_registers :=
  intros;
  first
    [ vm_closure_code
    | vm_compare_to_inequalities; vm_refine_context; intros; lia
    | vm_compare_to_inequalities; vm_refine_context; intros;
      match goal with
      | H : drop ?n ?s = WRet ?c :: ?e :: WInt ?x :: ?r |- ∃ _, drop ?n' ?s = _ =>
          let E := fresh "E" in assert (E : n' = n) by (unfold stack_free in *; lia);
          exists r; rw E; exact H
      end
    | vm_compare_to_inequalities; vm_refine_context; intros; split_and!; first [done | lia | vm_closure_code] ].

(** The word read in a block, in the form of the specifications:
    [env_fields h w !! i], the field [i] from the pointer [w] on. *)
Ltac vm_field_read :=
  try match goal with H : ir_gdata _ = WPtr _ |- _ => rw H end;
  match goal with
  | Hb : ?h !! ?b = Some ?bl |- env_fields ?h _ !! _ = Some _ =>
      first [ rw (env_fields_ptr_word h b _ bl Hb) lookup_drop | rw /env_fields /= Hb /= ]; vm_lookup_lia
  end.

Section blk_lemmas.
  Context `{!typeG Σ}.

  Lemma ty_le_refl (t : type) : ∀ l, (l ◁ₗ t ⊢ l ◁ₗ t).
  Proof. done. Qed.

  Lemma tys_le_cons t1 t2 l1 l2 :
    (∀ l, (l ◁ₗ t1 ⊢ l ◁ₗ t2)) → tys_le l1 l2 → tys_le (t1 :: l1) (t2 :: l2).
  Proof.
    move=> Ht [Hlen Hl]. split; [by rw /= Hlen|]. move=> [|i] ?? /= H1 H2; simplify_eq; [done|].
    by apply: Hl.
  Qed.

  (** The loop step of a copy into a fresh block. *)
  Lemma blk_tys_copy L pre stk k m w j :
    stk !! k = Some w → j = (length pre + k)%nat →
    <[j := (w @ vmword L)%I]> (blk_tys L pre (take k stk) (S m)) = blk_tys L pre (take (k + 1) stk) m.
  Proof.
    move=> Hw ->. have Hk : (k < length stk)%nat by apply: lookup_lt_Some.
    rw blk_tys_insert; last first. { rw length_take. lia. } rw Nat.add_1_r (take_S_r _ _ w) //.
  Qed.
End blk_lemmas.

Ltac vm_block_fill_next :=
  vm_compare_to_inequalities; apply: tys_le_eq;
  match goal with
  | |- <[?j := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?k ?stk) ?m1) = blk_tys ?L ?pre (take (?k + 1) ?stk) ?m2 =>
      let Em := fresh "Em" in
      assert (Em : m1 = S m2) by (unfold stack_free in *; lia); rw Em;
      apply: blk_tys_copy; [vm_lookup_lia|simpl; lia]
  end.



(** Leaving a copy loop extracted into a function of its own: the block of
    its postcondition is full. *)
Ltac vm_block_filled :=
  vm_compare_to_inequalities; apply: tys_le_eq;
  match goal with
  | |- blk_tys ?L ?pre (take ?k ?s) ?m = blk_tys ?L ?pre (take ?n ?s) 0%nat =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : k = n) by lia; assert (E2 : m = 0%nat) by lia; rw E2 E1; reflexivity
  end.

(** A heap given by a case on a decided condition: take the branch. *)
Section heap_if.
  Context `{!typeG Σ}.

  Lemma subsume_heap_own_if_true A M L1 h1 P `{!Decision P} `{!CanSolve P} (L2 : A → vmlay) ht he T :
    subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (ht x)) T
    ⊢ subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (if bool_decide P then ht x else he x)) T.
  Proof. unfold CanSolve in *. by rw bool_decide_true. Qed.
  Definition subsume_heap_own_if_true_inst := [instance subsume_heap_own_if_true].
  Global Existing Instance subsume_heap_own_if_true_inst | 1.

  Lemma subsume_heap_own_if_false A M L1 h1 P `{!Decision P} `{!CanSolve (¬ P)} (L2 : A → vmlay) ht he T :
    subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (he x)) T
    ⊢ subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (if bool_decide P then ht x else he x)) T.
  Proof. unfold CanSolve in *. by rw bool_decide_false. Qed.
  Definition subsume_heap_own_if_false_inst := [instance subsume_heap_own_if_false].
  Global Existing Instance subsume_heap_own_if_false_inst | 1.
End heap_if.

(** Code locations equal up to arithmetic. *)
Ltac vm_location_equal_lia :=
  match goal with
  | |- ?l offset{?ly}ₗ ?i = ?l offset{?ly}ₗ ?j =>
      let E := fresh "E" in assert (E : i = j) by lia; rw E
  end.

(** After a copy loop: the copied prefix is the whole block. *)
Ltac vm_block_fill_done :=
  vm_compare_to_inequalities;
  match goal with
  | |- (_ ++ replicate ?m _) = _ =>
      let Hm := fresh "Hm" in
      assert (Hm : m = 0%nat) by (unfold stack_free in *; lia); rw Hm /= app_nil_r
  end;
  repeat f_equal; lia.

(** A collection done by the allocator, or none. *)
Ltac vm_collection_step :=
  first [ apply: rtc_refl
        | apply: rtc_once; split; [simpl; assumption|reflexivity] ].

Section code_le.
  Context `{!typeG Σ}.

  Lemma intptr_code_le l p L c :
    p = vl_code L offset{code_ly}ₗ c → 0 ≤ c ≤ length (vl_prog L) →
    (l ◁ₗ p @ intptr i64 ⊢ l ◁ₗ (WCode c) @ vmword L).
  Proof.
    move=> -> ?. rw /ty_own/=. iDestruct 1 as (v aid ? ? ? ?) "[#Hlib Hl]".
    iExists v. iFrame. iSplit; [done|]. iSplit; [done|]. iExists aid. by iFrame "Hlib".
  Qed.

  (** Roots with repetitions. *)
End code_le.

Lemma collect_roots_sub ws ws' h h' :
  collect ws h h' → (∀ w, w ∈ ws' → w ∈ ws) → collect ws' h h'.
Proof.
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw. apply: HR. by apply: Hsub.
Qed.

(** Entering a copy loop: the fields written so far. *)
Ltac vm_block_fill_start :=
  vm_compare_to_inequalities; rw /blk_tys /= ?Nat.sub_0_r ?Nat.add_1_r /=;
  repeat (apply: tys_le_cons; [first [ apply: ty_le_refl | move=> ?; apply: int_vmword_le; vm_bounds_lia
                                     | move=> ?; apply: intptr_code_le; [simpl; (first [reflexivity | (vm_location_equal_lia; reflexivity)]) | vm_bounds_lia] ] |]);
  apply: tys_le_refl.

(** ** Block headers: [Hd_val(v)] = [((header_t * )v)[-1]] *)
Lemma header_val_wosize n t c : header_val n t c ≫ 10 = n.
Proof.
  rw /header_val Z.shiftr_div_pow2 //. change (2 ^ 10) with 1024.
  have ? := Z.mod_pos_bound c 4. have ? := Z.mod_pos_bound t 256.
  symmetry. apply Z.div_unique with ((c `mod` 4) * 256 + t `mod` 256); lia.
Qed.
#[export] Hint Rewrite header_val_wosize : lithium_rewrite vmh_header_val_wosize.

Lemma hdr_loc_eq l : (l offset{it_layout u64}ₗ -1) = (l offset{value_ly}ₗ -1).
Proof. done. Qed.

Section hdr.
  Context `{!typeG Σ}.

  (** Reading the header of an open block: the place one word before the
      fields, typed by [block_hdr]. *)
  Lemma type_place_block_hdr l β tys it v K T :
    (∃ n t, block_hdr l n t ∗
       ∀ col, typed_place K (l offset{it_layout u64}ₗ -1) Own (header_val n t col @ int u64)
         (λ l2 β2 ty2 typ R, T l2 β2 ty2 (λ _, array value_ly tys)
            (λ ty', (l offset{it_layout u64}ₗ -1) ◁ₗ typ ty' ∗ R ty')))
    ⊢ typed_place (BinOpPCtx (PtrOffsetOp (it_layout u64)) (IntOp it) v ((-1) @ int it) :: K) l β (array value_ly tys) T.
  Proof.
    iIntros "HT" (Φ) "Harr HΦ" => /=. iIntros "Hi".
    iDestruct "HT" as "(%n & %t & Hhdr & HT)".
    unfold int; simpl_type. iDestruct "Hi" as %Hv.
    rw /block_hdr. iDestruct "Hhdr" as (col) "Hh". rw -hdr_loc_eq.
    iDestruct (int_loc_in_bounds with "Hh") as "#Hlib".
    iApply wp_ptr_offset => //; [by apply val_to_of_loc| |].
    { iApply (loc_in_bounds_shorten with "Hlib"). lia. }
    iIntros "!#". iExists _. iSplit => //.
    iApply ("HT" $! col with "Hh"). iIntros (l' β2 ty2 typ R) "Hl' Htyp HT".
    iApply ("HΦ" with "Hl' [Htyp Harr] HT"). iIntros (ty') "Hl'".
    iMod ("Htyp" with "Hl'") as "[? $]". by iFrame.
  Qed.
  Definition type_place_block_hdr_inst := [instance type_place_block_hdr].
  Global Existing Instance type_place_block_hdr_inst | 0.

  (** ... and folding it back after the read. *)
  Lemma simplify_hyp_block_hdr l n t c M T :
    (block_hdr l n t -∗ ‖M‖ T)
    ⊢ simplify_hyp ((l offset{it_layout u64}ₗ -1) ◁ₗ (header_val n t c) @ int u64) M T.
  Proof. iIntros "HT Hl". iApply "HT". rw /block_hdr -hdr_loc_eq. by iExists c. Qed.
  Definition simplify_hyp_block_hdr_inst := [instance simplify_hyp_block_hdr with 0%N].
  Global Existing Instance simplify_hyp_block_hdr_inst.
End hdr.

(** ** ACCUMULATE *)
(** The block of a root after a collection: [h2 !! b = h !! b = Some _]. *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic (vm_find_block ?h2 ?b) _)) =>
  match goal with H1 : h2 !! b = ?h !! b, H2 : ?h !! b = Some _ |- _ =>
    eapply vm_find_block_tac; [rw H1; exact H2 | shelve] end : li_entails.

(** A fresh block while another block is open. *)
Global Hint Extern 4 (LiEntails _ _ (li_tactic (vm_find_block (delete ?b' ?h) ?b) _)) =>
  match goal with H : h !! b = None |- _ =>
    eapply (vm_find_block_tac _ _ _ _ None); [apply lookup_delete_None; right; exact H | shelve] end
  : li_entails.

(** Popping words, from one point of a pop loop to a later one. *)
Lemma stack_tys_drop_le2 `{!typeG Σ} L stk j j' ig :
  (length stk ≤ vl_cap L)%nat → (j ≤ j' ≤ length stk)%nat →
  stack_le ig (stack_tys L (drop j stk)) (stack_tys L (drop j' stk)).
Proof.
  move=> ? ?. have -> : drop j' stk = drop (j' - j) (drop j stk) by rw drop_drop; f_equal; lia.
  apply: stack_tys_drop_le; rw ?length_drop; lia.
Qed.

(** [env_fields h (WPtr b)] is the field list of the block of [b]. *)
Ltac vm_env_fields_rewrite :=
  repeat match goal with
  | H : ?h !! ?b = Some _ |- context [env_fields ?h (ptr_word ?b ?k)] => rw (env_fields_ptr_word _ _ _ _ H)
  | H : ?h !! ?b = Some _, H' : context [env_fields ?h (ptr_word ?b ?k)] |- _ =>
      rw (env_fields_ptr_word _ _ _ _ H) in H'
  | H : ?h !! ?b = Some _ |- context [env_fields ?h (WPtr ?b)] => rw /env_fields /= H /=
  | H : ?h !! ?b = Some _, H' : context [env_fields ?h (WPtr ?b)] |- _ => rw /env_fields /= H /= in H'
  end.

(** Two lookups at the same index give the same value. *)
Ltac vm_same_lookups :=
  repeat match goal with
  | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?i = Some ?b |- _ =>
      tryif constr_eq a b then fail else (rw H1 in H2; injection H2 as H2; subst b)
  end.

Ltac vm_acc_norm :=
  vm_compare_to_inequalities; vm_same_lookups; vm_refine_context; vm_env_fields_rewrite;
  repeat match goal with H : context [drop _ _ !! _] |- _ => rw lookup_drop in H end;
  try rw lookup_drop.

Ltac accumulate_side :=
  vm_acc_norm;
  first [ done
        | unfold header_val in *; vm_bounds_lia
        | apply: collect_root; [eassumption|set_solver]
        | apply: stack_tys_drop_le2; vm_drop_lengths; unfold stack_free in *; simpl in *; lia
        | apply: tys_le_eq; rw /blk_tys /= ?take_0 /= ?app_nil_r; repeat f_equal; unfold stack_free in *; lia
        | vm_block_fill_next
        | vm_block_fill_done
        | vm_collection_step ].

Ltac accumulate_step :=
  vm_acc_norm;
  match goal with
  | H : collect _ ?h ?h2, Hb : ?h !! ?be = Some _ |- handler _ _ _ _ =>
      have ? : h2 !! be = h !! be by (apply: collect_root; [exact H|set_solver])
  end;
  apply: handler_accumulate2; [lia|by etrans|lia|eassumption|eassumption].

(** A pop loop that copies into a block: the copied prefix grows by one. *)
Ltac vm_block_fill_next_normalize :=
  vm_acc_norm; apply: tys_le_eq;
  match goal with
  | |- <[?i := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?j ?s) ?m1) = blk_tys ?L ?pre (take ?j' ?s) ?m2 =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : j' = (j + 1)%nat) by (unfold stack_free in *; lia);
      assert (E2 : m1 = S m2) by (unfold stack_free in *; lia); rw E1 E2;
      apply: blk_tys_copy; [vm_lookup_lia|rw /= ?length_fmap; lia]
  end.

(** Leaving the pop loop extracted into [rocq_accumulate_fill]: the stack
    of its postcondition. *)
Ltac accumulate_pop_stack_lia := vm_acc_norm; f_equal; lia.

(** A full block, as the field list of the postcondition. *)
Ltac vm_block_filled_fields := rw /blk_tys ?fmap_app /= ?app_nil_r; reflexivity.

(** Leaving a copy loop: the block is full. *)
Ltac accumulate_block_filled_lia :=
  vm_acc_norm; rw /blk_tys ?fmap_app -?app_assoc; f_equal;
  match goal with
  | |- (?F <$> take ?j ?s) ++ replicate ?m _ = ?F <$> take ?j' ?s =>
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : m = 0%nat) by (unfold stack_free in *; lia);
      assert (E2 : j = j') by (unfold stack_free in *; lia); rw E1 E2 app_nil_r
  end.

Section place.
  Context `{!typeG Σ}.

  (** A field written through [&Field(v, i)] (by [caml_initialize]): put the
      type of its location back into the block array. *)
  Lemma subsume_array_insert_place A M l (i : nat) l' tys (L2 : A → vmlay) pre ws n T :
    find_in_context (FindLoc l') (λ '(β, ty), ⌜β = Own⌝ ∗
      subsume (l ◁ₗ array value_ly (<[i := ty]> tys)) M
        (λ x, l ◁ₗ array value_ly (blk_tys (L2 x) (pre x) (ws x) (n x))) T)
    ⊢ subsume (l ◁ₗ array value_ly (<[i := place l']> tys)) M
        (λ x, l ◁ₗ array value_ly (blk_tys (L2 x) (pre x) (ws x) (n x))) T.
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
  Definition subsume_array_insert_place_inst := [instance subsume_array_insert_place].
  Global Existing Instance subsume_array_insert_place_inst | 0.
End place.

(** ** MAKEBLOCK: [Atom(tag)] *)
Section atoms.
  Context `{!typeG Σ}.

  (** [(value)p] for a pointer into the atom table, a global allocation. *)
  Lemma type_cast_atoms_ptr_int (p : loc) β L idx (len : nat) it T :
    (⌜0 ≤ idx ≤ len⌝ -∗
      alloc_global (vl_atoms L) ∗ ⌜(vl_atoms L offset{value_ly}ₗ idx).2 ∈ it⌝ ∗
      (p ◁ₗ{β} array_ptr value_ly (vl_atoms L) idx len -∗
       ∀ v, T v ((vl_atoms L offset{value_ly}ₗ idx) @ intptr it)))
    ⊢ typed_un_op p (p ◁ₗ{β} array_ptr value_ly (vl_atoms L) idx len) (CastOp (IntOp it)) PtrOp T.
  Proof.
    iIntros "HT Hp". iEval (rw /ty_own/=) in "Hp". iDestruct "Hp" as "(-> & %Hlay & %Hidx & #Hb)".
    iDestruct ("HT" with "[//]") as "(#Hg & %Hit & HT)".
    iIntros (Φ) "HΦ".
    iAssert (loc_in_bounds (vl_atoms L offset{value_ly}ₗ idx) 0) as "#Hlib".
    { iApply (loc_in_bounds_offset with "Hb"); rw /offset_loc /shift_loc /= ?value_ly_size;
        [done|unfold addr in *; lia|].
      have -> : ly_size (mk_array_layout value_ly len) = (8 * len)%nat by done.
      unfold addr in *. lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hlib") as %[aid Haid].
    have [v' Hv'] := val_of_Z_is_Some (Some aid) it _ Hit.
    iApply (wp_cast_ptr_int _ _ _ _ _ _ (val_to_of_loc _) Haid Hv'). iSplit.
    - iDestruct (alloc_global_alive with "Hg") as "Ha".
      by iApply (alloc_alive_loc_mono with "Ha").
    - iNext. iApply ("HΦ" $! _ ((vl_atoms L offset{value_ly}ₗ idx) @ intptr it)%I with "[] [HT]").
      + unfold intptr; simpl_type. iExists aid. iSplit; [done|]. iSplit.
        { iPureIntro. by apply: val_to_of_Z. }
        iSplit; [iPureIntro; by apply: val_of_Z_to_prov|done].
      + iApply ("HT" with "[]"). rw !/(ty_own (array_ptr _ _ _ _))/=. by iFrame "Hb".
  Qed.
  Definition type_cast_atoms_ptr_int_inst := [instance type_cast_atoms_ptr_int].
  Global Existing Instance type_cast_atoms_ptr_int_inst | 0.

  (** An address one word past an atom header, as an integer, is an atom. *)
  Lemma subsume_intptr_vmword_atom_place A M l β p (L : A → vmlay) (t : A → Z) T :
    (∃ x, ⌜p = vl_atoms (L x) offset{value_ly}ₗ (t x + 1)⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} p @ intptr i64) M (λ x, l ◁ₗ{β} (WAtom (t x)) @ vmword (L x)) T.
  Proof.
    iIntros "(%x & -> & HT) Hl !>". iExists x. iFrame "HT".
    rw /ty_own/=. iDestruct "Hl" as (v aid ? ? ? ?) "[#Hlib Hl]".
    iExists v. iFrame. iSplit; [done|]. iExists aid. by iFrame "Hlib".
  Qed.
  Definition subsume_intptr_vmword_atom_place_inst := [instance subsume_intptr_vmword_atom_place].
  Global Existing Instance subsume_intptr_vmword_atom_place_inst.
End atoms.

Lemma insert0_replicate {A} (x u : A) n :
  (0 < n)%nat → <[0%nat := x]> (replicate n u) = x :: replicate (n - 1) u.
Proof. case: n => [|n] ? //=; [lia|by rw Nat.sub_0_r]. Qed.

(** Entering the copy loop of MAKEBLOCK: field 0 holds [accu]. *)
Ltac vm_mb_entry :=
  vm_compare_to_inequalities; vm_same_lookups; apply: tys_le_eq; rw /blk_tys /= ?take_0 /=;
  match goal with
  | |- <[?i := ?t]> (replicate ?n ?u) = ?t :: replicate ?m ?u =>
      let E1 := fresh "E" in
      assert (E1 : i = 0%nat) by lia; rw E1 insert0_replicate; [f_equal; f_equal; lia | lia]
  end.

(** Leaving the copy loop of MAKEBLOCK. *)
Lemma blk_tys_full `{!typeG Σ} L pre ws m : m = 0%nat → blk_tys L pre ws m = pre ++ (ws `at_type` vmword L)%I.
Proof. move=> ->. by rw /blk_tys app_nil_r. Qed.
Ltac vm_mb_exit :=
  vm_acc_norm; rw blk_tys_full; [simpl; repeat f_equal; unfold stack_free in *; lia | unfold stack_free in *; lia].

Ltac makeblock_step :=
  vm_acc_norm; try case_bool_decide;
  first [ exfalso; lia | apply: handler_makeblock_zero; first [eassumption | lia]
        | apply: handler_makeblock_pos; first [eassumption | lia] ].

Ltac makeblock_side :=
  vm_compare_to_inequalities; vm_same_lookups; try case_bool_decide;
  first [ done | solve [exfalso; lia] | solve [f_equal; lia] | solve [apply: rtc_refl] | solve [vm_collection_step]
        | solve [vm_mb_entry] | solve [vm_block_fill_next_normalize] | solve [vm_mb_exit] | solve [accumulate_block_filled_lia] | solve [accumulate_side]
        | solve [makeblock_step] ].
