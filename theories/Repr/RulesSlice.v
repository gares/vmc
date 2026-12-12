(** * Lithium rules for the allocating handlers with loops (GRAB, CLOSURE,
    ACCUMULATE, MAKEBLOCK) and for SWITCH *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types Rules ModelSlice.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** ** Partially initialised blocks

    The field types of a fresh block while a loop fills it: a prefix [pre],
    the words [ws] already copied, and [n] uninitialised fields. Opaque, so
    that loop invariants match it syntactically. *)
Definition blk_tys `{!typeG Σ} (L : vmlay) (pre : list type) (ws : list word) (n : nat) : list type :=
  pre ++ (ws `at_type` vmword L)%I ++ replicate n (uninit value_ly).
Global Typeclasses Opaque blk_tys.
Arguments blk_tys : simpl never.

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
#[export] Hint Rewrite @length_blk_tys : lithium_rewrite.
#[export] Hint Rewrite @blk_tys_lookup_uninit using vm_blk_solve : lithium_rewrite.
#[export] Hint Rewrite @blk_tys_lookup_pre using vm_blk_solve : lithium_rewrite.

(** [vm_refine] after turning [Z.compare] hypotheses (as Lithium leaves
    [¬ (x >= y)]) into inequalities that [lia] reads. *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic vm_refine _)) =>
  vm_compares; vm_refine; eapply vm_refine_tac; shelve : li_entails.
Ltac vm_side2 := vm_compares; vm_side.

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

Ltac vm_blk_step :=
  vm_compares; apply: tys_le_eq;
  match goal with
  | |- <[?j := (?w @ vmword ?L)%I]> (blk_tys ?L ?pre (take ?k ?stk) ?m1) = blk_tys ?L ?pre (take (?k + 1) ?stk) ?m2 =>
      let Em := fresh "Em" in
      assert (Em : m1 = S m2) by (unfold stack_free in *; lia); rw Em;
      apply: blk_tys_copy; [vm_lookup|simpl; lia]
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
Ltac vm_loc_eq :=
  match goal with
  | |- ?l offset{?ly}ₗ ?i = ?l offset{?ly}ₗ ?j =>
      let E := fresh "E" in assert (E : i = j) by lia; rw E
  end.

(** After a copy loop: the copied prefix is the whole block. *)
Ltac vm_blk_exit :=
  vm_compares;
  match goal with
  | |- (_ ++ replicate ?m _) = _ =>
      let Hm := fresh "Hm" in
      assert (Hm : m = 0%nat) by (unfold stack_free in *; lia); rw Hm /= app_nil_r
  end;
  repeat f_equal; lia.

(** A collection done by the allocator, or none. *)
Ltac vm_gc :=
  first [ apply: rtc_refl
        | apply: rtc_once; split; [simpl; assumption|reflexivity] ].

(** ** The VM stack after a push, before a call

    A function called after [*--sp = accu] (CLOSURE) needs the stack in
    [stkptr L ws] form, with [ws] an evar of the callee's specification.
    [vm_stack_shape] reads [ws] off the type of the stack array when it is
    [stack_tys L ws0] with one pushed word inserted. *)
Definition vm_stack_shape `{!typeG Σ} (ty : type) (T : option (list word) → iProp Σ) : iProp Σ :=
  ∃ o, T o.
Arguments vm_stack_shape : simpl never.
Global Typeclasses Opaque vm_stack_shape.

Lemma vm_stack_shape_tac `{!typeG Σ} Δ M ty o (T : option (list word) → iProp Σ) :
  LiEntailsShelved Δ M (T o) → LiEntails Δ M (li_tactic (vm_stack_shape ty) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_stack_shape => HT.
  rw environments.envs_entails_unseal in HT *. rw HT. apply li_modal_mono. iIntros "?". by iExists o.
Qed.

Global Hint Extern 10 (LiEntails _ _ (li_tactic (vm_stack_shape ?ty0) _)) =>
  let ty := eval cbn [snd fst] in ty0 in
  lazymatch ty with
  | array _ (<[?j := (?w @ vmword _)%I]> (stack_tys ?L ?ws0)) =>
      first [ assert_succeeds (assert ((j < stack_free L ws0)%nat) by (unfold stack_free in *; lia));
              eapply (vm_stack_shape_tac _ _ _ (Some (w :: ws0)))
            | eapply (vm_stack_shape_tac _ _ _ None) ]
  | _ => eapply (vm_stack_shape_tac _ _ _ None)
  end; shelve : li_entails.

Section stack_shape.
  Context `{!typeG Σ}.

  Lemma subsume_array_ptr_stkptr_shape A M l β ly base idx len (L2 : A → vmlay) ws2 T :
    find_in_context (FindLoc base) (λ '(β', ty), base ◁ₗ{β'} ty -∗
      li_tactic (vm_stack_shape ty) (λ o,
        ∃ x, ⌜ly = value_ly⌝ ∗ ⌜base = vl_stk (L2 x)⌝ ∗
          ⌜match o with Some ws => ws2 x = ws | None => True end⌝ ∗
          ⌜idx = stack_free (L2 x) (ws2 x)⌝ ∗ ⌜len = vl_cap (L2 x)⌝ ∗ T x))
    ⊢ subsume (l ◁ₗ{β} array_ptr ly base idx len) M (λ x, l ◁ₗ{β} stkptr (L2 x) (ws2 x)) T.
  Proof.
    iIntros "(%p & Hb & HT) Hl". destruct p as [β' ty]. iDestruct ("HT" with "Hb") as "HT".
    rw /li_tactic /vm_stack_shape. iDestruct "HT" as (o x) "(-> & -> & _ & -> & -> & HT)".
    iModIntro. iExists x. iFrame.
  Qed.
  Definition subsume_array_ptr_stkptr_shape_inst := [instance subsume_array_ptr_stkptr_shape].
  Global Existing Instance subsume_array_ptr_stkptr_shape_inst | 0.

End stack_shape.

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
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> b Hb. apply: HR. by apply: Hsub.
Qed.

(** Entering a copy loop: the fields written so far. *)
Ltac vm_blk_entry :=
  vm_compares; rw /blk_tys /= ?Nat.sub_0_r ?Nat.add_1_r /=;
  repeat (apply: tys_le_cons; [first [ apply: ty_le_refl | move=> ?; apply: int_vmword_le; vm_arith
                                     | move=> ?; apply: intptr_code_le; [simpl; (first [reflexivity | (vm_loc_eq; reflexivity)]) | vm_arith] ] |]);
  apply: tys_le_refl.

(** CLOSURE: the collection happens after the push, with [accu] twice among
    the roots. *)
Ltac vm_gc_closure :=
  apply: rtc_once; split; [simpl|reflexivity];
  match goal with H : collect _ _ _ |- _ =>
    apply: (collect_roots_sub _ _ _ _ H); move=> w; case_bool_decide; set_solver end.

Ltac vm_closure_handler :=
  vm_compares; apply: handler_closure'; first [eassumption | lia].

(** ** Calling a function after a push (CLOSURE)

    The callee's stack [ws] is an evar when the stack pointer is checked;
    the check of its index is postponed to the end, by which time [ws] has
    been found from the type of the stack array. *)
Section push_call.
  Context `{!typeG Σ}.

  Lemma simplify_goal_stkptr_late l β L ws M T :
    (∃ idx, l ◁ₗ{β} array_ptr value_ly (vl_stk L) idx (vl_cap L) ∗ (T ∗ ⌜idx = stack_free L ws⌝))
    ⊢ simplify_goal M (l ◁ₗ{β} stkptr L ws) T.
  Proof. iIntros "(%idx & Hl & HT & ->)". rw /simplify_goal. iFrame. by iModIntro. Qed.
  Definition simplify_goal_stkptr_late_inst := [instance simplify_goal_stkptr_late with 30%N].
  Global Existing Instance simplify_goal_stkptr_late_inst.

  (** A pushed word, on its way to a callee. *)
  Lemma stack_tys_push_eq L w ws0 j :
    (length ws0 < vl_cap L)%nat → j = (stack_free L ws0 - 1)%nat →
    <[j := (w @ vmword L)%I]> (stack_tys L ws0) = stack_tys L (w :: ws0).
  Proof.
    move=> Hlt ->. rw /stack_tys /stack_free fmap_cons /=.
    set n := (vl_cap L - S (length ws0))%nat.
    have -> : (vl_cap L - length ws0 = S n)%nat by rw /n; lia.
    rw replicate_S_end -app_assoc /=.
    match goal with |- <[?i := _]> _ = _ =>
      have -> : i = (length (replicate n (uninit value_ly)) + 0)%nat by rw length_replicate /n; lia end.
    by rw insert_app_r.
  Qed.

  Lemma subsume_array_stack_push A M l j w L ws0 `{!CanSolve (j = stack_free L ws0 - 1 ∧ length ws0 < vl_cap L)%nat}
      (L2 : A → vmlay) (ws2 : A → list word) T :
    (∃ x, ⌜L2 x = L⌝ ∗ ⌜ws2 x = w :: ws0⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (<[j := (w @ vmword L)%I]> (stack_tys L ws0))) M
        (λ x, l ◁ₗ array value_ly (stack_tys (L2 x) (ws2 x))) T.
  Proof.
    unfold CanSolve in *. iIntros "(%x & %HL & %Hws & HT) Hl !>". iExists x. iFrame "HT".
    rw HL Hws -(stack_tys_push_eq _ _ _ j) //; lia.
  Qed.
  Definition subsume_array_stack_push_inst := [instance subsume_array_stack_push].
  Global Existing Instance subsume_array_stack_push_inst | 0.
End push_call.
