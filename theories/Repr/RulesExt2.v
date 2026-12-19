(** * Lithium rules for the handlers of c/src/vm_ext.c that move a variable
    number of words on the VM stack in a loop (APPTERM, PUSHFIELDS, RESTART,
    PUSHACCMANY)

    The stack is accessed at offsets [sp + i] with a loop variable [i], or
    [sp + first], which the fast rules of [RulesStack.v] (constant offsets)
    do not cover. During these loops the stack array is kept as a
    [stack_gap_tys L ws j n]: the stack [ws] of the end of the loop, whose
    words [j .. j+n-1] are not written yet (uninitialised). Reads and writes
    at a symbolic offset compute the slot by [lia]; a write of the first
    missing word closes one slot of the gap. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelExt2 Types Rules RulesStack RulesSlice RulesExt.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

Definition stack_gap_tys `{!typeG Σ} (L : vmlay) (ws : list word) (j n : nat) : list type :=
  replicate (stack_free L ws) (uninit value_ly) ++ (take j ws `at_type` vmword L)%I ++
  replicate n (uninit value_ly) ++ (drop (j + n) ws `at_type` vmword L)%I.
Global Typeclasses Opaque stack_gap_tys.
Arguments stack_gap_tys : simpl never.

Section gap.
  Context `{!typeG Σ}.

  (** The slot [i] of the array. *)
  Lemma stack_gap_lookup L ws j n i :
    (j + n ≤ length ws)%nat →
    stack_gap_tys L ws j n !! i =
      if decide (i < stack_free L ws)%nat then Some (uninit value_ly)
      else if decide (i - stack_free L ws < j ∨ j + n ≤ i - stack_free L ws)%nat
        then (λ w, (w @ vmword L)%I) <$> ws !! (i - stack_free L ws)%nat
      else Some (uninit value_ly).
  Proof.
    move=> Hjn. rw /stack_gap_tys. set F := stack_free L ws.
    case: (decide (i < F)%nat) => Hi.
    { rw lookup_app_l ?length_replicate //. by apply lookup_replicate_2. }
    rw lookup_app_r ?length_replicate; [|lia].
    case: decide => Hp.
    - case: (decide (i - F < j)%nat) => Hj.
      + rw lookup_app_l ?length_fmap ?length_take; [|lia].
        by rw list_lookup_fmap lookup_take_lt.
      + rw lookup_app_r ?length_fmap ?length_take; [|lia].
        rw lookup_app_r ?length_replicate; [|lia].
        rw list_lookup_fmap lookup_drop. do 2 f_equal. lia.
    - rw lookup_app_r ?length_fmap ?length_take; [|lia].
      rw lookup_app_l ?length_replicate; [|lia]. apply lookup_replicate_2. lia.
  Qed.

  Lemma length_stack_gap_tys L ws j n :
    (j + n ≤ length ws)%nat → length (stack_gap_tys L ws j n) = (stack_free L ws + length ws)%nat.
  Proof.
    move=> ?. rw /stack_gap_tys !length_app !length_fmap length_replicate length_take
      length_replicate length_drop. lia.
  Qed.

  Lemma stack_gap_lookup_word L ws j n idx :
    0 ≤ idx → (stack_free L ws ≤ Z.to_nat idx)%nat →
    (Z.to_nat idx - stack_free L ws < j ∨ j + n ≤ Z.to_nat idx - stack_free L ws)%nat →
    (Z.to_nat idx - stack_free L ws < length ws)%nat → (j + n ≤ length ws)%nat →
    0 ≤ idx ∧ stack_gap_tys L ws j n !! Z.to_nat idx =
      Some ((ws !!! (Z.to_nat idx - stack_free L ws)%nat) @ vmword L)%I.
  Proof.
    move=> ? ? ? Hl ?. split; [done|]. rw stack_gap_lookup //.
    rw decide_False; last lia. rw decide_True //.
    have [w Hw] := lookup_lt_is_Some_2 _ _ Hl. by rw Hw list_lookup_total_alt Hw.
  Qed.

  Lemma stack_gap_lookup_gap L ws j n idx :
    0 ≤ idx → (stack_free L ws ≤ Z.to_nat idx)%nat →
    (j ≤ Z.to_nat idx - stack_free L ws < j + n)%nat → (j + n ≤ length ws)%nat →
    0 ≤ idx ∧ stack_gap_tys L ws j n !! Z.to_nat idx = Some (uninit value_ly).
  Proof.
    move=> ? ? ? ?. split; [done|]. rw stack_gap_lookup //.
    rw decide_False; last lia. rw decide_False //. lia.
  Qed.

  Lemma stack_gap_insert_word L ws j n idx w :
    (stack_free L ws ≤ Z.to_nat idx)%nat →
    (Z.to_nat idx - stack_free L ws < j ∨ j + n ≤ Z.to_nat idx - stack_free L ws)%nat →
    (Z.to_nat idx - stack_free L ws < length ws)%nat → (j + n ≤ length ws)%nat →
    <[Z.to_nat idx := (w @ vmword L)%I]> (stack_gap_tys L ws j n) =
      stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) j n.
  Proof.
    move=> ? ? ? ?. have HF : stack_free L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) = stack_free L ws.
    { by rw /stack_free length_insert. }
    apply: list_eq => i. rw list_lookup_insert (stack_gap_lookup L ws) //.
    rw (stack_gap_lookup L (<[_ := w]> ws)); last by rw length_insert.
    rw HF length_stack_gap_tys //.
    case: decide => [ [<- ?] | Hne].
    - rw decide_False; last lia. rw decide_True // list_lookup_insert_eq //.
    - repeat case: decide => //; intros. rw list_lookup_insert_ne //. lia.
  Qed.

  Lemma stack_gap_insert_first L ws j n idx w :
    (stack_free L ws ≤ Z.to_nat idx)%nat → (Z.to_nat idx - stack_free L ws = j)%nat →
    (0 < n)%nat → (j + n ≤ length ws)%nat →
    <[Z.to_nat idx := (w @ vmword L)%I]> (stack_gap_tys L ws j n) =
      stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) (S j) (n - 1).
  Proof.
    move=> ? Hp ? ?. have HF : stack_free L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) = stack_free L ws.
    { by rw /stack_free length_insert. }
    apply: list_eq => i. rw list_lookup_insert (stack_gap_lookup L ws) //.
    rw (stack_gap_lookup L (<[_ := w]> ws)); last by rw length_insert; lia.
    rw HF length_stack_gap_tys //.
    case: decide => [ [<- ?] | Hne].
    - rw decide_False; last lia. rw decide_True; last lia. rw list_lookup_insert_eq //. lia.
    - repeat case: decide => //; intros; try lia; rw ?list_lookup_insert_ne //; lia.
  Qed.

  Lemma stack_gap_insert_last L ws j n idx w :
    (stack_free L ws ≤ Z.to_nat idx)%nat → (Z.to_nat idx - stack_free L ws = j + n - 1)%nat →
    (0 < n)%nat → (j + n ≤ length ws)%nat →
    <[Z.to_nat idx := (w @ vmword L)%I]> (stack_gap_tys L ws j n) =
      stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) j (n - 1).
  Proof.
    move=> ? Hp ? ?. have HF : stack_free L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) = stack_free L ws.
    { by rw /stack_free length_insert. }
    apply: list_eq => i. rw list_lookup_insert (stack_gap_lookup L ws) //.
    rw (stack_gap_lookup L (<[_ := w]> ws)); last by rw length_insert; lia.
    rw HF length_stack_gap_tys //.
    case: decide => [ [<- ?] | Hne].
    - rw decide_False; last lia. rw decide_True; last lia. rw list_lookup_insert_eq //. lia.
    - repeat case: decide => //; intros; try lia; rw ?list_lookup_insert_ne //; lia.
  Qed.

  (** The free slot just above the top of the stack, at a symbolic offset
      (PUSHACCMANY's [sp[size - 1] = accu] after [sp -= size]). *)
  Lemma stack_tys_lookup_top L ws idx :
    0 ≤ idx → (Z.to_nat idx + 1 = stack_free L ws)%nat →
    0 ≤ idx ∧ stack_tys L ws !! Z.to_nat idx = Some (uninit value_ly).
  Proof.
    move=> ? ?. split; [done|]. rw /stack_tys lookup_app_l ?length_replicate; [|lia].
    apply: lookup_replicate_2. lia.
  Qed.

  Lemma stack_tys_insert_top L ws idx w :
    (Z.to_nat idx + 1 = stack_free L ws)%nat →
    <[Z.to_nat idx := (w @ vmword L)%I]> (stack_tys L ws) = stack_tys L (w :: ws).
  Proof.
    move=> H. rw /stack_tys.
    have Em : stack_free L ws = S (stack_free L ws - 1) by lia.
    have HF : stack_free L (w :: ws) = (stack_free L ws - 1)%nat by move: H; rw /stack_free /=; lia.
    have Ei : Z.to_nat idx = (stack_free L ws - 1)%nat by lia.
    rw HF Ei. move: (stack_free L ws - 1)%nat Em => m ->.
    by rw replicate_S_end -app_assoc insert_app_r_alt length_replicate // Nat.sub_diag /=.
  Qed.

  Lemma stack_gap_full L ws j : (j ≤ length ws)%nat → stack_gap_tys L ws j 0 = stack_tys L ws.
  Proof. move=> ?. by rw /stack_gap_tys /stack_tys /= Nat.add_0_r -fmap_app take_drop. Qed.

  (** Entering a loop that fills [n] new words. *)
  Lemma stack_tys_gap_entry L stk ws n :
    drop n ws = stk → length ws = (n + length stk)%nat → (length ws ≤ vl_cap L)%nat →
    stack_tys L stk = stack_gap_tys L ws 0 n.
  Proof.
    move=> Hd Hl ?. rw /stack_gap_tys /stack_tys /= Hd.
    have -> : stack_free L stk = (stack_free L ws + n)%nat by rw /stack_free; lia.
    by rw replicate_add -app_assoc.
  Qed.

  Lemma tys_le_gap_eq L ws1 ws2 j1 j2 n1 n2 :
    ws1 = ws2 → j1 = j2 → n1 = n2 → tys_le (stack_gap_tys L ws1 j1 n1) (stack_gap_tys L ws2 j2 n2).
  Proof. move=> -> -> ->. apply tys_le_refl. Qed.

  Lemma stack_le_tys_le l1 l2 : stack_le [] l1 l2 → tys_le l1 l2.
  Proof.
    move=> [Hlen Hle]. split; [done|]. move=> i t1 t2 H1 H2 l.
    case: (Hle i (not_elem_of_nil _)) => [Heq|[t [Ht [Hu Hop]]]].
    - rw H1 H2 in Heq. by simplify_eq.
    - rw H1 in Ht. rw H2 in Hu. simplify_eq. by apply: slot_le_uninit.
  Qed.

  Lemma tys_le_array l tys1 tys2 :
    tys_le tys1 tys2 → l ◁ₗ array value_ly tys1 ⊢ l ◁ₗ array value_ly tys2.
  Proof.
    move=> [Hlen Hle]. rw !/(ty_own (array _ _))/=. iIntros "(%Hly & #Hb & Hl)".
    rw -Hlen. iSplit; [done|]. iSplit; [done|].
    iApply (big_sepL_impl2 with "Hl"); [done|]. iIntros "!>" (k t1 t2 H1 H2) "Ht".
    by iApply (Hle k t1 t2 H1 H2).
  Qed.

  (** Subsuming the stack array into a gap view (loop invariants)... *)
  Lemma subsume_array_stack_gap A M l tys1 (L : A → vmlay) ws j n T :
    (∃ x, ⌜tys_le tys1 (stack_gap_tys (L x) (ws x) (j x) (n x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly tys1) M
        (λ x, l ◁ₗ array value_ly (stack_gap_tys (L x) (ws x) (j x) (n x))) T.
  Proof. iIntros "(%x & %Hle & HT) Hl !>". iExists x. iFrame "HT". by iApply tys_le_array. Qed.
  Definition subsume_array_stack_gap_inst := [instance subsume_array_stack_gap].
  Global Existing Instance subsume_array_stack_gap_inst | 0.

  (** ... and a gap view into the stack of a specification. *)
  Lemma subsume_stack_gap_tys A M l L ws j n (L2 : A → vmlay) ws2 T :
    (∃ x, ⌜tys_le (stack_gap_tys L ws j n) (stack_tys (L2 x) (ws2 x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_gap_tys L ws j n)) M
        (λ x, l ◁ₗ array value_ly (stack_tys (L2 x) (ws2 x))) T.
  Proof. iIntros "(%x & %Hle & HT) Hl !>". iExists x. iFrame "HT". by iApply tys_le_array. Qed.
  Definition subsume_stack_gap_tys_inst := [instance subsume_stack_gap_tys].
  Global Existing Instance subsume_stack_gap_tys_inst | 0.
End gap.

(** ** Arithmetic of the stack geometry *)
Create Rewrite HintDb vg_len.
#[export] Hint Rewrite @length_app @length_take @length_drop @length_insert @length_cons
  @length_replicate : vg_len.
#[export] Hint Rewrite Nat.min_l Nat.min_r using lia : vg_len.

(** Total lookups given by a hypothesis [l !! i = Some w], in the goal and
    the hypotheses. *)
Ltac vm_gap_total_lookups_rewrite :=
  repeat match goal with
  | H : ?l !! ?i = Some _ |- context [?l !!! ?i] => rw (list_lookup_total_alt l i) H /=
  | H : ?l !! ?i = Some _, H' : context [?l !!! ?i] |- _ => rw (list_lookup_total_alt l i) H /= in H'
  end.

Ltac vg_lia_full :=
  vm_compare_to_inequalities; vm_gap_total_lookups_rewrite; vm_env_fields_rewrite; unfold stack_free in *; autorewrite with vg_len in *; lia.

(** A faster variant for the arithmetic inside the Lithium tactics: only the
    goal is normalised, and the hypotheses with [min] or total lookups (the
    stack capacity of the precondition) are dropped first. *)
Ltac vg_clear_noise :=
  repeat match goal with
  | H : context [Nat.min _ _] |- _ => clear H
  | H : context [lookup_total _ _] |- _ => clear H
  end.
Ltac vg_lia_goal :=
  vm_compare_to_inequalities;
  repeat match goal with H : ?l !! ?i = Some _ |- context [?l !!! ?i] => rw (list_lookup_total_alt l i) H /= end;
  vm_env_fields_rewrite; vg_clear_noise; unfold stack_free; autorewrite with vg_len; lia.

Ltac vm_gap_lia := first [ vg_lia_goal | vg_lia_full ].

(** ** Lithium tactics: reads and writes in a gap view *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic (stack_lookup ?wr (stack_gap_tys ?L ?ws ?j ?n) ?idx) _)) =>
  first [ eapply (stack_lookup_some _ _ wr _ idx ((ws !!! (Z.to_nat idx - stack_free L ws)%nat) @ vmword L)%I);
          [ apply: stack_gap_lookup_word; vg_lia_goal | shelve ]
        | eapply (stack_lookup_some _ _ wr _ idx (uninit value_ly));
          [ apply: stack_gap_lookup_gap; vg_lia_goal | shelve ] ] : li_entails.

Global Hint Extern 5 (LiEntails _ _ (li_tactic (stack_put (stack_gap_tys ?L ?ws ?j ?n) ?idx
                                                   (with_refinement (vmword ?L) ?w)) _)) =>
  first [ eapply (stack_put_tac _ _ _ idx _
            (stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) (S j) (n - 1)));
          [ apply: stack_gap_insert_first; vg_lia_goal | shelve ]
        | eapply (stack_put_tac _ _ _ idx _
            (stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) j (n - 1)));
          [ apply: stack_gap_insert_last; vg_lia_goal | shelve ]
        | eapply (stack_put_tac _ _ _ idx _
            (stack_gap_tys L (<[(Z.to_nat idx - stack_free L ws)%nat := w]> ws) j n));
          [ apply: stack_gap_insert_word; vg_lia_goal | shelve ] ] : li_entails.

(** Reads and writes of the free slot just above the top of a [stack_tys] at
    an offset that the views of [RulesStack.v] do not parse. *)
Ltac vg_no_view tys idx :=
  tryif first [ let r := vs_locate tys idx in idtac | let r := vs_slocate tys idx in idtac ]
  then fail else idtac.

Ltac vg_put_top :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (stack_put (stack_tys ?L ?ws) ?idx (with_refinement (vmword ?L) ?w)) _) =>
      vg_no_view (stack_tys L ws) idx;
      eapply (stack_put_tac _ _ _ idx _ (stack_tys L (w :: ws)));
      [ apply: stack_tys_insert_top; vm_gap_lia | shelve ]
  end.

Global Hint Extern 5 (LiEntails _ _ (li_tactic (stack_lookup ?wr (stack_tys ?L ?ws) ?idx) _)) =>
  vg_no_view (stack_tys L ws) idx;
  eapply (stack_lookup_some _ _ wr _ idx (uninit value_ly));
  [ apply: stack_tys_lookup_top; vm_gap_lia | shelve ] : li_entails.
Global Hint Extern 5 (LiEntails _ _ (li_tactic (stack_put (stack_tys _ _) _ _) _)) =>
  vg_put_top : li_entails.
Global Hint Extern 5 (LiEntails _ _ (li_tactic (stack_put_read (stack_tys _ _) _ _ _) _)) =>
  eapply stack_put_read_tac; vg_put_top : li_entails.

(** ** List lemmas for the side conditions *)

(** APPTERM: after the words [k ..] of the [m] arguments are copied [d]
    words up. *)
Definition slide_ws (stk : list word) (d m k : nat) : list word :=
  take (d + k) stk ++ take (m - k) (drop k stk) ++ drop (d + m) stk.
Arguments slide_ws : simpl never.

Lemma slide_ws_lookup stk d m k i :
  (k ≤ m)%nat → (d + m ≤ length stk)%nat →
  slide_ws stk d m k !! i =
    if decide (i < d + k)%nat then stk !! i else if decide (i < d + m)%nat then stk !! (i - d)%nat
    else stk !! i.
Proof.
  move=> ? ?. rw /slide_ws. case: decide => ?.
  { rw lookup_app_l ?length_take; [|lia]. by rw lookup_take_lt. }
  rw lookup_app_r ?length_take; [|lia]. case: decide => ?.
  - rw lookup_app_l ?length_take ?length_drop; [|lia]. rw lookup_take_lt; [|lia].
    rw lookup_drop. f_equal. lia.
  - rw lookup_app_r ?length_take ?length_drop; [|lia]. rw lookup_drop. f_equal. lia.
Qed.

Lemma length_slide_ws stk d m k :
  (k ≤ m)%nat → (d + m ≤ length stk)%nat → length (slide_ws stk d m k) = length stk.
Proof. move=> ? ?. rw /slide_ws !length_app !length_take length_drop length_drop. lia. Qed.
#[export] Hint Rewrite length_slide_ws using lia : vg_len.

(** The index of a total lookup in the gap view of APPTERM's loop
    ([slide_ws] at the loop variable, or the [min] of the length of its
    [take] once that is normalised) is not a constant: the hints
    [lookup_total_idx0..2] (RulesExt.v), whose [lia] takes about a second on
    the loop's context, are not tried there. *)
Ltac vmx_idx_lia ::=
  match goal with
  | |- ?n = ?n => fail 1
  | |- context [slide_ws _ _ _ _] => fail 1
  | |- context [Nat.min _ _] => fail 1
  | |- _ => unfold stack_free in *; lia
  end.

Lemma slide_ws_init stk d m : (d + m ≤ length stk)%nat → slide_ws stk d m m = stk.
Proof. move=> ?. by rw /slide_ws Nat.sub_diag /= take_drop. Qed.

Lemma slide_ws_step stk d m k k' p q :
  (0 < k ≤ m)%nat → (d + m ≤ length stk)%nat → p = (d + k - 1)%nat → q = (k - 1)%nat → k' = (k - 1)%nat →
  <[p := slide_ws stk d m k !!! q]> (slide_ws stk d m k) = slide_ws stk d m k'.
Proof.
  move=> ? ? -> -> ->. have Hq : slide_ws stk d m k !!! (k - 1)%nat = stk !!! (k - 1)%nat.
  { rw !list_lookup_total_alt slide_ws_lookup; [|lia|lia]. by rw decide_True; last lia. }
  rw Hq. apply: list_eq => i. rw list_lookup_insert length_slide_ws; [|lia|lia].
  rw !slide_ws_lookup; [|lia|lia|lia|lia].
  case: decide => [ [<- ?] | ?].
  - rw decide_False; last lia. rw decide_True; last lia.
    have [w Hw] : is_Some (stk !! (k - 1)%nat) by apply lookup_lt_is_Some_2; lia.
    rw list_lookup_total_alt Hw /=. rw -Hw. f_equal. lia.
  - repeat case: decide => //; intros; try lia; f_equal; lia.
Qed.

Lemma slide_ws_final stk d m :
  slide_ws stk d m 0 = take d stk ++ (take m stk ++ drop (d + m) stk).
Proof. by rw /slide_ws Nat.add_0_r Nat.sub_0_r drop_0. Qed.

(** Popping the [d] top words. *)
Lemma tys_le_stack_pop `{!typeG Σ} L ws1 ws2 :
  (length (ws1 ++ ws2) ≤ vl_cap L)%nat →
  tys_le (stack_tys L (ws1 ++ ws2)) (stack_tys L ws2).
Proof.
  move=> ?. apply: stack_le_tys_le.
  have := stack_tys_drop_le L (ws1 ++ ws2) (length ws1) []. rw drop_app_length. apply => //.
  rw length_app. lia.
Qed.

(** PUSHACCMANY *)
#[export] Hint Rewrite length_pushaccmany_stk using lia : vg_len.

(** The loop step [sp[i - 1] = sp[first + i]] (downwards, [p = i - 1]). *)
Lemma pushaccmany_stk_step first size a stk p q :
  0 ≤ first → (Z.to_nat first ≤ length stk)%nat →
  (p < Z.to_nat size - 1)%nat → q = (p + Z.to_nat first + 1)%nat →
  <[p := pushaccmany_stk first size a stk !!! q]> (pushaccmany_stk first size a stk) =
    pushaccmany_stk first size a stk.
Proof.
  move=> ? ? ? ->. apply: list_insert_id.
  rw pushaccmany_stk_lookup_lt //. apply: list_lookup_lookup_total_lt.
  rw length_pushaccmany_stk; lia.
Qed.

(** Entering the loop, after [sp[size - 1] = accu]. *)
Lemma drop_pushaccmany_stk_eq first size a stk n ws :
  n = (Z.to_nat size - 1)%nat → ws = a :: stk → drop n (pushaccmany_stk first size a stk) = ws.
Proof. move=> -> ->. exact: drop_pushaccmany_stk. Qed.

(** PUSHFIELDS and RESTART: the [k]-th copied field. *)
Lemma insert_take_app {A} (l stk : list A) N p w :
  (p < N)%nat → (N ≤ length l)%nat → l !! p = Some w → <[p := w]> (take N l ++ stk) = take N l ++ stk.
Proof. move=> ? ? ?. apply: list_insert_id. rw lookup_app_l ?length_take; [|lia]. by rw lookup_take_lt. Qed.

Lemma insert_drop_app {A} (l stk : list A) N p w :
  (p + N < length l)%nat → l !! (N + p)%nat = Some w → <[p := w]> (drop N l ++ stk) = drop N l ++ stk.
Proof. move=> ? ?. apply: list_insert_id. rw lookup_app_l ?length_drop; [|lia]. by rw lookup_drop. Qed.

Lemma drop_app_len {A} (l1 l2 : list A) n : n = length l1 → drop n (l1 ++ l2) = l2.
Proof. move=> ->. by rw drop_app_length. Qed.
Lemma drop_app_cons_len {A} (l1 l2 : list A) x n : n = S (length l1) → drop n (l1 ++ x :: l2) = l2.
Proof. move=> ->. have -> : S (length l1) = (length l1 + 1)%nat by lia. by rw -drop_drop drop_app_length. Qed.
Lemma lookup_total_eq_Some {A} `{!Inhabited A} (l : list A) i j :
  i = j → (j < length l)%nat → l !! i = Some (l !!! j).
Proof. move=> -> ?. by apply: list_lookup_lookup_total_lt. Qed.

(** ** Side conditions of the four handlers *)
Ltac vg_arith := vm_compare_to_inequalities; vm_gap_total_lookups_rewrite; vm_env_fields_rewrite; autorewrite with vg_len in *; vm_bounds_lia.

(** The words written by a loop step are those of the final stack. *)
Ltac vg_ws :=
  vm_gap_total_lookups_rewrite; vm_env_fields_rewrite;
  first [ apply: slide_ws_step; vm_gap_lia
        | apply: pushaccmany_stk_step; vm_gap_lia
        | apply: insert_take_app; [vm_gap_lia|vm_gap_lia|vm_lookup_lia]
        | apply: insert_drop_app; [vm_gap_lia|vm_lookup_lia] ].

Ltac vg_tys :=
  lazymatch goal with
  (* loop entry *)
  | |- tys_le (stack_tys _ _) (stack_gap_tys _ (slide_ws ?stk ?d ?m ?K) _ _) =>
      apply: tys_le_eq; rw stack_gap_full; [|lia]; f_equal;
      (have -> : K = m by lia); rw slide_ws_init; [done|lia]
  | |- tys_le (stack_tys _ _) (stack_gap_tys _ (pushaccmany_stk _ _ _ _) _ _) =>
      apply: tys_le_eq; apply: stack_tys_gap_entry;
      [ apply: drop_pushaccmany_stk_eq; [vm_gap_lia|done] | vm_gap_lia | vm_gap_lia ]
  | |- tys_le (stack_tys _ _) (stack_gap_tys _ _ ?J _) =>
      apply: tys_le_eq; try (have -> : J = 0%nat by lia);
      apply: stack_tys_gap_entry; vm_gap_total_lookups_rewrite; vm_env_fields_rewrite;
      first [ apply: drop_app_len; vm_gap_lia | apply: drop_app_cons_len; vm_gap_lia | vm_gap_lia ]
  (* loop step *)
  | |- tys_le (stack_gap_tys _ _ _ _) (stack_gap_tys _ _ _ _) =>
      apply: tys_le_gap_eq; [vg_ws|vm_gap_lia|vm_gap_lia]
  (* loop exit, APPTERM: the other words of the frame are popped *)
  | |- tys_le (stack_gap_tys _ (slide_ws ?stk ?d ?m ?K) _ _) (stack_tys _ (take _ _ ++ drop ?s _)) =>
      vm_compare_to_inequalities; rw stack_gap_full; [|lia];
      (have -> : K = 0%nat by lia); rw slide_ws_final; (have -> : (d + m)%nat = s by lia);
      apply: tys_le_stack_pop; vm_gap_lia
  | |- tys_le (stack_gap_tys _ _ _ ?N) (stack_tys _ _) =>
      apply: tys_le_eq; (have -> : N = 0%nat by vm_gap_lia); rw stack_gap_full; [|vm_gap_lia]; f_equal;
      vm_gap_total_lookups_rewrite; done
  end.

Ltac vg_handler :=
  vm_gap_total_lookups_rewrite;
  lazymatch goal with
  | |- handler_x _ APPTERM _ _ =>
      apply: hx_appterm_lookup; [lia|eassumption|vm_lookup_lia|lia|lia|lia|eassumption|eassumption|lia]
  | |- handler_x _ PUSHFIELDS _ _ => apply: hx_pushfields_lookup; [lia|eassumption|lia|eassumption|lia]
  | |- handler_x _ RESTART _ _ =>
      apply: hx_restart_env; [eassumption|vm_gap_lia|vm_lookup_lia|vm_env_fields_rewrite; lia]
  | |- handler_x _ PUSHACCMANY _ _ =>
      apply: hx_pushaccmany_lookup; [lia|eassumption|vm_lookup_lia|lia|lia|lia|];
      apply: lookup_total_eq_Some; vm_gap_lia
  end.

Ltac vm_gap_side :=
  lazymatch goal with
  | |- tys_le _ _ => vg_tys
  | |- handler_x _ _ _ _ => vg_handler
  | |- _ => first [ vm_gap_lia | vg_arith ]
  end.
