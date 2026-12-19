(** * Lithium rules and tactics for c/src/vm_ext.c *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model ModelExt Types Rules RulesStack.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** Stack offsets after a push: [free - 1 + k - free = k - 1]. *)
Lemma nat_pidx1 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 - (c - l) = 0)%nat. Proof. lia. Qed.
Lemma nat_pidx2 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 - (c - l) = 1)%nat. Proof. lia. Qed.
Lemma nat_pidx3 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 + 1 - (c - l) = 2)%nat. Proof. lia. Qed.
Lemma nat_pidx4 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 + 1 + 1 - (c - l) = 3)%nat. Proof. lia. Qed.
Lemma nat_pidx5 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 + 1 + 1 + 1 - (c - l) = 4)%nat. Proof. lia. Qed.
Lemma nat_pidx6 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 + 1 + 1 + 1 + 1 - (c - l) = 5)%nat. Proof. lia. Qed.
Lemma nat_pidx7 (c l : nat) : (l < c)%nat → (c - l - 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - (c - l) = 6)%nat. Proof. lia. Qed.
#[export] Hint Rewrite nat_pidx1 using lia : lithium_rewrite vmh_nat_pidx1.
#[export] Hint Rewrite nat_pidx2 using lia : lithium_rewrite vmh_nat_pidx2.
#[export] Hint Rewrite nat_pidx3 using lia : lithium_rewrite vmh_nat_pidx3.
#[export] Hint Rewrite nat_pidx4 using lia : lithium_rewrite vmh_nat_pidx4.
#[export] Hint Rewrite nat_pidx5 using lia : lithium_rewrite vmh_nat_pidx5.
#[export] Hint Rewrite nat_pidx6 using lia : lithium_rewrite vmh_nat_pidx6.
#[export] Hint Rewrite nat_pidx7 using lia : lithium_rewrite vmh_nat_pidx7.

(** [list_subequiv] is monotone in the ignored indices. *)
Lemma list_subequiv_mono {A} ig1 ig2 (l1 l2 : list A) :
  list_subequiv ig1 l1 l2 → (∀ i, i ∈ ig1 → i ∈ ig2) → list_subequiv ig2 l1 l2.
Proof. move=> H Hsub i. case: (H i) => Hlen Heq. split => // Hi. apply: Heq => ?. by apply: Hi; apply: Hsub. Qed.

(** Pushing one word, when the pushed slot is among the written ones. *)
Lemma stack_le_push `{!typeG Σ} L a stk ig :
  (length stk < vl_cap L)%nat → (vl_cap L - length stk - 1)%nat ∈ ig →
  stack_le ig (stack_tys L stk) (stack_tys L (a :: stk)).
Proof.
  move=> ? ?. apply: subequiv_stack_le. apply: (list_subequiv_mono [(vl_cap L - length stk - 1)%nat]).
  - by apply: stack_tys_push.
  - move=> i /list_elem_of_singleton -> //.
Qed.
Ltac vm_stack_push_lia := apply: stack_le_push; [unfold stack_free in *; lia|rw ?elem_of_cons; tauto].

(** Reading [sp[n]] right after a push, for a symbolic [n ≥ 1]. *)
Lemma nat_pidx_sym (c l k : nat) : (l < c)%nat → (c - l - 1 + k - (c - S l) = k)%nat.
Proof. lia. Qed.
Lemma nat_pidx_sym1 (c l k : nat) : (l < c)%nat → (1 ≤ k)%nat → (c - l - 1 + k - (c - l) = k - 1)%nat.
Proof. lia. Qed.
Lemma lookup_total_cons_pos {A} `{!Inhabited A} (x : A) l (n : nat) :
  (1 ≤ n)%nat → (x :: l) !!! n = l !!! (n - 1)%nat.
Proof. move=> ?. destruct n as [|n]; [lia|]. by rw /= Nat.sub_0_r. Qed.
Lemma lookup_total_fmap_lt {A B} `{!Inhabited A} `{!Inhabited B} (f : A → B) l (i : nat) :
  (i < length l)%nat → (f <$> l) !!! i = f (l !!! i).
Proof. move=> ?. by rw list_lookup_total_fmap. Qed.
#[export] Hint Rewrite nat_pidx_sym using lia : lithium_rewrite vmh_nat_pidx_sym.
#[export] Hint Rewrite nat_pidx_sym1 using lia : lithium_rewrite vmh_nat_pidx_sym1.
#[export] Hint Rewrite @lookup_total_cons_pos using lia : lithium_rewrite vmh_lookup_total_cons_pos.
#[export] Hint Rewrite @lookup_total_fmap_lt using lia : lithium_rewrite vmh_lookup_total_fmap_lt.

(** [y = l !!! i] or [(a :: l) !! n = Some y] from a hypothesis [l !! j = Some y]. *)
Ltac vm_lookup_total_lia :=
  match goal with
  | H : ?l !! ?j = Some ?y |- ?y = lookup_total ?i ?l =>
      first [ by rw list_lookup_total_alt H
            | let E := fresh "E" in assert (E : i = j) by (unfold stack_free in *; lia);
              rw E list_lookup_total_alt H; done ]
  | H : ?l !! ?j = Some ?y |- lookup_total ?i ?l = ?y =>
      first [ by rw list_lookup_total_alt H
            | let E := fresh "E" in assert (E : i = j) by (unfold stack_free in *; lia);
              rw E list_lookup_total_alt H; done ]
  end.
Ltac vm_lookup_cons_lia :=
  match goal with
  | |- (?a :: ?l) !! ?n = Some ?y =>
      let E := fresh "E" in assert (E : n = S (n - 1)%nat) by lia;
      rw E /=; vm_lookup_lia
  end.

Lemma nat_pidx7' (c l : nat) : (l < c)%nat →
  (c - l - 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - (c - S l) - 1 = 6)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite nat_pidx7' using lia : lithium_rewrite vmh_nat_pidx7p.

Lemma lookup_total_at_type `{!typeG Σ} L (l : list word) (i : nat) :
  (i < length l)%nat → ((l `at_type` vmword L)%I : list type) !!! i = ((l !!! i) @ vmword L)%I.
Proof.
  move=> ?. have [w Hw] : is_Some (l !! i) by apply lookup_lt_is_Some_2.
  rw !list_lookup_total_alt list_lookup_fmap Hw //.
Qed.
#[export] Hint Rewrite @lookup_total_at_type using lia : lithium_rewrite vmh_lookup_total_at_type.

(** Small indices given up to arithmetic: [l !!! n] with [n = k] for
    [k ≤ 3] (used after [sp = sp + slot - k] in [APPTERMk]). *)
Ltac vmx_idx_lia :=
  match goal with
  | |- ?n = ?n => fail 1
  | |- _ => unfold stack_free in *; lia
  end.
Lemma lookup_total_idx0 {A} `{!Inhabited A} (l : list A) (n : nat) : n = 0%nat → l !!! n = l !!! 0%nat.
Proof. by move=> ->. Qed.
Lemma lookup_total_idx1 {A} `{!Inhabited A} (l : list A) (n : nat) : n = 1%nat → l !!! n = l !!! 1%nat.
Proof. by move=> ->. Qed.
Lemma lookup_total_idx2 {A} `{!Inhabited A} (l : list A) (n : nat) : n = 2%nat → l !!! n = l !!! 2%nat.
Proof. by move=> ->. Qed.
#[export] Hint Rewrite @lookup_total_idx0 using vmx_idx_lia : lithium_rewrite vmh_lookup_total_idx0.
#[export] Hint Rewrite @lookup_total_idx1 using vmx_idx_lia : lithium_rewrite vmh_lookup_total_idx1.
#[export] Hint Rewrite @lookup_total_idx2 using vmx_idx_lia : lithium_rewrite vmh_lookup_total_idx2.

(** [APPTERMk]: the [k] arguments slide up over the [s - k] other words of the
    frame; the written slots are ignored ([ig]), the others are popped. *)
Lemma stack_le_appterm `{!typeG Σ} L stk (k s : nat) ig :
  (length stk ≤ vl_cap L)%nat → (k ≤ s ≤ length stk)%nat →
  (∀ j, (vl_cap L - length stk + s - k ≤ j < vl_cap L - length stk + s)%nat → j ∈ ig) →
  stack_le ig (stack_tys L stk) (stack_tys L (take k stk ++ drop s stk)).
Proof.
  move=> Hle Hks Hig. rw /stack_le /stack_tys /stack_free !length_app !length_replicate !length_fmap
    length_app length_take length_drop.
  split; [lia|]. move=> i Hi.
  have Hi' : ¬ (vl_cap L - length stk + s - k ≤ i < vl_cap L - length stk + s)%nat.
  { move=> ?. apply: Hi. by apply: Hig. }
  destruct (decide (i < vl_cap L - length stk)%nat).
  - left. rw !lookup_app_l ?length_replicate; [|lia|lia]. rw !lookup_replicate_2 //; lia.
  - destruct (decide (i < vl_cap L - length stk + s - k)%nat).
    + right. have [w Hw] : is_Some (stk !! (i - (vl_cap L - length stk))%nat)
        by apply lookup_lt_is_Some_2; lia.
      eexists _. split; [|split].
      * rw lookup_app_r ?length_replicate; [|lia]. by rw list_lookup_fmap Hw.
      * rw lookup_app_l ?length_replicate; [|lia]. rw lookup_replicate_2 //; lia.
      * done.
    + left. rw !lookup_app_r ?length_replicate; [|lia|lia].
      rw !list_lookup_fmap lookup_app_r length_take; [|lia]. rw lookup_drop. f_equal. f_equal. lia.
Qed.
Ltac appterm_stack_le_lia k :=
  vm_refine_context; vm_lookups;
  apply: (stack_le_appterm _ _ k);
  [vm_bounds_lia|vm_bounds_lia|move=> ? ?; rw ?elem_of_cons ?elem_of_nil; unfold stack_free in *; simpl in *; lia].

(** Reading a stack slot puts its type back ([<[i:=ty]> tys] with
    [tys !! i = Some ty]); remove such inserts, so that later accesses at a
    symbolic index see [stack_tys] again. *)
Lemma stack_tys_lookup_at `{!typeG Σ} L ws (i j : nat) w :
  (length ws ≤ vl_cap L)%nat → i = (vl_cap L - length ws + j)%nat → ws !! j = Some w →
  stack_tys L ws !! i = Some (w @ vmword L)%I.
Proof.
  move=> ? -> Hw. rw /stack_tys /stack_free lookup_app_r length_replicate; [|lia].
  have -> : (vl_cap L - length ws + j - (vl_cap L - length ws))%nat = j by lia.
  by rw list_lookup_fmap Hw.
Qed.
Ltac vmx_stack_lookup_at j :=
  apply: (stack_tys_lookup_at _ _ _ j);
  [unfold stack_free in *; simpl in *; lia|unfold stack_free in *; simpl in *; lia|done].
Ltac vmx_insert_id_solve :=
  first [ rw list_lookup_insert_ne; [vmx_insert_id_solve|unfold stack_free in *; simpl in *; lia]
        | vmx_stack_lookup_at 0%nat | vmx_stack_lookup_at 1%nat | vmx_stack_lookup_at 2%nat ].
#[export] Hint Rewrite @list_insert_id using vmx_insert_id_solve : lithium_rewrite vmh_list_insert_id.

Lemma nat_add_sub1_sub (a k : nat) : (1 ≤ k)%nat → (a + k - 1 - a = k - 1)%nat.
Proof. lia. Qed.
Lemma nat_add_sub2_sub (a k : nat) : (2 ≤ k)%nat → (a + k - 2 - a = k - 2)%nat.
Proof. lia. Qed.
Lemma nat_add_sub3_sub (a k : nat) : (3 ≤ k)%nat → (a + k - 3 - a = k - 3)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite nat_add_sub1_sub using lia : lithium_rewrite vmh_nat_add_sub1_sub.
#[export] Hint Rewrite nat_add_sub2_sub using lia : lithium_rewrite vmh_nat_add_sub2_sub.
#[export] Hint Rewrite nat_add_sub3_sub using lia : lithium_rewrite vmh_nat_add_sub3_sub.
Lemma lookup_cons2_fmap_fold {A B} (f : A → B) x y l (n : nat) :
  (f x :: f y :: (f <$> l)) !! n = f <$> ((x :: y :: l) !! n).
Proof. by rw -list_lookup_fmap. Qed.
Lemma lookup_cons3_fmap_fold {A B} (f : A → B) x y z l (n : nat) :
  (f x :: f y :: f z :: (f <$> l)) !! n = f <$> ((x :: y :: z :: l) !! n).
Proof. by rw -list_lookup_fmap. Qed.
#[export] Hint Rewrite @lookup_cons3_fmap_fold : lithium_rewrite vmh_lookup_cons3_fmap_fold.
#[export] Hint Rewrite @lookup_cons2_fmap_fold : lithium_rewrite vmh_lookup_cons2_fmap_fold.
(** Fold a mapped cons back, so that a lookup at a symbolic index is a lookup
    in a mapped list. *)
Lemma lookup_cons_fmap_fold {A B} (f : A → B) x l (n : nat) :
  (f x :: (f <$> l)) !! n = f <$> ((x :: l) !! n).
Proof. by rw -list_lookup_fmap. Qed.
#[export] Hint Rewrite @lookup_cons_fmap_fold : lithium_rewrite vmh_lookup_cons_fmap_fold.
