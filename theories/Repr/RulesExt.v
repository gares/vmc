(** * Lithium rules and tactics for c/src/vm_ext.c *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model ModelExt Types Rules.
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
#[export] Hint Rewrite nat_pidx1 nat_pidx2 nat_pidx3 nat_pidx4 nat_pidx5 nat_pidx6 nat_pidx7
  using lia : lithium_rewrite.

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
Ltac vmx_stack_push := apply: stack_le_push; [unfold stack_free in *; lia|rw ?elem_of_cons; tauto].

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
#[export] Hint Rewrite nat_pidx_sym nat_pidx_sym1 @lookup_total_cons_pos @lookup_total_fmap_lt
  using lia : lithium_rewrite.

(** [y = l !!! i] or [(a :: l) !! n = Some y] from a hypothesis [l !! j = Some y]. *)
Ltac vmx_lookup_total :=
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
Ltac vmx_lookup_cons :=
  match goal with
  | |- (?a :: ?l) !! ?n = Some ?y =>
      let E := fresh "E" in assert (E : n = S (n - 1)%nat) by lia;
      rw E /=; vm_lookup
  end.

Lemma nat_pidx7' (c l : nat) : (l < c)%nat →
  (c - l - 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - (c - S l) - 1 = 6)%nat.
Proof. lia. Qed.
#[export] Hint Rewrite nat_pidx7' using lia : lithium_rewrite.

Global Instance word_inhabited : Inhabited word := populate (WInt 0).
Lemma lookup_total_at_type `{!typeG Σ} L (l : list word) (i : nat) :
  (i < length l)%nat → ((l `at_type` vmword L)%I : list type) !!! i = ((l !!! i) @ vmword L)%I.
Proof.
  move=> ?. have [w Hw] : is_Some (l !! i) by apply lookup_lt_is_Some_2.
  rw !list_lookup_total_alt list_lookup_fmap Hw //.
Qed.
#[export] Hint Rewrite @lookup_total_at_type using lia : lithium_rewrite.
