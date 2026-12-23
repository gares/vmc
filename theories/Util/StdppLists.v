(** * Generic lemmas on stdpp's lists and finite maps

    Facts on [!!], [!!!], [<[ ]>], [drop], [take], [replicate], [NoDup],
    [Forall2] and [gmap] that stdpp does not provide, the bridge
    [nth_error_lookup] between Stdlib's [nth_error] and stdpp's [!!], and
    fresh keys of a [gmap]. No MetaRocq. *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap.

(** ** Lists *)

Lemma nth_error_lookup {A} (l : list A) n : nth_error l n = l !! n.
Proof. by elim: l n => [|x l IH] [|n] //=. Qed.

Lemma lookup_total_nth {A} `{Inhabited A} (l : list A) i x : nth_error l i = Some x → l !!! i = x.
Proof. rw nth_error_lookup. exact: list_lookup_total_correct. Qed.

Lemma lookup_sig {A} (l : list A) i : (i < length l)%nat → {w | l !! i = Some w}.
Proof.
move=> H. case E: (l !! i) => [w|]; first by exists w.
exfalso. move/lookup_ge_None_1: E. lia.
Qed.

Lemma lookup_total_eq_Some {A} `{!Inhabited A} (l : list A) i j :
  i = j → (j < length l)%nat → l !! i = Some (l !!! j).
Proof. move=> -> ?. by apply: list_lookup_lookup_total_lt. Qed.

Lemma lookup_mid {A} (l1 l2 : list A) x x' j :
  (l1 ++ x :: l2) !! j = Some x' → j = length l1 → x' = x.
Proof. move=> H Ej. subst j. rw lookup_app_r // Nat.sub_diag in H. by case: H. Qed.

Lemma lookup_rest {A} (l1 l2 : list A) x x' j k :
  (l1 ++ x :: l2) !! j = Some x' → j = (length l1 + 1 + k)%nat → l2 !! k = Some x'.
Proof.
move=> H Ej. subst j. rw lookup_app_r in H; try lia.
have E : (length l1 + 1 + k - length l1 = S k)%nat by lia.
by rw E in H.
Qed.

Lemma lookup_rest_cons {A} (x : A) l2 x' j k :
  (x :: l2) !! j = Some x' → j = S k → l2 !! k = Some x'.
Proof. move=> H Ej. by subst j. Qed.

Lemma insert_take_app {A} (l stk : list A) N p w :
  (p < N)%nat → (N ≤ length l)%nat → l !! p = Some w → <[p := w]> (take N l ++ stk) = take N l ++ stk.
Proof. move=> ? ? ?. apply: list_insert_id. rw lookup_app_l ?length_take; try lia. by rw lookup_take_lt. Qed.

Lemma insert_drop_app {A} (l stk : list A) N p w :
  (p + N < length l)%nat → l !! (N + p)%nat = Some w → <[p := w]> (drop N l ++ stk) = drop N l ++ stk.
Proof. move=> ? ?. apply: list_insert_id. rw lookup_app_l ?length_drop; try lia. by rw lookup_drop. Qed.

Lemma insert0_replicate {A} (x u : A) n :
  (0 < n)%nat → <[0%nat := x]> (replicate n u) = x :: replicate (n - 1) u.
Proof. case: n => [|n] ? //=; [lia|by rw Nat.sub_0_r]. Qed.

Lemma drop_app_cons_len {A} (l1 l2 : list A) x n : n = S (length l1) → drop n (l1 ++ x :: l2) = l2.
Proof. move=> ->. have -> : S (length l1) = (length l1 + 1)%nat by lia. by rw -drop_drop drop_app_length. Qed.

Lemma drop_args3 {A} (l1 : list A) y l2 l3 n :
  n = (length l1 + S (length l2))%nat → drop n (l1 ++ y :: l2 ++ l3) = l3.
Proof. move=> ->. elim: l1 => [|a l1 IH] /=; [by rw drop_app_length|exact IH]. Qed.

Lemma elem_of_cons_app_sub {A} (aw e : A) (pre stk g : list A) :
  ∀ w, w ∈ e :: stk ++ g → w ∈ aw :: e :: (pre ++ stk) ++ g.
Proof. move=> w. rw !elem_of_cons !elem_of_app. tauto. Qed.

Lemma nodup_final {A} (x1 x2 x3 x4 x5 : A) :
  NoDup [x1; x2; x3; x4] → x5 ∉ [x1; x2; x3; x4] → NoDup [x4; x3; x2; x1; x5].
Proof.
rw !NoDup_cons !not_elem_of_cons => - [[H12 [H13 [H14 _]]] [[H23 [H24 _]] [[H34 _] _]]]
  [H51 [H52 [H53 [H54 _]]]].
do !split; try apply not_elem_of_nil; try constructor; congruence.
Qed.

Lemma nodup_final5 {A} (x1 x2 x3 x4 y x5 : A) :
  NoDup [x1; x2; x3; x4; y] → x5 ∉ [x1; x2; x3; x4; y] →
  NoDup [x4; x3; x2; x1; x5] ∧ y ∉ [x4; x3; x2; x1; x5].
Proof.
move=> H1 H2. rw !NoDup_cons !not_elem_of_cons in H1 H2 |- *.
intuition (try congruence; try apply: not_elem_of_nil; try constructor).
Qed.

(** ** [Forall2] *)

Lemma Forall2_drop_le {A B} {P : A → B → Prop} {l k m n} :
  Forall2 P l (drop m k) → (m ≤ n)%nat → Forall2 P (drop (n - m) l) (drop n k).
Proof.
move=> H Hle. rw {2}(_ : n = m + (n - m))%nat; try lia.
rw -drop_drop. exact: Forall2_drop.
Qed.

Lemma Forall2_mem_impl {A B} (P : A → B → Prop) (C : B → Prop) xs ys :
  Forall2 (λ x y, C y → P x y) xs ys → (∀ y, y ∈ ys → C y) → Forall2 P xs ys.
Proof.
elim=> [|x y xs' ys' Hxy _ IH] HC; constructor.
- apply: Hxy. apply: HC. by left.
- apply: IH => y' Hy'. apply: HC. by right.
Qed.

Lemma Forall2_tr {A B} (C : B → Prop) (P Q : A → B → Prop) vs us :
  (∀ v u, C u → P v u → Q v u) → (∀ u, u ∈ us → C u) → Forall2 P vs us → Forall2 Q vs us.
Proof.
move=> F Hk Hvs. apply: (Forall2_mem_impl _ C) Hk.
apply: Forall2_impl Hvs _ => v u Hv Hc. exact: F Hc Hv.
Qed.

(** ** Options and decisions *)

Lemma guard_bind_inv {A} (P : Prop) `{!Decision P} (f : P → option A) r :
  guard P ≫= f = Some r → ∃ p, f p = Some r.
Proof. case_guard => //= Hf. by eexists. Qed.

Lemma bool_decide_gt0 (n : Z) : bool_decide (n > 0)%Z = bool_decide (0 < n)%Z.
Proof. apply bool_decide_ext. lia. Qed.

Lemma carry_c_true (b : bool) : bool_decide (bool_to_Z b ≠ 0)%Z = b.
Proof. by case: b. Qed.

(** ** Finite maps *)

Section gmap.
Context `{Countable K} {A : Type}.
Implicit Types (m h : gmap K A) (R S : gset K).

Lemma map_filter_elem_lookup R m b :
  b ∈ R → filter (λ kv, kv.1 ∈ R) m !! b = m !! b.
Proof.
move=> Hb. case E: (m !! b) => [bl|].
- exact: map_lookup_filter_Some_2.
- apply map_lookup_filter_None_2. by left.
Qed.

Lemma map_filter_inter S R m :
  filter (λ kv, kv.1 ∈ R) (filter (λ kv, kv.1 ∈ S) m) = filter (λ kv, kv.1 ∈ S ∩ R) m.
Proof.
rw map_filter_filter. apply map_filter_ext=> i x _ /=. rw elem_of_intersection. tauto.
Qed.

Lemma map_filter_inter_None S R m k :
  filter (λ kv, kv.1 ∈ S) m !! k = None → filter (λ kv, kv.1 ∈ S ∩ R) m !! k = None.
Proof.
move=> /map_lookup_filter_None [Hk|Hk]; apply map_lookup_filter_None; [by left|right].
move=> x Hx /= /elem_of_intersection [HS _]. exact: Hk x Hx HS.
Qed.

Lemma lookup_Some_None_ne m b1 b2 bl : m !! b1 = Some bl → m !! b2 = None → b1 ≠ b2.
Proof. move=> H1 H2 E. subst b2. by rw H1 in H2. Qed.

Lemma Forall_insert_None m y bl l :
  Forall (λ b, m !! b = None) l → y ∉ l → Forall (λ b, <[y:=bl]> m !! b = None) l.
Proof.
move=> /Forall_forall Hl Hy. apply Forall_forall => b Hb.
apply lookup_insert_None. split; first exact: Hl.
move=> E. subst y. contradiction.
Qed.

Lemma insert_fresh_subseteq h h' b bl :
  h ⊆ h' → h !! b = None → h ⊆ <[b := bl]> h'.
Proof.
move=> Hs Hb. apply/map_subseteq_spec => b0 bl0 H0.
rw lookup_insert_ne; try congruence. exact: lookup_weaken H0 Hs.
Qed.

Context `{!Infinite K}.

Lemma fresh_key h : ∃ b, h !! b = None.
Proof. exists (fresh (dom h)). apply/not_elem_of_dom. exact: is_fresh. Qed.

Lemma fresh_keys h k :
  ∃ l, length l = k ∧ NoDup l ∧ Forall (λ b, h !! b = None) l.
Proof.
exists (fresh_list k (dom h)). split; first exact: length_fresh_list.
split; first exact: NoDup_fresh_list.
apply/Forall_forall => b Hb. apply/not_elem_of_dom. exact: fresh_list_is_fresh Hb.
Qed.

Lemma fresh_keys5 h :
  ∃ b1 b2 b3 b4 b5, NoDup [b1; b2; b3; b4; b5] ∧ Forall (λ b, h !! b = None) [b1; b2; b3; b4; b5].
Proof.
have [l [Hl [Hnd Hf]]] := fresh_keys h 5.
case: l Hl Hnd Hf => [|b1 [|b2 [|b3 [|b4 [|b5 [|? ?]]]]]] //= _ Hnd Hf.
by exists b1, b2, b3, b4, b5.
Qed.

End gmap.
