(** * Generic list lemmas on Stdlib and MetaRocq.Utils

    Facts on [Forall], [Forall2], [forallb], [All], [All2], [All2i],
    [OnOne2], [nth_error], [firstn]/[skipn], [map2] that neither Stdlib nor
    MetaRocq.Utils provides, and the confluence of a relation with the
    diamond property. Exports [ListsStd]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From Equations.Type Require Import Relation.
From Equations Require Import Equations.
From VMC.Util Require Export ListsStd.
Import ListNotations.

(** ** Lists *)

Lemma ne_app_l {A} (l1 l2 : list A) : l1 <> [] -> l1 ++ l2 <> [].
Proof. by case: l1. Qed.

Lemma ne_app_r {A} (l1 l2 : list A) : l2 <> [] -> l1 ++ l2 <> [].
Proof. by move=> H /app_eq_nil [_ /H]. Qed.

Lemma ne_cons_app {A} (x : A) l1 l2 : (x :: l1) ++ l2 <> [].
Proof. by []. Qed.

Lemma app_eq_r {A} (W rest : list A) : W ++ rest = rest -> W = [].
Proof. by move=> /(f_equal (@length _)); rw length_app; case: W => //= *; lia. Qed.

Lemma cons_neq {A} (x : A) l : x :: l <> l.
Proof. by move=> /(f_equal (@length _)) /=; lia. Qed.

Lemma app_cons_neq {A} (W : list A) x l : W ++ x :: l <> l.
Proof. by move=> /(f_equal (@length _)); rw length_app /=; lia. Qed.

Lemma length_concat_app {A} (l : list (list A)) c : #|c| <= #|concat l ++ c|.
Proof. rw length_app; lia. Qed.

Lemma concat_repeat_S {A} (x : list A) j :
  concat (repeat x (S j)) = concat (repeat x j) ++ x.
Proof. by rw (_ : S j = j + 1) ?repeat_app ?concat_app /= ?app_nil_r //; lia. Qed.

Lemma list_len_ind {A} (P : list A -> Prop) :
  (forall l, (forall l', #|l'| < #|l| -> P l') -> P l) -> forall l, P l.
Proof.
move=> H l; have [n Hn] : exists n, #|l| < n by exists (S #|l|).
elim: n l Hn => [|n IH] l Hl; first lia.
by apply: H => l' Hl'; apply: IH; lia.
Qed.

Lemma nil_or_snoc {A} (ys : list A) : (ys = []) + ∑ ys0 y, ys = ys0 ++ [y].
Proof.
elim/list_rect: ys => [|y ys [->|[ys0 [y' ->]]]]; first by left.
- by right; exists [], y.
- by right; exists (y :: ys0), y'.
Qed.

Lemma rev_eq {A} (l : list A) : rev l = List.rev l.
Proof. by elim: l => // a l IH; rw rev_cons IH. Qed.

Lemma map_rev_app {A B} (f : A -> B) vs ρ :
  map f (List.rev vs ++ ρ) = List.rev (map f vs) ++ map f ρ.
Proof. by rw map_app map_rev. Qed.

Lemma map_cst_length {A B} (c : B) (l : list A) (l' : list A) :
  #|l| = #|l'| -> map (fun _ => c) l = map (fun _ => c) l'.
Proof. by elim: l l' => [|x l ih] [|x' l'] //= [/ih ->]. Qed.

Lemma map_app_cons_id {A} (f : A -> A) l1 x l2 :
  map f (l1 ++ x :: l2) = l1 ++ x :: l2 -> [× map f l1 = l1, f x = x & map f l2 = l2].
Proof. by elim: l1 => [|y l1 ih] /= [e1 e2]; [|case: (ih e2) => -> -> ->]; rw ?e1. Qed.

Lemma map_eq_split {A B} (f : A -> B) l l1 x l2 :
  map f l = l1 ++ x :: l2 ->
  ∑ l1' x' l2', [× l = l1' ++ x' :: l2', l1 = map f l1', x = f x' & l2 = map f l2'].
Proof.
elim: l1 l => [|y l1 ih] [|z l] //= [e1 e2].
- by exists [], z, l; subst.
- have [l1' [x' [l2' [-> -> -> ->]]]] := ih _ e2.
  by exists (z :: l1'), x', l2'; subst.
Qed.

Lemma In_list_size {A} (f : A -> nat) x l : In x l -> f x <= list_size f l.
Proof. by elim: l => //= y l IH [<-|/IH]; lia. Qed.

Lemma prefix_app_l {A} (l1 l2 l : list A) : is_prefix (l1 ++ l2) l -> is_prefix l1 l.
Proof. by move=> [l3 ->]; exists (l2 ++ l3); rw app_assoc. Qed.

Lemma prefix_refl {A} (l : list A) : is_prefix l l.
Proof. by exists []; rw app_nil_r. Qed.

(** ** [nth_error], [nth], [firstn], [skipn], [seq], [map2] *)

Lemma nth_error_firstn_lt {A} (l : list A) n i : i < n -> nth_error (firstn n l) i = nth_error l i.
Proof.
elim: l n i => [|x l IH] [|n] [|i] H //=; try lia.
by apply: IH; lia.
Qed.

Lemma nth_error_set_nth {A} (σ : list A) l x l' :
  l < #|σ| -> nth_error (firstn l σ ++ x :: skipn (S l) σ) l' =
              if l' =? l then Some x else nth_error σ l'.
Proof.
elim: σ l l' => [|y σ IH] [|l] [|l'] /= H; try lia; try done.
by rw IH //; lia.
Qed.

Lemma nth_error_map_seq {A} (f : nat -> A) s n j :
  j < n -> nth_error (map f (seq s n)) j = Some (f (s + j)).
Proof.
elim: n s j => [|n IH] s [|j] Hj /=; try lia.
- by rw Nat.add_0_r.
- by rw IH; [lia|congr (Some (f _)); lia].
Qed.

Lemma nth_map_seq {A} (f : nat -> A) s n i d :
  nth i (map f (seq s n)) d = if i <? n then f (s + i) else d.
Proof.
elim: n s i => [|n IH] s [|i] //=; first by rw Nat.add_0_r.
by rw IH Nat.add_succ_r.
Qed.

Lemma nth_zeros c l : Forall (fun a => a = 0) l -> nth c l 0 = 0.
Proof. by move=> H; elim: H c => [|a l' -> _ IH] [|c] //=; case: c. Qed.

Lemma nth_error_map2 {A B C} (f : A -> B -> C) l1 l2 n x y :
  nth_error l1 n = Some x -> nth_error l2 n = Some y -> nth_error (map2 f l1 l2) n = Some (f x y).
Proof.
elim: l1 l2 n => [|a l1 IH] [|b l2] [|n] //=.
- by move=> [<-] [<-].
- exact: IH.
Qed.

Lemma nth_error_map2_inv {A B C} (f : A -> B -> C) l1 l2 n x :
  nth_error (map2 f l1 l2) n = Some x ->
  exists a b, nth_error l1 n = Some a /\ nth_error l2 n = Some b /\ x = f a b.
Proof.
elim: l1 l2 n => [|a l1 IH] [|b l2] [|n] //=; first by move=> [<-]; exists a, b.
exact: IH.
Qed.

Lemma length_map2_eq {A B C} (f : A -> B -> C) l1 l2 :
  #|l1| = #|l2| -> #|map2 f l1 l2| = #|l1|.
Proof. by elim: l1 l2 => [|a l1 IH] [|b l2] //= [/IH ->]. Qed.

(** ** [Forall] and [forallb] *)

Lemma Forall_and_impl {A} (P Q R : A -> Prop) l :
  Forall P l -> Forall Q l -> (forall x, P x -> Q x -> R x) -> Forall R l.
Proof. by move=> HP HQ H; elim: HP HQ => // x l' Hx _ IH /Forall_cons_iff [Hq Hl]; constructor; auto. Qed.

Lemma map_fix_Forall {A} (Q : A -> bool) (f : A -> A) l :
  Forall (fun x => Q x -> f x = x) l -> forallb Q l -> map f l = l.
Proof. by elim=> //= x l' Hx _ IH /andP [/Hx -> /IH ->]. Qed.

Lemma forallb_and_split {A} (f h : A -> bool) l :
  forallb (fun x => f x && h x) l = forallb f l && forallb h l.
Proof. by elim: l => //= x l ->; case: (f x); case: (h x); case: (forallb f l). Qed.

Lemma forallb_andb2 {A} (f g : A -> bool) l :
  forallb f l -> forallb g l -> forallb (fun x => f x && g x) l.
Proof. by elim: l => //= x l ih /andP[-> h1] /andP[-> h2]; exact: ih. Qed.

Lemma forallb_ext_Forall {A} (f h : A -> bool) l :
  Forall (fun x => f x = h x) l -> forallb f l = forallb h l.
Proof. by elim=> //= x l' -> _ ->. Qed.

Lemma forallb_rev_app {A} (p : A -> bool) vs ρ :
  forallb p (List.rev vs ++ ρ) = forallb p vs && forallb p ρ.
Proof. by rw forallb_app forallb_rev. Qed.

Lemma forallb_map_eq {A} (p : A -> bool) (h : A -> A) l :
  Forall (fun x => p (h x) = p x) l -> forallb p (map h l) = forallb p l.
Proof. by elim=> //= x l' -> _ ->. Qed.

Lemma forallb_map_Forall {A B} (p : B -> bool) (f : A -> B) (l : list A) :
  Forall (fun x => p (f x)) l -> forallb p (map f l).
Proof. by elim=> //= x l' -> _ ->. Qed.

Lemma forallb_impl_Forall {A} (p q : A -> bool) l :
  Forall (fun x => p x -> q x) l -> forallb p l -> forallb q l.
Proof. by elim=> //= x l' Hx _ IH /andP [/Hx -> /IH]. Qed.

Lemma forallb_Forall_and {A} (P : A -> Prop) (b : A -> bool) (Q : A -> Prop) l :
  Forall P l -> forallb b l -> (forall x, P x -> b x -> Q x) -> Forall Q l.
Proof.
move=> HP; elim: HP => //= x l' Hx _ IH /andP [Hb Hl] H.
by constructor; [apply: H | apply: IH].
Qed.

Lemma Forall_and_forallb {A} (P Q : A -> Prop) (b : A -> bool) l :
  Forall P l -> Forall Q l -> (forall x, P x -> Q x -> b x) -> forallb b l.
Proof.
move=> HP; elim: HP => //= x l' Hx _ IH HQ H; inversion HQ; subst.
by rw (H x) //= IH.
Qed.

(** ** [Forall2] *)

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n l l' :
  Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof.
move=> H; elim: H n => [|x y l1 l2 Hxy _ IH] [|n] /=; constructor => //; exact: IH.
Qed.

Lemma Forall2_set {A B} (P : A -> B -> Prop) l1 l2 n x y :
  Forall2 P l1 l2 -> nth_error l1 n = Some x -> P x y ->
  Forall2 P l1 (firstn n l2 ++ y :: skipn (S n) l2).
Proof.
move=> H; elim: H n => [|a b l1' l2' Hab H IH] [|n] //=.
- by move=> [->] Hp; constructor.
- by move=> Hn Hp; constructor => //; apply: IH.
Qed.

Lemma Forall2_of_nth {A B} (P : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  #|l1| = #|l2| ->
  (forall n x y, nth_error l1 n = Some x -> nth_error l2 n = Some y -> P x y) ->
  Forall2 P l1 l2.
Proof.
elim: l1 l2 => [|x l1 IH] [|y l2] //= Hl H; try lia.
by constructor; [exact: (H 0) | apply: IH => [|n]; [lia | exact: (H (S n))]].
Qed.

Lemma Forall2_nth_impl {A B} (P Q : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 P l1 l2 ->
  (forall n x y, nth_error l1 n = Some x -> nth_error l2 n = Some y -> P x y -> Q x y) ->
  Forall2 Q l1 l2.
Proof.
elim=> [|x y l1' l2' Hxy _ IH] H; constructor.
- exact: (H 0).
- by apply: IH => n; exact: (H (S n)).
Qed.

Lemma Forall2_In_impl {A B} (R R' : A -> B -> Prop) xs ys :
  (forall x y, In x xs -> R x y -> R' x y) -> Forall2 R xs ys -> Forall2 R' xs ys.
Proof.
move=> H HR; elim: HR H => [|x y xs' ys' Hxy _ IH] H; constructor.
- by apply: H => //; left.
- by apply: IH => x' y' Hi; apply: H; right.
Qed.

Lemma Forall2_map_Some {A B} (f : A -> option B) l l' :
  map f l = map Some l' -> Forall2 (fun a b => f a = Some b) l l'.
Proof.
elim: l l' => [|a l IH] [|b l'] //= [E1 E2]; constructor => //; exact: IH.
Qed.

Lemma Forall2_map_Forall {A B A' B'} (R : A -> B -> Prop) (R' : A' -> B' -> Prop) φ g xs ys :
  Forall2 R xs ys -> Forall (fun y => forall x, R x y -> R' (φ x) (g y)) ys ->
  Forall2 R' (map φ xs) (map g ys).
Proof.
elim=> [|x y xs' ys' Hxy _ IH] Hg /=; first by constructor.
by case/Forall_cons_iff: Hg => Hy Hg; constructor; [apply: Hy | apply: IH].
Qed.

Lemma Forall2_build2 {A B C} (Q1 : A -> C -> Prop) (Q2 : B -> C -> Prop) la lb :
  #|la| = #|lb| ->
  (forall j a b, nth_error la j = Some a -> nth_error lb j = Some b -> exists c, Q1 a c /\ Q2 b c) ->
  exists lc, Forall2 Q1 la lc /\ Forall2 Q2 lb lc.
Proof.
elim: la lb => [|a la IH] [|b lb] //=.
- by move=> _ _; exists [].
- move=> [Hl] H; have [c [H1 H2]] := H 0 _ _ erefl erefl.
  have [lc [F1 F2]] := IH lb Hl (fun j => H (S j)).
  by exists (c :: lc); split; constructor.
Qed.

Lemma opt_list_map_Forall2 {A B} (f : A -> option B) l l' :
  map_option_out (map f l) = Some l' -> Forall2 (fun a b => f a = Some b) l l'.
Proof.
elim: l l' => [|a l IH] l' /=; first by case=> <-.
case E: (f a) => [b|] //; case E': (map_option_out _) => [l''|] // [<-].
constructor => //; exact: IH.
Qed.

Lemma Forall2_opt_list_map {A B} (f : A -> option B) l l' :
  Forall2 (fun a b => f a = Some b) l l' -> map_option_out (map f l) = Some l'.
Proof. by elim=> //= a b l1 l2 -> _ ->. Qed.

(** ** [All] and [All2] *)

Lemma All_forallb_map_eq {A} (f : A -> A) (P : A -> Type) (p : A -> bool) l :
  All P l -> (forall x, P x -> p (f x) = p x) -> forallb p (map f l) = forallb p l.
Proof. move=> hl hf; rw forallb_map; exact: All_forallb_eq_forallb hl hf. Qed.

Lemma All_forallb_map {A B} (P : A -> Type) (f : A -> B) (q : B -> bool) l :
  All P l -> (forall x, P x -> q (f x)) -> forallb q (map f l).
Proof. by move=> h hf; elim: h => //= x l' hx _ ->; rw (hf _ hx). Qed.

Lemma All_forallb_map_impl {A B} (P : A -> Type) (f : A -> B) (p : A -> bool) (q : B -> bool) l :
  All P l -> (forall x, P x -> p x -> q (f x)) -> forallb p l -> forallb q (map f l).
Proof.
move=> h hf; elim: h => //= x l' hx _ ih /andP[h1 h2].
by rw (hf _ hx h1) ih.
Qed.

Lemma All_forallb_map_id {A} (P : A -> Type) (f : A -> A) (p : A -> bool) l :
  All P l -> (forall x, P x -> p x -> f x = x) -> forallb p l -> map f l = l.
Proof.
move=> h hf; elim: h => //= x l' hx _ ih /andP[h1 h2].
by rw (hf _ hx h1) ih.
Qed.

Lemma All_map_ext {A B} (P : A -> Type) (f g : A -> B) l :
  All P l -> (forall x, P x -> f x = g x) -> map f l = map g l.
Proof. by move=> h hf; elim: h => //= x l' hx _ ->; rw (hf _ hx). Qed.

Lemma All2_of_nth {A B} (P : A -> B -> Type) (l1 : list A) (l2 : list B) :
  #|l1| = #|l2| ->
  (forall n x y, nth_error l1 n = Some x -> nth_error l2 n = Some y -> ∥ P x y ∥) ->
  ∥ All2 P l1 l2 ∥.
Proof.
elim: l1 l2 => [|x l1 IH] [|y l2] //= Hl H; try lia.
have [Pxy] := H 0 x y erefl erefl.
have [IHl] := IH l2 ltac:(lia) (fun n => H (S n)).
by constructor; constructor.
Qed.

Lemma All2_cons_l {A B} {P : A -> B -> Type} x l l2 :
  All2 P (x :: l) l2 -> ∑ y l', (l2 = y :: l') × P x y × All2 P l l'.
Proof. by move=> h; depelim h; do 2 eexists; split; [reflexivity|split; eassumption]. Qed.

Lemma All2_singleton_l {A B} {P : A -> B -> Type} x l :
  All2 P [x] l -> ∑ y, (l = [y]) × P x y.
Proof.
case: l => [|y [|z l]] h.
- by depelim h.
- by exists y; split => //; depelim h.
- by depelim h; depelim h.
Qed.

Lemma All2_app_cons_inv {A B} (P : A -> B -> Type) l1 x l2 l' :
  All2 P (l1 ++ x :: l2) l' ->
  ∑ l1' x' l2', [× l' = l1' ++ x' :: l2', All2 P l1 l1', P x x' & All2 P l2 l2'].
Proof.
elim: l1 l' => [|y l1 ih] l' /= h.
- inversion h as [|? x' ? l2' hx hl]; subst.
  by exists [], x', l2'.
- inversion h as [|? y' ? l'' hy hl]; subst.
  have [l1' [x' [l2' [-> h1 hx h2]]]] := ih _ hl.
  by exists (y' :: l1'), x', l2'; split => //; constructor.
Qed.

Lemma All2_snoc_inv_l {A B} (P : A -> B -> Type) l x r :
  All2 P (l ++ [x]) r -> ∑ r' y, [× r = r' ++ [y], All2 P l r' & P x y].
Proof.
move=> /All2_app_inv_l [r1 [r2 [-> [h1 h2]]]].
inversion h2 as [|? y ? r3 hxy h3]; subst; inversion h3; subst.
by exists r1, y.
Qed.

Lemma All2_concat {A B} (P : A -> B -> Type) xss xss' :
  All2 (All2 P) xss xss' -> All2 P (concat xss) (concat xss').
Proof. by elim=> [|xs xs' l l' h _ ih] //=; exact: All2_app. Qed.

Lemma All2_map_both {A B C D : Type} (P : A -> B -> Type) (Q : C -> D -> Type)
  (g : A -> C) (h : B -> D) l l' :
  All2 P l l' -> (forall x y, P x y -> Q (g x) (h y)) -> All2 Q (map g l) (map h l').
Proof. by move=> a hgh; elim: a => [|x y l0 l0' r _ ih] /=; constructor => //; exact: hgh. Qed.

Lemma All_All2_map {A B} (f : A -> B) (P : A -> Type) (Q : B -> B -> Type) (Rl : A -> A -> Type)
    l l' :
  All P l -> All2 Rl l l' -> (forall x y, P x -> Rl x y -> Q (f x) (f y)) ->
  All2 Q (map f l) (map f l').
Proof.
move=> hP h hf; elim: h hP => //= x y l1 l2 r _ ih hP; depelim hP.
constructor; [exact: hf|exact: ih].
Qed.

Lemma All2_map_id {A} (f : A -> A) (P : A -> A -> Type) l l' :
  All2 P l l' -> (forall x y, P x y -> f x = x -> f y = y) -> map f l = l -> map f l' = l'.
Proof.
move=> a hf; elim: a => //= x y l0 l0' hxy _ ih [e1 e2].
by rw (hf _ _ hxy e1) (ih e2).
Qed.

Lemma map_fix_All2 {A} (f : A -> A) l l' :
  All2 (fun x y => f x = x -> f y = y) l l' -> map f l = l -> map f l' = l'.
Proof. by elim=> //= x y l1 l2 h _ ih [/h -> /ih ->]. Qed.

Lemma All2_img {A B C : Type} (P : B -> C -> Type) (F : A -> B) (G : C -> C) l l' :
  All2 P (map F l) l' -> (forall a b, P (F a) b -> b = G b) -> l' = map G l'.
Proof.
move=> h hG; elim: l l' h => [|a l ih] l' h /=; inversion h; subst => //=.
by rw -(hG _ _ X) -ih.
Qed.

Lemma All2_img_all {A B C : Type} (P : A -> Type) (Q : B -> C -> Type) (F : A -> B)
    (G : C -> C) l l' :
  All P l -> All2 Q (map F l) l' -> (forall a b, P a -> Q (F a) b -> b = G b) ->
  l' = map G l'.
Proof.
move=> hP; elim: hP l' => {l} [|a l pa _ ih] l' h hG /=; inversion h; subst => //=.
by rw -(hG _ _ pa X) -ih.
Qed.

Lemma All2_forallb_impl {A B} (P : A -> B -> Type) (p : A -> bool) (q : B -> bool) l l' :
  All2 P l l' -> (forall x y, P x y -> p x -> q y) -> forallb p l -> forallb q l'.
Proof. by move=> h hpq; elim: h => //= x y l0 l0' hxy _ ih /andP[/(hpq _ _ hxy) -> /ih]. Qed.

Lemma All2_forallb_l {A B} (P : A -> B -> Type) (p : A -> bool) l l' :
  All2 P l l' -> forallb p l -> All2 (fun x y => P x y × p x) l l'.
Proof. by elim=> [|x y l0 l0' r _ ih] //= /andP[h1 h2]; constructor => //; exact: ih. Qed.

Lemma All2_forallb_r {A B} (P : A -> B -> Type) (q : B -> bool) l l' :
  All2 P l l' -> forallb q l' -> All2 (fun x y => P x y × q y) l l'.
Proof. by elim=> [|x y l0 l0' r _ ih] //= /andP[h1 h2]; constructor => //; exact: ih. Qed.

Lemma All2_forallb_lr {A} (Q : A -> A -> Type) (p q : A -> bool) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  All2 (fun x y => Q x y × p x × q y) l l'.
Proof.
elim=> [|x y l0 l0' h _ ih]; first by constructor.
move=> /= /andP[hx hl] /andP[hy hl'].
by constructor; [exact: (h, (hx, hy))|exact: ih].
Qed.

Lemma All2_fb {A : Type} (p q : A -> bool) (Q S : A -> A -> Type) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  (forall x y, Q x y -> p x -> q y -> S x y) -> All2 S l l'.
Proof.
move=> a; elim: a => //= x y l0 l0' r _ ih /andP[h1 h2] /andP[h3 h4] h.
by constructor; [exact: h|exact: ih].
Qed.

Lemma All2_map_fb {A : Type} (p q : A -> bool) (Q S : A -> A -> Type) (f g : A -> A) l l' :
  All2 Q l l' -> forallb p l -> forallb q l' ->
  (forall x y, Q x y -> p x -> q y -> S (f x) (g y)) -> All2 S (map f l) (map g l').
Proof.
move=> a; elim: a => //= x y l0 l0' r _ ih /andP[h1 h2] /andP[h3 h4] h.
by constructor; [exact: h|exact: ih].
Qed.

Lemma forallb_All2_both {A} (Q1 Q2 : A -> A -> Type) (p q r : A -> bool) l m l' :
  All2 Q1 l m -> All2 Q2 m l' -> forallb p l -> forallb q l' ->
  (forall x y z, Q1 x y -> Q2 y z -> p x -> q z -> r y) -> forallb r m.
Proof.
move=> a; elim: a l' => [|x y l0 m0 h1 _ ih] [|z l'] //= a2; inversion a2; subst.
move=> /andP[hx hl] /andP[hz hl'] h; rw (h _ _ _ h1 X hx hz) /=.
exact: ih X0 hl hl' h.
Qed.

Lemma All2_forallb_split {A B} (P : A -> B -> Type) (f : B -> bool) l l' :
  All2 P l l' -> (forall l1 x l2 y, l = l1 ++ x :: l2 -> P x y -> f y) -> forallb f l'.
Proof.
elim=> [|x y l0 l0' hxy _ ih] //= h.
rw (h [] x l0 y erefl hxy) /=; apply: ih => l1 x' l2 y' e.
exact: h (x :: l1) x' l2 y' (f_equal _ e).
Qed.

Lemma All2_split {A B C} (S : A -> C -> Type) (R1 : A -> B -> Type)
    (R2 : B -> C -> Type) l l' :
  (forall x x', S x x' -> {y : B & R1 x y × R2 y x'}) ->
  All2 S l l' -> {m : list B & All2 R1 l m × All2 R2 m l'}.
Proof.
move=> hS; elim=> [|x x' l1 l1' /hS [y [h1 h2]] _ [m [hm1 hm2]]].
- by exists []; split; constructor.
- by exists (y :: m); split; constructor.
Qed.

Lemma All2_pairs {A} (P : A -> A -> Type) (Q1 Q2 Q3 : A -> A -> Type) l l' :
  (forall a a', P a a' -> ∑ b b', [× Q1 a b, Q2 a' b' & Q3 b b']) -> All2 P l l' ->
  ∑ m m', [× All2 Q1 l m, All2 Q2 l' m' & All2 Q3 m m'].
Proof.
move=> h; elim=> [|x y l0 l0' r _ [m [m' [h1 h2 h3]]]].
- by exists [], []; split; constructor.
- have [b [b' [hb1 hb2 hb3]]] := h _ _ r.
  by exists (b :: m), (b' :: m'); split; constructor.
Qed.

Lemma All2_join {A B C : Type} (P : A -> B -> Type) (Q : A -> C -> Type) (S : C -> B -> Type)
    l l' l2 :
  All2 P l l' -> All2 Q l l2 -> (forall x y z, P x y -> Q x z -> S z y) -> All2 S l2 l'.
Proof.
move=> h; elim: h l2 => [|x y l0 l0' r _ ih] l2 h2 hS; inversion h2; subst; constructor.
- exact: hS r X.
- exact: ih.
Qed.

Lemma All2_trip {A B C D} (P : A -> B -> Type) (Q : A -> C -> Type) (S : B -> Type)
    (T : B -> D -> Type) (U : C -> D -> Type) l l' l2 :
  All2 P l l' -> All2 Q l l2 -> All S l' ->
  (forall a b c, P a b -> Q a c -> S b -> ∑ d, T b d × U c d) ->
  ∑ l3, All2 T l' l3 × All2 U l2 l3.
Proof.
move=> h; elim: h l2 => [|a b l0 l0' r _ ih] l2 hq hs hf.
- by depelim hq; exists []; split; constructor.
- depelim hq; depelim hs.
  have [d [hT hU]] := hf _ _ _ r q s.
  have [l3 [h1 h2]] := ih _ hq hs hf.
  by exists (d :: l3); split; constructor.
Qed.

Lemma All2_trip3 {A B C D E} (P : A -> B -> Type) (Q : A -> C -> Type) (S : B -> Type)
    (T : B -> D -> Type) (U : D -> E -> Type) (V : C -> E -> Type) l l' l2 :
  All2 P l l' -> All2 Q l l2 -> All S l' ->
  (forall a b c, P a b -> Q a c -> S b -> ∑ d e, [× T b d, U d e & V c e]) ->
  ∑ l3 l4, [× All2 T l' l3, All2 U l3 l4 & All2 V l2 l4].
Proof.
move=> h; elim: h l2 => [|a b l0 l0' r _ ih] l2 hq hs hf.
- by depelim hq; exists [], []; split; constructor.
- depelim hq; depelim hs.
  have [d [e [hT hU hV]]] := hf _ _ _ r q s.
  have [l3 [l4 [h1 h2 h3]]] := ih _ hq hs hf.
  by exists (d :: l3), (e :: l4); split; constructor.
Qed.

Lemma All2_set {A B} (P : A -> B -> Type) (Q : B -> B -> Type) l l' k a x' :
  All2 P l l' -> nth_error l k = Some a -> P a x' -> (forall y, Q y y) ->
  (forall x, nth_error l' k = Some x -> Q x x') ->
  ∑ l'', [× All2 P l l'', All2 Q l' l'' & nth_error l'' k = Some x'].
Proof.
move=> h; elim: h k => [|a0 b0 l0 l0' r rs ih] [|k] //=.
- move=> [<-] hp hq hk; exists (x' :: l0'); split => //;
    constructor => //; [exact: (hk _ erefl)|exact: All2_refl].
- move=> e hp hq hk; have [l'' [h1 h2 h3]] := ih k e hp hq hk.
  by exists (b0 :: l''); split => //; constructor.
Qed.

Lemma All2_diamond {A} (Rel : A -> A -> Type) l l1 l2 :
  All2 (fun x x1 => forall x2, Rel x x2 -> ∑ x3, Rel x1 x3 × Rel x2 x3) l l1 ->
  All2 Rel l l2 -> ∑ l3, All2 Rel l1 l3 × All2 Rel l2 l3.
Proof.
move=> h; elim: h l2 => [|x x1 l0 l1' hx _ ih] l2 h2.
- by inversion h2; exists []; split; constructor.
- inversion h2 as [|? x2 ? l2' hx2 hl2]; subst.
  have [x3 [h13 h23]] := hx _ hx2.
  have [l3 [h13' h23']] := ih _ hl2.
  by exists (x3 :: l3); split; constructor.
Qed.

Lemma All2i_zip {A B C} (R1 : nat -> A -> B -> Type) (R2 : nat -> A -> C -> Type)
    (Q : B -> Type) (P : B -> C -> Prop) n l a b :
  All2i R1 n l a -> All2i R2 n l b -> All Q a ->
  (forall i x y z, R1 i x y -> R2 i x z -> Q y -> P y z) -> Forall2 P a b.
Proof.
move=> H1; elim: H1 b => [n0|n0 x y l' a' Hxy _ IH] b H2 HQ HP.
- by inversion H2; constructor.
- inversion H2 as [|? ? z ? b' Hxz H2']; subst; inversion HQ as [|? ? Hy HQ']; subst.
  by constructor; [exact: HP _ _ _ _ Hxy b' Hy | exact: IH Hxz HQ' HP].
Qed.

(** ** [OnOne2] *)

Lemma OnOne2_forallb {A} (P : A -> A -> Type) (p : A -> bool) l l' :
  OnOne2 P l l' -> (forall x y, P x y -> p x -> p y) -> forallb p l -> forallb p l'.
Proof.
move=> h hP; elim: h => [x y tl hxy|x tl tl' _ IH] /= /andP[hx htl].
- by rw (hP _ _ hxy hx) htl.
- by rw hx IH.
Qed.

Lemma OnOne2_map_eq {A B} (g : A -> B) (P : A -> A -> Type) l l' :
  OnOne2 P l l' -> (forall x y, P x y -> g x = g y) -> map g l = map g l'.
Proof. by move=> o hP; elim: o => [x y tl p|x tl tl' _ ih] /=; [rw (hP _ _ p)|rw ih]. Qed.

Lemma OnOne2_map_option_out {A B} (f : A -> option B) (P : A -> A -> Type) l l' inds :
  OnOne2 P l l' -> (forall x y, P x y -> forall i, f x = Some i -> f y = Some i) ->
  map_option_out (map f l) = Some inds -> map_option_out (map f l') = Some inds.
Proof.
move=> o hP; elim: o inds => [x y tl p|x tl tl' _ ih] inds /=.
- by case ex: (f x) => [i|] //=; rw (hP _ _ p _ ex).
- case: (f x) => [i|] //; case E: (map_option_out (map f tl)) => [l0|] // [<-].
  by rw (ih _ E).
Qed.

Lemma OnOne2_commute {A} {Q Pr Rd : A -> A -> Type} (N : A -> bool) {l l1 l2} :
  OnOne2 Q l l1 -> All2 Pr l l2 -> forallb N l ->
  (forall x y z, N x -> Q x y -> Pr x z -> ∑ w, Pr y w × Rd z w) ->
  (forall x, Rd x x) ->
  ∑ l3, All2 Pr l1 l3 × All2 Rd l2 l3.
Proof.
move=> h; elim: h l2 => {l l1} [x y l hq|x l l' _ ih] l2 h2 /= /andP[hx hl] hstep hrefl.
- have [z [l2' [-> [hp hl2]]]] := All2_cons_l _ _ _ h2.
  have [w [hw1 hw2]] := hstep _ _ _ hx hq hp.
  exists (w :: l2'); split; constructor => //.
  by elim: l2' {hl2} => [|a l2' ih]; constructor.
- have [z [l2' [-> [hp hl2]]]] := All2_cons_l _ _ _ h2.
  have [l3 [h1 h3]] := ih _ hl2 hl hstep hrefl.
  by exists (z :: l3); split; constructor.
Qed.

Lemma OnOne2_px {A} (R1 P T S : A -> A -> Type) (Qa Qb : A -> Type) l1 l1' l2 :
  OnOne2 R1 l1 l1' -> All2 P l1 l2 -> All Qa l1 -> All Qb l2 ->
  (forall x, S x x) -> (forall a b, P a b -> T a b) ->
  (forall a a' b, R1 a a' -> P a b -> Qa a -> Qb b -> ∑ b', S b b' × T a' b') ->
  ∑ l2', All2 S l2 l2' × All2 T l1' l2'.
Proof.
move=> h; elim: h l2 => [a a' l r|a l l' _ ih] l2 hp ha hb hS hT hst;
  depelim hp; depelim ha; depelim hb.
- have [b' [h1 h2]] := hst _ _ _ r p q q0.
  exists (b' :: l'); split; constructor => //.
  + exact: All2_refl.
  + exact: All2_impl hp hT.
- have [l2' [h1 h2]] := ih _ hp ha hb hS hT hst.
  by exists (y :: l2'); split; constructor => //; exact: hT.
Qed.

Lemma OnOne2_All2i_All2i_x {A B : Type} {l1 l2 : list A} {l3 : list B} {R1 : A -> A -> Type}
    {R2 R3 : nat -> B -> A -> Type} {n} :
  OnOne2 R1 l1 l2 -> All2i R2 n l3 l1 ->
  (forall n x y, R2 n x y -> R3 n x y) ->
  (forall n x y z, R1 x y -> R2 n z x -> R3 n z y) ->
  All2i R3 n l3 l2.
Proof.
move=> o; elim: o n l3 => [x y l r|x l l' _ ih] n l3 a h1 h2; depelim a; constructor.
- by apply: (h2 _ _ _ _ r); assumption.
- exact: All2i_impl a h1.
- by apply: h1; assumption.
- by apply: ih.
Qed.

Lemma OnOne2_Forall2_x {A B : Type} {l1 l2 : list A} {l3 : list B} {R1 : A -> A -> Type}
    {P : B -> A -> Prop} :
  OnOne2 R1 l1 l2 -> Forall2 P l3 l1 ->
  (forall x y z, R1 x y -> P z x -> P z y) -> Forall2 P l3 l2.
Proof.
move=> o; elim: o l3 => [x y l r|x l l' _ ih] l3 a h; inversion a; subst; constructor => //.
- by apply: (h _ _ _ r); assumption.
- by apply: ih.
Qed.

(** ** Confluence of a relation with the diamond property *)

Section Diamond.
Context {A : Type} (T : A -> A -> Type) (I : A -> Type).
Hypothesis hI : forall x y, I x -> T x y -> I y.
Hypothesis hdiam : forall x y z, I x -> T x y -> T x z -> ∑ w, T y w × T z w.

Lemma clos_rt_inv x y : I x -> clos_refl_trans T x y -> I y.
Proof.
move=> + h; elim: h => [x0 y0 h|x0|x0 y0 z0 _ ih1 _ ih2] hx //.
- exact: hI hx h.
- exact: ih2 (ih1 hx).
Qed.

Lemma diamond_strip_inv x y z : I x -> T x y -> clos_refl_trans T x z ->
  ∑ w, clos_refl_trans T y w × T z w.
Proof.
move=> hx hy hz; elim: hz y hx hy => {x z} [x z h|x|x z1 z2 h1 ih1 _ ih2] y hx hy.
- have [w [h1 h2]] := hdiam _ _ _ hx hy h; exists w; split => //; exact: rt_step.
- by exists y; split; [exact: rt_refl|].
- have [w1 [hw1 hz1]] := ih1 _ hx hy.
  have [w2 [hw2 hz2]] := ih2 _ (clos_rt_inv _ _ hx h1) hz1.
  by exists w2; split => //; exact: rt_trans hw1 hw2.
Qed.

Lemma diamond_confl_inv x y z : I x -> clos_refl_trans T x y -> clos_refl_trans T x z ->
  ∑ w, clos_refl_trans T y w × clos_refl_trans T z w.
Proof.
move=> hx hy; elim: hy z hx => {x y} [x y h|x|x y1 y2 h1 ih1 _ ih2] z hx hz.
- have [w [h1 h2]] := diamond_strip_inv _ _ _ hx h hz; exists w; split => //; exact: rt_step.
- by exists z; split; [|exact: rt_refl].
- have [w1 [hw1 hz1]] := ih1 _ hx hz.
  have [w2 [hw2 hz2]] := ih2 _ (clos_rt_inv _ _ hx h1) hw1.
  by exists w2; split => //; exact: rt_trans hz1 hz2.
Qed.

End Diamond.

Section DiamondNoInv.
Context {A : Type} (Rel : A -> A -> Type).
Hypothesis dia : forall t t1 t2, Rel t t1 -> Rel t t2 -> ∑ v, Rel t1 v × Rel t2 v.

Lemma diamond_strip t t1 t2 :
  Rel t t1 -> clos_refl_trans Rel t t2 -> ∑ v, clos_refl_trans Rel t1 v × Rel t2 v.
Proof.
move=> h1 h2; apply: (diamond_strip_inv Rel (fun _ => True)) h1 h2 => //.
by move=> x y z _; exact: dia.
Qed.

Lemma diamond_confl t u v :
  clos_refl_trans Rel t u -> clos_refl_trans Rel t v ->
  ∑ w, clos_refl_trans Rel u w × clos_refl_trans Rel v w.
Proof.
move=> h1 h2; apply: (diamond_confl_inv Rel (fun _ => True)) h1 h2 => //.
by move=> x y z _; exact: dia.
Qed.

End DiamondNoInv.
