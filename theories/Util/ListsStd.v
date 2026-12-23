(** * Generic list lemmas on Stdlib only

    The part of [Lists.v] that the layers without MetaRocq (Machine/) use;
    [Lists.v] exports it. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
Import ListNotations.

(** [Forall2_impl] as a transparent fixpoint, so that the guard checker
    sees through it in nested recursions. *)
Fixpoint F2map {A B : Type} (R R' : A -> B -> Prop) (f : forall a b, R a b -> R' a b)
    (l1 : list A) (l2 : list B) (H : Forall2 R l1 l2) {struct H} : Forall2 R' l1 l2 :=
  match H in Forall2 _ l1 l2 return Forall2 R' l1 l2 with
  | Forall2_nil _ => @Forall2_nil _ _ R'
  | Forall2_cons x y Hxy Hl => @Forall2_cons _ _ R' x y _ _ (f x y Hxy) (F2map R R' f _ _ Hl)
  end.

Lemma forallb_firstn {A} (p : A -> bool) n l : forallb p l -> forallb p (firstn n l).
Proof. by rw -{1}(firstn_skipn n l) forallb_app => /andP []. Qed.

Lemma skipn_nth_error_cons {A} (l : list A) n x :
  nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof. elim: n l => [|n IH] [|y l] //=; [by case=> ->|exact: IH]. Qed.
