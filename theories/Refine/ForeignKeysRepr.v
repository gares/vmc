(** * The foreign keys of Machine/ForeignKeys.v are [ReprGood.fkeys] *)
From Stdlib Require Import ssreflect ssrfun ssrbool List.
From VMC.Machine Require Import Values ForeignKeys.
From VMC.Refine Require Import ReprGood.
Import ListNotations.

Lemma leaves_fkeys v k : In (LForeign k) (leaves v) <-> In k (fkeys v).
Proof.
have Hl fs : list_all value (fun v => In (LForeign k) (leaves v) <-> In k (fkeys v)) fs ->
    (In (LForeign k) (flat_map leaves fs) <-> In k (flat_map fkeys fs)).
{ elim=> {fs} [|w Hw fs _ IH] //=. by rw !in_app_iff Hw IH. }
elim/value_ind: v => /=; try by move=> *; apply: Hl.
all: try by move=> *; split=> -[].
- move=> k'. split=> -[H|[]]; left; congruence.
- move=> es Hes d Hd. by rw !in_app_iff (Hl _ Hes) Hd.
Qed.

Lemma fv_fkeys P L v :
  fv (lq P L) v <-> (forall k, In k (fkeys v) -> P k) /\ (forall l, In (LRef l) (leaves v) -> L l).
Proof.
rw fv_lq. split=> -[H1 H2]; split=> // k Hk; apply: H1; exact/leaves_fkeys.
Qed.
