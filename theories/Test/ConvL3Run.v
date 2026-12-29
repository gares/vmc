(** * Running the L3 conversion test in Rocq

    ConvL3Check.v gives an executable checker of [conv3] that takes the
    re-entries into the bytecode interpreter as oracles. This file computes
    them, on a concrete heap, with the memory-level machine as a function
    (Refine/Exec.v): [run_ops] is the oracles of a side, [run_ops_ok] proves
    that they do what [conv3] asks ([oracles_ok]), and [conv3_run_sound]
    gives a [conv3] derivation from a computation, for both conversion
    problems and from any level. Two sorts are compared by [sort_leb].
    Test/TopApplicable.v uses it on two fixpoints, Test/TypesApplicable.v on
    two types with variables, for [Cumul].

    The payload of a fresh variable is an immediate word [relw n] here,
    which the decoder must read as the level [n] in any heap. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import List ZArith.
From stdpp Require Import -(coercions) base list gmap relations.
From MetaRocq.Utils Require ReflectEq.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From VMC.Repr Require Import Model ModelInt63.
From VMC.Repr Require GC.
From VMC.Refine Require Import Exec ConvL3.
From VMC.Test Require Import ConvL3Check.
Local Open Scope Z_scope.

Section Run.
Context (D : odec) (relw : nat → word) (S : side) (makeaccu : nat → option Z) (fuel : nat).
Hypothesis relw_dec : ∀ h n, dec_rel D h (relw n) = Some n.
Hypothesis relw_int : ∀ n, ∃ z, relw n = WInt z.
Hypothesis makeaccu_ok : ∀ n p, makeaccu n = Some p → sd_makeaccu S n = Some p.

(** [interprete] from [σ]: the heap at STOP and the accumulator. *)
Definition run_st (σ : state) : option (heap * word) :=
  match exec_run (sd_prog S) (sd_lit S) (sd_acc S) (sd_gdp S) fuel σ with
  | Some σ' => Some (st_heap σ', st_accu σ')
  | None => None
  end.

Lemma run_st_ok σ h r : run_st σ = Some (h, r) → run3 S σ h r.
Proof using Type.
  rw /run_st. case E: (exec_run _ _ _ _ _ σ) => [σ'|] // [<- <-].
  have [Hr Hf] := exec_run_ok _ _ _ _ _ _ _ E. exists σ'. by split.
Qed.

(** The fresh variables of levels [k .. k + m - 1], in new blocks. *)
Fixpoint alloc_fresh (h : heap) (k m : nat) : heap * list word :=
  match m with
  | O => (h, [])
  | Datatypes.S m =>
      let h1 := <[next h := Block 0 [relw k]]> h in
      let h2 := <[next h1 := Block Closure_tag [WCode (sd_acc S); WInt 2; WPtr (next h)]]> h1 in
      let r := alloc_fresh h2 (Datatypes.S k) m in
      (r.1, WPtr (next h1) :: r.2)
  end.

Lemma alloc_fresh_ok h k m :
  h ⊆ (alloc_fresh h k m).1 ∧ fresh_ok D S (alloc_fresh h k m).1 k (alloc_fresh h k m).2 ∧
  length (alloc_fresh h k m).2 = m.
Proof using relw_dec relw_int makeaccu_ok.
  elim: m h k => [|m IH] h k //=.
  set h1 := <[next h := _]> h. set h2 := <[next h1 := _]> h1.
  have [Hs [Hf Hl]] := IH h2 (Datatypes.S k).
  have Hs1 : h ⊆ h1 by apply: insert_subseteq; exact: next_fresh.
  have Hs2 : h1 ⊆ h2 by apply: insert_subseteq; exact: next_fresh.
  have Hs3 : h1 ⊆ (alloc_fresh h2 (Datatypes.S k) m).1 by transitivity h2.
  split; first by transitivity h1.
  split; last by rw Hl. split; last exact: Hf.
  exists (next h1), (next h), (relw k). split_and! => //.
  - apply: lookup_weaken Hs. exact: lookup_insert_eq.
  - apply: lookup_weaken Hs3. exact: lookup_insert_eq.
  - by have [z ->] := relw_int k.
Qed.

Definition run_ops : sideops heap := {|
  so_code := operand (sd_prog S);
  so_accumulate := sd_acc S;
  so_fresh := λ h k m, Some (alloc_fresh h k m);
  so_ptrs := GC.heap_ptrsb;
  so_alloc := λ h t ws, Some (<[next h := Block t ws]> h, WPtr (next h));
  so_apply := λ h c vf args, run_st (apply_st S c vf args h);
  so_type := λ h sw, run_st (type_st sw h);
  so_branch := λ h sw tc a,
    if tc then run_st (branch_st S sw true 0 a h)
    else match sd_popstop S (length (s3_stk sw)) with
         | Some ps => run_st (branch_st S sw false ps a h)
         | None => None
         end;
  so_fixtype := λ h tc et, run_st (fixtype_st tc et h);
  so_makeaccu := makeaccu |}.

Lemma run_ops_ok : oracles_ok D S run_ops.
Proof using relw_dec relw_int makeaccu_ok.
  split=> //=.
  - move=> h k m h0 ws [E]. have := alloc_fresh_ok h k m. by rw E.
  - exact: GC.heap_ptrsb_ok.
  - move=> h t ws h' w [<- <-]. exists (next h). split_and! => //. exact: next_fresh.
  - move=> h c vf args h' r. exact: run_st_ok.
  - move=> h sw h' r. exact: run_st_ok.
  - move=> h sw [] a h' r; first by move/run_st_ok; exact: as_tail.
    case E: (sd_popstop S _) => [ps|] // /run_st_ok. exact: as_pop.
  - move=> h tc et h' r. exact: run_st_ok.
Qed.
End Run.

(** The comparison of two sorts: equal sorts, and for [Cumul] also [Set]
    below any [Type]. It is sound for MetaRocq's [compare_sort] with any
    universe constraints; it does not look at them. *)
Definition sort_leb (pb : conv_pb) (s1 s2 : sort) : bool :=
  ReflectEq.eqb s1 s2 ||
  match pb, s1, s2 with
  | Cumul, sType u, sType _ => ReflectEq.eqb u (Universe.of_level Level.lzero)
  | _, _, _ => false
  end.

Lemma sort_leb_sound {cf : checker_flags} φ pb s1 s2 :
  sort_leb pb s1 s2 = true → compare_sort φ pb s1 s2.
Proof.
  rw /sort_leb. case: ReflectEq.eqb_spec => [->|_] /=.
  { move=> _. by case: pb; reflexivity. }
  case: pb => //. case: s1 => // u1. case: s2 => // u2.
  case: ReflectEq.eqb_spec => // -> _. rw /= /leq_universe. case: check_univs => // v _.
  exact: Nat.le_0_l.
Qed.

(** Two instances: their levels pairwise, as the sorts [Type@{l}], by
    [sort_leb Conv]. *)
Fixpoint inst_leb (ls1 ls2 : list Level.t) : bool :=
  match ls1, ls2 with
  | [], [] => true
  | l1 :: ls1, l2 :: ls2 =>
      sort_leb Conv (sType (Universe.of_level l1)) (sType (Universe.of_level l2)) && inst_leb ls1 ls2
  | _, _ => false
  end.

Lemma inst_leb_sound (sort_conv : conv_pb → sort → sort → Prop) :
  (∀ pb s1 s2, sort_leb pb s1 s2 = true → sort_conv pb s1 s2) →
  ∀ ls1 ls2, inst_leb ls1 ls2 = true → inst_conv3 sort_conv ls1 ls2.
Proof.
  move=> Hsort. elim=> [|l1 ls1 IH] [|l2 ls2] //= => [_|/andb_prop [H1 H2]]; constructor.
  - exact: Hsort.
  - exact: IH.
Qed.

(** The conversion test on two words, in [n] steps of the checker and runs
    of at most [fuel] steps; [poly] and [ipoly] tell the
    universe-polymorphic constants and inductive types. *)
Definition conv3_run_inst (D : odec) (relw : nat → word) (S1 S2 : side) (ma1 ma2 : nat → option Z)
    (poly : kername → bool) (ipoly : inductive → bool)
    (n fuel : nat) (pb : conv_pb) (k : nat) (h1 : heap) (w1 : word) (h2 : heap) (w2 : word) : verdict :=
  cv lookup_heap (dec_rel D) (dec_const D) ReflectEq.eqb (dec_ind D) ReflectEq.eqb (dec_sort D)
    sort_leb (dec_level D) subst_sort_inst poly ipoly inst_leb
    (run_ops relw S1 ma1 fuel) (run_ops relw S2 ma2 fuel) n pb k h1 w1 h2 w2.

(** Without polymorphic constants or inductive types. *)
Definition conv3_run D relw S1 S2 ma1 ma2 := conv3_run_inst D relw S1 S2 ma1 ma2 (λ _, false) (λ _, false).

Theorem conv3_run_inst_sound (sort_conv : conv_pb → sort → sort → Prop) D relw S1 S2 ma1 ma2 poly ipoly
    n fuel pb k h1 w1 h2 w2 :
  (∀ pb s1 s2, sort_leb pb s1 s2 = true → sort_conv pb s1 s2) →
  (∀ h h' p n, h ⊆ h' → dec_rel D h p = Some n → dec_rel D h' p = Some n) →
  (∀ h n, dec_rel D h (relw n) = Some n) → (∀ n, ∃ z, relw n = WInt z) →
  (∀ n p, ma1 n = Some p → sd_makeaccu S1 n = Some p) →
  (∀ n p, ma2 n = Some p → sd_makeaccu S2 n = Some p) →
  conv3_run_inst D relw S1 S2 ma1 ma2 poly ipoly n fuel pb k h1 w1 h2 w2 = VConv →
  conv3 sort_conv D S1 S2 pb k h1 w1 h2 w2.
Proof.
  move=> Hsort Hmono Hdec Hint Hma1 Hma2. apply: cv_sound => //.
  - by move=> c1 c2; case: ReflectEq.eqb_spec.
  - by move=> i1 i2; case: ReflectEq.eqb_spec.
  - exact: inst_leb_sound.
  - exact: run_ops_ok.
  - exact: run_ops_ok.
Qed.

Theorem conv3_run_sound (sort_conv : conv_pb → sort → sort → Prop) D relw S1 S2 ma1 ma2
    n fuel pb k h1 w1 h2 w2 :
  (∀ pb s1 s2, sort_leb pb s1 s2 = true → sort_conv pb s1 s2) →
  (∀ h h' p n, h ⊆ h' → dec_rel D h p = Some n → dec_rel D h' p = Some n) →
  (∀ h n, dec_rel D h (relw n) = Some n) → (∀ n, ∃ z, relw n = WInt z) →
  (∀ n p, ma1 n = Some p → sd_makeaccu S1 n = Some p) →
  (∀ n p, ma2 n = Some p → sd_makeaccu S2 n = Some p) →
  conv3_run D relw S1 S2 ma1 ma2 n fuel pb k h1 w1 h2 w2 = VConv →
  conv3 sort_conv D S1 S2 pb k h1 w1 h2 w2.
Proof. exact: conv3_run_inst_sound. Qed.
