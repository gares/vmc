(** * The invariant of the runs that adoption needs

    [ModelParrayStep.adopt_inv]: at MAKEBLOCK1 0 at a literal position, the
    block [k] in [accu] and the block of its elements are reached from
    nothing else. [adopt_inv_reentry] states it on every state of a run of
    [vm_step_pa] that refines a safe L2 run, from a state whose code
    pointers are good entries of the code ([ProgCheck.lit_goodB]) and
    whose heap has no dangling pointer ([GC.wf_ptrs], the hypothesis of
    the collector's glue lemma); [adopt_inv_run] from an initial state.

    The proof: [GC.wf_ptrs] is an invariant of the runs ([wf_ptrs_run]),
    so a fresh block is named by no word; along the L2 run, the code
    pointers of the values stay good and [pc] stays an instruction start,
    so control enters a literal sequence at its first instruction only,
    whose blocks are then fresh. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith.
From stdpp Require Import base gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine CodeBound.
From VMC.Repr Require Import Model ModelCofix ModelInt63 ModelInst ModelParrayStep.
From VMC.Repr Require GC.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ParrayWords RulesParraySpec.
From VMC.Refine Require Import Repr Sim SimSwitch SimCofix SimParray ProgCheck LitBound.
From VMC.Refine Require Load Exec.
Local Open Scope Z_scope.

Module M := VMC.Machine.Machine.

(** ** No dangling pointer *)

(** [GC.wf_ptrs σ lw] is
    [GC.ptrs_in (st_heap σ) (GC.roots σ lw) ∧ GC.heap_ptrs (st_heap σ)]. *)
Lemma ptrs_in_weaken h h' ws : h ⊆ h' → GC.ptrs_in h ws → GC.ptrs_in h' ws.
Proof.
  move=> Hs H w b Hw Hb. case: (H w b Hw Hb) => bl Hbl. exists bl. exact: lookup_weaken Hbl Hs.
Qed.

Lemma heap_ptrs_insert h b bl :
  GC.heap_ptrs h → h !! b = None → GC.ptrs_in (<[b := bl]> h) (blk_fields bl) → GC.heap_ptrs (<[b := bl]> h).
Proof.
  move=> H Hb Hbl b' bl'. case: (decide (b' = b)) => [->|Ne].
  - rw lookup_insert_eq => -[<-]. exact: Hbl.
  - rw lookup_insert_ne // => Hb'. apply: ptrs_in_weaken (H _ _ Hb'). exact: insert_subseteq.
Qed.

Lemma wf_ptrs_alloc pc stk a e x h lw b bl :
  GC.wf_ptrs (St pc stk a e x h) lw → h !! b = None → GC.ptrs_in (<[b := bl]> h) (blk_fields bl) →
  GC.wf_ptrs (St pc stk a e x (<[b := bl]> h)) lw.
Proof.
  move=> [Hr Hh] Hb Hbl. split.
  - apply: ptrs_in_weaken Hr. exact: insert_subseteq.
  - exact: heap_ptrs_insert.
Qed.

(** The block a word points into, if any, is in [h]. *)
Definition okw (h : gmap blk block) (w : word) : Prop := ∀ b, word_blk w = Some b → is_Some (h !! b).

Lemma okw_weaken h h' w : h ⊆ h' → okw h w → okw h' w.
Proof. move=> Hs H b Hb. case: (H b Hb) => bl Hbl. exists bl. exact: lookup_weaken Hbl Hs. Qed.

Lemma okw_ptr h b bl : h !! b = Some bl → okw h (WPtr b).
Proof. move=> Hb b' [<-]. by exists bl. Qed.

Lemma okw_ptr_word h b k bl : h !! b = Some bl → okw h (ptr_word b k).
Proof. move=> Hb b'. rw /ptr_word. case_bool_decide=> -[<-]; by exists bl. Qed.

Lemma ptrs_in_okw h ws : GC.ptrs_in h ws ↔ ∀ w, w ∈ ws → okw h w.
Proof. split=> H w; [move=> Hw b|move=> b Hw]; exact: H. Qed.

(** The words of the state [St pc stk a e x h] with the roots [lw] and the
    fields of [h] point into [h]. *)
Lemma wf_ptrs_words pc stk a e x h lw :
  GC.wf_ptrs (St pc stk a e x h) lw →
  (∀ w, w ∈ a :: e :: stk ++ lw → okw h w) ∧
  (∀ b bl w, h !! b = Some bl → w ∈ blk_fields bl → okw h w).
Proof. move=> [Hr Hh]. split; first by move=> w Hw b; exact: Hr. move=> b bl w Hb Hw b'. exact: Hh. Qed.

Lemma wf_ptrs_intro pc stk a e x h lw :
  (∀ w, w ∈ a :: e :: stk ++ lw → okw h w) → GC.heap_ptrs h → GC.wf_ptrs (St pc stk a e x h) lw.
Proof. move=> Hr Hh. split=> //. move=> w b Hw. exact: Hr. Qed.

Lemma heap_ptrs_insert' h b bl :
  GC.heap_ptrs h → h !! b = None → (∀ w, w ∈ blk_fields bl → okw (<[b := bl]> h) w) →
  GC.heap_ptrs (<[b := bl]> h).
Proof. move=> H Hb Hf. apply: heap_ptrs_insert => //. exact/ptrs_in_okw. Qed.

Lemma heap_ptrs_okw h b bl w : GC.heap_ptrs h → h !! b = Some bl → w ∈ blk_fields bl → okw h w.
Proof. move=> H Hb Hw b'. exact: H. Qed.

(** A collection keeps a tight heap tight. *)
Lemma heap_ptrs_collect ws h h' : GC.heap_ptrs h → collect ws h h' → GC.heap_ptrs h' ∧
  ∀ w, w ∈ ws → okw h w → okw h' w.
Proof.
  move=> H [R [HR [Hc ->]]]. split.
  - move=> b bl /map_lookup_filter_Some [Hb HbR] w b' Hw Hb'.
    case: (H _ _ Hb w b' Hw Hb') => bl' Hbl'. exists bl'. apply/map_lookup_filter_Some.
    split=> //. exact: Hc HbR Hb Hw Hb'.
  - move=> w Hw Hok b Hb. case: (Hok b Hb) => bl Hbl. exists bl. apply/map_lookup_filter_Some.
    split=> //. exact: HR Hw Hb.
Qed.

Lemma okw_nonptr h w : word_blk w = None → okw h w.
Proof. by move=> E b; rw E. Qed.

Lemma pushaccmany_in first size a stk w : w ∈ pushaccmany_stk first size a stk →
  w ∈ a :: stk ∨ w = WInt 0.
Proof.
  rw /pushaccmany_stk. elim: (Z.to_nat size - 1)%nat w => [|k IH] w //=; first by left.
  move=> /elem_of_cons [->|/IH //]. rw list_lookup_total_alt.
  case E: (_ !! _) => [v|] /=; last by right.
  apply: IH. exact: list_elem_of_lookup_2 E.
Qed.

Lemma map_WInt_in w ns : w ∈ map WInt ns → ∃ n, w = WInt n.
Proof. move=> /list_elem_of_In /in_map_iff [n [<- _]]. by exists n. Qed.

Lemma collect_wf ws H H1 :
  (∀ w, w ∈ ws → okw H w) → GC.heap_ptrs H → collect ws H H1 →
  (∀ w, w ∈ ws → okw H1 w) ∧ GC.heap_ptrs H1 ∧ (∀ b bl w, H1 !! b = Some bl → w ∈ blk_fields bl → okw H1 w).
Proof.
  move=> Hw Hh Hc. have [Hh1 Hk] := heap_ptrs_collect _ _ _ Hh Hc.
  split; first by move=> w Hin; apply: Hk Hin (Hw _ Hin).
  split=> // b bl w Hb Hin. exact: heap_ptrs_okw Hh1 Hb Hin.
Qed.

Lemma save_stack_wf L h a stk n sv h1 :
  (∀ w, w ∈ L → okw h w) → GC.heap_ptrs h → okw h a → (∀ w, w ∈ stk → okw h w) →
  save_stack h a stk n sv h1 →
  (∀ w, w ∈ a :: sv :: L → okw h1 w) ∧ GC.heap_ptrs h1 ∧ (∀ b bl w, h1 !! b = Some bl → w ∈ blk_fields bl → okw h1 w).
Proof.
  move=> HL Hh Ha Hs Hss. have Hsub := save_stack_sub _ _ _ _ _ _ Hss.
  have Hh1 : GC.heap_ptrs h1.
  { case: Hss Hsub => [|sz ba abl f1 bs _ _ _ _ _ _ Hbs] Hsub //.
    apply: heap_ptrs_insert' => // w /= Hw.
    apply: okw_weaken Hsub _. apply: Hs. exact: subseteq_drop _ _ _ (subseteq_take _ _ _ Hw). }
  split; last by split=> // b bl w Hb Hw; exact: heap_ptrs_okw Hh1 Hb Hw.
  move=> w /elem_of_cons [->|]; first exact: okw_weaken Hsub Ha.
  move=> /elem_of_cons [->|Hw]; last by apply: okw_weaken Hsub _; exact: HL.
  case: Hss Hsub Hh1 => [|sz ba abl f1 bs _ _ _ _ _ _ Hbs] Hsub _; first exact: okw_nonptr.
  apply: okw_ptr. exact: lookup_insert_eq.
Qed.

Lemma rec_funs_in w cs : w ∈ rec_funs cs → word_blk w = None.
Proof.
  move=> /list_elem_of_fmap [a [-> _]]. rw /rec_word.
  by case: (a mod 3)%nat => [|[|?]].
Qed.

Local Ltac mem_split :=
  repeat match goal with
  | H : _ ∈ _ :: _ |- _ => apply elem_of_cons in H as [H|H]
  | H : _ ∈ _ ++ _ |- _ => apply elem_of_app in H as [H|H]
  | H : _ ∈ [] |- _ => by apply not_elem_of_nil in H
  | H : _ ∈ pushaccmany_stk _ _ _ _ |- _ => apply pushaccmany_in in H as [H|H]
  | H : _ ∈ map WInt _ |- _ => apply map_WInt_in in H as [? H]
  | H : _ ∈ WCode <$> _ |- _ => apply list_elem_of_fmap in H as [? [H _]]
  | H : ?w ∈ rec_funs _ |- okw _ ?w => apply rec_funs_in in H; exact: okw_nonptr H
  end.

Local Ltac mem_solve :=
  repeat match goal with H : ?T |- _ =>
    lazymatch T with _ ∈ _ => fail | _ ⊆ _ => fail | _ => clear H end end;
  set_solver.

Local Ltac sub_heap :=
  by repeat (etransitivity; [|apply: insert_subseteq; by simplify_map_eq]); first [reflexivity|assumption].

(** [okw H w] for a word of the old state, [H] an extension of [h]. *)
Local Ltac okw_old :=
  match goal with
  | Hr : ∀ w, w ∈ ?L → okw ?h w |- okw ?H ?w =>
      apply: (okw_weaken h H); [sub_heap|apply: Hr; mem_solve]
  end.

Local Ltac okw_field :=
  match goal with
  | Hf : ∀ b bl w, ?h !! b = Some bl → w ∈ blk_fields bl → okw ?h w,
    Hb : ?h !! _ = Some _ |- okw ?H ?w =>
      apply: (okw_weaken h H); [sub_heap|apply: (Hf _ _ _ Hb); simpl; mem_solve]
  end.


Local Ltac okw_new :=
  first [ apply: okw_nonptr; reflexivity
        | apply: okw_ptr; by simplify_map_eq
        | apply: okw_ptr_word; by simplify_map_eq ].

Local Ltac okw_any := first [okw_new | okw_old | okw_field].

Local Ltac lookups_in :=
  repeat match goal with
  | H : ?l !! _ = Some ?w |- _ =>
      lazymatch type of l with list word =>
        let H' := fresh "Hin" in have H' := list_elem_of_lookup_2 _ _ _ H; clear H end
  | H : drop ?n ?l = ?l' |- _ =>
      let H' := fresh "Hsub" in (have H' : l' ⊆ l by (rw -H; exact: subseteq_drop)); clear H
  end;
  repeat match goal with
  | H : _ ∈ drop ?n ?l |- _ => apply subseteq_drop in H
  | H : _ ∈ take ?n ?l |- _ => apply subseteq_take in H
  | H : ?l' ⊆ drop ?n ?l |- _ => apply (λ H, transitivity (R := (⊆)) H (subseteq_drop n l)) in H
  | H : ?l' ⊆ take ?n ?l |- _ => apply (λ H, transitivity (R := (⊆)) H (subseteq_take n l)) in H
  end;
  repeat match goal with
  | |- context [take ?n ?l] =>
      let H' := fresh "Hsub" in have H' := subseteq_take n l;
      move: H'; generalize (take n l) => ? ?
  | |- context [drop ?n ?l] =>
      let H' := fresh "Hsub" in have H' := subseteq_drop n l;
      move: H'; generalize (drop n l) => ? ?
  end;
  repeat match goal with
  | H : ?l' ⊆ drop ?n ?l |- _ => apply (λ H, transitivity (R := (⊆)) H (subseteq_drop n l)) in H
  | H : ?l' ⊆ take ?n ?l |- _ => apply (λ H, transitivity (R := (⊆)) H (subseteq_take n l)) in H
  end.

Local Ltac okw_mem :=
  let w := fresh "w" in let Hw := fresh "Hw" in
  intros w Hw; simpl in Hw; mem_split;
  repeat match goal with H : ?v = _ |- _ => is_var v; lazymatch type of v with word => subst v end end;
  okw_any.

Local Ltac do_collects :=
  repeat match goal with
  | Hs : save_stack ?h ?a ?stk ?n ?sv ?h1, Hr : ∀ w, w ∈ ?L → okw ?h w,
    Hf : ∀ b bl w, ?h !! b = Some bl → _ → okw ?h w, Hh : GC.heap_ptrs ?h |- _ =>
      let Hr1 := fresh "Hr" in let Hh1 := fresh "Hh" in let Hf1 := fresh "Hf" in
      have [Hr1 [Hh1 Hf1]] := save_stack_wf L h a stk n sv h1 Hr Hh ltac:(okw_any)
        ltac:(let w := fresh in let Hw := fresh in intros w Hw; okw_old) Hs;
      clear Hs Hr Hf Hh
  | Hc : collect ?ws ?H ?H1, Hr : ∀ w, w ∈ _ → okw ?h w, Hf : ∀ b bl w, ?h !! b = Some bl → _ → okw ?h w,
    Hh : GC.heap_ptrs ?h |- _ =>
      let Hr1 := fresh "Hr" in let Hh1 := fresh "Hh" in let Hf1 := fresh "Hf" in
      have [Hr1 [Hh1 Hf1]] := collect_wf ws H H1 ltac:(okw_mem)
        ltac:(repeat (apply: heap_ptrs_insert'; [| by simplify_map_eq | okw_mem]); assumption) Hc;
      clear Hc Hr Hf Hh
  end.

Local Ltac wf_goal :=
  apply: wf_ptrs_intro; [okw_mem|];
  repeat (apply: heap_ptrs_insert'; [| by simplify_map_eq | okw_mem]);
  try assumption.

Local Ltac wf_start :=
  match goal with H : GC.wf_ptrs _ _ |- _ =>
    let Hr := fresh "Hr" in let Hf := fresh "Hf" in let Hh := fresh "Hh" in
    have Hh : GC.heap_ptrs _ := proj2 H; cbn [st_heap] in Hh; apply wf_ptrs_words in H as [Hr Hf] end;
  repeat match goal with H : ?v = _ |- _ => is_var v; lazymatch type of v with list word => subst v | word => subst v end end;
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => apply Forall_cons in H as [? H]
  | H : Forall _ [] |- _ => clear H
  | H : NoDup (_ :: _) |- _ => apply NoDup_cons in H as [? H]
  | H : _ ∉ _ :: _ |- _ => apply not_elem_of_cons in H as [? H]
  | H : _ ∉ [] |- _ => clear H
  | H : NoDup [] |- _ => clear H
  end;
  repeat match goal with X := _ : list word |- _ => subst X end;
  repeat match goal with |- context [bool_decide ?P] =>
    repeat match goal with H : context [bool_decide P] |- _ => revert H end;
    destruct (bool_decide P); intros end;
  lookups_in.

Lemma handler_wf prog op σ σ' lw : handler prog op σ σ' → GC.wf_ptrs σ lw → GC.wf_ptrs σ' lw.
Proof.
  case=> *.
  1-6: wf_start; wf_goal.
  1-6: wf_start; wf_goal.
  all: wf_start; wf_goal.
Qed.

Lemma handler_x_wf prog op σ σ' lw : handler_x prog op σ σ' → GC.wf_ptrs σ lw → GC.wf_ptrs σ' lw.
Proof.
  case=> *.
  1-5: wf_start; do_collects; wf_goal.
  1-5: wf_start; do_collects; wf_goal.
  1-5: wf_start; do_collects; wf_goal.
  all: wf_start; do_collects; wf_goal.
Qed.

Lemma handler_y_wf prog acc gdp op σ σ' : handler_y prog acc gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  case=> *.
  1: wf_start; do_collects.
  1: apply: wf_ptrs_intro; [okw_mem|].
  1: do 2 (apply: heap_ptrs_insert'; [| by simplify_map_eq | okw_mem]).
  1: repeat (apply: heap_ptrs_insert'; [| by simplify_map_eq | okw_mem]); try assumption.
  1: wf_start; do_collects; wf_goal.
  1: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  1-3: wf_start; do_collects; wf_goal.
  all: wf_start; do_collects; wf_goal.
Qed.

Lemma okw_union_r (m h : gmap blk block) w : okw h w → okw (m ∪ h) w.
Proof. move=> H b Hb. apply/lookup_union_is_Some. right. exact: H. Qed.

Lemma zmap_in {V} (ks : list blk) (vs : list V) k v :
  (list_to_map (zip ks vs) : gmap blk V) !! k = Some v → k ∈ ks ∧ v ∈ vs.
Proof. move=> Hk. have H : (k, v) ∈ zip ks vs by exact: elem_of_list_to_map_2 Hk. split; [exact: elem_of_zip_l H|exact: elem_of_zip_r H]. Qed.

Lemma zmap_some {V} (ks : list blk) (vs : list V) k :
  NoDup ks → length ks = length vs → k ∈ ks → is_Some ((list_to_map (zip ks vs) : gmap blk V) !! k).
Proof.
  move=> Hnd Hl /list_elem_of_lookup [j Hj].
  have [v Hv] : is_Some (vs !! j) by apply/lookup_lt_is_Some; rw -Hl; exact: lookup_lt_Some Hj.
  exists v. exact: zmap_lookup Hnd Hl Hj Hv.
Qed.

Lemma cofix_heap_wf acc cs fvs bt bas bfs bxs h1 :
  GC.heap_ptrs h1 → is_Some (h1 !! bt) → (∀ w, w ∈ fvs → okw h1 w) → NoDup (bas ++ bfs ++ bxs) →
  length bas = length cs → length bfs = length cs → length bxs = length cs →
  GC.heap_ptrs (cofix_heap acc cs fvs bt bas bfs bxs h1) ∧
  (∀ w, okw h1 w → okw (cofix_heap acc cs fvs bt bas bfs bxs h1) w) ∧
  (∀ b, b ∈ bas → is_Some (cofix_heap acc cs fvs bt bas bfs bxs h1 !! b)).
Proof.
  move=> Hh Hbt Hfv Hnd L1 L2 L3. set HH := cofix_heap acc cs fvs bt bas bfs bxs h1.
  move: (Hnd) => /NoDup_app [N1 [D1 /NoDup_app [N2 [D2 N3]]]].
  have Hold : ∀ w, okw h1 w → okw HH w by move=> w Hw; do 3 apply: okw_union_r.
  have S1 : ∀ b, b ∈ bas → is_Some (HH !! b).
  { move=> b Hb. apply/lookup_union_is_Some. left. apply: zmap_some => //. by rw length_fmap L1 L3. }
  have S2 : ∀ b, b ∈ bfs → is_Some (HH !! b).
  { move=> b Hb. apply/lookup_union_is_Some. right. apply/lookup_union_is_Some. left.
    apply: zmap_some => //. by rw length_fmap L2. }
  have S3 : ∀ b, b ∈ bxs → is_Some (HH !! b).
  { move=> b Hb. do 2 (apply/lookup_union_is_Some; right). apply/lookup_union_is_Some. left.
    apply: zmap_some => //. by rw length_fmap L3 L2. }
  split; last by split.
  move=> b bl. rw /HH /cofix_heap.
  move=> /lookup_union_Some_raw [].
  { move=> Hl. have [_ Hv] := zmap_in _ _ _ _ Hl.
    move: Hv => /list_elem_of_fmap [bx [-> Hbx]]. change (GC.ptrs_in HH (blk_fields (cofix_accu acc bx))).
    apply/ptrs_in_okw => w /=. rw !elem_of_cons elem_of_nil.
    move=> [->|[->|[->|[]]]]; try exact: okw_nonptr. move=> b' [<-]. exact: S3. }
  move=> [_] /lookup_union_Some_raw [].
  { move=> Hl. have [_ Hv] := zmap_in _ _ _ _ Hl.
    move: Hv => /list_elem_of_fmap [c [-> _]]. change (GC.ptrs_in HH (blk_fields (cofix_clos bas fvs bt c))).
    apply/ptrs_in_okw => w /=. rw !elem_of_cons !elem_of_app.
    move=> [->|[->|[/list_elem_of_fmap [b' [-> Hb']]|[Hw|/list_elem_of_singleton ->]]]];
      try exact: okw_nonptr.
    - move=> ? [<-]. exact: S1.
    - exact: Hold (Hfv _ Hw).
    - apply: Hold. case: Hbt => ? ?. exact: okw_ptr. }
  move=> [_] /lookup_union_Some_raw [].
  { move=> Hl. have [_ Hv] := zmap_in _ _ _ _ Hl.
    move: Hv => /list_elem_of_fmap [bf [-> Hbf]]. change (GC.ptrs_in HH (blk_fields (cofix_atom bf))).
    apply/ptrs_in_okw => w /=. rw list_elem_of_singleton => -> ? [<-]. exact: S2. }
  move=> [_ Hb]. change (GC.ptrs_in HH (blk_fields bl)).
  apply/ptrs_in_okw => w Hw. apply: Hold. exact: heap_ptrs_okw Hh Hb Hw.
Qed.

Lemma list_insert_in (l : list word) n w w' : w' ∈ <[n := w]> l → w' = w ∨ w' ∈ l.
Proof.
  move=> /list_elem_of_lookup [i /list_lookup_insert_Some [[_ [-> _]]|[_ Hi]]]; first by left.
  right. exact: list_elem_of_lookup_2 Hi.
Qed.

Lemma heap_ptrs_update h b bl bl' :
  GC.heap_ptrs h → h !! b = Some bl → (∀ w, w ∈ blk_fields bl' → okw h w) → GC.heap_ptrs (<[b := bl']> h).
Proof.
  move=> Hh Hb Hf. have Hs : ∀ w, okw h w → okw (<[b := bl']> h) w.
  { move=> w Hw b' Hb'. case: (decide (b' = b)) => [->|Ne]; first by rw lookup_insert_eq.
    rw lookup_insert_ne //. exact: Hw. }
  move=> b' bl''. case: (decide (b' = b)) => [->|Ne].
  - rw lookup_insert_eq => -[<-]. apply/ptrs_in_okw => w Hw. exact: Hs (Hf _ Hw).
  - rw lookup_insert_ne // => Hb'. apply/ptrs_in_okw => w Hw. exact: Hs (heap_ptrs_okw _ _ _ _ Hh Hb' Hw).
Qed.

Lemma okw_update h b bl w : is_Some (h !! b) → okw h w → okw (<[b := bl]> h) w.
Proof.
  move=> Hb Hw b' Hb'. case: (decide (b' = b)) => [->|Ne]; first by rw lookup_insert_eq.
  rw lookup_insert_ne //. exact: Hw.
Qed.

Local Ltac cofix_case :=
  match goal with |- GC.wf_ptrs (St _ _ (WPtr ?ba) _ _ (cofix_heap ?acc ?cs ?fvs ?bt ?bas ?bfs ?bxs ?h1)) _ =>
  match goal with
  | Hr0 : ∀ w, w ∈ _ → okw h1 w, Hh0 : GC.heap_ptrs h1, Hn : NoDup (bas ++ bfs ++ bxs),
    Hba : bas !! _ = Some ba, L1 : length bas = ?N, L2 : length bfs = ?N, L3 : length bxs = ?N |- _ =>
    let Lc := fresh "Lc" in let Hbt := fresh "Hbt" in
    (have Lc : length cs = N by (subst cs; rw /lbls_at length_fmap length_seq));
    have Hbt : is_Some (h1 !! bt) := Hr0 (WPtr bt) ltac:(mem_solve) bt eq_refl;
    let Hh2 := fresh "Hh" in let Hold := fresh "Hold" in let HS := fresh "HS" in
    have [Hh2 [Hold HS]] := cofix_heap_wf acc cs fvs bt bas bfs bxs h1 Hh0 Hbt
      ltac:(let w := fresh in let Hw := fresh in intros w Hw; apply: Hr0; mem_solve) Hn
      ltac:(congruence) ltac:(congruence) ltac:(congruence);
    apply: wf_ptrs_intro => //;
    let w := fresh "w" in let Hw := fresh "Hw" in
    intros w Hw; simpl in Hw; apply elem_of_cons in Hw as [->|Hw];
    [ let b' := fresh in intros b' [= <-]; apply: HS; exact: list_elem_of_lookup_2 Hba
    | apply: Hold; apply: Hr0; mem_solve ]
  end end.

Local Ltac setfield_case :=
  match goal with |- GC.wf_ptrs (St _ _ _ _ _ (<[?b := ?bl']> ?h)) _ =>
  match goal with
  | Hb : h !! b = Some ?bl, Hr : ∀ w, w ∈ _ → okw h w, Hh : GC.heap_ptrs h,
    Hf : ∀ b bl w, h !! b = Some bl → _ → okw h w |- _ =>
    apply: wf_ptrs_intro;
    [ let w := fresh in let Hw := fresh in
      intros w Hw; apply: (okw_update h b bl' w); [by eexists|apply: Hr; simpl in Hw; mem_solve]
    | apply: (heap_ptrs_update h b bl bl' Hh Hb);
      let w := fresh in let Hw := fresh in
      intros w Hw; simpl in Hw; apply list_insert_in in Hw as [->|Hw];
      [apply: Hr; mem_solve|exact: Hf _ _ _ Hb Hw] ]
  end end.

Lemma handler_z_wf prog acc gdp op σ σ' : handler_z prog acc gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof. case=> *; wf_start; do_collects; first [wf_goal|cofix_case|setfield_case]. Qed.

Lemma handler_i_wf prog acc gdp op σ σ' : handler_i prog acc gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof. case=> *; wf_start; do_collects; wf_goal. Qed.

Definition field_of (h : gmap blk block) (w : word) : Prop := ∃ b bl, h !! b = Some bl ∧ w ∈ blk_fields bl.

Lemma warray_in h w ws : warray h w = Some ws → ∀ v, v ∈ ws → field_of h v.
Proof.
  case: w => //= [b|t]; last by case_bool_decide=> // -[<-] v /elem_of_nil.
  case E: (h !! b) => [[t ws']|] //. case_bool_decide=> // -[<-] v Hv. by exists b, (Block t ws').
Qed.

Lemma inst_words_in h w q ls : inst_words h w = Some (q, ls) → field_of h q ∧ ∀ v, v ∈ ls → field_of h v.
Proof.
  case: w => //= b. case E: (h !! b) => [[t [|q' [|l' [|? ?]]]]|] //. case_bool_decide=> //.
  case E1: (warray h q') => [[|? ?]|] //. case E2: (warray h l') => [ls'|] // -[<- <-].
  split; first by exists b, (Block t [q'; l']); split=> //; set_solver.
  exact: warray_in E2.
Qed.

Lemma wsubst_levels_in h li lu lr : wsubst_levels h li lu = Some lr → ∀ v, v ∈ lr → v ∈ li ∨ v ∈ lu.
Proof.
  elim: lu lr => [|l lu IH] lr /=; first by move=> [<-] v /elem_of_nil.
  case E1: (wsubst_level h li l) => [l'|] //. case E2: (wsubst_levels h li lu) => [lr'|] // -[<-] v.
  move=> /elem_of_cons [->|/(IH _ E2) [?|?]]; [|by left|by right; right].
  move: E1. rw /wsubst_level. case: (wlevel_index h l) => [[n|]|] //.
  - case_bool_decide=> // E. left. exact: list_elem_of_lookup_2 E.
  - move=> [<-]. right. by left.
Qed.

Lemma okw_field_of h H w : h ⊆ H → (∀ b bl w, h !! b = Some bl → w ∈ blk_fields bl → okw h w) →
  field_of h w → okw H w.
Proof. move=> Hs Hf [b [bl [Hb Hw]]]. apply: okw_weaken Hs _. exact: Hf Hb Hw. Qed.

Lemma handler_u_wf prog gdp op σ σ' : handler_u prog gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  case=> [pc stk accu env x h n bg gbl wu qi li qu lu _ _ _ Hg _ Hwu Ha Hu _
         |pc stk accu env x h n bg gbl wu qi li qu lu lr bp bl _ _ _ Hg _ Hwu Ha Hu Hs _ Hbp Hbl Hne]
    /wf_ptrs_words [Hr Hf] /=.
  all: have Hwf : field_of h wu by exists bg, gbl; split=> //; exact: list_elem_of_lookup_2 Hwu.
  - apply: wf_ptrs_intro; last by move=> b bl' Hb; apply/ptrs_in_okw => w Hw; exact: Hf Hb Hw.
    move=> w /elem_of_cons [->|Hw]; [exact: okw_field_of Hf Hwf|apply: Hr; set_solver].
  - have [Hq Hl] := inst_words_in _ _ _ _ Hu. have [_ Hli] := inst_words_in _ _ _ _ Ha.
    have Hsub : h ⊆ <[bp := Block 0 [qu; WPtr bl]]> (<[bl := Block 0 lr]> h).
    { etransitivity; [|apply: insert_subseteq; by simplify_map_eq]. exact: insert_subseteq. }
    apply: wf_ptrs_intro.
    + move=> w /elem_of_cons [->|Hw]; first by apply: okw_ptr; simplify_map_eq.
      apply: okw_weaken Hsub _. apply: Hr. set_solver.
    + apply: heap_ptrs_insert'; [|by simplify_map_eq|].
      * apply: heap_ptrs_insert' => //; last first.
        { move=> w /= /(wsubst_levels_in _ _ _ _ Hs) [/Hli|/Hl] Hw;
            apply: okw_field_of Hf Hw; exact: insert_subseteq. }
        move=> b bl' Hb. apply/ptrs_in_okw => w Hw. exact: Hf Hb Hw.
      * move=> w /= /elem_of_cons [->|/elem_of_cons [->|/elem_of_nil //]].
        { exact: okw_field_of Hsub Hf Hq. }
        apply: okw_ptr. by simplify_map_eq.
Qed.

Lemma handler_pi_wf prog acc gdp op σ σ' : handler_pi prog acc gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  move=> [[[[H|H]|H]|H]|[H|H]].
  - exact: handler_wf H.
  - exact: handler_x_wf H.
  - exact: handler_y_wf H.
  - exact: handler_z_wf H.
  - exact: handler_i_wf H.
  - exact: handler_u_wf H.
Qed.

Section ArrEval.
Context {A : Type} (P : A → Prop).

Lemma nth_P (l : list A) d n : P d → (∀ x, x ∈ l → P x) → P (nth n l d).
Proof.
  elim: l n => [|y l IH] [|n] Hd Hl //=; [apply: Hl; exact: list_elem_of_here|].
  apply: IH => // x Hx. apply: Hl. exact: list_elem_of_further.
Qed.

Lemma list_set_P (l : list A) n e : P e → (∀ x, x ∈ l → P x) → ∀ x, x ∈ list_set l n e → P x.
Proof.
  elim: l n => [|y l IH] [|n] He Hl x //=; first by move=> /elem_of_nil.
  - by move=> /elem_of_nil.
  - move=> /elem_of_cons [->//|Hx]. apply: Hl. exact: list_elem_of_further Hx.
  - move=> /elem_of_cons [->|Hx]; first by apply: Hl; exact: list_elem_of_here.
    apply: (IH n) Hx => // z Hz. apply: Hl. exact: list_elem_of_further.
Qed.

Lemma arr_eval_P ai (aa : A → option (list A * A)) op ws r :
  (∀ t l d, aa t = Some (l, d) → P d ∧ ∀ x, x ∈ l → P x) → (∀ w, w ∈ ws → P w) →
  arr_eval ai aa op ws = Some r →
  match r with ARval v => P v | ARint _ => True | ARarr l d => P d ∧ ∀ x, x ∈ l → P x end.
Proof.
  move=> Ha Hw.
  case: op; case: ws Hw => [|a [|b [|c [|? ?]]]] Hw //=;
    repeat match goal with |- context [match ?x with _ => _ end] =>
      let E := fresh "E" in case E: x => // end;
    move=> [<-]; repeat match goal with p : (list A * A)%type |- _ => destruct p end.
  all: repeat match goal with H : (_, _) = (_, _) |- _ => case: H => <- <- end.
  all: try (move=> <-); rw ?/arr_make ?/arr_get ?/arr_set.
  all: try match goal with H : _ = Some (?l, ?d) |- _ => have [Hd Hl] := Ha _ _ _ H end.
  - split; first by apply: Hw; set_solver.
    move=> x /list_elem_of_In Hx. rw (repeat_spec _ _ _ Hx). apply: Hw. set_solver.
  - exact: nth_P.
  all: repeat match goal with H : ?x = ?y |- _ => is_var y; subst y end.
  - by case: E0 => _ <-.
  - split=> //. apply: list_set_P => //. apply: Hw. set_solver.
  - by split.
Qed.
End ArrEval.

Lemma arr_handle_ok h t l d : GC.heap_ptrs h → arr_handle h t = Some (l, d) →
  okw h d ∧ ∀ w, w ∈ l → okw h w.
Proof.
  move=> Hh. rw /arr_handle. repeat case_match => //. case=> <- <-. subst.
  split; first (apply: heap_ptrs_okw; [exact: Hh|eassumption|exact: list_elem_of_here]).
  move=> v Hv. apply: heap_ptrs_okw; [exact: Hh|eassumption|exact: list_elem_of_further].
Qed.

Lemma arr_plain_ok h t l d : GC.heap_ptrs h → arr_plain h t = Some (l, d) →
  okw h d ∧ ∀ w, w ∈ l → okw h w.
Proof.
  move=> Hh. rw /arr_plain. repeat case_match => //. subst.
  case Ea: (arr_elems h w0) => [l'|] //= [<- <-].
  split; first (apply: heap_ptrs_okw; [exact: Hh|exact: H6|set_solver]).
  move: Ea. rw /arr_elems. case: w0 H6 => //.
  - move=> a _. case Ear: (h !! a) => [[tg l'']|] //. case: tg Ear => // Ear [<-] w Hw.
    apply: heap_ptrs_okw; [exact: Hh|exact: Ear|exact: Hw].
  - move=> z _. case: z => // [[<-]] ? /elem_of_nil //.
Qed.

Lemma arr_view_ok op h t l d : GC.heap_ptrs h → arr_view op h t = Some (l, d) →
  okw h d ∧ ∀ w, w ∈ l → okw h w.
Proof.
  move=> Hh. case: op; rw /arr_view; try exact: arr_handle_ok Hh.
  all: rw /arr_ro; case E: (arr_handle h t) => [r|]; [move=> [Hr]; subst r; exact: arr_handle_ok Hh E|exact: arr_plain_ok Hh].
Qed.

Lemma arr_call_result_wf op h1 ws w h2 :
  GC.heap_ptrs h1 → (∀ v, v ∈ ws → okw h1 v) → arr_call_result op h1 ws w h2 →
  GC.heap_ptrs h2 ∧ okw h2 w ∧ ∀ v, okw h1 v → okw h2 v.
Proof.
  move=> Hh Hws. rw arr_call_result_unseal /arr_call_result_def /arr_eval_words.
  case E: (arr_eval _ _ _ _) => [r|] //.
  have := arr_eval_P (okw h1) _ _ _ _ _ (λ t l d, arr_view_ok op h1 t l d Hh) Hws E.
  case: r {E} => [v|i|l d] /=.
  - move=> Hv [-> ->]. by split.
  - move=> _ [-> ->]. by split.
  - move=> [Hd Hl] [[_ [-> ->]]|[_ [b [Hb [-> ->]]]]].
    + split=> //. split=> //. case: ws Hws => [|v ws] Hws /=; first exact: okw_nonptr.
      apply: Hws. exact: list_elem_of_here.
    + have Hs : h1 ⊆ <[b := Block parray_tag (d :: l)]> h1 by exact: insert_subseteq.
      split; last split; last by move=> v; exact: okw_weaken Hs.
      * apply: heap_ptrs_insert' => // v /= /elem_of_cons [->|Hv]; apply: okw_weaken Hs _;
          [exact: Hd|exact: Hl].
      * apply: okw_ptr. exact: lookup_insert_eq.
Qed.

Lemma heap_ptrs_of_fields h :
  (∀ b bl w, h !! b = Some bl → w ∈ blk_fields bl → okw h w) → GC.heap_ptrs h.
Proof. move=> Hf b bl Hb. apply/ptrs_in_okw => w. exact: Hf Hb. Qed.

Lemma ccall_step_wf prog gdp k nt σ σ' : ccall_step prog gdp k nt σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  case=> [pc stk a e x h w ofs _ _ _ [Hr Hh] //|pc stk a e x h σ'' _].
  case=> {σ''} pc' stk' a' e' x' h0 n bg gbl wf op h1 w h2 _ _ _ _ _ _ _ _ _ Hc Hres.
  move=> /wf_ptrs_words [Hr Hf].
  have [Hr1 [Hh1 _]] := collect_wf _ _ _ Hr (heap_ptrs_of_fields _ Hf) Hc.
  have Hws : ∀ v, v ∈ take k (a' :: stk') → okw h1 v.
  { move=> v /(subseteq_take _ _ _) Hv. apply: Hr1. move: Hv. rw !elem_of_cons elem_of_app. tauto. }
  have [Hh2 [Hw Hold]] := arr_call_result_wf _ _ _ _ _ Hh1 Hws Hres.
  apply: wf_ptrs_intro => // v /= /elem_of_cons [->//|Hv]. apply: Hold. apply: Hr1.
  move: Hv. rw !elem_of_cons !elem_of_app. move=> [->|[Hv|Hv]]; [by right; left| |by do 2 right; right].
  do 2 right. left. exact: subseteq_drop Hv.
Qed.

Lemma adopt_wf stk env gdp h k war d l b :
  h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
  adopt_ok (stk ++ env :: ir_list gdp) h k war d → h !! b = None →
  (∀ w, w ∈ WPtr k :: env :: stk ++ ir_list gdp → okw h w) → GC.heap_ptrs h →
  let h' := <[b := Block parray_tag (d :: l)]> (delete k (match war with WPtr ar => delete ar h | _ => h end)) in
  (∀ w, w ∈ WPtr b :: env :: stk ++ ir_list gdp → okw h' w) ∧ GC.heap_ptrs h'.
Proof.
  move=> Hk Hl [[Rk Fk] Har] Hb Hr Hh h'.
  set H := delete k (match war with WPtr ar => delete ar h | _ => h end).
  have HbH : H !! b = None.
  { rw /H lookup_delete_None. right. case: (war) => // ?. rw lookup_delete_None. by right. }
  have Hs : H ⊆ h' by exact: insert_subseteq.
  have Hold : ∀ w, okw h w → word_blk w ≠ Some k → (∀ ar, war = WPtr ar → word_blk w ≠ Some ar) → okw H w.
  { move=> w Hw Nk Na b' Hb'. rw /H lookup_delete_is_Some.
    split; first by move=> Ek; apply: Nk; rw Hb' Ek.
    case: (war) Na => [?|ar|?|?|?|? ?] Na; try exact: Hw Hb'. rw lookup_delete_is_Some.
    split; last exact: Hw Hb'.
    move=> Ea. apply: (Na ar) => //. by rw Hb' Ea. }
  have HinH : ∀ b' bl, H !! b' = Some bl → h !! b' = Some bl ∧ b' ≠ k ∧ ∀ ar, war = WPtr ar → b' ≠ ar.
  { move=> b' bl. rw /H lookup_delete_Some => -[Nk]. case: (war) => [?|ar|?|?|?|? ?] //=;
      try (move=> ?; split=> //; split=> //).
    rw lookup_delete_Some => -[Na Hb']. split=> //. split=> // ? [<-]. done. }
  have Hfk : ∀ w, w ∈ [war; d] → okw h w by move=> w; exact: heap_ptrs_okw Hh Hk.
  have Hd : okw H d.
  { apply: Hold; first by apply: Hfk; set_solver.
    - apply: (Fk k) => //; set_solver.
    - move=> ar Ea. have [Ra _] := Har ar Ea. apply: Ra. set_solver. }
  have Hel : ∀ w, w ∈ l → okw H w.
  { case Ew: war Hl => [?|ar|t|?|?|? ?] //=.
    - case Ear: (h !! ar) => [[tg l']|] //. case: tg Ear => // Ear [<-] w Hw.
      have Hka : ar ≠ k.
      { move=> Ek. apply: (Fk k _ (WPtr ar) Hk) => //=; last by rw Ek.
        rw Ew. exact: list_elem_of_here. }
      apply: Hold.
      + exact: heap_ptrs_okw Hh Ear Hw.
      + exact: (Fk ar _ _ Ear) Hw.
      + move=> ar' Ea. move: Ea. rw Ew => -[<-]. have [_ Fa] := Har ar Ew.
        apply: (Fa ar (Block 0 l') w) => //. by rw lookup_delete_ne.
    - case: t Ew => // _ [<-] ? /elem_of_nil //. }
  split.
  - move=> w /elem_of_cons [->|Hw]; first by apply: okw_ptr; exact: lookup_insert_eq.
    apply: okw_weaken Hs _. apply: Hold.
    + apply: Hr. move: Hw. rw !elem_of_cons !elem_of_app. tauto.
    + apply: Rk. move: Hw. rw !elem_of_cons !elem_of_app elem_of_cons. tauto.
    + move=> ar Ea. have [Ra _] := Har ar Ea. apply: Ra. move: Hw. rw !elem_of_cons !elem_of_app elem_of_cons. tauto.
  - apply: heap_ptrs_insert' => //.
    + move=> b' bl /HinH [Hb' [Nk Na]]. apply/ptrs_in_okw => w Hw. apply: Hold.
      * exact: heap_ptrs_okw Hh Hb' Hw.
      * exact: (Fk b' _ _ Hb') Hw.
      * move=> ar Ea. have [_ Fa] := Har ar Ea. apply: (Fa b' _ _ _ _ Hw) => //.
        by rw lookup_delete_ne.
    + move=> w /= /elem_of_cons [->|Hw]; apply: okw_weaken Hs _; [exact: Hd|exact: Hel].
Qed.

Lemma gc_step_wf gdp σ σ' : gc_step_full gdp σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  case: σ => pc stk a e x h [Hc ->] /wf_ptrs_words [Hr Hf] /=.
  have [Hr1 [Hh1 _]] := collect_wf _ _ _ Hr (heap_ptrs_of_fields _ Hf) Hc.
  exact: wf_ptrs_intro.
Qed.

Lemma wf_ptrs_run prog lit acc gdp σ σ' :
  GC.wf_ptrs σ (ir_list gdp) → rtc (vm_step_pa prog lit acc gdp) σ σ' → GC.wf_ptrs σ' (ir_list gdp).
Proof.
  move=> + Hrun. elim: Hrun => // {}σ σ1 σ2 [[op [_ Hs]]|Hgc] _ IH Hw; apply: IH; last exact: gc_step_wf Hgc Hw.
  have Hf : GC.wf_ptrs (Loop.fetched σ) (ir_list gdp) by move: Hw; case: (σ).
  move: Hf. case: Hs => {op σ1} [op σ0 σ1 _ Hh|pc stk env x h k war d l b _ _ Hk Hl Ha Hb|op k nt σ0 σ1 _ Hc].
  - exact: handler_pi_wf Hh.
  - move=> /wf_ptrs_words [Hr Hf].
    have [Hr' Hh'] := adopt_wf stk env gdp h k war d l b Hk Hl Ha Hb Hr
      (heap_ptrs_of_fields _ Hf).
    exact: wf_ptrs_intro.
  - exact: ccall_step_wf Hc.
Qed.

Section LoadWf.
Context (acc_pc : Z) (fw : nat → word).

Definition alloc_wf (v : value) : Prop :=
  ∀ h, GC.heap_ptrs h → let r := Load.alloc_val acc_pc fw v h in
    h ⊆ r.1 ∧ GC.heap_ptrs r.1 ∧ okw r.1 r.2.

Lemma alloc_list_wf vs : Forall alloc_wf vs →
  ∀ h, GC.heap_ptrs h → let r := Load.alloc_list (Load.alloc_val acc_pc fw) vs h in
    h ⊆ r.1 ∧ GC.heap_ptrs r.1 ∧ ∀ w, w ∈ r.2 → okw r.1 w.
Proof using.
  elim=> {vs} [|v vs Hv _ IH] h Hh /=; first by split=> //; split=> // ? /elem_of_nil.
  case: (Load.alloc_val _ _ v h) (Hv h Hh) => h1 w /= [H1 [Hh1 Hw]].
  case: (Load.alloc_list _ vs h1) (IH h1 Hh1) => h2 ws /= [H2 [Hh2 Hws]].
  split; first by transitivity h1. split=> //.
  move=> w' /elem_of_cons [->|Hw']; [exact: okw_weaken H2 Hw|exact: Hws].
Qed.

Lemma alloc_fields_wf vs : list_all value (λ v, Load.plain fw v = true → alloc_wf v) vs →
  forallb (Load.plain fw) vs = true → Forall alloc_wf vs.
Proof using.
  elim=> {vs} [|v Hv vs _ IH] /=; first by constructor.
  move/andb_prop=> [/Hv H /IH Hs]. by constructor.
Qed.

Lemma alloc_new_wf h bl : GC.heap_ptrs h → (∀ w, w ∈ blk_fields bl → okw h w) →
  let h' := <[Exec.next h := bl]> h in h ⊆ h' ∧ GC.heap_ptrs h' ∧ ∀ k, okw h' (ptr_word (Exec.next h) k).
Proof using.
  move=> Hh Hf h'. have Hs : h ⊆ h' by apply: insert_subseteq; exact: Exec.next_fresh.
  split=> //. split.
  - apply: heap_ptrs_insert' => //; first exact: Exec.next_fresh.
    move=> w Hw. exact: okw_weaken Hs (Hf w Hw).
  - move=> k. apply: okw_ptr_word. exact: lookup_insert_eq.
Qed.

Lemma alloc_val_wf v : Load.plain fw v = true → alloc_wf v.
Proof using.
  elim/value_ind: v => [n|t fs IH|cp info env IH|cp|cp|k|cps env IH i|cps|l|n|es IHes d IHd|op] /= Hp h Hh.
  all: cbv zeta; cbn [Load.alloc_val fst snd].
  all: try (split=> //; split=> //; exact: okw_nonptr).
  - move: Hp => /andb_prop [_ Hp].
    have [Hs [Hh1 Hw]] := alloc_list_wf _ (alloc_fields_wf _ IH Hp) h Hh.
    have [Hs' [Hh' Hk]] := alloc_new_wf _ (Block t (Load.alloc_list (Load.alloc_val acc_pc fw) fs h).2) Hh1 Hw.
    split; first by etransitivity. split=> //. apply: okw_ptr; exact: lookup_insert_eq.
  - have [Hs [Hh1 Hw]] := alloc_list_wf _ (alloc_fields_wf _ IH Hp) h Hh.
    have [Hs' [Hh' Hk]] := alloc_new_wf _ (Block Closure_tag (WCode (Load.cp_word acc_pc cp) ::
      WInt (imm_of_int (int_of_imm info)) :: (Load.alloc_list (Load.alloc_val acc_pc fw) env h).2)) Hh1
      ltac:(move=> w /= /elem_of_cons [->|/elem_of_cons [->|Hw']]; [exact: okw_nonptr|exact: okw_nonptr|exact: Hw]).
    split; first by etransitivity. split=> //. apply: okw_ptr; exact: lookup_insert_eq.
  - have [Hs [Hh' Hk]] := alloc_new_wf h (Block abstract_tag [WCode (Load.cp_word acc_pc cp)]) Hh
      ltac:(move=> w /= /list_elem_of_singleton ->; exact: okw_nonptr).
    split=> //. split=> //. apply: okw_ptr; exact: lookup_insert_eq.
  - split=> //. split=> //. case: (fw k) Hp => // *; exact: okw_nonptr.
  - move: Hp => /andb_prop [_ Hp].
    have [Hs [Hh1 Hw]] := alloc_list_wf _ (alloc_fields_wf _ IH Hp) h Hh.
    have [Hs' [Hh' Hk]] := alloc_new_wf _ (Block Closure_tag (rec_funs (Load.cp_word acc_pc <$> cps) ++
      (Load.alloc_list (Load.alloc_val acc_pc fw) env h).2)) Hh1
      ltac:(move=> w /= /elem_of_app [/rec_funs_in Hw'|Hw']; [exact: okw_nonptr|exact: Hw]).
    split; first by etransitivity. split=> //; exact: Hk.
  - have [Hs [Hh' Hk]] := alloc_new_wf h (Block abstract_tag (WCode <$> (Load.cp_word acc_pc <$> cps))) Hh
      ltac:(move=> w /= /list_elem_of_fmap [? [-> _]]; exact: okw_nonptr).
    split=> //. split=> //. apply: okw_ptr; exact: lookup_insert_eq.
  - move: Hp => /andb_prop [Hpe Hpd].
    have [Hs1 [Hh1 Hws]] := alloc_list_wf _ (alloc_fields_wf _ IHes Hpe) h Hh.
    case E: (Load.alloc_val _ _ d (Load.alloc_list (Load.alloc_val acc_pc fw) es h).1)
      (IHd Hpd (Load.alloc_list (Load.alloc_val acc_pc fw) es h).1 Hh1) => [h2 wd] /= [Hs2 [Hh2 Hwd]].
    have [Hs' [Hh' Hk]] := alloc_new_wf h2 (Block parray_tag (wd :: (Load.alloc_list (Load.alloc_val acc_pc fw) es h).2)) Hh2
      ltac:(move=> w /= /elem_of_cons [->//|Hw']; exact: okw_weaken Hs2 (Hws _ Hw')).
    split; first by etransitivity; [exact: Hs1|etransitivity; [exact: Hs2|exact: Hs']].
    split=> //. apply: okw_ptr; exact: lookup_insert_eq.
  - have [Hs [Hh' Hk]] := alloc_new_wf h (Block camlprim_tag [WInt (Z.of_nat (arr_index op))]) Hh
      ltac:(move=> w /= /list_elem_of_singleton ->; exact: okw_nonptr).
    split=> //. split=> //. apply: okw_ptr; exact: lookup_insert_eq.
Qed.

Lemma load_mem_wf_ptrs gd N envv gdp σ0 :
  forallb (Load.plain fw) gd = true → Load.plain fw envv = true →
  Load.load_mem acc_pc fw gd N envv = (gdp, σ0) → GC.wf_ptrs σ0 (ir_list gdp).
Proof using.
  move=> Hgd He. rw /Load.load_mem.
  have He0 : GC.heap_ptrs (∅ : gmap blk block) by move=> ? ?; rw lookup_empty.
  have Pa : Load.plain fw (Vblock default_tag (map rel_atom (seq 0 N))) = true by rw /= Load.plain_rel_atoms.
  have Pg : Load.plain fw (Vblock default_tag gd) = true by rw /= Hgd.
  case E1: (Load.alloc_val _ _ _ ∅) (alloc_val_wf _ Pa ∅ He0) => [h1 wa] [_ [Hh1 Hwa]].
  case E2: (Load.alloc_val _ _ _ h1) (alloc_val_wf _ Pg h1 Hh1) => [h2 wg] [H2 [Hh2 Hwg]].
  case E3: (Load.alloc_val _ _ _ h2) (alloc_val_wf _ He h2 Hh2) => [h3 we] [H3 [Hh3 Hwe]] [<- <-].
  cbn [fst snd] in *.
  apply: wf_ptrs_intro => // w. rw /ir_list /= !elem_of_cons elem_of_nil.
  move=> [->|[->|[->|[->|[]]]]].
  - exact: okw_nonptr.
  - exact: Hwe.
  - apply: okw_weaken H3 _. exact: Hwg.
  - apply: okw_weaken H3 _. apply: okw_weaken H2 _. exact: Hwa.
Qed.
End LoadWf.

(** ** Adoption *)

Lemma no_ref_sub ws h h' own t : h' ⊆ h → no_ref ws h own t → no_ref ws h' own t.
Proof. move=> Hs [H1 H2]. split=> // b bl w Hb. apply: H2. exact: lookup_weaken Hb Hs. Qed.

(** A fresh block, whose fields are words of [h], is named by nothing. *)
Lemma no_ref_fresh ws h h0 b bl :
  GC.heap_ptrs h → h0 ⊆ h → h !! b = None → (∀ w, w ∈ ws → okw h w) →
  (∀ w, w ∈ blk_fields bl → okw h w) → no_ref ws (<[b := bl]> h0) None b.
Proof.
  move=> Hh Hs Hb Hws Hbl.
  have Hn : ∀ w, okw h w → word_blk w ≠ Some b by move=> w Hw E; case: (Hw _ E); rw Hb => ? [].
  split; first by move=> w /Hws /Hn.
  move=> b' bl' w. case: (decide (b' = b)) => [->|Ne].
  - rw lookup_insert_eq => -[<-] _ /Hbl /Hn //.
  - rw lookup_insert_ne // => Hb' _ Hw. apply: Hn. exact: heap_ptrs_okw Hh (lookup_weaken _ _ _ _ Hb' Hs) Hw.
Qed.

Definition mb_ops : list opcode := [MAKEBLOCK; MAKEBLOCK1; MAKEBLOCK2; MAKEBLOCK3].

Local Ltac not_mb :=
  repeat match goal with H : (?a, _) = (?b, _) |- _ => is_var a; (have ? : a = b by congruence); clear H; subst a end;
  match goal with H : _ ∈ mb_ops |- _ => move: H end; rw /mb_ops !elem_of_cons elem_of_nil; intuition discriminate.

Local Ltac split_in :=
  repeat match goal with
  | H : _ ∈ _ :: _ |- _ => apply elem_of_cons in H as [H|H]; try discriminate H
  | H : _ ∈ [] |- _ => by apply not_elem_of_nil in H
  end.

Lemma handler_pi_mb prog acc gdp op σ σ' : op ∈ mb_ops → handler_pi prog acc gdp op σ σ' → handler prog op σ σ'.
Proof.
  move=> Hop [[[[H|H]|H]|H]|[H|H]] //; exfalso.
  1,2,3: case: H Hop => *; split_in.
  1-38: not_mb.
  1-38: not_mb.
  - case: H Hop => *; match goal with H : _ ∈ mb_ops |- _ => move: H end.
    all: rw /mb_ops !elem_of_cons elem_of_nil => -[|[|[|[|[]]]]] E; subst.
    all: match goal with H : prim_op_of_opcode _ = _ |- _ => discriminate H | H : prim_op_of_opcode_g _ = _ |- _ => discriminate H end.
  - move: H Hop => /ModelInst.handler_u_op ->; rw /mb_ops !elem_of_cons elem_of_nil; intuition discriminate.
Qed.

Lemma handler_mb prog op pc stk a e x h σ' : op ∈ mb_ops → handler prog op (St pc stk a e x h) σ' →
  (op = MAKEBLOCK ∧ operand prog pc = Some 0) ∨
  ∃ n tag b pc', (op = MAKEBLOCK2 → n = 2%nat ∧ pc' = pc + 1 ∧ operand prog pc = Some tag) ∧
    (n - 1 ≤ length stk)%nat ∧ h !! b = None ∧
    σ' = St pc' (drop (n - 1) stk) (WPtr b) e x (<[b := Block tag (a :: take (n - 1) stk)]> h).
Proof.
  move=> Hop H. inversion H; subst; try (exfalso; split_in; not_mb).
  - right. exists n, tag, b, (pc + 1). split; last done. move=> E; subst op. split_in.
    match goal with H : (_, _) = (_, _) |- _ => by case: H => -> end.
  - by left.
  - right. by exists (Z.to_nat wosize), tag, b, (pc + 2).
Qed.

Lemma arr_elems_okw h w l : GC.heap_ptrs h → arr_elems h w = Some l → ∀ v, v ∈ l → okw h v.
Proof.
  move=> Hh. case: w => //= [ar|t].
  - case E: (h !! ar) => [[tg l']|] //. case: tg E => // E [<-] v Hv. exact: heap_ptrs_okw Hh E Hv.
  - case: t => // [[<-]] v /elem_of_nil [].
Qed.

Lemma op_of_operand prog q op op' :
  operand prog q = Some (Z.of_nat (opcode_number op)) → operand prog q = Some (Z.of_nat (opcode_number op')) →
  op' = op.
Proof. move=> -> [/Nat2Z.inj E]. exact: opcode_number_inj. Qed.

(** A MAKEBLOCK of at least one field at [q]. *)
Definition mb_start (prog : list Z) (q : Z) : Prop :=
  ∃ op, operand prog q = Some (Z.of_nat (opcode_number op)) ∧ op ∈ mb_ops ∧
    (op = MAKEBLOCK → ∃ n, operand prog (q + 1) = Some n ∧ 1 ≤ n).

Lemma camlcall_kn_mb op k nt : op ∈ mb_ops → camlcall_kn op = Some (k, nt) → False.
Proof. rw /mb_ops !elem_of_cons elem_of_nil => -[|[|[|[|[]]]]] -> //. Qed.

Lemma step_mb_fresh prog lit acc gdp σ σ' :
  mb_start prog (st_pc σ) → step_pa prog lit acc gdp σ σ' → GC.wf_ptrs σ (ir_list gdp) →
  ∃ b, st_accu σ' = WPtr b ∧ no_ref (st_stack σ' ++ st_env σ' :: ir_list gdp) (st_heap σ') None b.
Proof.
  case: σ => pc stk a e x h /= [op [Hop [Hmb Hn]]] [op' [Hop' Hh]] Hwf.
  have ? := op_of_operand _ _ _ _ Hop Hop'. subst op'.
  have Hh0 : GC.heap_ptrs h := proj2 Hwf. have [Hr Hf] := wf_ptrs_words _ _ _ _ _ _ _ Hwf.
  rw /Loop.fetched /= in Hh. inversion Hh; subst.
  - have [[Eo E]|[n [tag [b [pc' [_ [Hl [Hb ->]]]]]]]] := handler_mb _ _ _ _ _ _ _ _ _ Hmb (handler_pi_mb _ _ _ _ _ _ Hmb H0).
    + have [n [E' Hn1]] := Hn Eo. rw E' in E. case: E => E. lia.
    + exists b. split=> //=. apply: (no_ref_fresh _ h) => //.
      * move=> w Hw. apply: Hr. move: Hw. rw elem_of_app elem_of_cons => -[Hw|[->|Hw]]; last set_solver; last set_solver.
        have := subseteq_drop _ _ _ Hw. set_solver.
      * move=> w /= /elem_of_cons [->|Hw]; apply: Hr; first set_solver.
        have := subseteq_take _ _ _ Hw. set_solver.
  - exists b. split=> //=. apply: (no_ref_fresh _ h) => //.
    + case: (war) => *; try exact: delete_subseteq. etransitivity; exact: delete_subseteq.
    + move=> w Hw. apply: Hr. set_solver.
    + move=> w /= /elem_of_cons [->|Hw].
      * match goal with H : h !! _ = Some (Block 0 [_; _]) |- _ => apply: (heap_ptrs_okw _ _ _ _ Hh0 H) end. set_solver.
      * match goal with H : arr_elems h _ = Some _ |- _ => exact: arr_elems_okw Hh0 H _ Hw end.
  - match goal with H : camlcall_kn _ = Some _ |- _ => by case: (camlcall_kn_mb _ _ _ Hmb H) end.
Qed.

Lemma step_mb2 prog lit acc gdp σ σ' ar :
  operand prog (st_pc σ) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) → operand prog (st_pc σ + 1) = Some 0 →
  step_pa prog lit acc gdp σ σ' → GC.wf_ptrs σ (ir_list gdp) → st_accu σ = WPtr ar →
  no_ref (st_stack σ ++ st_env σ :: ir_list gdp) (st_heap σ) None ar →
  ∀ k war d, st_accu σ' = WPtr k → st_heap σ' !! k = Some (Block 0 [war; d]) →
    adopt_ok (st_stack σ' ++ st_env σ' :: ir_list gdp) (st_heap σ') k war d.
Proof.
  case: σ => pc stk a e x h Hop Htag [op' [Hop' Hh]] Hwf Ea [N1 N2].
  have ? := op_of_operand _ _ _ _ Hop Hop'. subst op'.
  cbn [st_pc st_accu st_stack st_env st_heap st_extra] in *. subst a.
  have Hh0 : GC.heap_ptrs h := proj2 Hwf. have [Hr Hf] := wf_ptrs_words _ _ _ _ _ _ _ Hwf.
  have Hmb : MAKEBLOCK2 ∈ mb_ops by rw /mb_ops; set_solver.
  rw /Loop.fetched /= in Hh. inversion Hh; subst.
  - have [[E _]|[n [tag [b [pc' [Hn [Hl [Hb ->]]]]]]]] := handler_mb _ _ _ _ _ _ _ _ _ Hmb (handler_pi_mb _ _ _ _ _ _ Hmb H0);
      first discriminate E.
    have [-> [_ Ht]] := Hn eq_refl. rw Htag in Ht. case: Ht => <-.
    destruct stk as [|d0 stk1]; first by simpl in Hl; lia. cbn [drop take Nat.sub] in *.
    move=> k war d [<-]. rw lookup_insert_eq => -[<- <-].
    have Har : is_Some (h !! ar) by apply: (Hr (WPtr ar)) => //; set_solver.
    split.
    + apply: (no_ref_fresh _ h) => //.
      * move=> w Hw. apply: Hr. set_solver.
      * move=> w /= Hw. apply: Hr. set_solver.
    + move=> ? [<-]. rw delete_insert_eq. split.
      * move=> w /elem_of_cons [->|Hw] /=.
        { move=> [E]. subst. rw Hb in Har. by case: Har. }
        apply: N1. set_solver.
      * move=> b' bl w /lookup_delete_Some [_ Hb']. exact: N2 Hb'.
  - match goal with H : camlcall_kn _ = Some _ |- _ => by case: (camlcall_kn_mb _ _ _ Hmb H) end.
Qed.

(** The invariant on the states of a literal sequence: before MAKEBLOCK2 0
    at [p - 2], [accu] is a block that nothing else names; before
    MAKEBLOCK1 0 at [p], the condition of the adoption. *)
Definition lit_inv (lit : list Z) (gdp : iroots) (σ : state) : Prop :=
  (∀ p, p ∈ lit → st_pc σ = p - 2 → ∃ ar, st_accu σ = WPtr ar ∧
     no_ref (st_stack σ ++ st_env σ :: ir_list gdp) (st_heap σ) None ar) ∧
  (∀ p, p ∈ lit → st_pc σ = p → ∀ k war d, st_accu σ = WPtr k →
     st_heap σ !! k = Some (Block 0 [war; d]) →
     adopt_ok (st_stack σ ++ st_env σ :: ir_list gdp) (st_heap σ) k war d).

Lemma lit_inv_adopt prog lit gdp σ : lit_inv lit gdp σ → adopt_inv prog lit gdp σ.
Proof. move=> [_ H] [_ [Hp _]] k war d Ha Hk. apply: (H _ Hp) => //. rw /Loop.fetched /=. lia. Qed.

Lemma lit_inv_gc lit gdp σ σ' : gc_step_full gdp σ σ' → lit_inv lit gdp σ → lit_inv lit gdp σ'.
Proof.
  move=> [[R [_ [_ Hh']]] E] [H1 H2]. rw E /=.
  have Hs : st_heap σ' ⊆ st_heap σ by rw Hh'; exact: map_filter_subseteq.
  split.
  - move=> p Hp Epc. case: (H1 p Hp Epc) => ar [Ea Hn]. exists ar. split=> //. exact: no_ref_sub Hs Hn.
  - move=> p Hp Epc k war d Ea Hk. have [Hn Har] := H2 p Hp Epc k war d Ea (lookup_weaken _ _ _ _ Hk Hs).
    split; first exact: no_ref_sub Hs Hn.
    move=> ar Ear. apply: no_ref_sub (Har ar Ear). exact: delete_mono.
Qed.

(** One step: control reaches [p - 2] from a MAKEBLOCK of at least one
    field, and [p] from [p - 2]. *)
Lemma lit_inv_step prog lit acc gdp σ σ' :
  (∀ p, p ∈ lit → operand prog (p - 2) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) ∧ operand prog (p - 1) = Some 0) →
  (∀ p, p ∈ lit → st_pc σ' = p - 2 → mb_start prog (st_pc σ)) →
  (∀ p, p ∈ lit → st_pc σ' = p → st_pc σ = p - 2) →
  lit_inv lit gdp σ → GC.wf_ptrs σ (ir_list gdp) → step_pa prog lit acc gdp σ σ' → lit_inv lit gdp σ'.
Proof.
  move=> Hlit H2 H0 [I1 I2] Hwf Hs. split.
  - move=> p Hp Epc. exact: step_mb_fresh (H2 p Hp Epc) Hs Hwf.
  - move=> p Hp Epc. have Epc0 := H0 p Hp Epc. have [Hop Htag] := Hlit p Hp.
    have [ar [Ea Hn]] := I1 p Hp Epc0.
    apply: (step_mb2 _ _ _ _ σ _ ar) => //; rw Epc0 //. by have -> : p - 2 + 1 = p - 1 by lia.
Qed.

(** ** The literal sequences of a checked code *)

Lemma lit_entries c gd : lit_check c gd = true → M.clit c ≠ [] →
  (∀ p, In p (M.clit c) → lit_at_ok c p = true) ∧ lit_entries_ok c gd = true.
Proof.
  rw /lit_check => /andb_prop [/forallb_forall H1]. case: (M.clit c) H1 => // ? ? H1 H2 _.
Qed.

Lemma lit_seq c gd p : lit_check c gd = true → M.clit c ≠ [] → In p (M.clit c) →
  M.fetch c (p - 2) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) ∧ M.fetch c (p - 1) = Some 0 ∧
  M.fetch c p = Some (Z.of_nat (opcode_number MAKEBLOCK1)) ∧
  lit_start c p ∈ lit_bounds c ∧ lit_start c p < p - 2 ∧ mb_start c (lit_start c p) ∧
  ∃ i, M.decode c (Cpos (lit_start c p)) = Some (i, p - 2) ∧ ∀ nc nb, i ≠ M.Iswitch nc nb.
Proof.
  move=> Hc Hne Hp. have [Ha He] := lit_entries _ _ Hc Hne.
  have Hb : lit_start c p ∈ lit_bounds c.
  { move: He; rw /lit_entries_ok => /andb_prop [_ /forallb_forall H]. exact: bool_decide_eq_true_1 (H _ Hp). }
  move: (Ha _ Hp) Hb. rw /lit_at_ok /lit_start. cbv zeta.
  case E: (existsb _ _ && _) =>
    /andb_prop [/andb_prop [/andb_prop [/andb_prop [/is_word_ok F1 /is_word_ok F2] /is_word_ok F3] /is_word_ok F4] Hst] Hb;
    do 4 (split=> //).
  - case/andb_prop: E => /existsb_exists [o [Ho /is_word_ok Fo]] /is_word_ok F5.
    split; first lia.
    have F5' : M.fetch c (p - 4 + 1) = Some 0 by have -> : p - 4 + 1 = p - 3 by lia.
    case: Ho => [Eo|[Eo|[Eo|[]]]]; subst o.
    all: split; [eexists; split; [by rw -fetch_operand|split; [rw /mb_ops; set_solver|by []]]|].
    all: rw /M.decode; cbn beta iota; rw Fo; cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta.
    all: rw F5'; cbn beta iota; have -> : p - 4 + 1 + 1 = p - 2 by lia.
    1: case: (M.is_lit c (p - 4) && (0 =? 0)).
    all: eexists; split; first reflexivity.
    all: by move=> ? ?.
  - rw Bool.orb_false_l in Hst. case/andb_prop: Hst => /andb_prop [/is_word_ok Fo Hn] /is_word_ok F5.
    case Fn: (M.fetch c (p - 4)) Hn => [n|] // /Z.leb_le Hn.
    split; first lia. split.
    { exists MAKEBLOCK. split; first by rw -fetch_operand. split; first by rw /mb_ops; set_solver.
      move=> _. exists n. split; last lia. rw -fetch_operand. by have -> : p - 5 + 1 = p - 4 by lia. }
    rw /M.decode; cbn beta iota; rw Fo; cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta.
    have -> : p - 5 + 1 = p - 4 by lia. rw /M.fetch_count Fn; cbn beta iota.
    case: Z.ltb_spec => Hn0; first lia. cbn beta iota.
    have -> : p - 4 + 1 = p - 3 by lia. rw F5; cbn beta iota. have -> : p - 4 + 2 = p - 2 by lia.
    eexists; split; [reflexivity|by move=> ? ?].
Qed.

Lemma lit_inner_in c p q : In p (M.clit c) → lit_start c p < q → q ≤ p → lit_inner c q = true.
Proof. move=> Hp H1 H2. apply/existsb_exists. exists p. split=> //. apply/andb_true_intro. split; lia. Qed.

Lemma decode_mb2 c p : M.fetch c (p - 2) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) → M.fetch c (p - 1) = Some 0 →
  M.decode c (Cpos (p - 2)) = Some (M.Imakeblock 2 0, p).
Proof.
  move=> F1 F2. rw /M.decode; cbn beta iota; rw F1; cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta.
  have -> : p - 2 + 1 = p - 1 by lia. rw F2. cbn beta iota. by have -> : p - 1 + 1 = p by lia.
Qed.

Section run.
Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots) {na : nat}.
Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
Hypothesis Hlit : lit_check prog gd = true.
Hypothesis Hne : M.clit prog ≠ [].

(** A good position or the [accumulate] code is not inside a literal
    sequence. *)
Lemma not_lit_pos p cp z : p ∈ M.clit prog → repr_cp acc_pc cp z →
  (∀ q, cp = Cpos q → lit_good prog (lit_bounds prog) q = true) → z ≠ p - 2 ∧ z ≠ p.
Proof using prog_acc Hlit Hne.
  move=> /list_elem_of_In Hp Hz Hg.
  have [F1 [_ [F3 [_ [Hlt _]]]]] := lit_seq _ _ _ Hlit Hne Hp.
  case: cp Hz Hg => [q|] /= -> Hg.
  - have := Hg q eq_refl. rw /lit_good => /andb_prop [_ Hn].
    split=> E; subst q; rw (lit_inner_in _ p) in Hn => //; lia.
  - split=> E; [have := op_of_operand prog acc_pc ACCUMULATE MAKEBLOCK2 prog_acc
                |have := op_of_operand prog acc_pc ACCUMULATE MAKEBLOCK1 prog_acc];
      rw E -fetch_operand ?F1 ?F3 => /(_ eq_refl) E'; discriminate E'.
Qed.

(** The L3 step [σ → σ2] matched by the L2 step [s → s2] that ends at a
    position [z] inside a literal sequence comes from the previous
    instruction of the sequence. *)
Lemma from_prev {m m2} σ σ2 s s2 p : p ∈ M.clit prog →
  repr_state acc_pc fw m σ s → repr_state acc_pc fw m2 σ2 s2 → linv prog s →
  M.step prog gd s = Some (M.Continue s2) →
  (st_pc σ2 = p - 2 → st_pc σ = lit_start prog p) ∧ (st_pc σ2 = p → st_pc σ = p - 2).
Proof using prog_acc Hlit Hne.
  move=> Hp Hr Hr2 Hli Hs.
  have [F1 [F2 [F3 [Hb [Hlt [_ [i0 [Hd0 Hi0]]]]]]]] := lit_seq _ _ _ Hlit Hne (proj1 (list_elem_of_In _ _) Hp).
  have [_ Hj] := linv_step _ _ _ _ Hlit Hne Hli Hs.
  have Hfall : ∀ z, st_pc σ2 = z → (z = p - 2 ∨ z = p) →
      ∃ q i, st_pc σ = q ∧ q ∈ lit_bounds prog ∧ M.decode prog (Cpos q) = Some (i, z) ∧
             ∀ nc nb, i ≠ M.Iswitch nc nb.
  { move=> z Ez Hz. have Hp2 := rs_pc _ _ _ _ Hr2. rw Ez in Hp2.
    case Ec: (M.st_pc s2) Hp2 => [q'|] /= Hq'.
    - subst q'. case: (Hj z Ec) => [Hg|[q [i [Eq [Hq [Hd Hi]]]]]].
      + exfalso. have [N1 N2] := not_lit_pos p (Cpos z) z Hp eq_refl (λ q E, ltac:(case: E => <-; exact: Hg)).
        case: Hz; [exact: N1|exact: N2].
      + exists q, i. split; last done. have := rs_pc _ _ _ _ Hr. by rw Eq.
    - exfalso. have [N1 N2] := not_lit_pos p Caccumulate z Hp Hq' (λ q E, ltac:(discriminate E)).
      case: Hz; [exact: N1|exact: N2]. }
  have Hni : ∀ nc nb, M.Imakeblock 2 0 ≠ M.Iswitch nc nb by [].
  have Hd2 := decode_mb2 _ _ F1 F2.
  have Hb2 : p - 2 ∈ lit_bounds prog.
  { case: (bound_next _ _ _ _ Hb Hd0 Hi0) => // H. have := CodeBound.decode_range _ _ _ Hd2. lia. }
  split=> Ez.
  - have [q [i [Eq [Hq [Hd Hi]]]]] := Hfall _ Ez (or_introl eq_refl).
    rw Eq. exact: bound_next_inj _ _ _ _ _ _ Hq Hb Hd Hd0 Hi Hi0.
  - have [q [i [Eq [Hq [Hd Hi]]]]] := Hfall _ Ez (or_intror eq_refl).
    rw Eq. exact: bound_next_inj _ _ _ _ _ _ Hq Hb2 Hd Hd2 Hi Hni.
Qed.

Lemma lit_run {m} σ0 s0 :
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  linv prog s0 → lit_inv (M.clit prog) gdp σ0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → lit_inv (M.clit prog) gdp σ.
Proof using prog_acc prog_int32 gd_tailcall Hlit Hne.
  move=> Hr Hgd Hli Hinv Hwf Hsafe Hacc σ Hrtc.
  elim: Hrtc m s0 Hr Hgd Hli Hinv Hwf Hsafe Hacc => {σ0 σ} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hli Hinv Hwf Hsafe Hacc //.
  - case: (step_pa_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd H12
             (Hsafe s (M.star_refl _ _ _)) (Hacc s (M.star_refl _ _ _))) => s2 [m2 [Hs2 [Hr2 Hgd2]]].
    have Hs2' := M.step_sound _ _ _ _ Hs2.
    have Hcode : ∀ p, p ∈ M.clit prog → operand prog (p - 2) = Some (Z.of_nat (opcode_number MAKEBLOCK2)) ∧
        operand prog (p - 1) = Some 0.
    { move=> p /list_elem_of_In Hp. have [F3 [F2 _]] := lit_seq _ _ _ Hlit Hne Hp. by split; rw -fetch_operand. }
    apply: (IH m2 s2) => //.
    + exact: (proj1 (linv_step _ _ _ _ Hlit Hne Hli Hs2')).
    + apply: (lit_inv_step prog _ acc_pc gdp σ1) => //.
      * move=> p Hp E. have [H _] := from_prev _ _ _ _ p Hp Hr Hr2 Hli Hs2'. rw (H E).
        by have [_ [_ [_ [_ [_ [Hmb _]]]]]] := lit_seq _ _ _ Hlit Hne (proj1 (list_elem_of_In _ _) Hp).
      * move=> p Hp E. exact: (proj2 (from_prev _ _ _ _ p Hp Hr Hr2 Hli Hs2')) E.
    + exact: wf_ptrs_run Hwf (rtc_once _ _ (or_introl H12)).
    + exact: safe_step Hsafe Hs2.
    + exact: accu_ok_step Hacc Hs2.
  - case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
    apply: (IH m2 s) => //.
    + exact: lit_inv_gc H12 Hinv.
    + exact: gc_step_wf H12 Hwf.
Qed.
End run.

Lemma adopt_inv_reentry {na m} (B : Z → bool) (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true → (∀ q, B q = true → lit_goodB prog q = true) →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  CodeBound.binv B s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using.
  move=> Hacc Hint Htail Hlit HB Hr Hgd Hb0 Hwf Hsafe Haok σ Hrun.
  case: (decide (M.clit prog = [])) => [Ec|Hne].
  { rw /adopt_inv /adopt_at Ec => -[_ [H _]]. by apply not_elem_of_nil in H. }
  apply: lit_inv_adopt.
  apply: (lit_run prog gd acc_pc fw gdp Hacc Hint Htail Hlit Hne σ0 s0 Hr Hgd _ _ Hwf Hsafe Haok σ Hrun).
  - exact: linv_init Hlit Hne HB Hb0.
  - have Hg : ∀ q, M.st_pc s0 = Cpos q → lit_good prog (lit_bounds prog) q = true.
    { move=> q Eq. have := CodeBound.bi_pc _ _ Hb0. rw Eq /= => /HB. rw /lit_goodB.
      by case: (M.clit prog) Hne. }
    split=> p Hp E; exfalso;
      have [N1 N2] := not_lit_pos prog gd acc_pc Hacc Hlit Hne p _ _ Hp (rs_pc _ _ _ _ Hr) Hg;
      [exact: N1 E|exact: N2 E].
Qed.

Lemma adopt_inv_run {na m} (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  M.st_pc s0 = Cpos 0 → CodeBound.nocode s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using.
  move=> Hacc Hint Htail Hlit Hr Hgd Hpc Hnc Hwf Hsafe Haok.
  apply: (adopt_inv_reentry (lit_goodB prog)) Hr Hgd _ Hwf Hsafe Haok => //.
  apply: CodeBound.binv_nocode Hnc Hpc _. rw /lit_goodB.
  case E: (M.clit prog) => [|? ?] //. have [_ He] := lit_entries _ _ Hlit ltac:(by rw E).
  by move: He; rw /lit_entries_ok => /andb_prop [/andb_prop [/andb_prop [H _] _] _].
Qed.
