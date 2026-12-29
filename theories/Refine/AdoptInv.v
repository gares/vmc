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
From VMC.Refine Require Import Repr Sim SimSwitch SimCofix ProgCheck.
From VMC.Refine Require Load.
Local Open Scope Z_scope.

Module M := VMC.Machine.Machine.

(** ** No dangling pointer *)

(** The fields of the blocks of [h] point into [h]. [GC.wf_ptrs σ lw] is
    [GC.ptrs_in (st_heap σ) (GC.roots σ lw) ∧ heap_ptrs (st_heap σ)]. *)
Definition heap_ptrs (h : gmap blk block) : Prop :=
  ∀ b bl, h !! b = Some bl → GC.ptrs_in h (blk_fields bl).

Lemma ptrs_in_weaken h h' ws : h ⊆ h' → GC.ptrs_in h ws → GC.ptrs_in h' ws.
Proof.
  move=> Hs H w b Hw Hb. case: (H w b Hw Hb) => bl Hbl. exists bl. exact: lookup_weaken Hbl Hs.
Qed.

Lemma heap_ptrs_insert h b bl :
  heap_ptrs h → h !! b = None → GC.ptrs_in (<[b := bl]> h) (blk_fields bl) → heap_ptrs (<[b := bl]> h).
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
  (∀ w, w ∈ a :: e :: stk ++ lw → okw h w) → heap_ptrs h → GC.wf_ptrs (St pc stk a e x h) lw.
Proof. move=> Hr Hh. split=> //. move=> w b Hw. exact: Hr. Qed.

Lemma heap_ptrs_insert' h b bl :
  heap_ptrs h → h !! b = None → (∀ w, w ∈ blk_fields bl → okw (<[b := bl]> h) w) →
  heap_ptrs (<[b := bl]> h).
Proof. move=> H Hb Hf. apply: heap_ptrs_insert => //. exact/ptrs_in_okw. Qed.

Lemma heap_ptrs_okw h b bl w : heap_ptrs h → h !! b = Some bl → w ∈ blk_fields bl → okw h w.
Proof. move=> H Hb Hw b'. exact: H. Qed.

(** A collection keeps a tight heap tight. *)
Lemma heap_ptrs_collect ws h h' : heap_ptrs h → collect ws h h' → heap_ptrs h' ∧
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
  (∀ w, w ∈ ws → okw H w) → heap_ptrs H → collect ws H H1 →
  (∀ w, w ∈ ws → okw H1 w) ∧ heap_ptrs H1 ∧ (∀ b bl w, H1 !! b = Some bl → w ∈ blk_fields bl → okw H1 w).
Proof.
  move=> Hw Hh Hc. have [Hh1 Hk] := heap_ptrs_collect _ _ _ Hh Hc.
  split; first by move=> w Hin; apply: Hk Hin (Hw _ Hin).
  split=> // b bl w Hb Hin. exact: heap_ptrs_okw Hh1 Hb Hin.
Qed.

Lemma save_stack_wf L h a stk n sv h1 :
  (∀ w, w ∈ L → okw h w) → heap_ptrs h → okw h a → (∀ w, w ∈ stk → okw h w) →
  save_stack h a stk n sv h1 →
  (∀ w, w ∈ a :: sv :: L → okw h1 w) ∧ heap_ptrs h1 ∧ (∀ b bl w, h1 !! b = Some bl → w ∈ blk_fields bl → okw h1 w).
Proof.
  move=> HL Hh Ha Hs Hss. have Hsub := save_stack_sub _ _ _ _ _ _ Hss.
  have Hh1 : heap_ptrs h1.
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
    Hf : ∀ b bl w, ?h !! b = Some bl → _ → okw ?h w, Hh : heap_ptrs ?h |- _ =>
      let Hr1 := fresh "Hr" in let Hh1 := fresh "Hh" in let Hf1 := fresh "Hf" in
      have [Hr1 [Hh1 Hf1]] := save_stack_wf L h a stk n sv h1 Hr Hh ltac:(okw_any)
        ltac:(let w := fresh in let Hw := fresh in intros w Hw; okw_old) Hs;
      clear Hs Hr Hf Hh
  | Hc : collect ?ws ?H ?H1, Hr : ∀ w, w ∈ _ → okw ?h w, Hf : ∀ b bl w, ?h !! b = Some bl → _ → okw ?h w,
    Hh : heap_ptrs ?h |- _ =>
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
    have Hh : heap_ptrs _ := proj2 H; cbn [st_heap] in Hh; apply wf_ptrs_words in H as [Hr Hf] end;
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
  case=> *; wf_start; wf_goal.
Qed.

Lemma handler_x_wf prog op σ σ' lw : handler_x prog op σ σ' → GC.wf_ptrs σ lw → GC.wf_ptrs σ' lw.
Proof. case=> *; wf_start; do_collects; wf_goal. Qed.

Lemma handler_y_wf prog acc gdp op σ σ' : handler_y prog acc gdp op σ σ' →
  GC.wf_ptrs σ (ir_list gdp) → GC.wf_ptrs σ' (ir_list gdp).
Proof. case=> *; wf_start; do_collects; wf_goal. Qed.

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
  heap_ptrs h1 → is_Some (h1 !! bt) → (∀ w, w ∈ fvs → okw h1 w) → NoDup (bas ++ bfs ++ bxs) →
  length bas = length cs → length bfs = length cs → length bxs = length cs →
  heap_ptrs (cofix_heap acc cs fvs bt bas bfs bxs h1) ∧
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
  heap_ptrs h → h !! b = Some bl → (∀ w, w ∈ blk_fields bl' → okw h w) → heap_ptrs (<[b := bl']> h).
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
  | Hr0 : ∀ w, w ∈ _ → okw h1 w, Hh0 : heap_ptrs h1, Hn : NoDup (bas ++ bfs ++ bxs),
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
  | Hb : h !! b = Some ?bl, Hr : ∀ w, w ∈ _ → okw h w, Hh : heap_ptrs h,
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

Lemma wf_ptrs_run prog lit acc gdp σ σ' :
  GC.wf_ptrs σ (ir_list gdp) → rtc (vm_step_pa prog lit acc gdp) σ σ' → GC.wf_ptrs σ' (ir_list gdp).
Proof using. Admitted. (* INTERFACE: to prove *)

Lemma load_mem_wf_ptrs acc_pc fw gd N envv gdp σ0 :
  forallb (Load.plain fw) gd = true → Load.plain fw envv = true →
  Load.load_mem acc_pc fw gd N envv = (gdp, σ0) → GC.wf_ptrs σ0 (ir_list gdp).
Proof using. Admitted. (* INTERFACE: to prove *)

(** ** Adoption *)

Lemma adopt_inv_reentry {na m} (B : Z → bool) (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true → (∀ q, B q = true → lit_goodB prog q = true) →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  CodeBound.binv B s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using. Admitted. (* INTERFACE: to prove *)

Lemma adopt_inv_run {na m} (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  M.st_pc s0 = Cpos 0 → CodeBound.nocode s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using. Admitted. (* INTERFACE: to prove *)
