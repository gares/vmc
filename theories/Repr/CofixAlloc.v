(** * CLOSURECOFIX: the collections and writes of its C code (c/src/vm_cofix.c)

    The C handler of CLOSURECOFIX allocates the type vector, one
    accumulator per cofixpoint ([Val_int(1)] as its atom), then, for each
    cofixpoint, the closure of its body and its atom, which [caml_modify]
    writes into the accumulator. Each allocation may run a collection
    (the trusted specifications of c/src/vm_state.h). The L3 handler
    [hz_closurecofix] (ModelCofix.v) allocates everything after the type
    vector atomically, with the final atoms, after one collection.

    The C sequence is such a step: the roots of the model's collection
    (the type vector, [env], the stack and [rocq_global_data]) stay roots
    of every later collection, and every new block stays reachable (the
    accumulators are on the stack, an atom is a field of its accumulator,
    a closure a field of its atom, or in [accu] before its atom exists).
    So the heap is always the new blocks on top of one collection of the
    heap after the type vector ([cinv]), and the overwritten atoms
    [Val_int(1)], not pointers, are seen by no collection.
    [closurecofix_step] puts the pieces together. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelSwitch ModelFix ModelCofix.
Local Open Scope Z_scope.

(** The accumulator of a cofixpoint as allocated (rocq_interp.c:938-941),
    its atom [Val_int(1)] not written yet. *)
Definition cofix_accu0 (acc : Z) : block := Block Closure_tag [WCode acc; WInt 2; WInt 1].

(** The heap [H] is the map [new] of new blocks on top of a collection
    of [h0] with roots [ws0]. *)
Definition cinv (ws0 : list word) (h0 : gmap blk block) (new H : gmap blk block) : Prop :=
  ∃ hold, collect ws0 h0 hold ∧ new ##ₘ hold ∧ H = new ∪ hold.

(** The accumulators [bas], not linked yet. *)
Definition accs_map (acc : Z) (bas : list blk) : gmap blk block :=
  list_to_map (zip bas (replicate (length bas) (cofix_accu0 acc))).

(** After the allocation of the accumulators [bas] (the last allocated
    first) from the heap [h0], with roots [ws0]. *)
Definition accus_inv (acc : Z) (ws0 : list word) (h0 : gmap blk block) (bas : list blk)
    (H : gmap blk block) : Prop :=
  NoDup bas ∧ ((bas = [] ∧ H = h0) ∨ cinv ws0 h0 (accs_map acc bas) H).

(** The new blocks once the cofixpoints [0 .. k-1] are built: the
    accumulators [bas] (linked to their atoms [bxs] for the first [k]),
    the closures [bfs] of the bodies [cs] and the atoms [bxs] ([k] each),
    with the free variables [fvs] and the type vector [bt]. *)
Definition funs_ok (acc : Z) (cs : list Z) (fvs : list word) (bt : blk) (bas bfs bxs : list blk)
    (k : nat) (new : gmap blk block) : Prop :=
  (∀ j ba, bas !! j = Some ba →
     new !! ba = Some (if bool_decide (j < k)%nat then cofix_accu acc (bxs !!! j) else cofix_accu0 acc)) ∧
  (∀ j bf, bfs !! j = Some bf → new !! bf = Some (cofix_clos bas fvs bt (cs !!! j))) ∧
  (∀ j bx, bxs !! j = Some bx → new !! bx = Some (cofix_atom (bfs !!! j))) ∧
  (∀ b, b ∈ dom new → b ∈ bas ∨ b ∈ bfs ∨ b ∈ bxs).

Definition funs_inv (acc : Z) (cs : list Z) (fvs : list word) (bt : blk) (bas : list blk)
    (ws0 : list word) (h0 : gmap blk block) (k : nat) (H : gmap blk block) : Prop :=
  ∃ bfs bxs new, length bfs = k ∧ length bxs = k ∧ (k ≤ length bas)%nat ∧
    NoDup (bas ++ bfs ++ bxs) ∧ funs_ok acc cs fvs bt bas bfs bxs k new ∧ cinv ws0 h0 new H.

(** ** Collections *)

Lemma collect_sub_c ws ws' h h' :
  collect ws h h' → (∀ w, w ∈ ws' → w ∈ ws) → collect ws' h h'.
Proof.
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw. apply: HR. by apply: Hsub.
Qed.

Lemma cinv_start ws0 ws h0 H :
  collect ws h0 H → (∀ w, w ∈ ws0 → w ∈ ws) → cinv ws0 h0 ∅ H.
Proof.
  move=> Hc Hs. exists H. split; first exact: collect_sub_c Hc Hs.
  split; [exact: map_disjoint_empty_l|by rw map_empty_union].
Qed.

(** A collection with more roots, which keeps the new blocks. *)
Lemma cinv_collect ws0 h0 new H ws H2 :
  cinv ws0 h0 new H → (∀ w, w ∈ ws0 → w ∈ ws) →
  (∀ R, roots_in R ws → heap_closed H R → ∀ b, b ∈ dom new → b ∈ R) →
  collect ws H H2 → cinv ws0 h0 new H2.
Proof.
  move=> [hold [[R1 [Hr1 [Hc1 Eh]]] [Hd EH]]] Hs Hdom [R2 [Hr2 [Hc2 EH2]]].
  have Hn := Hdom R2 Hr2 Hc2.
  exists (filter (λ kv, kv.1 ∈ R2) hold). split_and!.
  - exists (R1 ∩ R2). split_and!.
    + apply: roots_in_inter => //. move=> w b Hw Hb. apply: (Hr2 w) => //. exact: Hs.
    + move=> b bl w b' /elem_of_intersection [Hb1 Hb2] Hb Hw Hb'.
      apply elem_of_intersection. split; first exact: Hc1 b bl w b' Hb1 Hb Hw Hb'.
      have Hhold : hold !! b = Some bl by rw Eh; apply map_lookup_filter_Some_2.
      have Hnew : new !! b = None by apply: map_disjoint_Some_r; eassumption.
      apply: (Hc2 b bl w b' Hb2) => //. by rw EH lookup_union_r.
    + by rw Eh filter_inter.
  - apply: map_disjoint_weaken_r; first exact: Hd. exact: map_filter_subseteq.
  - rw EH2 EH map_filter_union //. f_equal. apply map_filter_id => b bl Hb /=.
    apply: Hn. by apply elem_of_dom_2 with bl.
Qed.

Lemma cinv_insert ws0 h0 new H b bl :
  cinv ws0 h0 new H → H !! b = None → cinv ws0 h0 (<[b := bl]> new) (<[b := bl]> H).
Proof.
  move=> [hold [Hc [Hd EH]]] Hb. subst H.
  move: Hb => /lookup_union_None [_ Hh]. exists hold. split_and! => //.
  - by apply map_disjoint_insert_l.
  - by rw insert_union_l.
Qed.

Lemma cinv_write ws0 h0 new H b bl :
  cinv ws0 h0 new H → is_Some (new !! b) → cinv ws0 h0 (<[b := bl]> new) (<[b := bl]> H).
Proof.
  move=> [hold [Hc [Hd EH]]] [bl0 Hb]. subst H.
  have Hh : hold !! b = None by apply: map_disjoint_Some_l; eassumption.
  exists hold. split_and! => //.
  - by apply map_disjoint_insert_l.
  - by rw insert_union_l.
Qed.

Lemma cinv_lookup ws0 h0 new H b bl : cinv ws0 h0 new H → new !! b = Some bl → H !! b = Some bl.
Proof. move=> [hold [_ [_ ->]]] Hb. by rw lookup_union_l'. Qed.

(** ** The accumulators *)

Lemma accs_map_cons acc b bas : accs_map acc (b :: bas) = <[b := cofix_accu0 acc]> (accs_map acc bas).
Proof. done. Qed.

Lemma accs_map_dom acc bas b : b ∈ dom (accs_map acc bas) → b ∈ bas.
Proof.
  elim: bas => [|b' bas IH] /=.
  - by rw dom_empty_L => /elem_of_empty.
  - rw accs_map_cons dom_insert_L => /elem_of_union [/elem_of_singleton ->|/IH ?];
      [exact: list_elem_of_here|exact: list_elem_of_further].
Qed.

Lemma accs_map_in acc bas b : b ∈ bas → is_Some (accs_map acc bas !! b).
Proof.
  elim: bas => [/elem_of_nil []|b' bas IH /elem_of_cons [->|Hin]]; rw accs_map_cons.
  - rw lookup_insert_eq. by eexists.
  - case: (decide (b = b')) => [->|?]; first (rw lookup_insert_eq; by eexists).
    rw lookup_insert_ne //. exact: IH.
Qed.

Lemma roots_stack_blk R aw e (stk : list word) g b :
  roots_in R (aw :: e :: stk ++ g) → WPtr b ∈ stk → b ∈ R.
Proof.
  move=> Hr Hb. apply: (Hr (WPtr b)) => //.
  apply list_elem_of_further, list_elem_of_further, elem_of_app. by left.
Qed.

Lemma roots_sub_main (aw e : word) (pre stk g : list word) :
  ∀ w, w ∈ e :: stk ++ g → w ∈ aw :: e :: (pre ++ stk) ++ g.
Proof.
  move=> w. rw !elem_of_cons !elem_of_app. tauto.
Qed.

Lemma accus_start acc ws0 h0 : accus_inv acc ws0 h0 [] h0.
Proof. split; [constructor|by left]. Qed.

(** One accumulator (rocq_closurecofix_accu): allocated after a collection
    whose roots are [accu], [env], the stack with the accumulators so far
    and the global data. *)
Lemma accus_step acc e stk g h0 bas H aw H2 b :
  accus_inv acc (e :: stk ++ g) h0 bas H →
  collect (aw :: e :: (WPtr <$> bas) ++ stk ++ g) H H2 → H2 !! b = None →
  accus_inv acc (e :: stk ++ g) h0 (b :: bas) (<[b := cofix_accu0 acc]> H2).
Proof.
  move=> [Hnd Hc] Hcol Hb. rw app_assoc in Hcol.
  have Hc2 : cinv (e :: stk ++ g) h0 (accs_map acc bas) H2.
  { case: Hc => [[? ?]|Hc]; first subst.
    - rw /accs_map /=. exact: cinv_start Hcol (roots_sub_main _ _ _ _ _).
    - apply: cinv_collect Hc (roots_sub_main _ _ _ _ _) _ Hcol.
      move=> R Hr _ b' /accs_map_dom Hb'. apply: (roots_stack_blk _ _ _ _ _ _ Hr).
      apply elem_of_app; left. by apply list_elem_of_fmap_2. }
  split.
  - constructor => // Hin. have [bl Hl] := accs_map_in acc _ _ Hin.
    have := cinv_lookup _ _ _ _ _ _ Hc2 Hl. by rw Hb.
  - right. rw accs_map_cons. exact: cinv_insert.
Qed.

(** ** Maps of zipped lists *)

Lemma list_to_map_zip_lookup {V} (ks : list blk) (vs : list V) j k v :
  NoDup ks → (length ks ≤ length vs)%nat → ks !! j = Some k → vs !! j = Some v →
  (list_to_map (zip ks vs) : gmap blk V) !! k = Some v.
Proof.
  move=> Hnd Hl Hk Hv. apply: elem_of_list_to_map_1; first by rw fst_zip.
  apply: (list_elem_of_lookup_2 _ j). by rw lookup_zip_with Hk Hv.
Qed.

Lemma list_to_map_zip_None {V} (ks : list blk) (vs : list V) k :
  k ∉ ks → (list_to_map (zip ks vs) : gmap blk V) !! k = None.
Proof.
  move=> Hk. apply: not_elem_of_list_to_map_1 => /list_elem_of_fmap [[k' v] [/= Ek Hin]].
  subst k'. apply: Hk. exact: elem_of_zip_l Hin.
Qed.

Lemma accs_map_lookup acc bas j ba :
  NoDup bas → bas !! j = Some ba → accs_map acc bas !! ba = Some (cofix_accu0 acc).
Proof.
  move=> Hnd Hj. apply: (list_to_map_zip_lookup _ _ j) => //.
  - by rw length_replicate.
  - apply: lookup_replicate_2. exact: lookup_lt_Some Hj.
Qed.

(** ** The cofixpoints *)

Lemma lookup_total_of {A} `{Inhabited A} (l : list A) j x : l !! j = Some x → l !!! j = x.
Proof. move=> Hl. by rw list_lookup_total_alt Hl. Qed.

Lemma lookup_some_total {A} `{Inhabited A} (l : list A) j : (j < length l)%nat → l !! j = Some (l !!! j).
Proof. exact: list_lookup_lookup_total_lt. Qed.


Lemma funs_start acc cs fvs bt bas ws0 h0 H :
  accus_inv acc ws0 h0 bas H → bas ≠ [] → funs_inv acc cs fvs bt bas ws0 h0 0 H.
Proof.
  move=> [Hnd [[-> _]|Hc]] Hne; first done.
  exists [], [], (accs_map acc bas). rw /funs_ok.
  split_and!; [done|done|simpl; lia|by rw !app_nil_r| |by move=> j bf|by move=> j bx| |done].
  - move=> j ba Hj /=. exact: accs_map_lookup Hj.
  - move=> b /accs_map_dom. by left.
Qed.

Lemma funs_ok_dom acc cs fvs bt bas bfs bxs k new b :
  funs_ok acc cs fvs bt bas bfs bxs k new → b ∈ bas ∨ b ∈ bfs ∨ b ∈ bxs → is_Some (new !! b).
Proof.
  move=> [Ha [Hf [Hx _]]] [/list_elem_of_lookup [j Hj]|[/list_elem_of_lookup [j Hj]|/list_elem_of_lookup [j Hj]]];
    eexists; [exact: Ha Hj|exact: Hf Hj|exact: Hx Hj].
Qed.

Lemma funs_inv_accu acc cs fvs bt bas ws0 h0 k H :
  funs_inv acc cs fvs bt bas ws0 h0 k H → (k < length bas)%nat →
  H !! (bas !!! k) = Some (cofix_accu0 acc).
Proof.
  move=> [bfs [bxs [new [_ [_ [_ [_ [[Ha _] Hc]]]]]]]] Hk.
  apply: (cinv_lookup _ _ _ _ _ _ Hc). have Hk' : bas !! k = Some (bas !!! k) by apply: list_lookup_lookup_total_lt.
  rw (Ha _ _ Hk') bool_decide_false //. lia.
Qed.

Lemma funs_inv_accu_ex acc cs fvs bt bas ws0 k H :
  (∃ h0, funs_inv acc cs fvs bt bas ws0 h0 k H) → (k < length bas)%nat →
  H !! (bas !!! k) = Some (cofix_accu0 acc).
Proof. move=> [h0 Hi]. exact: funs_inv_accu Hi. Qed.

(** The blocks of [new] are reachable from the accumulators. *)
Lemma funs_reach acc cs fvs bt bas bfs bxs k new H R :
  funs_ok acc cs fvs bt bas bfs bxs k new → length bfs = k → length bxs = k → (k ≤ length bas)%nat →
  (∀ b bl, new !! b = Some bl → H !! b = Some bl) →
  (∀ b, b ∈ bas → b ∈ R) → heap_closed H R → ∀ b, b ∈ dom new → b ∈ R.
Proof.
  move=> [Ha [Hf [Hx Hd]]] Hlf Hlx Hkb Hsub HR Hcl.
  have Hbx : ∀ j bx, bxs !! j = Some bx → bx ∈ R.
  { move=> j bx Hj. have Hjk : (j < k)%nat by rw -Hlx; exact: lookup_lt_Some Hj.
    have Hj' : bas !! j = Some (bas !!! j) by apply: list_lookup_lookup_total_lt; lia.
    have Hba : bas !!! j ∈ R by apply: HR; exact: list_elem_of_lookup_2 Hj'.
    have Hl := Ha _ _ Hj'. rw bool_decide_true // (lookup_total_of _ _ _ Hj) in Hl.
    apply: (Hcl _ _ (WPtr bx) bx Hba (Hsub _ _ Hl)) => //=.
    apply: list_elem_of_further; apply: list_elem_of_further; exact: list_elem_of_here. }
  move=> b /Hd [Hb|[Hb|Hb]].
  - exact: HR.
  - move: Hb => /list_elem_of_lookup [j Hj].
    have Hjk : (j < k)%nat by rw -Hlf; exact: lookup_lt_Some Hj.
    have Hj' : bxs !! j = Some (bxs !!! j) by apply: list_lookup_lookup_total_lt; lia.
    have Hl := Hx _ _ Hj'. rw (lookup_total_of _ _ _ Hj) in Hl.
    apply: (Hcl _ _ (WPtr b) b (Hbx _ _ Hj') (Hsub _ _ Hl)) => //=. exact: list_elem_of_here.
  - move: Hb => /list_elem_of_lookup [j Hj]. exact: Hbx Hj.
Qed.

Lemma some_none_ne (m : gmap blk block) b1 b2 bl : m !! b1 = Some bl → m !! b2 = None → b1 ≠ b2.
Proof. move=> H1 H2 E. subst b2. by rw H1 in H2. Qed.

(** The cofixpoint [k]: its closure, its atom, the link from its
    accumulator. *)
Lemma funs_ok_step acc cs fvs bt bas bfs bxs k new bf bx ba c :
  funs_ok acc cs fvs bt bas bfs bxs k new → length bfs = k → length bxs = k →
  NoDup (bas ++ bfs ++ bxs) → bas !! k = Some ba → c = cs !!! k →
  new !! bf = None → new !! bx = None → bf ≠ bx →
  funs_ok acc cs fvs bt bas (bfs ++ [bf]) (bxs ++ [bx]) (S k)
    (<[ba := cofix_accu acc bx]> (<[bx := cofix_atom bf]> (<[bf := cofix_clos bas fvs bt c]> new))).
Proof.
  move=> Hok Hlf Hlx Hnd Hba Ec Hbf Hbx Hfx.
  have [Ha [Hf [Hx Hd]]] := Hok.
  have [Hndb [Hdis Hnd2]] := proj1 (NoDup_app _ _) Hnd.
  have [Hndf [Hdis2 Hndx]] := proj1 (NoDup_app _ _) Hnd2.
  have Hnew : ∀ b, b ∈ bas ∨ b ∈ bfs ∨ b ∈ bxs → is_Some (new !! b).
  { move=> b Hb. exact: funs_ok_dom Hok Hb. }
  have [bla Hla] := Hnew ba (or_introl (list_elem_of_lookup_2 _ _ _ Hba)).
  have Hbaf : ba ≠ bf := some_none_ne _ _ _ _ Hla Hbf.
  have Hbax : ba ≠ bx := some_none_ne _ _ _ _ Hla Hbx.
  rw /funs_ok. split_and!.
  - move=> j b Hj. case: (decide (j = k)) => [Ej|Hjk].
    + subst j. rw Hba in Hj. case: Hj => <-.
      have -> : bool_decide (k < S k)%nat = true by apply: bool_decide_eq_true_2; lia.
      have -> : (bxs ++ [bx]) !!! k = bx by rw lookup_total_app_r ?Hlx ?Nat.sub_diag //; lia.
      by rw lookup_insert_eq.
    + have Hb_ne : ba ≠ b.
      { move=> E; subst b. apply: Hjk. exact: NoDup_lookup Hndb Hj Hba. }
      have [bl Hl] := Hnew b (or_introl (list_elem_of_lookup_2 _ _ _ Hj)).
      have Hxb : bx ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbx).
      have Hfb : bf ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbf).
      rw (lookup_insert_ne _ _ _ _ Hb_ne) (lookup_insert_ne _ _ _ _ Hxb) (lookup_insert_ne _ _ _ _ Hfb).
      rw (Ha _ _ Hj). case_bool_decide as H1; case_bool_decide as H2; try (exfalso; lia).
      * rw lookup_total_app_l //. rw -Hlx in H1. done.
      * done.
  - move=> j b Hj. case: (decide (j < k)%nat) => Hlt.
    + rw lookup_app_l in Hj; try lia.
      have Hbf' : b ∈ bfs := list_elem_of_lookup_2 _ _ _ Hj.
      have [bl Hl] := Hnew b (or_intror (or_introl Hbf')).
      have Hab : ba ≠ b.
      { move=> E; subst b. apply: (Hdis ba (list_elem_of_lookup_2 _ _ _ Hba)). apply elem_of_app. by left. }
      have Hxb : bx ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbx).
      have Hfb : bf ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbf).
      rw (lookup_insert_ne _ _ _ _ Hab) (lookup_insert_ne _ _ _ _ Hxb) (lookup_insert_ne _ _ _ _ Hfb).
      by rw (Hf _ _ Hj).
    + have Ej : j = k.
      { have := lookup_lt_Some _ _ _ Hj. rw length_app /=. lia. }
      subst j. rw lookup_app_r in Hj; try lia. rw Hlf Nat.sub_diag /= in Hj. case: Hj => <-.
      rw (lookup_insert_ne _ _ _ _ Hbaf) (lookup_insert_ne _ _ _ _ (not_eq_sym Hfx)).
      by rw lookup_insert_eq Ec.
  - move=> j b Hj. case: (decide (j < k)%nat) => Hlt.
    + rw lookup_app_l in Hj; try lia.
      have Hbx' : b ∈ bxs := list_elem_of_lookup_2 _ _ _ Hj.
      have [bl Hl] := Hnew b (or_intror (or_intror Hbx')).
      have Hab : ba ≠ b.
      { move=> E; subst b. apply: (Hdis ba (list_elem_of_lookup_2 _ _ _ Hba)). apply elem_of_app. by right. }
      have Hxb : bx ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbx).
      have Hfb : bf ≠ b := not_eq_sym (some_none_ne _ _ _ _ Hl Hbf).
      rw (lookup_insert_ne _ _ _ _ Hab) (lookup_insert_ne _ _ _ _ Hxb) (lookup_insert_ne _ _ _ _ Hfb).
      rw (Hx _ _ Hj) lookup_total_app_l //. by rw Hlf.
    + have Ej : j = k.
      { have := lookup_lt_Some _ _ _ Hj. rw length_app /=. lia. }
      subst j. rw lookup_app_r in Hj; try lia. rw Hlx Nat.sub_diag /= in Hj. case: Hj => <-.
      have -> : (bfs ++ [bf]) !!! k = bf by rw lookup_total_app_r ?Hlf ?Nat.sub_diag //; lia.
      by rw (lookup_insert_ne _ _ _ _ Hbax) lookup_insert_eq.
  - move=> b. rw !dom_insert_L.
    move=> /elem_of_union [/elem_of_singleton ->|/elem_of_union [/elem_of_singleton ->|/elem_of_union [/elem_of_singleton ->|/Hd Hb]]].
    + left. exact: list_elem_of_lookup_2 Hba.
    + right; right. apply elem_of_app. right. exact: list_elem_of_here.
    + right; left. apply elem_of_app. right. exact: list_elem_of_here.
    + rw !elem_of_app. tauto.
Qed.

(** One iteration of the second loop (rocq_closurecofix_fun): the
    closure [bf] allocated after a collection, its atom [bx] after another
    one, then the write of [bx] into the accumulator [ba]. *)
Lemma funs_inv_step acc cs fvs bt bas ws0 h0 k H (aw e : word) (ws g : list word) H1 bf c H3 bx ba :
  funs_inv acc cs fvs bt bas ws0 h0 k H → (k < length bas)%nat →
  (∀ w, w ∈ ws0 → w ∈ e :: ws ++ g) → (∀ b, b ∈ bas → WPtr b ∈ ws) →
  collect (aw :: e :: ws ++ g) H H1 → H1 !! bf = None →
  c = cs !!! k → ba = bas !!! k →
  collect (WPtr bf :: e :: ws ++ g) (<[bf := cofix_clos bas fvs bt c]> H1) H3 → H3 !! bx = None →
  funs_inv acc cs fvs bt bas ws0 h0 (S k)
    (setfield_heap (<[bx := cofix_atom bf]> H3) (WPtr ba) 2 (WPtr bx)).
Proof.
  move=> [bfs [bxs [new [Hlf [Hlx [Hkb [Hnd [Hok Hc]]]]]]]] Hk Hs0 Hst Hcol1 Hbf Ec Eba Hcol2 Hbx.
  have Hroots : ∀ (r : word) R, roots_in R (r :: e :: ws ++ g) → ∀ b, b ∈ bas → b ∈ R.
  { move=> r R HR b Hb. apply: (HR (WPtr b)) => //.
    apply: list_elem_of_further; apply: list_elem_of_further. apply elem_of_app; left. exact: Hst. }
  have Hsub : ∀ r w, w ∈ ws0 → w ∈ r :: e :: ws ++ g.
  { move=> r w /Hs0 Hw. exact: list_elem_of_further. }
  have Hc1 : cinv ws0 h0 new H1.
  { apply: (cinv_collect _ _ _ _ _ _ Hc (Hsub aw) _ Hcol1) => R HR Hcl.
    apply: (funs_reach _ _ _ _ _ _ _ _ _ H R Hok Hlf Hlx Hkb _ (Hroots _ R HR) Hcl).
    move=> b bl. exact: cinv_lookup Hc. }
  have Hnew : ∀ b, b ∈ bas ∨ b ∈ bfs ∨ b ∈ bxs → is_Some (new !! b).
  { move=> b Hb. exact: funs_ok_dom Hok Hb. }
  have Hbfnew : new !! bf = None.
  { case Ebl: (new !! bf) => [bl|] //. by rw (cinv_lookup _ _ _ _ _ _ Hc1 Ebl) in Hbf. }
  have Hc2 := cinv_insert _ _ _ _ _ (cofix_clos bas fvs bt c) Hc1 Hbf.
  have Hc3 : cinv ws0 h0 (<[bf := cofix_clos bas fvs bt c]> new) H3.
  { apply: (cinv_collect _ _ _ _ _ _ Hc2 (Hsub (WPtr bf)) _ Hcol2) => R HR Hcl b.
    rw dom_insert_L => /elem_of_union [/elem_of_singleton ->|Hb].
    - apply: (HR (WPtr bf)) => //. exact: list_elem_of_here.
    - apply: (funs_reach _ _ _ _ _ _ _ _ _ _ R Hok Hlf Hlx Hkb _ (Hroots _ R HR) Hcl _ Hb).
      move=> b' bl Hl. apply: (cinv_lookup _ _ _ _ _ _ Hc2).
      have Hne : bf ≠ b' := not_eq_sym (some_none_ne _ _ _ _ Hl Hbfnew).
      by rw (lookup_insert_ne _ _ _ _ Hne). }
  have Hbxnew : new !! bx = None.
  { case Ebl: (new !! bx) => [bl|] //.
    have Hne : bf ≠ bx := not_eq_sym (some_none_ne _ _ _ _ Ebl Hbfnew).
    have Hl : (<[bf := cofix_clos bas fvs bt c]> new) !! bx = Some bl by rw (lookup_insert_ne _ _ _ _ Hne).
    by rw (cinv_lookup _ _ _ _ _ _ Hc3 Hl) in Hbx. }
  have Hfx : bf ≠ bx.
  { move=> E. subst bx. have Hl : (<[bf := cofix_clos bas fvs bt c]> new) !! bf = Some (cofix_clos bas fvs bt c)
      by rw lookup_insert_eq. by rw (cinv_lookup _ _ _ _ _ _ Hc3 Hl) in Hbx. }
  have Hba : bas !! k = Some ba by rw Eba; apply: list_lookup_lookup_total_lt.
  have Hla : new !! ba = Some (cofix_accu0 acc).
  { rw (proj1 Hok _ _ Hba). have -> : bool_decide (k < k)%nat = false by apply: bool_decide_eq_false_2; lia.
    done. }
  have Hbaf : ba ≠ bf := some_none_ne _ _ _ _ Hla Hbfnew.
  have Hbax : ba ≠ bx := some_none_ne _ _ _ _ Hla Hbxnew.
  have Hc4 := cinv_insert _ _ _ _ _ (cofix_atom bf) Hc3 Hbx.
  have Hl4 : (<[bx := cofix_atom bf]> (<[bf := cofix_clos bas fvs bt c]> new)) !! ba = Some (cofix_accu0 acc).
  { by rw (lookup_insert_ne _ _ _ _ (not_eq_sym Hbax)) (lookup_insert_ne _ _ _ _ (not_eq_sym Hbaf)). }
  have Hc5 := cinv_write _ _ _ _ _ (cofix_accu acc bx) Hc4 (mk_is_Some _ _ Hl4).
  have -> : setfield_heap (<[bx := cofix_atom bf]> H3) (WPtr ba) 2 (WPtr bx) =
            <[ba := cofix_accu acc bx]> (<[bx := cofix_atom bf]> H3).
  { by rw /setfield_heap (cinv_lookup _ _ _ _ _ _ Hc4 Hl4). }
  exists (bfs ++ [bf]), (bxs ++ [bx]),
    (<[ba := cofix_accu acc bx]> (<[bx := cofix_atom bf]> (<[bf := cofix_clos bas fvs bt c]> new))).
  split_and!.
  - rw length_app /=. lia.
  - rw length_app /=. lia.
  - lia.
  - have Hperm : bf :: bx :: bas ++ bfs ++ bxs ≡ₚ bas ++ (bfs ++ [bf]) ++ bxs ++ [bx] by solve_Permutation.
    apply (NoDup_Permutation_proper _ _ Hperm). apply NoDup_cons. split.
    + rw elem_of_cons !elem_of_app => -[E|Hb]; first done.
      have [bl Hl] := Hnew bf Hb. by rw Hl in Hbfnew.
    + apply NoDup_cons. split; last done.
      rw !elem_of_app => Hb. have [bl Hl] := Hnew bx Hb. by rw Hl in Hbxnew.
  - exact: funs_ok_step.
  - exact: Hc5.
Qed.

(** ** The heap after the handler *)

Lemma funs_heap acc cs fvs bt bas bfs bxs new hold :
  funs_ok acc cs fvs bt bas bfs bxs (length bas) new →
  length bfs = length bas → length bxs = length bas → length cs = length bas →
  NoDup (bas ++ bfs ++ bxs) → new ##ₘ hold →
  new ∪ hold = cofix_heap acc cs fvs bt bas bfs bxs hold.
Proof.
  move=> Hok Hlf Hlx Hlc Hnd Hdj.
  have [Ha [Hf [Hx Hd]]] := Hok.
  have [Hndb [Hdis Hnd2]] := proj1 (NoDup_app _ _) Hnd.
  have [Hndf [Hdis2 Hndx]] := proj1 (NoDup_app _ _) Hnd2.
  rw /cofix_heap !map_union_assoc. f_equal. apply: map_eq => b.
  set A := list_to_map (zip bas (cofix_accu acc <$> bxs)) : gmap blk block.
  set B := list_to_map (zip bfs (cofix_clos bas fvs bt <$> cs)) : gmap blk block.
  set C := list_to_map (zip bxs (cofix_atom <$> bfs)) : gmap blk block.
  case: (decide (b ∈ bas)) => [Hb|Hnb].
  { move: Hb => /list_elem_of_lookup [j Hj]. have Hjl := lookup_lt_Some _ _ _ Hj.
    have HA : A !! b = Some (cofix_accu acc (bxs !!! j)).
    { apply: (list_to_map_zip_lookup _ _ j) => //; first by rw length_fmap; lia.
      rw list_lookup_fmap (list_lookup_lookup_total_lt bxs j) //. lia. }
    rw (Ha _ _ Hj) bool_decide_true // -map_union_assoc. by rw (lookup_union_l' _ _ _ (mk_is_Some _ _ HA)). }
  have HA : A !! b = None by apply: list_to_map_zip_None.
  rw -map_union_assoc (lookup_union_r _ _ _ HA).
  case: (decide (b ∈ bfs)) => [Hb|Hnf].
  { move: Hb => /list_elem_of_lookup [j Hj]. have Hjl := lookup_lt_Some _ _ _ Hj.
    have HB : B !! b = Some (cofix_clos bas fvs bt (cs !!! j)).
    { apply: (list_to_map_zip_lookup _ _ j) => //; first by rw length_fmap; lia.
      rw list_lookup_fmap (list_lookup_lookup_total_lt cs j) //. lia. }
    rw (Hf _ _ Hj). by rw (lookup_union_l' _ _ _ (mk_is_Some _ _ HB)). }
  have HB : B !! b = None by apply: list_to_map_zip_None.
  rw (lookup_union_r _ _ _ HB).
  case: (decide (b ∈ bxs)) => [Hb|Hnx].
  { move: Hb => /list_elem_of_lookup [j Hj]. have Hjl := lookup_lt_Some _ _ _ Hj.
    have HC : C !! b = Some (cofix_atom (bfs !!! j)).
    { apply: (list_to_map_zip_lookup _ _ j) => //; first by rw length_fmap; lia.
      rw list_lookup_fmap (list_lookup_lookup_total_lt bfs j) //. lia. }
    by rw (Hx _ _ Hj) HC. }
  have HC : C !! b = None by apply: list_to_map_zip_None.
  rw HC. case En: (new !! b) => [bl|] //.
  have : b ∈ dom new by apply: elem_of_dom_2 En.
  move=> /Hd. tauto.
Qed.

(** CLOSURECOFIX as its C code runs it (c/src/vm_cofix.c): the collection
    of the allocation of the type vector, then [hz_closurecofix]. *)
Lemma closurecofix_step prog acc gdp pc stk accu env x h nf nv st h2 bt bas H ba :
  operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
  0 < nf → 0 ≤ nv → 0 ≤ st < nf → (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat →
  (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then accu :: stk else stk))%nat →
  collect (accu :: env :: (if bool_decide (0 < nv) then accu :: stk else stk) ++ ir_list gdp) h h2 →
  h2 !! bt = None →
  funs_inv acc (lbls_at prog (pc + 3 + nf) (Z.to_nat nf))
    (take (Z.to_nat nv) (if bool_decide (0 < nv) then accu :: stk else stk)) bt bas
    (env :: (WPtr bt :: (if bool_decide (0 < nv) then accu :: stk else stk)) ++ ir_list gdp)
    (<[bt := Block Abstract_tag (WCode <$> lbls_at prog (pc + 3) (Z.to_nat nf))]> h2) (Z.to_nat nf) H →
  length bas = Z.to_nat nf → ba = bas !!! Z.to_nat st →
  ∃ h1 σ', rtc (gc_step_full gdp) (St pc stk accu env x h) (St pc stk accu env x h1) ∧
    handler_z prog acc gdp CLOSURECOFIX (St pc stk accu env x h1) σ' ∧
    rtc (gc_step_full gdp) σ'
      (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) (if bool_decide (0 < nv) then accu :: stk else stk))
         (WPtr ba) env x H).
Proof.
  set stk' := if bool_decide (0 < nv) then accu :: stk else stk.
  move=> Hnf Hnv Hst Hnf0 Hnv0 Hst0 Hlen Hnvl Hcol Hbt [bfs [bxs [new [Hlf [Hlx [Hkb [Hnd [Hok Hc]]]]]]]] Hlb Eba.
  have [hold [Hch [Hdj EH]]] := Hc.
  exists h2. eexists. split_and!.
  - apply: rtc_once. split; last done. apply: (collect_sub_c _ _ _ _ Hcol) => w.
    rw /= /stk'. case: (bool_decide _); rw !elem_of_cons !elem_of_app ?elem_of_cons; tauto.
  - apply: (hz_closurecofix _ _ _ pc stk accu env x h2 nf nv st bt hold bas bfs bxs ba) => //.
    + apply: (collect_sub_c _ _ _ _ Hch) => w. rw !elem_of_cons !elem_of_app !elem_of_cons. tauto.
    + apply Forall_forall => b Hb.
      have Hb' : b ∈ bas ∨ b ∈ bfs ∨ b ∈ bxs by rw -!elem_of_app.
      have [bl Hl] := funs_ok_dom _ _ _ _ _ _ _ _ _ b Hok Hb'.
      exact: map_disjoint_Some_l Hdj Hl.
    + rw Eba. apply: list_lookup_lookup_total_lt. lia.
  - rw -Hlb in Hok. rw EH (funs_heap _ _ _ _ _ _ _ _ _ Hok).
    all: first [(rw Hlb; exact: rtc_refl) | done | (rw ?length_lbls_at; lia)].
Qed.

(** ** For the C proofs *)

Lemma cofix_sp_word (bas : list blk) (r : list word) j w :
  ((WPtr <$> bas) ++ r) !! j = Some w → (j < length bas)%nat → w = WPtr (bas !!! j).
Proof.
  move=> Hw Hj. rw lookup_app_l in Hw; try (rw length_fmap; lia).
  rw list_lookup_fmap (list_lookup_lookup_total_lt bas j Hj) in Hw. by case: Hw.
Qed.

Lemma cofix_in_roots (bas : list blk) j (r : list word) (a e : word) (g : list word) :
  (j < length bas)%nat → WPtr (bas !!! j) ∈ a :: e :: ((WPtr <$> bas) ++ r) ++ g.
Proof.
  move=> Hj. apply: list_elem_of_further; apply: list_elem_of_further.
  apply elem_of_app; left. apply elem_of_app; left. apply: list_elem_of_fmap_2.
  apply: list_elem_of_lookup_2. exact: list_lookup_lookup_total_lt.
Qed.

(** The accumulator [ba] across the two allocations of
    rocq_closurecofix_fun. *)
Lemma cofix_fun_lookup ws1 h h2 bf B ws2 h3 ba bl :
  collect ws1 h h2 → WPtr ba ∈ ws1 → h !! ba = Some bl → h2 !! bf = None →
  collect ws2 (<[bf := B]> h2) h3 → WPtr ba ∈ ws2 → h3 !! ba = Some bl.
Proof.
  move=> Hc1 Hin1 Hl Hbf Hc2 Hin2.
  have Hl2 : h2 !! ba = Some bl by rw (collect_root _ _ _ _ Hc1 Hin1).
  have Hne : bf ≠ ba := not_eq_sym (some_none_ne _ _ _ _ Hl2 Hbf).
  by rw (collect_root _ _ _ _ Hc2 Hin2) (lookup_insert_ne _ _ _ _ Hne).
Qed.

Lemma closurecofix_step' prog acc gdp pc stk accu env x h nf nv st stk' h2 bt bas H ba pc' stk2 ts cs :
  operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
  0 < nf → 0 ≤ nv → 0 ≤ st < nf → (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat →
  stk' = (if bool_decide (0 < nv) then accu :: stk else stk) →
  (Z.to_nat nv ≤ length stk')%nat →
  collect (accu :: env :: stk' ++ ir_list gdp) h h2 → h2 !! bt = None →
  funs_inv acc cs (take (Z.to_nat nv) stk') bt bas (env :: (WPtr bt :: stk') ++ ir_list gdp)
    (<[bt := Block Abstract_tag (WCode <$> ts)]> h2) (Z.to_nat nf) H →
  ts = lbls_at prog (pc + 3) (Z.to_nat nf) → cs = lbls_at prog (pc + 3 + nf) (Z.to_nat nf) →
  length bas = Z.to_nat nf → ba = bas !!! Z.to_nat st → pc' = pc + 3 + 2 * nf →
  stk2 = drop (Z.to_nat nv) stk' →
  ∃ h1 σ', rtc (gc_step_full gdp) (St pc stk accu env x h) (St pc stk accu env x h1) ∧
    handler_z prog acc gdp CLOSURECOFIX (St pc stk accu env x h1) σ' ∧
    rtc (gc_step_full gdp) σ' (St pc' stk2 (WPtr ba) env x H).
Proof.
  move=> ? ? ? ? ? ? ? E1 ? ? ? Hi E2 E3 ? ? E4 E5. subst stk' ts cs pc' stk2.
  eapply closurecofix_step; eassumption.
Qed.

Lemma funs_inv_accu_at acc cs fvs bt bas ws0 h0 k H ba :
  funs_inv acc cs fvs bt bas ws0 h0 k H → bas !! k = Some ba → H !! ba = Some (cofix_accu0 acc).
Proof.
  move=> Hi Hb. have Hk := lookup_lt_Some _ _ _ Hb.
  rw -(lookup_total_of _ _ _ Hb). exact: funs_inv_accu Hi Hk.
Qed.

(** [funs_inv] at [k2] and [H2] from [funs_inv] at [k1] and [H1], for every
    heap [h0] of the accumulators: the effect of a part of the second loop. *)
Definition funs_imp (acc : Z) (cs : list Z) (fvs : list word) (bt : blk) (bas : list blk)
    (ws0 : list word) (k1 : nat) (H1 : gmap blk block) (k2 : nat) (H2 : gmap blk block) : Prop :=
  ∀ h0, funs_inv acc cs fvs bt bas ws0 h0 k1 H1 → funs_inv acc cs fvs bt bas ws0 h0 k2 H2.

Lemma funs_imp_refl acc cs fvs bt bas ws0 k k' H :
  k' = k → funs_imp acc cs fvs bt bas ws0 k H k' H.
Proof. by move=> -> ?. Qed.

Lemma funs_imp_trans acc cs fvs bt bas ws0 k1 H1 k2 H2 k3 H3 k3' :
  funs_imp acc cs fvs bt bas ws0 k1 H1 k2 H2 → funs_imp acc cs fvs bt bas ws0 k2 H2 k3 H3 → k3' = k3 →
  funs_imp acc cs fvs bt bas ws0 k1 H1 k3' H3.
Proof. move=> H12 H23 -> h0 Hi. exact: H23 (H12 h0 Hi). Qed.

Lemma funs_imp_eq acc cs fvs bt bas ws0 k1 H1 k2 H2 k2' :
  funs_imp acc cs fvs bt bas ws0 k1 H1 k2 H2 → k2' = k2 → funs_imp acc cs fvs bt bas ws0 k1 H1 k2' H2.
Proof. by move=> ? ->. Qed.

Lemma funs_imp_apply acc cs fvs bt bas ws0 h0 k1 H1 k2 H2 k1' :
  funs_imp acc cs fvs bt bas ws0 k1 H1 k2 H2 → funs_inv acc cs fvs bt bas ws0 h0 k1' H1 → k1' = k1 →
  funs_inv acc cs fvs bt bas ws0 h0 k2 H2.
Proof. move=> Hi Hf E. subst k1'. exact: Hi Hf. Qed.

(** The stack after [sp = sp + nfunc + 1 + nvars]. *)
Lemma cofix_drop_eq (bas : list blk) (w : word) (stk : list word) n :
  drop n stk = drop (length bas + 1 + n) ((WPtr <$> bas) ++ w :: stk).
Proof.
  rw drop_app_ge; try (rw length_fmap; lia).
  rw length_fmap. by have -> : (length bas + 1 + n - length bas = S n)%nat by lia.
Qed.

(** [setfield_heap] as Lithium unfolds it. *)
Lemma funs_imp_setfield_fold acc cs fvs bt bas ws0 k1 H1 k2 H b w :
  funs_imp acc cs fvs bt bas ws0 k1 H1 k2 (setfield_heap H (WPtr b) 2 w) →
  funs_imp acc cs fvs bt bas ws0 k1 H1 k2
    (match H !! b with
     | Some bl => <[b := Block bl.(blk_tag) (<[2%nat := w]> bl.(blk_fields))]> H
     | None => H
     end).
Proof. done. Qed.
