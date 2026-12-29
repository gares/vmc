(** * Good words: every reading of a word has its code pointers in a set

    [wgood B m h w]: every value [x] that the word [w] represents in the
    location map [m] and the heap [h] ([Repr.repr_val]) satisfies
    [CodeBound.vb B x]: whichever reading the refinement picks for a word
    of the conversion test, the abstract state it starts has [binv].

    [wgood] is not monotone in the heap (a dangling pointer has no reading).
    The invariant carried along is [wok B m h w], inductive: the words
    reachable from [w] through the blocks of [h] that are not cells are in
    [h], and the code words of these blocks are in [B]. It is monotone in
    the heap ([wok_weaken]), unchanged by writes into cells ([wok_heap]),
    monotone in the location map ([wok_locs]), and
    implies [wgood] ([wok_wgood]). Conversely a reading [x] with [vb B x]
    gives [wok] ([wok_of_repr]), when the foreign words of [x] are
    [inert] ([fgn_inert]) and the [accumulate] code is in [B]; hence two readings of
    one word agree on [vb] ([repr_val_vb_det]).

    [cells_ok B m h]: the blocks of the cells are [wok] blocks; with it,
    every field of a [wok] block is [wok] ([wok_sub]). The words the
    conversion test builds itself are [wok]: the fresh variables
    ([fresh_wok]), the arguments of the branches ([branch_arg_wok]), the
    copies of [mk_fix_body3] ([mk_fix_body_wok]) and those of
    [mk_cofix_body3] ([cofix_body_wok]). *)
From Stdlib Require Import ssreflect ssrfun Lia.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Values.
From VMC.Machine Require CodeBound.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import Repr ConvL3.
Local Open Scope Z_scope.

Section good.
Context (B : Z → bool) (acc_pc : Z) (fw : nat → word).

Abbreviation vb := (CodeBound.vb B).
Abbreviation cp_ok := (CodeBound.cp_ok B).

Definition wgood (m : locmap) (h : heap) (w : word) : Prop :=
  ∀ x, repr_val acc_pc fw m h x w → vb x = true.

Inductive wok (m : locmap) (h : heap) : word → Prop :=
| wok_int n : wok m h (WInt n)
| wok_atom t : wok m h (WAtom t)
| wok_code c : wok m h (WCode c)
| wok_ret c : wok m h (WRet c)
| wok_block w b t ws :
    word_blk w = Some b → h !! b = Some (Block t ws) →
    (∀ w', w' ∈ ws → wok m h w') → (∀ c, WCode c ∈ ws → B c = true) → wok m h w
| wok_cell w l b : word_blk w = Some b → m !! l = Some b → wok m h w.

(** A foreign word: an immediate, or a pointer to a block of immediates. *)
Definition inert (h : heap) (w : word) : Prop :=
  match w with
  | WPtr b => ∃ t ns, h !! b = Some (Block t (WInt <$> ns))
  | WCode _ | WInfix _ _ => False
  | _ => True
  end.

(** The foreign keys of a value. *)
Fixpoint fkeys (x : value) : list nat :=
  match x with
  | Vforeign k => [k]
  | Vblock _ fs | Vclos _ _ fs | Vinfix _ fs _ => flat_map fkeys fs
  | Varray es d => flat_map fkeys es ++ fkeys d
  | _ => []
  end.

(** The foreign words of the value [x] are [inert] in [h]. This is a
    condition on a reading, not on the heap: a block at the position of a
    foreign pointer [fw k] can be read as [Vforeign k] whatever it holds
    ([Repr.fgn_ok]), and allocations may put any block there. *)
Definition fgn_inert (h : heap) (x : value) : Prop := ∀ k, In k (fkeys x) → inert h (fw k).

Definition fgn_cell (h : heap) (c : cell) : Prop :=
  fgn_inert h (cell_atom c) ∧ ∀ y, y ∈ cell_args c → fgn_inert h y.

(** The cells of the store that the location map [m] maps. *)
Definition fgn_store (m : locmap) (h : heap) (st : list cell) : Prop :=
  ∀ l c, is_Some (m !! l) → nth_error st l = Some c → fgn_cell h c.

Definition cells_ok (m : locmap) (h : heap) : Prop :=
  ∀ l b, m !! l = Some b → ∃ t ws, h !! b = Some (Block t ws) ∧
    (∀ w, w ∈ ws → wok m h w) ∧ (∀ c, WCode c ∈ ws → B c = true).

(** ** Basic facts *)

Lemma cp_ok_of cp c : repr_cp acc_pc cp c → B c = true → cp_ok cp = true.
Proof. by case: cp => [p|] //= ->. Qed.

Lemma B_of_cp cp c : B acc_pc = true → repr_cp acc_pc cp c → cp_ok cp = true → B c = true.
Proof. by case: cp => [p|] /= HB ->. Qed.

Lemma cps_ok cps cs :
  Forall2 (repr_cp acc_pc) cps cs → (∀ c, c ∈ cs → B c = true) → forallb cp_ok cps = true.
Proof.
  elim=> [|cp c cps' cs' Hc _ IH] //= H. rw (cp_ok_of _ _ Hc (H _ (list_elem_of_here _ _))) /=.
  apply: IH => c' Hc'. apply: H. exact: list_elem_of_further.
Qed.

Lemma B_of_cps cps cs :
  B acc_pc = true → Forall2 (repr_cp acc_pc) cps cs → forallb cp_ok cps = true →
  ∀ c, c ∈ cs → B c = true.
Proof.
  move=> HB. elim=> [|cp c cps' cs' Hc _ IH] /= H c'; first by move=> /elem_of_nil.
  move: H => /andb_prop [H1 H2] /elem_of_cons [->|Hin]; first exact: B_of_cp Hc H1.
  exact: IH.
Qed.

Lemma code_in_rec_funs cs ws c : c ∈ cs → WCode c ∈ rec_funs cs ++ ws.
Proof.
  move=> /list_elem_of_lookup [j Hj]. apply: (list_elem_of_lookup_2 _ (3 * j)%nat).
  rw rec_funs_code; [by rw (list_lookup_total_correct _ _ _ Hj)|exact: lookup_lt_Some Hj].
Qed.

Lemma rec_funs_elem cs w :
  w ∈ rec_funs cs → (∃ c, c ∈ cs ∧ w = WCode c) ∨ ∃ n, w = WInt n.
Proof.
  rw /rec_funs => /list_elem_of_fmap [a [-> /elem_of_seq Ha]]. rw /rec_word.
  case E: (a mod 3)%nat => [|[|k]]; [left|right; eexists; done|right; eexists; done].
  eexists. split=> //. apply: list_elem_of_lookup_total_2.
  have : (a < 3 * length cs)%nat by lia. move: E. clear. move=> E Ha.
  apply: Nat.Div0.div_lt_upper_bound. lia.
Qed.

Lemma inert_weaken h h' w : h ⊆ h' → inert h w → inert h' w.
Proof.
  move=> Hs. case: w => //= b [t [ns Hb]]. exists t, ns. exact: lookup_weaken Hb Hs.
Qed.

Lemma inert_wok m h w : inert h w → wok m h w.
Proof.
  case: w => //=; try by constructor.
  move=> b [t [ns Hb]]. apply: (wok_block _ _ (WPtr b) b t _ erefl Hb).
  - by move=> w' /list_elem_of_fmap [n [-> _]]; constructor.
  - by move=> c /list_elem_of_fmap [n [? _]].
Qed.

Lemma no_code m h x c : fgn_inert h x → repr_val acc_pc fw m h x (WCode c) → False.
Proof.
  move=> Hfw H. inversion H; subst.
  - have := Hfw k (or_introl erefl). by rw H0.
  - move: H0. rw /ptr_word. by case_bool_decide.
Qed.

Lemma wok_inv m h w b t ws :
  wok m h w → word_blk w = Some b → h !! b = Some (Block t ws) →
  (∃ l, m !! l = Some b) ∨ ((∀ w', w' ∈ ws → wok m h w') ∧ (∀ c, WCode c ∈ ws → B c = true)).
Proof.
  case=> //=.
  - move=> w0 b0 t0 ws0 -> Hb0 H1 H2 [<-]. rw Hb0 => -[_ <-]. by right.
  - move=> w0 l b0 -> Hl [<-] _. left. by exists l.
Qed.

(** The fields of a [wok] block that is not a cell. *)
Lemma wok_fields m h w b t ws :
  wok m h w → word_blk w = Some b → not_cell m b → h !! b = Some (Block t ws) →
  (∀ w', w' ∈ ws → wok m h w') ∧ (∀ c, WCode c ∈ ws → B c = true).
Proof.
  move=> Hw Hwb Hn Hb. case: (wok_inv _ _ _ _ _ _ Hw Hwb Hb) => // -[l Hl]. by case: (Hn l).
Qed.

(** The fields of a [wok] block. *)
Lemma wok_sub m h w b t ws :
  cells_ok m h → wok m h w → word_blk w = Some b → h !! b = Some (Block t ws) →
  (∀ w', w' ∈ ws → wok m h w') ∧ (∀ c, WCode c ∈ ws → B c = true).
Proof.
  move=> Hc Hw Hwb Hb. case: (wok_inv _ _ _ _ _ _ Hw Hwb Hb) => // -[l Hl].
  case: (Hc _ _ Hl) => t' [ws' [Hb' H]]. move: Hb'. rw Hb => -[_ E]. by subst ws'.
Qed.

(** A pointer to, or into, a block of [wok] fields. *)
Lemma wok_ptr m h b k t ws :
  h !! b = Some (Block t ws) → (∀ w', w' ∈ ws → wok m h w') → (∀ c, WCode c ∈ ws → B c = true) →
  wok m h (ptr_word b k).
Proof. move=> Hb H1 H2. exact: wok_block _ _ _ b t ws (word_blk_ptr_word b k) Hb H1 H2. Qed.

(** A block that is not a closure is not a cell. *)
Lemma store_inv_not_cell m h st b t ws :
  store_inv acc_pc fw m h st → h !! b = Some (Block t ws) → t ≠ Closure_tag → not_cell m b.
Proof.
  move=> [_ Hc] Hb Ht l Hl. case: (Hc _ _ Hl) => c [wa [ws' [_ [Hb' _]]]].
  move: Hb'. rw Hb => -[E _]. by apply: Ht.
Qed.

(** ** Changing the heap and the location map *)

Lemma wok_weaken m h h' w : h ⊆ h' → wok m h w → wok m h' w.
Proof.
  move=> Hs. elim=> {w}; try by constructor.
  - move=> w b t ws Hwb Hb _ IH Hc. apply: (wok_block _ _ _ b t ws Hwb) => //.
    exact: lookup_weaken Hb Hs.
  - move=> w l b Hwb Hl. exact: wok_cell Hwb Hl.
Qed.

(** The heap changes only in the blocks of cells (a write into a cell). *)
Lemma wok_heap m h h' w :
  (∀ b bl, not_cell m b → h !! b = Some bl → h' !! b = Some bl) → wok m h w → wok m h' w.
Proof.
  move=> Hs. elim=> {w}; try by constructor.
  - move=> w b t ws Hwb Hb _ IH Hc.
    case: (decide (b ∈ (map_img m : gset blk))) => [/elem_of_map_img [l Hl]|Hn].
    + exact: wok_cell Hwb Hl.
    + apply: (wok_block _ _ _ b t ws Hwb) => //. apply: Hs Hb => l Hl. apply: Hn.
      apply/elem_of_map_img. by exists l.
  - move=> w l b Hwb Hl. exact: wok_cell Hwb Hl.
Qed.

Lemma wok_locs m m' h w : m ⊆ m' → wok m h w → wok m' h w.
Proof.
  move=> Hm. elim=> {w}; try by constructor.
  - move=> w b t ws Hwb Hb _ IH Hc. exact: wok_block _ _ _ b t ws Hwb Hb IH Hc.
  - move=> w l b Hwb Hl. apply: wok_cell Hwb _. exact: lookup_weaken Hl Hm.
Qed.

Lemma cells_ok_weaken m h h' : h ⊆ h' → cells_ok m h → cells_ok m h'.
Proof.
  move=> Hs Hc l b Hl. case: (Hc _ _ Hl) => t [ws [Hb [H1 H2]]]. exists t, ws.
  split; first exact: lookup_weaken Hb Hs. split=> // w Hw. exact: wok_weaken Hs (H1 _ Hw).
Qed.

(** ** [wok] and the readings *)

Lemma forall2_vb m h xs ws :
  Forall2 (λ x w, wok m h w → vb x = true) xs ws → (∀ w, w ∈ ws → wok m h w) →
  forallb vb xs = true.
Proof.
  elim=> [|x w xs' ws' Hx _ IH] //= H. rw (Hx (H _ (list_elem_of_here _ _))) /=.
  apply: IH => w' Hw'. apply: H. exact: list_elem_of_further.
Qed.

Lemma wok_wgood m h w : wok m h w → wgood m h w.
Proof.
  move=> Hw x Hx. move: Hw. elim/repr_val_ind': Hx => //.
  - move=> t fs b ws Hb Htg _ IH Hn Hw.
    case: (wok_fields _ _ _ _ _ _ Hw erefl Hn Hb) => H1 _ /=. exact: forall2_vb IH H1.
  - move=> cp info env b c ws Hb Hc _ IH Hn Hw.
    case: (wok_fields _ _ _ _ _ _ Hw erefl Hn Hb) => H1 H2 /=.
    rw (cp_ok_of _ _ Hc (H2 _ (list_elem_of_here _ _))) /=.
    apply: forall2_vb IH _ => w' Hw'. apply: H1. by do 2 apply: list_elem_of_further.
  - move=> cp b c Hb Hc Hn Hw. case: (wok_fields _ _ _ _ _ _ Hw erefl Hn Hb) => _ H2 /=.
    apply: cp_ok_of Hc _. apply: H2. exact: list_elem_of_here.
  - move=> cps env i b cs ws Hb Hc _ IH Hi Hl Hn Hw.
    case: (wok_fields _ _ _ _ _ _ Hw (word_blk_ptr_word _ _) Hn Hb) => H1 H2 /=.
    rw (cps_ok _ _ Hc) /=; last by move=> c' Hc'; apply: H2; exact: code_in_rec_funs.
    apply: forall2_vb IH _ => w' Hw'. apply: H1. apply/elem_of_app. by right.
  - move=> cps b cs Hb Hc Hn Hw. case: (wok_fields _ _ _ _ _ _ Hw erefl Hn Hb) => _ H2 /=.
    apply: cps_ok Hc _ => c' Hc'. apply: H2. exact: list_elem_of_fmap_2.
  - move=> es d b ws wd Hb _ IH _ IHd Hn Hw.
    case: (wok_fields _ _ _ _ _ _ Hw erefl Hn Hb) => H1 _ /=.
    have -> : forallb vb es = true.
    { apply: forall2_vb IH _ => w' Hw'. apply: H1. exact: list_elem_of_further. }
    apply: IHd. apply: H1. exact: list_elem_of_here.
Qed.

Lemma fgn_inert_list h fs :
  (∀ k, In k (flat_map fkeys fs) → inert h (fw k)) ↔ ∀ y, y ∈ fs → fgn_inert h y.
Proof.
  split.
  - move=> H y Hy k Hk. apply: H. apply/in_flat_map. exists y. split=> //. exact/list_elem_of_In.
  - move=> H k /in_flat_map [y [Hy Hk]]. exact: H _ (proj2 (list_elem_of_In _ _) Hy) _ Hk.
Qed.

Lemma fgn_inert_weaken h h' x : h ⊆ h' → fgn_inert h x → fgn_inert h' x.
Proof. move=> Hs H k Hk. exact: inert_weaken Hs (H k Hk). Qed.

(** The keys of [x] are among those of [y]. *)
Lemma fgn_inert_keys h x y :
  (∀ k, In k (fkeys x) → In k (fkeys y)) → fgn_inert h y → fgn_inert h x.
Proof. move=> Hk H k Hx. exact: H _ (Hk _ Hx). Qed.

(** The values whose foreign words are immediates (e.g. [Load.plain] ones). *)
Lemma fgn_inert_int h x : (∀ k, In k (fkeys x) → ∃ n, fw k = WInt n) → fgn_inert h x.
Proof. move=> H k Hk. by case: (H k Hk) => n ->. Qed.

Lemma forall2_wok m h xs ws :
  Forall2 (λ x w, fgn_inert h x → vb x = true → wok m h w) xs ws →
  (∀ y, y ∈ xs → fgn_inert h y) → forallb vb xs = true →
  ∀ w, w ∈ ws → wok m h w.
Proof.
  elim=> [|x w xs' ws' Hx _ IH] /= Hf H w'; first by move=> /elem_of_nil.
  move: H => /andb_prop [H1 H2] /elem_of_cons [->|Hin].
  - exact: Hx (Hf _ (list_elem_of_here _ _)) H1.
  - apply: IH _ H2 _ Hin => y Hy. apply: Hf. exact: list_elem_of_further.
Qed.

Lemma forall2_no_code m h xs ws c :
  (∀ y, y ∈ xs → fgn_inert h y) → Forall2 (repr_val acc_pc fw m h) xs ws → WCode c ∈ ws → False.
Proof.
  move=> Hfw Hxs /list_elem_of_lookup [j Hj].
  case: (Forall2_lookup_r _ _ _ _ _ Hxs Hj) => x [Hxj Hx].
  exact: no_code (Hfw _ (list_elem_of_lookup_2 _ _ _ Hxj)) Hx.
Qed.

Lemma wok_of_repr m h x w :
  fgn_inert h x → B acc_pc = true → repr_val acc_pc fw m h x w → vb x = true → wok m h w.
Proof.
  move=> Hf0 HB Hx. move: Hf0. elim/repr_val_ind': Hx; try by constructor.
  - move=> t fs b ws Hb Htg Hfs IH Hn /= /fgn_inert_list Hf Hv.
    apply: (wok_block _ _ (WPtr b) b t ws erefl Hb).
    + exact: forall2_wok IH Hf Hv.
    + move=> c Hc. by case: (forall2_no_code _ _ _ _ _ Hf Hfs Hc).
  - move=> cp info env b c ws Hb Hc Hfs IH Hn /= /fgn_inert_list Hf /andb_prop [Hcp Hv].
    apply: (wok_block _ _ (WPtr b) b _ _ erefl Hb).
    + move=> w' /elem_of_cons [->|/elem_of_cons [->|Hw']]; try by constructor.
      exact: forall2_wok IH Hf Hv _ Hw'.
    + move=> c' /elem_of_cons [[->]|/elem_of_cons [//|Hw']]; first exact: B_of_cp Hc Hcp.
      by case: (forall2_no_code _ _ _ _ _ Hf Hfs Hw').
  - move=> k _ Hf _. exact: inert_wok (Hf k (or_introl erefl)).
  - move=> cp b c Hb Hc Hn _ /= Hcp. apply: (wok_block _ _ (WPtr b) b _ _ erefl Hb).
    + move=> w' /list_elem_of_singleton ->. by constructor.
    + move=> c' /list_elem_of_singleton [->]. exact: B_of_cp Hc Hcp.
  - move=> cps env i b cs ws Hb Hc Hfs IH Hi Hl Hn /= /fgn_inert_list Hf /andb_prop [Hcp Hv].
    apply: (wok_block _ _ _ b _ _ (word_blk_ptr_word _ _) Hb).
    + move=> w' /elem_of_app [/rec_funs_elem [[c [_ ->]]|[n ->]]|Hw']; try by constructor.
      exact: forall2_wok IH Hf Hv _ Hw'.
    + move=> c' /elem_of_app [/rec_funs_elem [[c [Hc' [->]]]|[n //]]|Hw'].
      * exact: B_of_cps HB Hc Hcp _ Hc'.
      * by case: (forall2_no_code _ _ _ _ _ Hf Hfs Hw').
  - move=> cps b cs Hb Hc Hn _ /= Hcp. apply: (wok_block _ _ (WPtr b) b _ _ erefl Hb).
    + move=> w' /list_elem_of_fmap [c [-> _]]. by constructor.
    + move=> c' /list_elem_of_fmap [c [[->] Hc']]. exact: B_of_cps HB Hc Hcp _ Hc'.
  - move=> l b Hl _ _. exact: (wok_cell _ _ (WPtr b) l b erefl Hl).
  - move=> es d b ws wd Hb Hes IH Hd IHd Hn /= Hf /andb_prop [Hv Hvd].
    have Hfe : ∀ y, y ∈ es → fgn_inert h y.
    { apply/fgn_inert_list => k Hk. apply: Hf. apply/in_or_app. by left. }
    have Hfd : fgn_inert h d by move=> k Hk; apply: Hf; apply/in_or_app; right.
    apply: (wok_block _ _ (WPtr b) b _ _ erefl Hb).
    + move=> w' /elem_of_cons [->|Hw']; [exact: IHd Hfd Hvd|exact: forall2_wok IH Hfe Hv _ Hw'].
    + move=> c /elem_of_cons [Ec|Hw'].
      * subst wd. by case: (no_code _ _ _ _ Hfd Hd).
      * by case: (forall2_no_code _ _ _ _ _ Hfe Hes Hw').
  - move=> op b Hb Hn _ _. apply: (wok_block _ _ (WPtr b) b _ _ erefl Hb).
    + move=> w' /list_elem_of_singleton ->. by constructor.
    + by move=> c /list_elem_of_singleton.
Qed.

Lemma wgood_of_repr m h x w :
  fgn_inert h x → B acc_pc = true → repr_val acc_pc fw m h x w → vb x = true → wgood m h w.
Proof. move=> Hfw HB Hx Hv. apply: wok_wgood. exact: wok_of_repr Hx Hv. Qed.

(** Two readings of one word agree on [vb]. *)
Lemma repr_val_vb_det m h x x' w :
  fgn_inert h x → B acc_pc = true →
  repr_val acc_pc fw m h x w → repr_val acc_pc fw m h x' w → vb x = true → vb x' = true.
Proof. move=> Hfw HB Hx Hx' Hv. exact: wgood_of_repr Hfw HB Hx Hv _ Hx'. Qed.

Lemma wgood_weaken m h h' x w :
  h ⊆ h' → fgn_inert h x → B acc_pc = true →
  repr_val acc_pc fw m h x w → wgood m h w → wgood m h' w.
Proof.
  move=> Hs Hfw HB Hx Hg.
  exact: (wgood_of_repr _ _ _ _ (fgn_inert_weaken _ _ _ Hs Hfw) HB (repr_val_weaken Hs Hx) (Hg _ Hx)).
Qed.

(** The fields of a block read as a [Vblock]. *)
Lemma wgood_field m h b t fs ws n w :
  wgood m h (WPtr b) → h !! b = Some (Block t ws) → t < parray_tag →
  Forall2 (repr_val acc_pc fw m h) fs ws → not_cell m b → ws !! n = Some w → wgood m h w.
Proof.
  move=> Hg Hb Ht Hfs Hn Hw y Hy.
  have Hl : (n < length fs)%nat by rw (Forall2_length _ _ _ Hfs); exact: lookup_lt_Some Hw.
  have Hfs' : Forall2 (repr_val acc_pc fw m h) (<[n := y]> fs) ws.
  { rw -(list_insert_id ws n w Hw). exact: Forall2_insert. }
  have /= /forallb_forall H := Hg _ (RBlock _ _ _ _ _ _ _ _ Hb Ht Hfs' Hn).
  apply: H. apply/list_elem_of_In. apply: (list_elem_of_lookup_2 _ n).
  by rw list_lookup_insert_eq.
Qed.

(** ** Cells *)

Lemma cells_ok_of_store m h st :
  fgn_store m h st → B acc_pc = true → store_inv acc_pc fw m h st →
  forallb (CodeBound.cb B) st = true → cells_ok m h.
Proof.
  move=> Hfw HB [_ Hc] /forallb_forall Hst l b Hl.
  case: (Hc _ _ Hl) => c [wa [ws [Hn [Hb [Ha Hws]]]]].
  move: (Hst _ (nth_error_In _ _ Hn)) => /andb_prop [Hva Hvs].
  case: (Hfw _ _ (mk_is_Some _ _ Hl) Hn) => Hfa Hfs.
  have IH : Forall2 (λ x w, fgn_inert h x → vb x = true → wok m h w) (cell_args c) ws.
  { elim: Hws {Hn Hvs Hfs} => [|x w' xs ws' Hx _ IH]; constructor=> // Hf Hv.
    exact: wok_of_repr Hf HB Hx Hv. }
  exists Closure_tag, (WCode acc_pc :: WInt closure_info :: wa :: ws). split=> //. split.
  - move=> w /elem_of_cons [->|/elem_of_cons [->|/elem_of_cons [->|Hw]]]; try by constructor.
    + exact: wok_of_repr Hfa HB Ha Hva.
    + exact: forall2_wok IH Hfs Hvs _ Hw.
  - move=> c' /elem_of_cons [[->] //|/elem_of_cons [//|/elem_of_cons [Hw|Hw]]].
    + subst wa. by case: (no_code _ _ _ _ Hfa Ha).
    + by case: (forall2_no_code _ _ _ _ _ Hfs Hws Hw).
Qed.

(** The store of a state whose cells are all in the location map. *)
Lemma store_cb m h st :
  store_inv acc_pc fw m h st → cells_ok m h →
  (∀ l, (l < length st)%nat → ∃ b, m !! l = Some b) → forallb (CodeBound.cb B) st = true.
Proof.
  move=> [_ Hc] Hok Hall. apply/forallb_forall => cl Hcl. case: (In_nth_error _ _ Hcl) => l Hl.
  have /Hall [b Hm] : (l < length st)%nat by apply/nth_error_Some; rw Hl.
  case: (Hc _ _ Hm) => c [wa [ws [Hn [Hb [Ha Hws]]]]]. move: Hn. rw Hl => -[E]. subst cl.
  case: (Hok _ _ Hm) => t [ws' [Hb' [H1 _]]]. move: Hb'. rw Hb => -[_ E]. subst ws'.
  rw /CodeBound.cb. apply/andb_true_intro. split.
  - apply: wok_wgood _ _ Ha. apply: H1. by do 2 apply: list_elem_of_further; apply: list_elem_of_here.
  - apply/forallb_forall => x /list_elem_of_In /list_elem_of_lookup [j Hj].
    case: (Forall2_lookup_l _ _ _ _ _ Hws Hj) => w [Hw Hx]. apply: wok_wgood _ _ Hx.
    apply: H1. do 3 apply: list_elem_of_further. exact: list_elem_of_lookup_2 Hw.
Qed.

(** A stack word: a return address must be in [B] too. *)
Lemma ib_of_wok m h i w :
  wok m h w → (∀ c, w = WRet c → B c = true) → repr_item acc_pc fw m h i w →
  CodeBound.ib B i = true.
Proof.
  case: i => [v|cp|n] /= Hw Hr; first exact: wok_wgood Hw v.
  - case: w Hw Hr => // c _ Hr Hc. exact: cp_ok_of Hc (Hr _ erefl).
  - done.
Qed.

End good.

(** ** The words of the conversion test *)

Section conv.
Context (B : Z → bool).

Abbreviation wok := (wok B).

Lemma wok_sub_in m h w b t ws w' :
  cells_ok B m h → wok m h w → word_blk w = Some b → h !! b = Some (Block t ws) → w' ∈ ws →
  wok m h w'.
Proof. move=> Hc Hw Hwb Hb. exact: (wok_sub _ _ _ _ _ _ _ Hc Hw Hwb Hb).1. Qed.

Lemma wok_sub_code m h w b t ws c :
  cells_ok B m h → wok m h w → word_blk w = Some b → h !! b = Some (Block t ws) →
  WCode c ∈ ws → B c = true.
Proof. move=> Hc Hw Hwb Hb. exact: (wok_sub _ _ _ _ _ _ _ Hc Hw Hwb Hb).2. Qed.

(** The code of a closure or of a function of a block of fixpoints. *)
Lemma code_of_B m h w c : cells_ok B m h → wok m h w → code_of h w = Some c → B c = true.
Proof.
  move=> Hc Hw. case: w Hw => //= [b|b k] Hw.
  - case Eb: (h !! b) => [[t [|[] fs]]|] //. case_bool_decide => // -[<-].
    apply: (wok_sub_code _ _ _ _ _ _ _ Hc Hw erefl Eb). exact: list_elem_of_here.
  - case Eb: (h !! b) => [[t fs]|] //. case_bool_decide => //.
    case E: (fs !! Z.to_nat k) => [[]|] // [<-].
    apply: (wok_sub_code _ _ _ _ _ _ _ Hc Hw erefl Eb). exact: list_elem_of_lookup_2 E.
Qed.

Lemma code_wrapper_B m h w c : cells_ok B m h → wok m h w → code_wrapper h w c → B c = true.
Proof.
  move=> Hc Hw [b [E Hb]]. subst w. apply: (wok_sub_code _ _ _ _ _ _ _ Hc Hw erefl Hb).
  exact: list_elem_of_here.
Qed.

(** A [vswitch] record read from a [wok] word. *)
Lemma read_switch_wok m h z sw :
  cells_ok B m h → wok m h z → read_switch h z sw →
  B (s3_type_code sw) = true ∧ B (s3_code sw) = true ∧ wok m h (s3_annot sw) ∧
  wok m h (s3_env sw) ∧ ∀ w, w ∈ s3_stk sw → wok m h w.
Proof.
  move=> Hc Hz Hsw. case: Hsw Hz => bz wt wc tc c an sv env stk Hb Ht Hcw Hsv Hz /=.
  have Hf w : w ∈ [wt; wc; an; sv; env] → wok m h w.
  { exact: (wok_sub_in _ _ (WPtr bz) _ _ _ _ Hc Hz erefl Hb). }
  split; first by apply: code_wrapper_B Hc (Hf _ _) Ht; set_solver.
  split; first by apply: code_wrapper_B Hc (Hf _ _) Hcw; set_solver.
  split; first by apply: Hf; set_solver.
  split; first by apply: Hf; set_solver.
  case: Hsv Hf => [t|b t fs Hb'] Hf; first by move=> w /elem_of_nil.
  move=> w Hw. apply: (wok_sub_in _ _ (WPtr b) _ _ _ _ Hc _ erefl Hb' Hw). apply: Hf. set_solver.
Qed.

(** A block of fixpoints read from a [wok] word. *)
Lemma read_fix_wok m h f b i fs cs tcs inf :
  cells_ok B m h → wok m h f → read_fix h f b i fs cs tcs inf →
  (∀ w, w ∈ fs → wok m h w) ∧ (∀ c, WCode c ∈ fs → B c = true) ∧
  (∀ c, c ∈ cs → B c = true) ∧ (∀ tc, tc ∈ tcs → B tc = true).
Proof.
  move=> Hc Hf [{}b {}i {}fs tv {}tcs {}cs {}inf Hp Hb Hl Htv _ _ Hcs].
  have Hfb : word_blk f = Some b by case: Hp.
  case: (wok_sub _ _ _ _ _ _ _ Hc Hf Hfb Hb) => H1 H2.
  split=> //. split=> //. split.
  - move=> c /list_elem_of_lookup [j Hj]. apply: H2. exact: list_elem_of_lookup_2 (Hcs _ _ Hj).
  - move=> tc Htc. have Hw : WPtr tv ∈ fs := last_Some_elem_of _ _ Hl.
    apply: (wok_sub_code _ _ (WPtr tv) _ _ _ _ Hc (H1 _ Hw) erefl Htv).
    exact: list_elem_of_fmap_2.
Qed.

Definition atom_wok m h (a : atom3) : Prop :=
  match a with
  | A3id p | A3ind p | A3sort p => wok m h p
  | A3sort_inst p a => wok m h p ∧ wok m h a
  | A3rel _ => True
  end.

Definition zip_wok m h (z : zip3) : Prop :=
  match z with
  | Z3app args => ∀ w, w ∈ args → wok m h w
  | Z3switch sw => wok m h sw
  | Z3fix f args => wok m h f ∧ ∀ w, w ∈ args → wok m h w
  | Z3proj _ => True
  end.

Definition args_wok m h (o : option (list word)) : Prop :=
  ∀ args, o = Some args → ∀ w, w ∈ args → wok m h w.

(** The words of a weak head normal form. *)
Definition whd_wok m h (d : whd3) : Prop :=
  match d with
  | W3prod dom codom => wok m h dom ∧ wok m h codom
  | W3fun f => wok m h f
  | W3const _ => True
  | W3block _ fs => ∀ w, w ∈ fs → wok m h w
  | W3accu w a stk => wok m h w ∧ atom_wok m h a ∧ ∀ z, z ∈ stk → zip_wok m h z
  | W3fix w f args => wok m h w ∧ wok m h f ∧ args_wok m h args
  | W3cofix w cf args => wok m h w ∧ wok m h cf ∧ args_wok m h args
  | W3array es d => (∀ w, w ∈ es → wok m h w) ∧ wok m h d
  end.

Lemma push_args_wok m h args stk :
  (∀ w, w ∈ args → wok m h w) → (∀ z, z ∈ stk → zip_wok m h z) →
  ∀ z, z ∈ push_args args stk → zip_wok m h z.
Proof.
  case: args => [|a args] //= Ha Hs z /elem_of_cons [->|Hz] //. exact: Hs.
Qed.

Lemma whd_accu_wok m h a stk a0 stk' :
  cells_ok B m h → whd_accu3 h a stk a0 stk' → wok m h a → (∀ z, z ∈ stk → zip_wok m h z) →
  atom_wok m h a0 ∧ ∀ z, z ∈ stk' → zip_wok m h z.
Proof.
  move=> Hc. elim=> {a stk a0 stk'}.
  - move=> b f0 f1 ba args stk p Hb Hba Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    split.
    + apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
    + apply: push_args_wok Hs => w Hw. apply: Hf. set_solver.
  - move=> b f0 f1 ba args stk p Hb Hba Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    split.
    + apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
    + apply: push_args_wok Hs => w Hw. apply: Hf. set_solver.
  - move=> b f0 f1 ba args stk p Hb Hba _ Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    split=> [|z /elem_of_nil] //.
    apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
  - move=> b f0 f1 ba args stk p a Hb Hba Hp Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    split=> [|z /elem_of_nil] //. split.
    + apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
    + have Hz := push_args_wok _ _ args stk (λ w Hw, Hf w ltac:(set_solver)) Hs.
      rw Hp in Hz. apply: (Hz (Z3app [a])); set_solver.
  - move=> b f0 f1 ba args stk a' z a0 stk' Hb Hba _ IH Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    have Hg w : w ∈ [a'; z] → wok m h w.
    { move=> Hw. apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba Hw). apply: Hf. set_solver. }
    apply: IH; first by apply: Hg; set_solver.
    move=> z' /elem_of_cons [->|Hz']; first by apply: Hg; set_solver.
    apply: push_args_wok Hs _ Hz' => w Hw. apply: Hf. set_solver.
  - move=> b f0 f1 ba args stk a' bf fc fi f fargs a0 stk' Hb Hba Hbf _ IH Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    have Hg w : w ∈ [a'; WPtr bf] → wok m h w.
    { move=> Hw. apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba Hw). apply: Hf. set_solver. }
    have Hk w : w ∈ fc :: fi :: f :: fargs → wok m h w.
    { move=> Hw. apply: (wok_sub_in _ _ (WPtr bf) _ _ _ _ Hc _ erefl Hbf Hw). apply: Hg. set_solver. }
    apply: IH; first by apply: Hg; set_solver.
    move=> z' /elem_of_cons [->|Hz'].
    + split; first by apply: Hk; set_solver.
      move=> w Hw. apply: Hk. set_solver.
    + apply: push_args_wok Hs _ Hz' => w Hw. apply: Hf. set_solver.
  - move=> b f0 f1 ba args stk n a' a0 stk' Hb Hba _ IH Ha Hs.
    have Hf w : w ∈ f0 :: f1 :: WPtr ba :: args → wok m h w := wok_sub_in _ _ _ _ _ _ _ Hc Ha erefl Hb.
    apply: IH.
    + apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
    + move=> z' /elem_of_cons [->|Hz'] //.
      apply: push_args_wok Hs _ Hz' => w Hw. apply: Hf. set_solver.
Qed.

Lemma whd_val_wok S m h w d :
  cells_ok B m h → wok m h w → whd_val3 S h w d → whd_wok m h d.
Proof.
  move=> Hc Hw Hd. case: Hd Hw => /=.
  - done.
  - by move=> t _ _ w' /elem_of_nil.
  - move=> b d' c' Hb Hw. split; apply: (wok_sub_in _ _ _ _ _ _ _ Hc Hw erefl Hb); set_solver.
  - move=> b t fs Hb _ Hw w'. exact: wok_sub_in Hc Hw erefl Hb.
  - done.
  - move=> b c fs a stk Hb _ Ha Hw. split=> //. apply: whd_accu_wok Hc Ha Hw _.
    by move=> z /elem_of_nil.
  - move=> w' c _ _ Hw. by split=> // args.
  - move=> b c f1 f args Hb _ Hw. split=> //.
    have Hf w' : w' ∈ WCode c :: f1 :: f :: args → wok m h w'.
    { exact: (wok_sub_in _ _ (WPtr b) _ _ _ _ Hc Hw erefl Hb). }
    split; first by apply: Hf; set_solver.
    move=> args' [<-] w' Hw'. apply: Hf. set_solver.
  - move=> w' c n _ _ _ Hw. split=> //. split=> //. by move=> z /elem_of_nil.
  - move=> b c f1 ba args t cf fa Hb _ Hba _ Hw. split=> //.
    have Hf w' : w' ∈ WCode c :: f1 :: WPtr ba :: args → wok m h w'.
    { exact: (wok_sub_in _ _ (WPtr b) _ _ _ _ Hc Hw erefl Hb). }
    split.
    + apply: (wok_sub_in _ _ (WPtr ba) _ _ _ _ Hc _ erefl Hba); [apply: Hf|]; set_solver.
    + rw /cofix_args => args'. case: args Hb Hf => [|a args] Hb Hf //= [<-] w' Hw'.
      apply: Hf. set_solver.
  - move=> b d' l Hb Hw.
    have Hf w' : w' ∈ d' :: l → wok m h w' := wok_sub_in _ _ _ _ _ _ _ Hc Hw erefl Hb.
    split=> [w' Hw'|]; apply: Hf; set_solver.
Qed.

(** A block of cofixpoints read from a [wok] word. *)
Lemma read_cofix_wok S m h cf fs tcs cfs :
  cells_ok B m h → wok m h cf → read_cofix S h cf fs tcs cfs →
  (∀ w, w ∈ fs → wok m h w) ∧ (∀ c, WCode c ∈ fs → B c = true) ∧
  (∀ tc, tc ∈ tcs → B tc = true) ∧ (∀ w, w ∈ cfs → wok m h w).
Proof.
  move=> Hc Hcf [b {}fs tv {}tcs {}cfs E Hb Hl Htv _ Hcfs]. subst cf.
  case: (wok_sub _ _ _ _ _ _ _ Hc Hcf erefl Hb) => H1 H2.
  split=> //. split=> //. split.
  - move=> tc Htc. have Hw : WPtr tv ∈ fs := last_Some_elem_of _ _ Hl.
    apply: (wok_sub_code _ _ (WPtr tv) _ _ _ _ Hc (H1 _ Hw) erefl Htv).
    exact: list_elem_of_fmap_2.
  - move=> w /list_elem_of_lookup [j Hj]. case: (Hcfs _ _ Hj) => a [w' [o [Ha Hd]]].
    have := whd_val_wok _ _ _ _ _ Hc (H1 _ (list_elem_of_lookup_2 _ _ _ Ha)) Hd. by case=> _ [].
Qed.

(** The payloads of the fresh variables are [inert]. *)
Definition pay_inert (D : odec) : Prop :=
  ∀ h p n, dec_rel D h p = Some n → rel_payload_ok h p → inert h p.

Lemma rel_accu_wok D Sd m h h' n w :
  pay_inert D → B (sd_acc Sd) = true → h ⊆ h' → rel_accu D Sd h n w → wok m h' w.
Proof.
  move=> Hpay HB Hs [b [ba [p [-> [Hb [Hba [Hd Hp]]]]]]].
  have Hpw : wok m h' p by apply: inert_wok; apply: inert_weaken Hs _; exact: Hpay Hd Hp.
  apply: (wok_block _ _ _ (WPtr b) b _ _ erefl (lookup_weaken _ _ _ _ Hb Hs)).
  - move=> w' /elem_of_cons [->|/elem_of_cons [->|/list_elem_of_singleton ->]]; try by constructor.
    apply: (wok_block _ _ _ (WPtr ba) ba _ _ erefl (lookup_weaken _ _ _ _ Hba Hs)).
    + by move=> w'' /list_elem_of_singleton ->.
    + move=> c /list_elem_of_singleton E. subst p. by have := Hpay _ _ _ Hd Hp.
  - by move=> c /elem_of_cons [[->]|/elem_of_cons [//|/list_elem_of_singleton]].
Qed.

Lemma fresh_wok D Sd m h h' k ws :
  pay_inert D → B (sd_acc Sd) = true → h ⊆ h' → fresh_ok D Sd h k ws →
  ∀ w, w ∈ ws → wok m h' w.
Proof.
  move=> Hpay HB Hs. elim: ws k => [|w ws IH] k /=; first by move=> _ w /elem_of_nil.
  move=> [Hw Hws] w' /elem_of_cons [->|Hw']; [exact: rel_accu_wok Hpay HB Hs Hw|exact: IH Hws _ Hw'].
Qed.

Lemma fresh_no_code D Sd h k ws c : fresh_ok D Sd h k ws → WCode c ∈ ws → False.
Proof.
  elim: ws k => [|w ws IH] k /=; first by move=> _ /elem_of_nil.
  move=> [[b [_ [_ [E _]]]] Hws] /elem_of_cons [Ew|Hw]; [by subst w|exact: IH Hws Hw].
Qed.

(** The argument of a branch ([branch_arg3]). *)
Lemma branch_arg_wok D Sd m h k tag ar h' a :
  pay_inert D → B (sd_acc Sd) = true → branch_arg3 D Sd h k tag ar h' a → h ⊆ h' ∧ wok m h' a.
Proof.
  move=> Hpay HB. case=> [_|h0 ws b _ _ Hs _ Hf _ Hb|h0 ws b _ _ Hs _ Hf _ Hb]; first by split=> //; constructor.
  - have Hs' : h0 ⊆ <[b := Block tag ws]> h0 by apply: insert_subseteq.
    split; first by etrans; [exact: Hs|exact: Hs'].
    apply: (wok_block _ _ _ (WPtr b) b _ _ erefl (lookup_insert_eq _ _ _)).
    + exact: fresh_wok Hpay HB Hs' Hf.
    + move=> c Hc. by case: (fresh_no_code _ _ _ _ _ _ Hf Hc).
  - have Hs' : h0 ⊆ <[b := Block 245 (WInt (tag - 245) :: ws)]> h0 by apply: insert_subseteq.
    split; first by etrans; [exact: Hs|exact: Hs'].
    apply: (wok_block _ _ _ (WPtr b) b _ _ erefl (lookup_insert_eq _ _ _)).
    + move=> w /elem_of_cons [->|Hw]; [constructor|exact: fresh_wok Hpay HB Hs' Hf _ Hw].
    + move=> c /elem_of_cons [//|Hc]. by case: (fresh_no_code _ _ _ _ _ _ Hf Hc).
Qed.

Lemma set_codes_elem j ps fs w :
  w ∈ set_codes j ps fs → w ∈ fs ∨ ∃ p, p ∈ ps ∧ w = WCode p.
Proof.
  elim: ps j fs => [|p ps IH] j fs /=; first by left.
  move=> /IH [|[p' [Hp' ->]]]; last by right; exists p'; split=> //; exact: list_elem_of_further.
  move=> /list_elem_of_lookup [i Hi]. case: (decide (i = 3 * j)%nat) => [E|Ne].
  - subst i. move: Hi. case: (decide (3 * j < length fs)%nat) => Hl.
    + rw list_lookup_insert_eq // => -[<-]. right. exists p. split=> //. exact: list_elem_of_here.
    + rw list_insert_ge; last lia. move=> Hi. left. exact: list_elem_of_lookup_2 Hi.
  - rw list_lookup_insert_ne in Hi; last lia. left. exact: list_elem_of_lookup_2 Hi.
Qed.

(** The copy of a block of fixpoints and its closures ([mk_fix_body3]). *)
Lemma mk_fix_body_wok Sd m h k fs cs inf h0 bs :
  (∀ p n, makeaccu_at Sd p n → B p = true) → (∀ c, c ∈ cs → B (c + 2) = true) →
  (∀ w, w ∈ fs → wok m h w) → (∀ c, WCode c ∈ fs → B c = true) →
  mk_fix_body3 Sd h k fs cs inf h0 bs → h ⊆ h0 ∧ ∀ w, w ∈ bs → wok m h0 w.
Proof.
  move=> HM Hc2 Hfs Hcfs [{}h0 ps b' {}bs Hs _ _ Hps Hb' Hl Hbs]. split=> // w /list_elem_of_lookup [j Hj].
  have [c Hc] : is_Some (cs !! j) by apply: lookup_lt_is_Some_2; rw -Hl; exact: lookup_lt_Some Hj.
  case: (Hbs _ _ _ Hc Hj) => bj [-> Hbj].
  have Hb'ok : wok m h0 (ptr_word b' (inf - 2)).
  { apply: wok_ptr Hb' _ _.
    - move=> w' /set_codes_elem [Hw'|[p [_ ->]]]; last by constructor.
      exact: wok_weaken Hs (Hfs _ Hw').
    - move=> c' /set_codes_elem [Hw'|[p [Hp [->]]]]; first exact: Hcfs.
      case/list_elem_of_lookup: Hp => i Hi. exact: HM (Hps _ _ Hi). }
  apply: (wok_block _ _ _ (WPtr bj) bj _ _ erefl Hbj).
  - by move=> w' /elem_of_cons [->|/elem_of_cons [->|/list_elem_of_singleton ->]]; try constructor.
  - move=> c' /elem_of_cons [[->]|/elem_of_cons [//|/list_elem_of_singleton E]].
    + apply: Hc2. exact: list_elem_of_lookup_2 Hc.
    + move: E. rw /ptr_word. by case_bool_decide.
Qed.

(** The copy of the closure of a block of cofixpoints and the accumulator
    of its body ([mk_cofix_body3]). *)
Lemma cofix_body_wok D Sd m h0 k fs ndef c rels be bat bs :
  pay_inert D → B (sd_acc Sd) = true → B c = true →
  (∀ w, w ∈ fs → wok m h0 w) → (∀ c', WCode c' ∈ fs → B c' = true) →
  fresh_ok D Sd h0 k rels →
  h0 !! be = Some (Block Closure_tag (WCode c :: take 1 (drop 1 fs) ++ rels ++ drop (2 + ndef) fs)) →
  h0 !! bat = Some (Block Atom_cofix_tag [WInt 0]) →
  h0 !! bs = Some (Block Closure_tag [WCode (sd_acc Sd); WInt 2; WPtr bat]) →
  wok m h0 (WPtr be) ∧ wok m h0 (WPtr bs).
Proof.
  move=> Hpay HB Hc Hfs Hcfs Hr Hbe Hbat Hbs.
  have Hsub w : w ∈ take 1 (drop 1 fs) ++ drop (2 + ndef) fs → w ∈ fs.
  { move=> /elem_of_app [/elem_of_take [i [Hi _]]|Hw].
    - rw lookup_drop in Hi. exact: list_elem_of_lookup_2 Hi.
    - move: Hw => /list_elem_of_lookup [i Hi]. rw lookup_drop in Hi. exact: list_elem_of_lookup_2 Hi. }
  split.
  - apply: (wok_block _ _ _ (WPtr be) be _ _ erefl Hbe).
    + move=> w /elem_of_cons [->|/elem_of_app [Hw|/elem_of_app [Hw|Hw]]]; try by constructor.
      * apply: Hfs. apply: Hsub. set_solver.
      * exact: fresh_wok Hpay HB (reflexivity _) Hr _ Hw.
      * apply: Hfs. apply: Hsub. set_solver.
    + move=> c' /elem_of_cons [[->] //|/elem_of_app [Hw|/elem_of_app [Hw|Hw]]].
      * apply: Hcfs. apply: Hsub. set_solver.
      * by case: (fresh_no_code _ _ _ _ _ _ Hr Hw).
      * apply: Hcfs. apply: Hsub. set_solver.
  - apply: (wok_block _ _ _ (WPtr bs) bs _ _ erefl Hbs).
    + move=> w /elem_of_cons [->|/elem_of_cons [->|/list_elem_of_singleton ->]]; try by constructor.
      apply: (wok_block _ _ _ (WPtr bat) bat _ _ erefl Hbat).
      * by move=> w' /list_elem_of_singleton ->; constructor.
      * by move=> c' /list_elem_of_singleton.
    + by move=> c' /elem_of_cons [[->]|/elem_of_cons [//|/list_elem_of_singleton]].
Qed.

End conv.
