(** * The GC glue lemma

    The handler proofs (Refine/Sim.v, and the RefinedC specifications of
    c/src/vm_*.h) work with logical blocks that never move: an L3 state
    ([Model.state]) names blocks by [blk], and the address of a block is
    given separately by an address map ([vl_addr] of a [vmlay], Types.v).
    OCaml's collector moves blocks and frees the dead ones. This file shows
    that, under the rooting discipline, a moving collection is invisible at
    the logical level: the memory it produces is the placement, under a new
    address map, of the same logical state with the dead blocks removed, and
    removing dead blocks preserves the L3–L2 representation relation.

    - Concrete memory ([cstate]): the registers, the VM stack and the heap
      with real addresses ([Addr], instantiated with Caesium's [loc] at the
      end). [conc μ σ C]: [C] is the L3 state [σ] placed by the address map
      [μ] (injective on the heap).
    - Trusted model of a moving collection ([gc]), in the style of
      Melocoton's logical-block model: some set [live] of addresses, which
      contains every pointer of the roots and is closed under the pointers of
      its blocks, is moved by an injective forwarding map [f]; every pointer
      in the roots and in the moved blocks is forwarded; all other blocks are
      freed. Any [live] superset of the reachable blocks is allowed (a minor
      collection keeps the dead blocks of the major heap).
    - The roots are the VM registers [accu] and [env] (saved on the VM stack
      by [Setup_for_gc]), the VM stack, and the other registered roots [rs]
      ([CAMLparam] roots, globals, the OCaml side's own values such as the
      foreign table). The rooting discipline is the hypothesis that every
      pointer the code uses after the collection is among them: [lw] are the
      logical words of [rs]. A pointer kept elsewhere (an unrooted C local) is
      not forwarded and says nothing about the new memory; in RefinedC this is
      the [vmword L] vs [vmword L'] type error (Types.v).
    - [gc_glue]: the memory after [gc] is [conc μ' (restrict R σ)] with
      [μ' = f ∘ μ] and [R] a closed set of blocks containing the roots; the
      rooted words are [lw] placed by [μ'].
    - [gc_glue_repr]: moreover [restrict R σ] represents every L2 state that
      [σ] represents, and the rooted words represent the same values.
    - [gc_glue_vmlay]: the same with the address map of a [vmlay]: the new
      layout is [vmlay_set_addr L A], as in the allocation specification of
      c/src/vm_state.h ([rocq_alloc_small]). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Values.
From VMC.Util Require Import StdppLists.
From VMC.Repr Require Import Model.
From VMC.Repr Require TypesBlock.
From VMC.Refine Require Import Repr.
Local Open Scope Z_scope.

(** ** Logical collections *)

(** The roots of an L3 state, and the other rooted words [lw]. *)
Definition roots (σ : state) (lw : list word) : list word :=
  st_accu σ :: st_env σ :: st_stack σ ++ lw.

(** No dangling pointer: the roots and the fields of the heap point into the
    heap. *)
Definition ptrs_in (h : gmap blk block) (ws : list word) : Prop :=
  ∀ w b, w ∈ ws → word_blk w = Some b → is_Some (h !! b).

(** The fields of the blocks of [h] point into [h]; [heap_ptrsb] decides it. *)
Definition heap_ptrs (h : gmap blk block) : Prop :=
  ∀ b bl, h !! b = Some bl → ptrs_in h (blk_fields bl).

Definition heap_ptrsb (h : gmap blk block) : bool :=
  forallb (λ bbl, forallb (λ w, if word_blk w is Some b then bool_decide (is_Some (h !! b)) else true)
    (blk_fields bbl.2)) (map_to_list h).

Lemma heap_ptrsb_ok h : heap_ptrsb h = true → heap_ptrs h.
Proof.
  move=> H b bl Hb w b' Hw Hw'.
  have Hin : In (b, bl) (map_to_list h).
  { apply/list_elem_of_In. exact/elem_of_map_to_list. }
  have /= H1 := proj1 (forallb_forall _ _) H _ Hin.
  have := proj1 (forallb_forall _ _) H1 w (proj1 (list_elem_of_In _ _) Hw).
  rw Hw'. by move=> /bool_decide_eq_true.
Qed.

Definition wf_ptrs (σ : state) (lw : list word) : Prop :=
  ptrs_in (st_heap σ) (roots σ lw) ∧
  ∀ b bl, st_heap σ !! b = Some bl → ptrs_in (st_heap σ) (blk_fields bl).

(** [R] contains every block that a block of [R] points to. *)
Definition closed (h : gmap blk block) (R : gset blk) : Prop :=
  ∀ b bl w b', b ∈ R → h !! b = Some bl → w ∈ blk_fields bl → word_blk w = Some b' → b' ∈ R.

(** The heap restricted to the blocks of [R]. *)
Definition restrict (R : gset blk) (σ : state) : state :=
  St (st_pc σ) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ)
     (filter (λ kv, kv.1 ∈ R) (st_heap σ)).

Lemma restrict_subseteq R σ : st_heap (restrict R σ) ⊆ st_heap σ.
Proof. exact: map_filter_subseteq. Qed.

(** The location map (Refine/Repr.v) restricted to the cells whose block
    is in [R]: a collection removes the blocks of the dead cells. *)
Definition restrict_locs (R : gset blk) (m : locmap) : locmap :=
  filter (λ kv, kv.2 ∈ R) m.

Lemma restrict_locs_lookup (R : gset blk) (m : locmap) l b :
  restrict_locs R m !! l = Some b ↔ m !! l = Some b ∧ b ∈ R.
Proof. exact: map_lookup_filter_Some. Qed.

Lemma restrict_locs_subseteq R m : restrict_locs R m ⊆ m.
Proof. exact: map_filter_subseteq. Qed.

Lemma not_cell_restrict R m b : not_cell m b → not_cell (restrict_locs R m) b.
Proof. move=> Hn l /restrict_locs_lookup [Hl _]. exact: Hn Hl. Qed.

Section restrict.
  Context (acc_pc : Z) (fw : nat → word).
  Local Abbreviation repr_val := (repr_val acc_pc fw).

  (** Removing blocks outside a closed set [R] keeps the values whose root
      word points into [R]. *)
  Lemma repr_val_restrict m h R v w :
    closed h R → (∀ b, word_blk w = Some b → b ∈ R) →
    repr_val m h v w → repr_val (restrict_locs R m) (filter (λ kv, kv.1 ∈ R) h) v w.
  Proof.
    move=> HR Hw H. move: H Hw.
    elim/repr_val_ind' => [n|t|t fs b ws Hb Htg _ IH Hn|cp info env b c ws Hb Hc _ IH Hn|k Hk|cp b c Hb Hc Hn|cp c Hc
                          |cps env i b cs ws Hb Hc _ IH Hi Hl Hn|cps b cs Hb Hc Hn|l b Hl|n
                          |es d b ws wd Hb _ IH Hd IHd Hn|op b Hb Hn] Hw.
    - by constructor.
    - by constructor.
    - have HbR : b ∈ R by exact: Hw.
      apply: RBlock; [by apply/map_lookup_filter_Some|done| |exact: not_cell_restrict].
      apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)); first exact: IH.
      move=> w' Hw' b' ?. exact: HR HbR Hb Hw' _.
    - have HbR : b ∈ R by exact: Hw.
      apply: RClos => //; [by apply/map_lookup_filter_Some| |exact: not_cell_restrict].
      apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)); first exact: IH.
      move=> w' Hw' b' ?. apply: (HR _ _ _ _ HbR Hb) => //. by right; right.
    - constructor. move: Hk Hw. case: (fw k) => //= b [[bl [Hb Ht]] Hn] Hw.
      split; last exact: not_cell_restrict.
      exists bl. split=> //. apply/map_lookup_filter_Some. split=> //. exact: Hw.
    - apply: RCode => //; last exact: not_cell_restrict. apply/map_lookup_filter_Some. split=> //. exact: Hw.
    - by constructor.
    - have HbR : b ∈ R by apply: Hw; rw /ptr_word; case_bool_decide.
      apply: RInfix => //; [by apply/map_lookup_filter_Some| |exact: not_cell_restrict].
      apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)); first exact: IH.
      move=> w' Hw' b' ?. apply: (HR _ _ _ _ HbR Hb) => //. apply/elem_of_app. by right.
    - apply: RCodes => //; last exact: not_cell_restrict. apply/map_lookup_filter_Some. split=> //. exact: Hw.
    - apply: RRef. apply/restrict_locs_lookup. split=> //. exact: Hw.
    - by constructor.
    - have HbR : b ∈ R by exact: Hw.
      apply: RArray; [by apply/map_lookup_filter_Some| | |exact: not_cell_restrict].
      + apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)); first exact: IH.
        move=> w' Hw' b' ?. apply: (HR _ _ _ _ HbR Hb) => //. by right.
      + apply: IHd => b' ?. apply: (HR _ _ _ _ HbR Hb) => //. by left.
    - apply: RCamlprim => //; last exact: not_cell_restrict. apply/map_lookup_filter_Some. split=> //. exact: Hw.
  Qed.

  (** The cells whose block is kept still hold what the store says: their
      fields point into [R]. *)
  Lemma store_inv_restrict m h R st :
    closed h R → store_inv acc_pc fw m h st →
    store_inv acc_pc fw (restrict_locs R m) (filter (λ kv, kv.1 ∈ R) h) st.
  Proof.
    move=> HR [Hi Hc]. split.
    - move=> l1 l2 b /restrict_locs_lookup [H1 _] /restrict_locs_lookup [H2 _]. exact: Hi H1 H2.
    - move=> l b /restrict_locs_lookup [Hl HbR].
      case: (Hc _ _ Hl) => c [wa [ws [Hn [Hb [Ha Hws]]]]]. exists c, wa, ws.
      split=> //. split; first by apply/map_lookup_filter_Some.
      split.
      + apply: repr_val_restrict => // b' Hb'. apply: (HR _ _ _ _ HbR Hb) Hb'. by right; right; left.
      + apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)).
        * apply: Forall2_impl; first exact: Hws. move=> v w Hv Hw. exact: repr_val_restrict.
        * move=> w Hw b' Hb'. apply: (HR _ _ _ _ HbR Hb) Hb'. by right; right; right.
  Qed.

  Lemma repr_state_restrict m σ s lw R :
    closed (st_heap σ) R → (∀ w b, w ∈ roots σ lw → word_blk w = Some b → b ∈ R) →
    repr_state acc_pc fw m σ s → repr_state acc_pc fw (restrict_locs R m) (restrict R σ) s.
  Proof.
    move=> HR Hroots [Hpc Hst Ha He Hx Hs]. split=> //=.
    - apply: (Forall2_mem_impl _ (λ w, ∀ b, word_blk w = Some b → b ∈ R)).
      + apply: Forall2_impl; first exact: Hst.
        case=> [v|cp|x] w /= Hi Hw; [|done|done].
        exact: repr_val_restrict.
      + move=> w Hw b ?. apply: (Hroots w) => //. by right; right; apply/elem_of_app; left.
    - apply: repr_val_restrict => // b Hb. apply: (Hroots (st_accu σ)) => //. rw /roots. by left.
    - apply: repr_val_restrict => // b Hb. apply: (Hroots (st_env σ)) => //. rw /roots. by right; left.
    - exact: store_inv_restrict.
  Qed.
End restrict.

(** ** Concrete memory *)

Section concrete.
  Context {Addr : Type} `{Countable Addr}.

  Inductive cword :=
  | CInt (n : Z) | CPtr (a : Addr) | CAtom (t : Z) | CCode (c : Z) | CRet (c : Z)
  | CInfix (a : Addr) (k : Z).

  (** The block (address) a concrete word points into. *)
  Definition cword_addr (w : cword) : option Addr :=
    match w with CPtr a | CInfix a _ => Some a | _ => None end.

  Record cblock := CBlock { cb_tag : Z; cb_fields : list cword }.

  Record cstate := CSt {
    c_pc : Z;
    c_stack : list cword;
    c_accu : cword;
    c_env : cword;
    c_extra : Z;
    c_heap : gmap Addr cblock;
  }.

  Definition croots (C : cstate) (rs : list cword) : list cword :=
    c_accu C :: c_env C :: c_stack C ++ rs.

  (** Placement of logical words and blocks by an address map. *)
  Definition conc_word (μ : blk → Addr) (w : word) : cword :=
    match w with
    | WInt n => CInt n | WPtr b => CPtr (μ b) | WAtom t => CAtom t
    | WCode c => CCode c | WRet c => CRet c | WInfix b k => CInfix (μ b) k
    end.

  Definition conc_block (μ : blk → Addr) (bl : block) : cblock :=
    CBlock (blk_tag bl) (conc_word μ <$> blk_fields bl).

  Record conc (μ : blk → Addr) (σ : state) (C : cstate) : Prop := {
    conc_pc : c_pc C = st_pc σ;
    conc_stack : c_stack C = conc_word μ <$> st_stack σ;
    conc_accu : c_accu C = conc_word μ (st_accu σ);
    conc_env : c_env C = conc_word μ (st_env σ);
    conc_extra : c_extra C = st_extra σ;
    conc_heap_1 : ∀ b bl, st_heap σ !! b = Some bl → c_heap C !! μ b = Some (conc_block μ bl);
    conc_heap_2 : ∀ a cb, c_heap C !! a = Some cb → ∃ b, μ b = a ∧ is_Some (st_heap σ !! b);
    conc_inj : ∀ b1 b2, is_Some (st_heap σ !! b1) → is_Some (st_heap σ !! b2) →
               μ b1 = μ b2 → b1 = b2;
  }.

  (** Forwarding of pointers by the collector. *)
  Definition fwd (f : Addr → Addr) (w : cword) : cword :=
    match w with CPtr a => CPtr (f a) | CInfix a k => CInfix (f a) k | w => w end.

  Definition fwd_block (f : Addr → Addr) (cb : cblock) : cblock :=
    CBlock (cb_tag cb) (fwd f <$> cb_fields cb).

  (** The trusted model of a moving collection, with registered roots [rs]
      that become [rs']. An interior pointer keeps its block alive and is
      forwarded with it (OCaml's [Infix_tag] pointers: the collector moves
      the whole block and keeps the offset). *)
  Definition gc (C : cstate) (rs : list cword) (C' : cstate) (rs' : list cword) : Prop :=
    ∃ (live : gset Addr) (f : Addr → Addr),
      (∀ w a, w ∈ croots C rs → cword_addr w = Some a → a ∈ live) ∧
      (∀ a cb w a', a ∈ live → c_heap C !! a = Some cb → w ∈ cb_fields cb → cword_addr w = Some a' →
         a' ∈ live) ∧
      (∀ a1 a2, a1 ∈ live → a2 ∈ live → f a1 = f a2 → a1 = a2) ∧
      (∀ a cb, a ∈ live → c_heap C !! a = Some cb → c_heap C' !! f a = Some (fwd_block f cb)) ∧
      (∀ a' cb', c_heap C' !! a' = Some cb' →
         ∃ a, a ∈ live ∧ f a = a' ∧ is_Some (c_heap C !! a)) ∧
      c_pc C' = c_pc C ∧ c_stack C' = fwd f <$> c_stack C ∧
      c_accu C' = fwd f (c_accu C) ∧ c_env C' = fwd f (c_env C) ∧ c_extra C' = c_extra C ∧
      rs' = fwd f <$> rs.

  Lemma fwd_conc f μ w : fwd f (conc_word μ w) = conc_word (f ∘ μ) w.
  Proof. by case: w. Qed.

  Lemma fwd_conc_list f μ (ws : list word) : fwd f <$> (conc_word μ <$> ws) = conc_word (f ∘ μ) <$> ws.
  Proof. rw -list_fmap_compose. apply: list_fmap_ext => i w _ /=. exact: fwd_conc. Qed.

  Lemma croots_conc μ σ C lw :
    conc μ σ C → croots C (conc_word μ <$> lw) = conc_word μ <$> roots σ lw.
  Proof.
    case=> _ Hst Ha He _ _ _ _. by rw /croots /roots Hst Ha He fmap_cons fmap_cons fmap_app.
  Qed.

  Lemma ptr_conc μ w b (ws : list word) :
    w ∈ ws → word_blk w = Some b → conc_word μ w ∈ conc_word μ <$> ws ∧ cword_addr (conc_word μ w) = Some (μ b).
  Proof.
    move=> Hw Hb. split; first by apply: (list_elem_of_fmap_2 (conc_word μ)) Hw.
    by case: w Hw Hb => //= [b'|b' k] _ [->].
  Qed.

  (** ** The glue lemma *)
  Theorem gc_glue μ σ C lw C' rs' :
    conc μ σ C → wf_ptrs σ lw → gc C (conc_word μ <$> lw) C' rs' →
    ∃ (f : Addr → Addr) (R : gset blk),
      closed (st_heap σ) R ∧ (∀ w b, w ∈ roots σ lw → word_blk w = Some b → b ∈ R) ∧
      conc (f ∘ μ) (restrict R σ) C' ∧ rs' = conc_word (f ∘ μ) <$> lw.
  Proof.
    move=> HC [Hroots Hfields] [live [f [Hlroots [Hlclosed [Hfinj [Hmove [Hnew
      [Hpc [Hst [Ha [He [Hx Hrs]]]]]]]]]]]].
    set R : gset blk := filter (λ b, μ b ∈ live) (dom (st_heap σ)).
    have HR b : b ∈ R ↔ is_Some (st_heap σ !! b) ∧ μ b ∈ live.
    { rw /R elem_of_filter elem_of_dom. tauto. }
    exists f, R. split; [|split; [|split]].
    - move=> b bl w b' /HR [_ Hlive] Hb Hw Hb'. apply/HR. split.
      + exact: Hfields Hb _ _ Hw Hb'.
      + have [Hc1 Hc2] := ptr_conc μ _ _ _ Hw Hb'.
        exact: (Hlclosed _ _ _ _ Hlive (conc_heap_1 _ _ _ HC _ _ Hb) Hc1 Hc2).
    - move=> w b Hw Hb. apply/HR. split; first exact: Hroots Hw Hb.
      have [Hc1 Hc2] := ptr_conc μ _ _ _ Hw Hb.
      apply: Hlroots Hc2. by rw (croots_conc _ _ _ _ HC).
    - case: HC => HCpc HCst HCa HCe HCx HCh1 HCh2 HCinj. split=> /=.
      + by rw Hpc.
      + by rw Hst HCst fwd_conc_list.
      + by rw Ha HCa fwd_conc.
      + by rw He HCe fwd_conc.
      + by rw Hx.
      + move=> b bl /map_lookup_filter_Some [Hb /HR [_ Hlive]].
        rw (Hmove _ _ Hlive (HCh1 _ _ Hb)) /fwd_block /conc_block /=.
        by rw fwd_conc_list.
      + move=> a' cb' /Hnew [a [Hlive [<- [cb Ha']]]].
        case: (HCh2 _ _ Ha') => b [Eb Hb]. subst a. exists b. split=> //.
        case: Hb => bl Hb. exists bl. apply/map_lookup_filter_Some. split=> //. apply/HR. split; [by exists bl|done].
      + move=> b1 b2 [bl1 /map_lookup_filter_Some [Hb1 /HR [_ Hl1]]]
                     [bl2 /map_lookup_filter_Some [Hb2 /HR [_ Hl2]]] /= E.
        apply: HCinj; [by exists bl1|by exists bl2|]. exact: Hfinj.
    - by rw Hrs fwd_conc_list.
  Qed.

  (** The collected state is well formed again, so collections compose. *)
  Lemma wf_ptrs_restrict σ lw R :
    closed (st_heap σ) R → (∀ w b, w ∈ roots σ lw → word_blk w = Some b → b ∈ R) → wf_ptrs σ lw →
    wf_ptrs (restrict R σ) lw.
  Proof.
    move=> HR Hroots [Hr Hf]. split.
    - move=> w b Hw Hb. case: (Hr _ _ Hw Hb) => bl Hbl. exists bl. apply/map_lookup_filter_Some.
      split=> //. exact: Hroots Hw Hb.
    - move=> b bl /map_lookup_filter_Some [Hb HbR] w b' Hw Hb'.
      case: (Hf _ _ Hb _ _ Hw Hb') => bl' Hbl'. exists bl'. apply/map_lookup_filter_Some.
      split=> //. exact: HR HbR Hb Hw Hb'.
  Qed.

  (** With the representation relation: after a collection, the memory is
      the placement of a logical state that represents the same L2 state,
      with the same registers and stack, and a smaller heap; the rooted
      words represent the same values. *)
  Theorem gc_glue_repr acc_pc fw m μ σ C lw C' rs' s :
    conc μ σ C → wf_ptrs σ lw → gc C (conc_word μ <$> lw) C' rs' →
    repr_state acc_pc fw m σ s →
    ∃ (μ' : blk → Addr) σ' m',
      conc μ' σ' C' ∧ rs' = conc_word μ' <$> lw ∧ wf_ptrs σ' lw ∧
      st_pc σ' = st_pc σ ∧ st_stack σ' = st_stack σ ∧ st_accu σ' = st_accu σ ∧
      st_env σ' = st_env σ ∧ st_extra σ' = st_extra σ ∧ st_heap σ' ⊆ st_heap σ ∧
      m' ⊆ m ∧ repr_state acc_pc fw m' σ' s ∧
      (∀ v w, w ∈ lw → repr_val acc_pc fw m (st_heap σ) v w →
              repr_val acc_pc fw m' (st_heap σ') v w).
  Proof.
    move=> HC Hwf Hgc Hr.
    case: (gc_glue _ _ _ _ _ _ HC Hwf Hgc) => f [R [HR [Hroots [HC' Hrs]]]].
    exists (f ∘ μ), (restrict R σ), (restrict_locs R m). do 2 (split; first done).
    split; first exact: wf_ptrs_restrict.
    do 5 (split; first done). split; first exact: restrict_subseteq.
    split; first exact: restrict_locs_subseteq.
    split; first exact: repr_state_restrict Hroots Hr.
    move=> v w Hw. apply: repr_val_restrict => // b ?. apply: (Hroots w) => //.
    by right; right; apply/elem_of_app; right.
  Qed.

  (** [conc] depends on the address map only on the blocks of the heap. *)
  Lemma conc_ext μ1 μ2 σ C lw :
    wf_ptrs σ lw → (∀ b, is_Some (st_heap σ !! b) → μ1 b = μ2 b) →
    conc μ1 σ C → conc μ2 σ C ∧ conc_word μ1 <$> lw = conc_word μ2 <$> lw.
  Proof.
    move=> [Hr Hf] Hμ [Hpc Hst Ha He Hx Hh1 Hh2 Hinj].
    have Hw1 w : (∀ b, word_blk w = Some b → is_Some (st_heap σ !! b)) →
                 conc_word μ1 w = conc_word μ2 w.
    { case: w => //= b; [|move=> k]; move=> Hb; rw Hμ //; exact: Hb. }
    have Hw ws : ptrs_in (st_heap σ) ws → conc_word μ1 <$> ws = conc_word μ2 <$> ws.
    { move=> Hws. apply: list_fmap_ext => i w Hi. apply: Hw1 => b Hb.
      apply: (Hws w) => //. exact: list_elem_of_lookup_2 Hi. }
    have Hroot ws : (∀ w, w ∈ ws → w ∈ roots σ lw) → ptrs_in (st_heap σ) ws.
    { move=> Hin w b Hw0 Hb. apply: (Hr w) => //. exact: Hin. }
    split; last first.
    { apply: Hw. apply: Hroot => w Hw'. by right; right; apply/elem_of_app; right. }
    split=> //.
    - rw Hst. apply: Hw. apply: Hroot => w Hw'. by right; right; apply/elem_of_app; left.
    - rw Ha. apply: Hw1 => b Hb. apply: (Hr (st_accu σ)) => //. rw /roots. by left.
    - rw He. apply: Hw1 => b Hb. apply: (Hr (st_env σ)) => //. rw /roots. by right; left.
    - move=> b bl Hb. rw -Hμ; last by exists bl.
      rw (Hh1 _ _ Hb) /conc_block (Hw _ (Hf _ _ Hb)) //.
    - move=> a cb /Hh2 [b [<- Hb]]. exists b. split=> //. by rw Hμ.
    - move=> b1 b2 Hb1 Hb2. rw -Hμ // -Hμ //. exact: Hinj.
  Qed.
End concrete.

Arguments cstate : clear implicits.
Arguments cword : clear implicits.

(** ** The address map of a [vmlay] *)

(** The address map that places the blocks of [h] at [μ]. *)
Definition addr_map {Addr} (μ : blk → Addr) (h : gmap blk block) : gmap blk Addr :=
  map_imap (λ b _, Some (μ b)) h.

Lemma addr_map_lookup {Addr} `{Inhabited Addr} (μ : blk → Addr) h b :
  is_Some (h !! b) → addr_map μ h !!! b = μ b.
Proof.
  case=> bl Hb. apply: lookup_total_correct. by rw /addr_map map_lookup_imap Hb.
Qed.

Lemma addr_map_dom {Addr} (μ : blk → Addr) h : dom (addr_map μ h) = dom h.
Proof.
  apply/set_eq => b. rw !elem_of_dom /addr_map map_lookup_imap.
  by case: (h !! b) => [bl|] /=; split=> -[].
Qed.

(** The glue lemma for the layouts of Types.v: a collection at an
    allocation point, starting from the memory that layout [L] describes,
    produces the memory that [vmlay_set_addr L A] describes, for an address
    map [A] whose domain is the (collected) heap. *)
Theorem gc_glue_vmlay acc_pc fw m (L : TypesBlock.vmlay) σ C lw C' rs' s :
  conc (TypesBlock.addr_of L) σ C → wf_ptrs σ lw →
  gc C (conc_word (TypesBlock.addr_of L) <$> lw) C' rs' →
  repr_state acc_pc fw m σ s →
  ∃ A σ' m',
    let L' := TypesBlock.vmlay_set_addr L A in
    conc (TypesBlock.addr_of L') σ' C' ∧ rs' = conc_word (TypesBlock.addr_of L') <$> lw ∧
    dom A = dom (st_heap σ') ∧ wf_ptrs σ' lw ∧
    st_pc σ' = st_pc σ ∧ st_stack σ' = st_stack σ ∧ st_accu σ' = st_accu σ ∧
    st_env σ' = st_env σ ∧ st_extra σ' = st_extra σ ∧ st_heap σ' ⊆ st_heap σ ∧
    m' ⊆ m ∧ repr_state acc_pc fw m' σ' s ∧
    (∀ v w, w ∈ lw → repr_val acc_pc fw m (st_heap σ) v w →
            repr_val acc_pc fw m' (st_heap σ') v w).
Proof.
  move=> HC Hwf Hgc Hr.
  case: (gc_glue_repr _ _ _ _ _ _ _ _ _ _ HC Hwf Hgc Hr)
    => μ' [σ' [m' [HC' [Hrs [Hwf' Hrest]]]]].
  exists (addr_map μ' (st_heap σ')), σ', m' => /=.
  have [HC'' Hlw] := conc_ext μ' (TypesBlock.addr_of (TypesBlock.vmlay_set_addr L (addr_map μ' (st_heap σ'))))
                       σ' C' lw Hwf' (λ b Hb, eq_sym (addr_map_lookup μ' _ b Hb)) HC'.
  split; first done. split; first by rw Hrs.
  split; first exact: addr_map_dom. by split.
Qed.
