(** * Representation of abstract states (L2) by memory-level states (L3)

    [repr_state σ s]: the L3 state [σ] (Repr/Model.v: logical blocks, words)
    represents the L2 state [s] (Machine/Machine.v: abstract values).

    - Values ([repr_val h v w]): [Vint i] is [WInt (imm_of_int i)], the
      word read signed ([Long_val]: L3's [WInt n] is the word [2n + 1]);
      a [Vblock t []] is the
      static atom [WAtom t] (MAKEBLOCK 0); a [Vblock t fs] is a pointer to a
      heap block of tag [t] whose fields represent [fs]; a [Vclos cp info env]
      (accumulators included) is a pointer to a block
      [Closure_tag | WCode c | WInt info' | env...] with [c] representing
      [cp], where [info'] is the signed reading of the immediate
      [int_of_imm info] that L2 reads in field 1 ([info'] is [info] in the
      range of [Long_val], e.g. the [Val_int(2)] of every closure);
      a [Vforeign k] is the word [fw k] of the foreign table [fw], kept by the
      OCaml side (the VM never inspects it, so its block, if any, is not
      described, except that it is not a closure: [fgn_ok]); a bytecode wrapper [Vcode cp] is, as built by
      MAKESWITCHBLOCK ([Rocq_alloc_small(accu, 1, Abstract_tag);
      Code_val(accu) = typlbl]), a pointer to a block
      [Abstract_tag | WCode c] with [c] representing [cp]; a return address
      [Vretaddr cp] copied from the stack into a block is the stack word
      itself, [WRet c]; the saved count [Vextra n] of a frame copied into
      a block is, as the stack item [SExtra n], the word [WInt n]; a pointer [Vinfix cps env i] to the function
      [i] of a block of mutually recursive closures (CLOSUREREC) is [ptr_word b (3i)]
      (a pointer to field [3i] of the block [b], [WPtr b] for [i = 0]), where
      the block is [Closure_tag | rec_funs cs | env...] with [cs]
      representing [cps]; a type vector [Vcodes cps] is a pointer to a
      block [Abstract_tag | WCode c ...].
    - Code pointers ([repr_cp]): [Cpos p] is [p]; the static [accumulate]
      code, which L3 does not distinguish, is a fixed position [acc_pc] of
      the bytecode holding ACCUMULATE (hypothesis of Refine/Sim.v).
    - Stack: word by word; a return address [SRetAddr cp] is [WRet c]; the
      saved count of extra arguments [SExtra n] of a frame is [WInt n]
      (Machine/Values.v).
    - [rocq_extra_args]: [Z.of_nat].
    - Cofixpoint accumulators ([Vref l], a cell of the store of L2): a
      pointer to the heap block
      [Closure_tag | accumulate | Val_int(2) | atom | args...], exactly the
      layout of the VM (vmbytegen.ml:66-98). The relation is indexed by a
      location map [m : locmap], a partial injective map from the
      locations of the L2 store to the blocks of the L3 heap ([RRef]);
      what the block holds is stated once for all the cells, by the store
      invariant [store_inv], and not in [repr_val]: a cell may point back
      to itself (CLOSURECOFIX ties the cycle, SETFIELD writes a memoised
      value that may contain the cell). The blocks of the cells are the
      only blocks the VM mutates: every other rule of [repr_val] reads a
      block that is not a cell ([not_cell]), so that a write into a cell
      ([repr_val_heap]) changes no represented value. The map grows when a
      cell is allocated ([repr_val_locs]) and shrinks when a collection
      removes the block of a dead cell (Repr/GC.v).

    L2's ACCUMULATE decides whether the accumulator it builds is a cell
    of the store or an immutable closure ([Values.alloc_accu], a deviation
    from the C code). It is justified here: at L3 both are the same heap
    block, and the refinement chooses to extend the location map or not
    ([alloc_accu_repr]).

    The relation mentions logical block identities only, never addresses:
    it does not depend on the address map [vl_addr] of a [vmlay]
    (Repr/Types.v), so it is unchanged when an allocation replaces the
    layout [L] by [vmlay_set_addr L A]. That a moving collection is such a
    replacement (plus the removal of dead blocks, which [repr_state] does not
    see either) is the glue lemma of Repr/GC.v. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Values.
From VMC.Machine Require Machine.
From VMC.Util Require Import StdppLists.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model ParrayWords.
Local Open Scope Z_scope.

Module M := VMC.Machine.Machine.
Coercion M.cwords : M.code >-> list.

(** Silences the warning on the nested inductive [repr_val]. *)
Scheme All for Forall2.

(** The location map: the heap block of each live cell of the L2 store. *)
Definition locmap : Type := gmap nat blk.

(** The block [b] is not the block of a cell. *)
Definition not_cell (m : locmap) (b : blk) : Prop := ∀ l, m !! l ≠ Some b.

Lemma not_cell_empty b : not_cell ∅ b.
Proof. move=> l. by rw lookup_empty. Qed.

(** A smaller location map has fewer cells. *)
Lemma not_cell_sub (m m' : locmap) b : m' ⊆ m → not_cell m b → not_cell m' b.
Proof. move=> Hs Hn l Hl. apply: (Hn l). exact: lookup_weaken Hl Hs. Qed.

(** The empty location map: the L2 store has no cell (the runs that build
    no cofixpoint; Main/ works there, see Main/World0.v). *)
Definition no_cells : locmap := ∅.

Section repr.
  Context (acc_pc : Z) (fw : nat → word).

  Definition repr_cp (cp : codeptr) (c : Z) : Prop :=
    match cp with Cpos p => c = p | Caccumulate => c = acc_pc end.

  (** The word of a foreign value: an immediate, or a pointer to a block of
      the heap that is not a closure (OCaml data such as the names of the
      atoms). GRABREC reads the tag of its recursive argument ([Is_accu]),
      which on a foreign value must not find [Closure_tag], since L2 treats
      a foreign value as no accumulator. *)
  Definition fgn_ok (m : locmap) (h : gmap blk block) (w : word) : Prop :=
    match w with
    | WPtr b => (∃ bl, h !! b = Some bl ∧ bl.(blk_tag) ≠ Closure_tag) ∧ not_cell m b
    | WInfix _ _ => False
    | _ => True
    end.

  Lemma fgn_ok_weaken m h h' w : h ⊆ h' → fgn_ok m h w → fgn_ok m h' w.
  Proof.
    move=> Hs. case: w => //= b [[bl [Hb Ht]] Hn]. split=> //. exists bl. split=> //.
    exact: lookup_weaken Hb Hs.
  Qed.

  Inductive repr_val (m : locmap) (h : gmap blk block) : value → word → Prop :=
  | RInt i : repr_val m h (Vint i) (WInt (imm_of_int i))
  | RAtom t : repr_val m h (Vblock t []) (WAtom t)
  | RBlock t fs b ws :
      h !! b = Some (Block t ws) → t < parray_tag → Forall2 (repr_val m h) fs ws → not_cell m b →
      repr_val m h (Vblock t fs) (WPtr b)
  | RClos cp info env b c ws :
      h !! b = Some (Block Closure_tag (WCode c :: WInt (imm_of_int (int_of_imm info)) :: ws)) →
      repr_cp cp c → Forall2 (repr_val m h) env ws → not_cell m b →
      repr_val m h (Vclos cp info env) (WPtr b)
  | RForeign k : fgn_ok m h (fw k) → repr_val m h (Vforeign k) (fw k)
  | RCode cp b c :
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c → not_cell m b →
      repr_val m h (Vcode cp) (WPtr b)
  | RRetaddr cp c : repr_cp cp c → repr_val m h (Vretaddr cp) (WRet c)
  | RInfix cps env i b cs ws :
      h !! b = Some (Block Closure_tag (rec_funs cs ++ ws)) →
      Forall2 repr_cp cps cs → Forall2 (repr_val m h) env ws → (i < length cps)%nat →
      Z.of_nat (length cps) < 2 ^ 31 →
      not_cell m b →
      repr_val m h (Vinfix cps env i) (ptr_word b (3 * Z.of_nat i))
  | RCodes cps b cs :
      h !! b = Some (Block abstract_tag (WCode <$> cs)) → Forall2 repr_cp cps cs →
      not_cell m b →
      repr_val m h (Vcodes cps) (WPtr b)
  (* A cofixpoint accumulator: the block of its cell. Its contents are
     given by [store_inv] below. *)
  | RRef l b : m !! l = Some b → repr_val m h (Vref l) (WPtr b)
  (* The saved count of a frame copied into a block (MAKESWITCHBLOCK): the
     word [Val_long(n)] of the stack item [SExtra n]. *)
  | RExtra n : repr_val m h (Vextra n) (WInt (Z.of_nat n))
  (* An array handle, OCaml's (Repr/ModelParray.v): its default, then
     its elements. *)
  | RArray es d b ws wd :
      h !! b = Some (Block parray_tag (wd :: ws)) → Forall2 (repr_val m h) es ws →
      repr_val m h d wd → not_cell m b →
      repr_val m h (Varray es d) (WPtr b)
  (* The OCaml closure of an operation on arrays. *)
  | RCamlprim op b :
      h !! b = Some (Block camlprim_tag [WInt (Z.of_nat (arr_index op))]) → not_cell m b →
      repr_val m h (Vcamlprim op) (WPtr b).

  (** An immediate built from a word in the range of [Long_val]
      ([Val_long n], e.g. a constant of the code). *)
  Lemma repr_val_imm m h n : - 2 ^ 62 ≤ n ≤ 2 ^ 62 - 1 → repr_val m h (Vint (int_of_imm n)) (WInt n).
  Proof. move=> H. rw -{2}(imm_of_intK n H). constructor. Qed.

  (** A closure whose info word is in the range of [Long_val] (e.g. the
      [Val_int(2)] of every closure the handlers build). *)
  Lemma repr_clos m h cp info env b c ws :
    h !! b = Some (Block Closure_tag (WCode c :: WInt info :: ws)) →
    tagged_min ≤ info ≤ tagged_max →
    repr_cp cp c → Forall2 (repr_val m h) env ws → not_cell m b →
    repr_val m h (Vclos cp info env) (WPtr b).
  Proof.
    move=> Hb Hi. rw -(imm_of_intK info) in Hb; first by move: Hi; rw /tagged_min /tagged_max.
    exact: RClos.
  Qed.

  (** An immediate counting something ([Val_long] of a [nat]). *)
  Lemma repr_val_nat m h n : Z.of_nat n ≤ 2 ^ 62 - 1 →
    repr_val m h (Vint (int_of_nat n)) (WInt (Z.of_nat n)).
  Proof. move=> H. rw -[X in WInt X](imm_of_int_nat n H). constructor. Qed.

  (** Induction principle with the induction hypothesis on the fields. *)
  Section ind.
    Context (m : locmap) (h : gmap blk block) (P : value → word → Prop).
    Hypothesis HInt : ∀ i, P (Vint i) (WInt (imm_of_int i)).
    Hypothesis HAtom : ∀ t, P (Vblock t []) (WAtom t).
    Hypothesis HBlock : ∀ t fs b ws,
      h !! b = Some (Block t ws) → t < parray_tag → Forall2 (repr_val m h) fs ws → Forall2 P fs ws →
      not_cell m b → P (Vblock t fs) (WPtr b).
    Hypothesis HClos : ∀ cp info env b c ws,
      h !! b = Some (Block Closure_tag (WCode c :: WInt (imm_of_int (int_of_imm info)) :: ws)) →
      repr_cp cp c → Forall2 (repr_val m h) env ws → Forall2 P env ws →
      not_cell m b → P (Vclos cp info env) (WPtr b).
    Hypothesis HForeign : ∀ k, fgn_ok m h (fw k) → P (Vforeign k) (fw k).
    Hypothesis HCode : ∀ cp b c,
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c → not_cell m b →
      P (Vcode cp) (WPtr b).
    Hypothesis HRetaddr : ∀ cp c, repr_cp cp c → P (Vretaddr cp) (WRet c).
    Hypothesis HInfix : ∀ cps env i b cs ws,
      h !! b = Some (Block Closure_tag (rec_funs cs ++ ws)) →
      Forall2 repr_cp cps cs → Forall2 (repr_val m h) env ws → Forall2 P env ws → (i < length cps)%nat →
      Z.of_nat (length cps) < 2 ^ 31 →
      not_cell m b → P (Vinfix cps env i) (ptr_word b (3 * Z.of_nat i)).
    Hypothesis HCodes : ∀ cps b cs,
      h !! b = Some (Block abstract_tag (WCode <$> cs)) → Forall2 repr_cp cps cs →
      not_cell m b → P (Vcodes cps) (WPtr b).
    Hypothesis HRef : ∀ l b, m !! l = Some b → P (Vref l) (WPtr b).
    Hypothesis HExtra : ∀ n, P (Vextra n) (WInt (Z.of_nat n)).
    Hypothesis HArray : ∀ es d b ws wd,
      h !! b = Some (Block parray_tag (wd :: ws)) → Forall2 (repr_val m h) es ws → Forall2 P es ws →
      repr_val m h d wd → P d wd → not_cell m b → P (Varray es d) (WPtr b).
    Hypothesis HCamlprim : ∀ op b,
      h !! b = Some (Block camlprim_tag [WInt (Z.of_nat (arr_index op))]) → not_cell m b →
      P (Vcamlprim op) (WPtr b).

    Fixpoint repr_val_ind' v w (H : repr_val m h v w) {struct H} : P v w :=
      let fix go vs ws (H : Forall2 (repr_val m h) vs ws) : Forall2 P vs ws :=
        match H with
        | List.Forall2_nil _ => List.Forall2_nil _
        | List.Forall2_cons _ _ Hx Hl =>
            List.Forall2_cons _ _ (repr_val_ind' _ _ Hx) (go _ _ Hl)
        end in
      match H with
      | RInt _ _ n => HInt n
      | RAtom _ _ t => HAtom t
      | RBlock _ _ t fs b ws Hb Ht Hfs Hn => HBlock t fs b ws Hb Ht Hfs (go _ _ Hfs) Hn
      | RClos _ _ cp info env b c ws Hb Hc Hfs Hn =>
          HClos cp info env b c ws Hb Hc Hfs (go _ _ Hfs) Hn
      | RForeign _ _ k Hk => HForeign k Hk
      | RCode _ _ cp b c Hb Hc Hn => HCode cp b c Hb Hc Hn
      | RRetaddr _ _ cp c Hc => HRetaddr cp c Hc
      | RInfix _ _ cps env i b cs ws Hb Hc Hfs Hi Hl Hn =>
          HInfix cps env i b cs ws Hb Hc Hfs (go _ _ Hfs) Hi Hl Hn
      | RCodes _ _ cps b cs Hb Hc Hn => HCodes cps b cs Hb Hc Hn
      | RRef _ _ l b Hl => HRef l b Hl
      | RExtra _ _ n => HExtra n
      | RArray _ _ es d b ws wd Hb Hes Hd Hn =>
          HArray es d b ws wd Hb Hes (go _ _ Hes) Hd (repr_val_ind' _ _ Hd) Hn
      | RCamlprim _ _ op b Hb Hn => HCamlprim op b Hb Hn
      end.
  End ind.

  (** ** Changing the heap and the location map *)

  (** The values represented in [h] are represented in every heap that has
      the same blocks outside the cells: a larger heap (allocation), and a
      heap where a cell was written (SETFIELD, CLOSURECOFIX). *)
  Lemma repr_val_heap m h h' v w :
    (∀ b bl, not_cell m b → h !! b = Some bl → h' !! b = Some bl) →
    repr_val m h v w → repr_val m h' v w.
  Proof.
    move=> Hsub H. elim/repr_val_ind': H.
    - by constructor.
    - by constructor.
    - move=> t fs b ws Hb Ht _ IH Hn. apply: RBlock => //. exact: Hsub.
    - move=> cp info env b c ws Hb Hc _ IH Hn. apply: RClos => //. exact: Hsub.
    - move=> k Hk. constructor. move: Hk. case: (fw k) => //= b [[bl [Hb Ht]] Hn].
      split=> //. exists bl. split=> //. exact: Hsub.
    - move=> cp b c Hb Hc Hn. apply: RCode => //. exact: Hsub.
    - by constructor.
    - move=> cps env i b cs ws Hb Hc _ IH Hi Hl Hn. apply: RInfix => //. exact: Hsub.
    - move=> cps b cs Hb Hc Hn. apply: RCodes => //. exact: Hsub.
    - move=> l b Hl. exact: RRef.
    - by constructor.
    - move=> es d b ws wd Hb _ IH _ IHd Hn. apply: RArray => //. exact: Hsub.
    - move=> op b Hb Hn. apply: RCamlprim => //. exact: Hsub.
  Qed.

  (** A larger heap (e.g. after an allocation) represents the same values. *)
  Lemma repr_val_weaken m h h' v w : h ⊆ h' → repr_val m h v w → repr_val m h' v w.
  Proof. move=> Hsub. apply: repr_val_heap => b bl _ Hb. exact: lookup_weaken Hb Hsub. Qed.

  (** A larger location map represents the same values, when the blocks of
      the new cells are not blocks of [h] (they are fresh). *)
  Lemma repr_val_locs m m' h v w :
    m ⊆ m' → (∀ l b, m' !! l = Some b → m !! l = None → h !! b = None) →
    repr_val m h v w → repr_val m' h v w.
  Proof.
    move=> Hm Hnew.
    have Hnc b bl : h !! b = Some bl → not_cell m b → not_cell m' b.
    { move=> Hb Hn l Hl. destruct (m !! l) as [b'|] eqn:E.
      - have E' : m' !! l = Some b' by eapply lookup_weaken; eassumption.
        move: E'. rw Hl => -[?]; subst b'. exact: Hn E.
      - have := Hnew _ _ Hl E. by rw Hb. }
    move=> H. elim/repr_val_ind': H.
    - by constructor.
    - by constructor.
    - move=> t fs b ws Hb Ht _ IH Hn. apply: RBlock => //. exact: Hnc Hb Hn.
    - move=> cp info env b c ws Hb Hc _ IH Hn. apply: RClos => //. exact: Hnc Hb Hn.
    - move=> k Hk. constructor. move: Hk. case: (fw k) => //= b [[bl [Hb Ht]] Hn].
      split; first by exists bl. exact: Hnc Hb Hn.
    - move=> cp b c Hb Hc Hn. apply: RCode => //. exact: Hnc Hb Hn.
    - by constructor.
    - move=> cps env i b cs ws Hb Hc _ IH Hi Hl Hn. apply: RInfix => //. exact: Hnc Hb Hn.
    - move=> cps b cs Hb Hc Hn. apply: RCodes => //. exact: Hnc Hb Hn.
    - move=> l b Hl. apply: RRef. exact: lookup_weaken Hl Hm.
    - by constructor.
    - move=> es d b ws wd Hb _ IH _ IHd Hn. apply: RArray => //. exact: Hnc Hb Hn.
    - move=> op b Hb Hn. apply: RCamlprim => //. exact: Hnc Hb Hn.
  Qed.

  Lemma repr_vals_heap m h h' vs ws :
    (∀ b bl, not_cell m b → h !! b = Some bl → h' !! b = Some bl) →
    Forall2 (repr_val m h) vs ws → Forall2 (repr_val m h') vs ws.
  Proof. move=> Hsub H. eapply Forall2_impl; first exact H. move=> v w. exact: repr_val_heap. Qed.

  Lemma repr_vals_locs m m' h vs ws :
    m ⊆ m' → (∀ l b, m' !! l = Some b → m !! l = None → h !! b = None) →
    Forall2 (repr_val m h) vs ws → Forall2 (repr_val m' h) vs ws.
  Proof. move=> Hm Hn H. eapply Forall2_impl; first exact H. move=> v w. exact: repr_val_locs. Qed.

  Lemma repr_vals_weaken m h h' vs ws :
    h ⊆ h' → Forall2 (repr_val m h) vs ws → Forall2 (repr_val m h') vs ws.
  Proof. move=> Hsub H. eapply Forall2_impl; first exact H. move=> v w. exact: repr_val_weaken. Qed.

  (** Stack words. *)
  Definition repr_item (m : locmap) (h : gmap blk block) (i : stack_item) (w : word) : Prop :=
    match i, w with
    | SVal v, w => repr_val m h v w
    | SRetAddr cp, WRet c => repr_cp cp c
    | SRetAddr _, _ => False
    | SExtra n, WInt x => x = Z.of_nat n
    | SExtra _, _ => False
    end.

  Lemma repr_item_heap m h h' i w :
    (∀ b bl, not_cell m b → h !! b = Some bl → h' !! b = Some bl) →
    repr_item m h i w → repr_item m h' i w.
  Proof. case: i => [v|cp|n] //= Hsub. exact: repr_val_heap. Qed.

  Lemma repr_item_weaken m h h' i w : h ⊆ h' → repr_item m h i w → repr_item m h' i w.
  Proof. case: i => [v|cp|n] //= Hsub. exact: repr_val_weaken. Qed.

  Lemma repr_item_locs m m' h i w :
    m ⊆ m' → (∀ l b, m' !! l = Some b → m !! l = None → h !! b = None) →
    repr_item m h i w → repr_item m' h i w.
  Proof. case: i => [v|cp|n] //= Hm Hn. exact: repr_val_locs. Qed.

  Lemma repr_item_tr m h m' h' (C : word → Prop) :
    (∀ v u, C u → repr_val m h v u → repr_val m' h' v u) →
    ∀ i u, C u → repr_item m h i u → repr_item m' h' i u.
  Proof. move=> F [v|cp|n] u Hu //=. exact: F. Qed.

  Lemma repr_stack_weaken m h h' sp ws :
    h ⊆ h' → Forall2 (repr_item m h) sp ws → Forall2 (repr_item m h') sp ws.
  Proof. move=> Hsub H. eapply Forall2_impl; first exact H. move=> i w. exact: repr_item_weaken. Qed.

  Lemma repr_stack_vals m h vs ws :
    Forall2 (repr_item m h) (map SVal vs) ws ↔ Forall2 (repr_val m h) vs ws.
  Proof.
    elim: vs ws => [|v vs IH] [|w ws] /=; split=> H; inversion H; subst; constructor => //.
    all: by apply/IH.
  Qed.

  (** ** The store

      [store_inv m h st]: the location map is injective, and the block of
      each cell it maps is the accumulator of the cell,
      [Closure_tag | accumulate | Val_int(2) | atom | args...], whose atom
      and arguments represent those of the cell in the store [st] of L2.
      The cells outside the map (not allocated at L3: none in a run; or
      dead and collected) are not constrained. The atom is any value: for
      a cofixpoint, the block [[Cfx_t | fcofix]] or
      [[Cfxe_t | fcofix | result]] (vmbytegen.ml:66-98), a [Vblock] with
      the tag [atom_cofix_tag] or [atom_cofixevaluated_tag]. *)
  Record store_inv (m : locmap) (h : gmap blk block) (st : store) : Prop := {
    si_inj : ∀ l1 l2 b, m !! l1 = Some b → m !! l2 = Some b → l1 = l2;
    si_cell : ∀ l b, m !! l = Some b →
      ∃ c wa ws, nth_error st l = Some c ∧
        h !! b = Some (Block Closure_tag (WCode acc_pc :: WInt closure_info :: wa :: ws)) ∧
        repr_val m h (cell_atom c) wa ∧ Forall2 (repr_val m h) (cell_args c) ws;
  }.

  Lemma store_inv_empty h st : store_inv ∅ h st.
  Proof. split=> [l1 l2 b|l b]; by rw lookup_empty. Qed.

  (** The block of a cell is in the heap: a fresh block is not a cell. *)
  Lemma store_inv_fresh m h st b : store_inv m h st → h !! b = None → not_cell m b.
  Proof. move=> [_ Hc] Hb l Hl. case: (Hc _ _ Hl) => c [wa [ws [_ [Hb' _]]]]. by rw Hb in Hb'. Qed.

  (** The cells of the map are cells of the store. *)
  Lemma store_inv_lt m h st l b : store_inv m h st → m !! l = Some b → (l < length st)%nat.
  Proof.
    move=> [_ Hc] Hl. case: (Hc _ _ Hl) => c [wa [ws [Hn _]]].
    apply/nth_error_Some. by rw Hn.
  Qed.

  (** A larger heap (allocation of a block that is not a cell). *)
  Lemma store_inv_weaken m h h' st : h ⊆ h' → store_inv m h st → store_inv m h' st.
  Proof.
    move=> Hsub [Hi Hc]. split=> // l b Hl.
    case: (Hc _ _ Hl) => c [wa [ws [Hn [Hb [Ha Hws]]]]]. exists c, wa, ws.
    split=> //. split; first exact: lookup_weaken Hb Hsub.
    split; [exact: repr_val_weaken Ha|exact: repr_vals_weaken Hws].
  Qed.

  (** ** States *)

  Record repr_state (m : locmap) (σ : state) (s : M.state) : Prop := {
    rs_pc : repr_cp (M.st_pc s) (st_pc σ);
    rs_stack : Forall2 (repr_item m (st_heap σ)) (M.st_sp s) (st_stack σ);
    rs_accu : repr_val m (st_heap σ) (M.st_accu s) (st_accu σ);
    rs_env : repr_val m (st_heap σ) (M.st_env s) (st_env σ);
    rs_extra : st_extra σ = Z.of_nat (M.st_extra s);
    rs_store : store_inv m (st_heap σ) (M.st_store s);
  }.

  (** The heap may grow (allocation) without changing what is represented. *)
  Lemma repr_state_weaken m σ s h' :
    st_heap σ ⊆ h' → repr_state m σ s →
    repr_state m (St (st_pc σ) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) h') s.
  Proof.
    move=> Hsub [Hpc Hst Ha He Hx Hs]. split=> //=.
    - exact: repr_stack_weaken Hst.
    - exact: repr_val_weaken Ha.
    - exact: repr_val_weaken He.
    - exact: store_inv_weaken Hs.
  Qed.

  (** [m'] and [h'] represent every value that [m] and [h] do: what a
      handler step keeps (allocations, writes into cells, new cells). A
      collection keeps the values of its roots only (Repr/GC.v). *)
  Definition repr_ext (m : locmap) (h : gmap blk block) (m' : locmap) (h' : gmap blk block)
      : Prop :=
    ∀ v w, repr_val m h v w → repr_val m' h' v w.

  Lemma repr_ext_refl m h : repr_ext m h m h.
  Proof. by move=> v w. Qed.

  Lemma repr_ext_trans m1 h1 m2 h2 m3 h3 :
    repr_ext m1 h1 m2 h2 → repr_ext m2 h2 m3 h3 → repr_ext m1 h1 m3 h3.
  Proof. move=> H1 H2 v w Hv. exact: H2 (H1 _ _ Hv). Qed.

  Lemma repr_ext_weaken m h h' : h ⊆ h' → repr_ext m h m h'.
  Proof. move=> Hsub v w. exact: repr_val_weaken. Qed.

  Lemma repr_ext_item m h m' h' i w :
    repr_ext m h m' h' → repr_item m h i w → repr_item m' h' i w.
  Proof. move=> He. case: i => [v|cp|n] //=. exact: He. Qed.

  Lemma repr_ext_vals m h m' h' vs ws :
    repr_ext m h m' h' → Forall2 (repr_val m h) vs ws → Forall2 (repr_val m' h') vs ws.
  Proof. move=> He H. eapply Forall2_impl; first exact H. exact: He. Qed.

  Lemma repr_ext_stack m h m' h' sp ws :
    repr_ext m h m' h' → Forall2 (repr_item m h) sp ws → Forall2 (repr_item m' h') sp ws.
  Proof. move=> He H. eapply Forall2_impl; first exact H. move=> i w. exact: repr_ext_item. Qed.

  (** ** Reading and writing the cells *)

  (** The words of the accumulator block of a cell, or of an immutable
      closure ([closure_words], Values.v): what ACCUMULATE copies. *)
  Lemma closure_words_repr m h st v b cp info fs :
    store_inv m h st → repr_val m h v (WPtr b) → closure_words st v = Some (cp, info, fs) →
    ∃ c ws, h !! b = Some (Block Closure_tag (WCode c :: WInt (imm_of_int (int_of_imm info)) :: ws)) ∧
            repr_cp cp c ∧ Forall2 (repr_val m h) fs ws.
  Proof.
    move=> Hs Hv. inversion Hv; subst => //=.
    - move=> [<- <- <-]. by eexists _, _.
    - have [c [wa [ws [-> [Hb [Ha Hws]]]]]] := si_cell _ _ _ Hs _ _ ltac:(eassumption).
      move=> [<- <- <-]. exists acc_pc, (wa :: ws). split=> //. split=> //. by constructor.
  Qed.

  (** The arguments of an accumulator ([accu_args], Values.v) are the
      fields from 3 of its block. *)
  Lemma accu_args_repr m h st v b bl args :
    store_inv m h st → repr_val m h v (WPtr b) → h !! b = Some bl → accu_args st v = Some args →
    Forall2 (repr_val m h) args (drop 3 (blk_fields bl)).
  Proof.
    move=> Hs Hv Hb. inversion Hv; subst => //=.
    - match goal with H : h !! b = Some (Block Closure_tag _) |- _ => rw Hb in H; case: H => ? end.
      subst bl. match goal with H : Forall2 _ _ _ |- _ => case: H => //= end.
      move=> a w env' ws' _ Hws [<-]. exact: Hws.
    - have [c [wa [ws [-> [Hb' [Ha Hws]]]]]] := si_cell _ _ _ Hs _ _ ltac:(eassumption).
      rw Hb in Hb'. case: Hb' => ?; subst bl. by move=> [<-].
  Qed.

  (** A write into the block of a cell ([caml_modify], a plain field write)
      keeps every represented value: no rule but [RRef] reads the block
      of a cell. *)
  Lemma repr_ext_set_cell m h l b bl :
    m !! l = Some b → repr_ext m h m (<[b := bl]> h).
  Proof.
    move=> Hl v w. apply: repr_val_heap => b' bl' Hn Hb'.
    rw lookup_insert_ne //. move=> ?; subst b'. exact: Hn Hl.
  Qed.

  (** SETFIELD 2 on a cell: the store after [set_atom] is represented by
      the heap where field 2 of the block of the cell is overwritten. *)
  Lemma store_inv_set_atom m h st l b t fs a wa st' :
    store_inv m h st → m !! l = Some b → h !! b = Some (Block t fs) →
    set_atom st l a = Some st' → repr_val m h a wa →
    store_inv m (<[b := Block t (<[2%nat := wa]> fs)]> h) st'.
  Proof.
    move=> Hs Hl Hb Hset Ha.
    have [c [wa0 [ws [Hn [Hb' [_ Hws]]]]]] := si_cell _ _ _ Hs _ _ Hl.
    move: Hb; rw Hb' => -[? ?]; subst t fs.
    move: Hset; rw /set_atom Hn => -[<-].
    have Hlt : (l < length st)%nat by apply/nth_error_Some; rw Hn.
    have Hext := repr_ext_set_cell _ h _ _
      (Block Closure_tag (<[2%nat := wa]> (WCode acc_pc :: WInt closure_info :: wa0 :: ws))) Hl.
    split; first exact: si_inj Hs.
    move=> l' b' Hl'. rw nth_error_lookup -insert_take_drop //.
    case: (decide (l' = l)) => [E|N].
    - subst l'. move: Hl'; rw Hl => -[<-].
      exists (mkCell a (cell_args c)), wa, ws. rw list_lookup_insert_eq // lookup_insert_eq /=.
      split=> //. split=> //. split; first exact: Hext.
      eapply Forall2_impl; first exact Hws. exact: Hext.
    - have [c' [wa' [ws' [Hn' [Hb'' [Ha' Hws']]]]]] := si_cell _ _ _ Hs _ _ Hl'.
      exists c', wa', ws'. rw list_lookup_insert_ne; first by move=> E; apply: N.
      rw -nth_error_lookup. split=> //.
      split. { rw lookup_insert_ne // => E. subst b'. apply: N. exact: si_inj Hs _ _ _ Hl' Hl. }
      split; first exact: Hext.
      eapply Forall2_impl; first exact Hws'. exact: Hext.
  Qed.

  (** A new cell, in a fresh block: the location [length st] is mapped to
      it. *)
  Lemma store_inv_alloc_cell m h st b a args wa ws :
    store_inv m h st → h !! b = None →
    repr_val m h a wa → Forall2 (repr_val m h) args ws →
    let m' := <[length st := b]> m in
    let h' := <[b := Block Closure_tag (WCode acc_pc :: WInt closure_info :: wa :: ws)]> h in
    store_inv m' h' (st ++ [mkCell a args]) ∧ repr_ext m h m' h' ∧ m ⊆ m'.
  Proof.
    move=> Hs Hb Ha Hws m' h'.
    have Hnew : m !! length st = None.
    { case E: (m !! length st) => [b0|] //. have := store_inv_lt _ _ _ _ _ Hs E. lia. }
    have Hm : m ⊆ m' by exact: insert_subseteq.
    have Hh : h ⊆ h' by exact: insert_subseteq.
    have Hext : repr_ext m h m' h'.
    { move=> v w Hv. apply: (repr_val_heap m' h); first by move=> b0 bl _ H0; exact: lookup_weaken H0 Hh.
      apply: repr_val_locs Hv => // l b0. rw /m'.
      case: (decide (length st = l)) => [<-|N]; first by rw lookup_insert_eq => -[<-].
      rw lookup_insert_ne //. by move=> ->. }
    split; last by split.
    split.
    - move=> l1 l2 b0. rw /m'.
      case: (decide (length st = l1)) => [<-|N1]; case: (decide (length st = l2)) => [<-|N2] //.
      + rw lookup_insert_eq lookup_insert_ne // => -[<-] H2.
        by case: (store_inv_fresh _ _ _ _ Hs Hb _ H2).
      + rw lookup_insert_eq lookup_insert_ne // => H1 [E]. subst b0.
        by case: (store_inv_fresh _ _ _ _ Hs Hb _ H1).
      + rw !lookup_insert_ne //. exact: si_inj Hs _ _ _.
    - move=> l b0. rw /m'. case: (decide (length st = l)) => [<-|N].
      + rw lookup_insert_eq => -[<-]. exists (mkCell a args), wa, ws.
        rw nth_error_lookup list_lookup_middle // /h' lookup_insert_eq /=.
        split=> //. split=> //. split; first exact: Hext.
        eapply Forall2_impl; first exact Hws. exact: Hext.
      + rw lookup_insert_ne // => Hl.
        have [c [wa' [ws' [Hn [Hb' [Ha' Hws']]]]]] := si_cell _ _ _ Hs _ _ Hl.
        exists c, wa', ws'. split.
        { rw nth_error_lookup lookup_app_l; first by apply/nth_error_Some; rw Hn.
          by rw -nth_error_lookup. }
        split; first exact: lookup_weaken Hb' Hh.
        split; first exact: Hext.
        eapply Forall2_impl; first exact Hws'. exact: Hext.
  Qed.

  (** The accumulator that ACCUMULATE allocates ([alloc_accu], Values.v),
      in a fresh block [b] holding the words of the closure: when L2
      makes it a cell of the store, the location map is extended with
      [b]; otherwise it is an immutable closure and the map is unchanged.
      In both cases the heap block is the same: this is where the
      deviation of L2 (it decides by the tag of the atom) is justified. A
      cell must hold the code pointer [accumulate] and the info word 2,
      which [alloc_accu] does not record. *)
  Lemma alloc_accu_repr m h st cp info fs c ws b v st' :
    store_inv m h st → h !! b = None →
    repr_cp cp c → Forall2 (repr_val m h) fs ws →
    alloc_accu st cp info fs = (v, st') →
    (∀ l, v = Vref l → c = acc_pc ∧ info = closure_info) →
    let h' := <[b := Block Closure_tag (WCode c :: WInt (imm_of_int (int_of_imm info)) :: ws)]> h in
    ∃ m', repr_val m' h' v (WPtr b) ∧ store_inv m' h' st' ∧ repr_ext m h m' h'.
  Proof.
    move=> Hs Hb Hc Hws Hal Href h'.
    have Hh : h ⊆ h' by exact: insert_subseteq.
    have Himm : ∃ m', repr_val m' h' (Vclos cp info fs) (WPtr b) ∧ store_inv m' h' st ∧
                      repr_ext m h m' h'.
    { exists m. split.
      - apply: RClos; [exact: lookup_insert_eq|exact: Hc|exact: repr_vals_weaken Hh Hws|].
        exact: store_inv_fresh Hs Hb.
      - split; [exact: store_inv_weaken Hh Hs|exact: repr_ext_weaken]. }
    move: Hal Href. rw /alloc_accu. case: fs Hws Himm => [|a args] Hws Himm; first by case=> <- <-.
    case: is_cofix_atom; last by case=> <- <-.
    case=> <- <- Href. case: (Href _ eq_refl) => ? ?; subst c info.
    inversion Hws as [|? wa ? ws' Ha Hargs]; subst.
    have [H1 [H2 _]] := store_inv_alloc_cell _ _ _ _ _ _ _ _ Hs Hb Ha Hargs.
    exists (<[length st := b]> m). split; last by split.
    apply: RRef. exact: lookup_insert_eq.
  Qed.

  (** ** Blocks of mutually recursive closures *)

  (** A field of the block ([rec_field], Values.v) is represented by the
      word of the L3 block. *)
  Lemma rec_field_repr m h cps cs env ws a u :
    Forall2 repr_cp cps cs → Forall2 (repr_val m h) env ws → Z.of_nat (length cps) < 2 ^ 31 →
    rec_field (length cps) env a = Some u →
    ∃ w, (rec_funs cs ++ ws) !! a = Some w ∧ repr_val m h u w.
  Proof.
    move=> Hcs Hws Hl31. have En : length cps = length cs := Forall2_length _ _ _ Hcs.
    rw /rec_field En. case: (Nat.ltb_spec a (3 * length cs - 1)) => Ha.
    - case: (Nat.eqb_spec (a mod 3) 1) => // Hm [<-].
      eexists; split.
      + have Hl : (a < length (rec_funs cs))%nat by rw length_rec_funs.
        rw lookup_app_l // rec_funs_lookup //.
      + have Hdiv : (a / 3 < length cs)%nat.
        { apply: Nat.Div0.div_lt_upper_bound. lia. }
        rw /rec_word Hm.
        have -> : ((Z.of_nat (length cs) - Z.of_nat (a / 3)) * 3 - 1)%Z =
                  Z.of_nat ((length cs - a / 3) * 3 - 1) by lia.
        rw -(imm_of_int_nat ((length cs - a / 3) * 3 - 1)); last by constructor.
        move: Hl31; rw En => Hlc.
        have h1 : ((length cs - a / 3) * 3 - 1 <= 3 * length cs)%nat by lia.
        lia.
    - rw nth_error_lookup => Hu.
      have [w Hw] := Forall2_lookup_l _ _ _ _ _ Hws Hu.
      exists w. have Hl : (length (rec_funs cs) ≤ a)%nat by rw length_rec_funs; lia.
      rw lookup_app_r // length_rec_funs. exact Hw.
  Qed.

  (** [Field(v, n)] of a value represented by a pointer to field [k] of a
      block is represented by field [k + n] of the block. (The fields of
      a cell are read in the store: [sfield_repr].) *)
  Lemma field_repr_ptr m h v b k bl n u :
    repr_val m h v (ptr_word b k) → 0 ≤ k → h !! b = Some bl → field v n = Some u →
    ∃ w, blk_fields bl !! (Z.to_nat k + n)%nat = Some w ∧ repr_val m h u w.
  Proof.
    move=> Hv Hk Hb. remember (ptr_word b k) as pw eqn:E.
    case: Hv E => [n'|t|t fs b' ws Hb' Htg Hfs Hnc|cp info env b' c ws Hb' Hc Hfs Hnc|k'|cp b' c Hb' Hc Hnc|cp c Hc
                  |cps env i b' cs ws Hb' Hcs Hws Hi Hl31 Hnc|cps b' cs Hb' Hcs Hnc|l b' Hl|n'|es d b' ws wd Hb' Hes Hd Hnc|op b' Hb' Hnc] E;
      try by move: E; rw /ptr_word; case_bool_decide.
    all: try (simpl; intro Hu'; discriminate Hu').
    all: rw /= in E |- *.
    - move: E; rw /ptr_word; case_bool_decide as Hk0 => // -[?]; subst.
      move: Hb; rw Hb' => -[<-] /=. rw nth_error_lookup => Hu.
      have [w [Hw ?]] := Forall2_lookup_l _ _ _ _ _ Hfs Hu. exists w. by split.
    - move: E; rw /ptr_word; case_bool_decide as Hk0 => // -[?]; subst.
      move: Hb; rw Hb' => -[<-] /=. case: n => [|[|n]] //=.
      + move=> [<-]. eexists; split; first done. by constructor.
      + rw nth_error_lookup => Hu.
        have [w [Hw ?]] := Forall2_lookup_l _ _ _ _ _ Hfs Hu. exists w. by split.
    - case: (ptr_word_inj _ _ _ _ (eq_sym E)) => ??; subst.
      move: Hb; rw Hb' => -[<-] /= Hu.
      have [w [Hw ?]] := rec_field_repr _ _ _ _ _ _ _ _ Hcs Hws Hl31 Hu.
      exists w. split=> //. have E3 : (Z.to_nat (3 * Z.of_nat i) + n = 3 * i + n)%nat by lia. by rw E3.
  Qed.

  (** [Field(v, i)] in the store ([sfield], Values.v) of a value
      represented by a pointer to a block: the field of the block. For a
      cell, the fields of its accumulator block. *)
  Lemma sfield_repr m h st v b bl n u :
    store_inv m h st → repr_val m h v (WPtr b) → h !! b = Some bl → sfield st v n = Some u →
    ∃ w, blk_fields bl !! n = Some w ∧ repr_val m h u w.
  Proof.
    move=> Hs Hv Hb.
    have Hp : repr_val m h v (ptr_word b 0) by rw /ptr_word bool_decide_true.
    have Hi u' : field v n = Some u' → ∃ w, blk_fields bl !! n = Some w ∧ repr_val m h u' w.
    { move=> Hf. exact: (field_repr_ptr _ _ _ _ 0 _ _ _ Hp _ Hb Hf). }
    case: v Hv {Hp} Hi => [?|? ?|? ? ?|?|?|?|? ? ?|?|l|?|? ?|?] Hv Hi; try exact: Hi.
    clear Hi. inversion Hv as [| | | | | | | | |? ? Hl| | |]; subst.
    have [c [wa [ws [Hn [Hb' [Ha Hws]]]]]] := si_cell _ _ _ Hs _ _ Hl.
    rw Hb in Hb'. case: Hb' => ?; subst bl. rw /= Hn.
    case: n => [|[|[|n]]] //=.
    - move=> [<-]. eexists; split; first done. by constructor.
    - move=> [<-]. by exists wa.
    - rw nth_error_lookup => Hu.
      have [w [Hw ?]] := Forall2_lookup_l _ _ _ _ _ Hws Hu. by exists w.
  Qed.

  (** The block of a value is ordinary, unless the value is an array, the
      closure of an operation on arrays (pseudo-tag blocks), or foreign. *)
  Lemma repr_val_ordinary m h st v w b bl :
    store_inv m h st → repr_val m h v w → word_blk w = Some b → h !! b = Some bl →
    (∀ es d, v ≠ Varray es d) → (∀ op, v ≠ Vcamlprim op) → (∀ k, v ≠ Vforeign k) →
    ordinary_block bl.
  Proof.
    move=> Hs Hv Hw Hb Ha Hp Hf. rw /ordinary_block /parray_tag.
    case: Hv Hw Ha Hp Hf => /=
      [n|t|t fs b' ws Hb' Ht _ _|cp info env b' c ws Hb' _ _ _|k _|cp b' c Hb' _ _|cp c _
      |cps env i b' cs ws Hb' _ _ _ _ _|cps b' cs Hb' _ _|l b' Hl|n|es d b' ws wd _ _ _ _|op b' _ _] //=
      Hw Ha Hp Hf; try (by case: (Ha es d)); try (by case: (Hp op)); try (by case: (Hf k)).
    all: try (case: Hw => ?; subst; rw Hb' in Hb; case: Hb => <- /=; rw /parray_tag in Ht; lia).
    all: try (case: Hw => ?; subst; rw Hb' in Hb; case: Hb => <- /=; rw /Closure_tag /abstract_tag; lia).
    - move: Hw. rw /ptr_word.
      case_bool_decide => /= -[?]; subst; rw Hb' in Hb; case: Hb => <- /=; rw /Closure_tag; lia.
    - case: Hw => ?; subst.
      have [c [wa [ws [_ [Hb' _]]]]] := si_cell _ _ _ Hs _ _ Hl.
      rw Hb' in Hb. case: Hb => <- /=. rw /Closure_tag. lia.
  Qed.

  Lemma repr_block_ordinary m h t fs w b bl :
    repr_val m h (Vblock t fs) w → word_blk w = Some b → h !! b = Some bl → ordinary_block bl.
  Proof.
    move=> Hv Hw Hb. inversion Hv; subst; move: Hw => //= -[?]; subst.
    by move: Hb; rw /ordinary_block; match goal with H : _ !! _ = Some _ |- _ => rw H end => -[<-].
  Qed.

  (** The block of a value with a field is ordinary. *)
  Lemma field_ordinary m h st v w n u b bl :
    store_inv m h st → repr_val m h v w → field v n = Some u → word_blk w = Some b →
    h !! b = Some bl → ordinary_block bl.
  Proof.
    move=> Hs Hv Hf Hw Hb.
    apply: (repr_val_ordinary _ _ _ _ _ _ _ Hs Hv Hw Hb).
    all: by move=> * ?; subst v.
  Qed.

  (** ** Inversions: a value with a field is a pointer to a block *)

  Lemma field_inv {m} h v w n u :
    repr_val m h v w → field v n = Some u → (∀ cps env i, v ≠ Vinfix cps env i) →
    ∃ b bl wf, w = WPtr b ∧ h !! b = Some bl ∧ blk_fields bl !! n = Some wf ∧ repr_val m h u wf.
  Proof.
    move=> Hv Hu Hni.
    have [b [bl [Ew Hb]]] : ∃ b bl, w = WPtr b ∧ h !! b = Some bl.
    { inversion Hv; subst => //=; eauto.
      - by case: n Hu.
      - by case: (Hni cps env i). }
    subst w.
    have Hp : repr_val m h v (ptr_word b 0) by rw /ptr_word bool_decide_true.
    case: (field_repr_ptr _ _ _ _ 0 _ _ _ Hp ltac:(done) Hb Hu) => wf [? ?]. by exists b, bl, wf.
  Qed.

  (** A field read through the store ([sfield]): of a block or closure, or
      of the block of a cell. *)
  Lemma sfield_inv {m} h st v w n u :
    store_inv m h st → repr_val m h v w → sfield st v n = Some u →
    (∀ cps env i, v ≠ Vinfix cps env i) →
    ∃ b bl wf, w = WPtr b ∧ h !! b = Some bl ∧ blk_fields bl !! n = Some wf ∧ repr_val m h u wf.
  Proof.
    move=> Hsi Hv Hu Hni.
    have [[l El]|Hnr] : (∃ l, v = Vref l) ∨ sfield st v n = field v n.
    { case: (v) => *; by [left; eexists | right]. }
    - subst v. inversion Hv as [| | | | | | | | |? b Hlb| | |]; subst.
      have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ Hsi _ _ Hlb.
      have [wf [? ?]] := sfield_repr _ _ _ _ _ _ _ _ Hsi Hv Hb Hu.
      by eexists b, _, wf.
    - rw Hnr in Hu. exact: field_inv Hv Hu Hni.
  Qed.

  (** The environment of ACCUMULATE is a pointer to a block. *)
  Lemma closure_words_inv {m} h st v w r :
    store_inv m h st → repr_val m h v w → closure_words st v = Some r →
    ∃ b bl, w = WPtr b ∧ h !! b = Some bl.
  Proof.
    move=> Hsi Hv. case: v Hv => //= [cp info env|l] Hv _.
    - inversion Hv; subst. by eexists _, _.
    - inversion Hv as [| | | | | | | | |? b Hlb| | |]; subst.
      have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ Hsi _ _ Hlb. by eexists _, _.
  Qed.

End repr.

Arguments repr_val_weaken {_ _ _ _ _ _ _}.
Arguments repr_vals_weaken {_ _ _ _ _ _ _}.
Arguments repr_item_weaken {_ _ _ _ _ _ _}.
Arguments repr_stack_weaken {_ _ _ _ _ _ _}.
Arguments repr_state_weaken {_ _ _ _ _ _}.
(* The location map of the projections is implicit. *)
Arguments rs_pc _ _ {_} _ _ _.
Arguments rs_stack _ _ {_} _ _ _.
Arguments rs_accu _ _ {_} _ _ _.
Arguments rs_env _ _ {_} _ _ _.
Arguments rs_extra _ _ {_} _ _ _.
Arguments rs_store _ _ {_} _ _ _.
