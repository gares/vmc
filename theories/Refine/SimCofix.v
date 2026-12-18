(** * L2 → L3 refinement for the cofixpoint handlers

    Repr/ModelCofix.v gives the L3 handlers of the cofixpoint instructions
    ([handler_z]: CLOSURECOFIX, SETFIELD, MAKESWITCHBLOCK and PROJ on the
    accumulator of a cofixpoint) and the machine with cofixpoints
    ([vm_step_co]). This file states their refinement of the L2 rules
    [SR_closurecofix], [SR_setfield], [SR_makeswitchblock_cofix],
    [SR_makeswitchblock_cofixeval], [SR_proj_cofix] and
    [SR_proj_cofixeval] (Machine/Machine.v), as SimSwitch.v does for
    [handler_y]:

    - [handler_z_refine]: one handler step. It is where the location map
      of [repr_val] changes other than by a collection: CLOSURECOFIX
      ([refine_closurecofix]) restricts the map to the blocks its
      collection keeps and maps the new cells [length σ + j] to the
      accumulators it allocates (the store invariant of the new cells is
      proved for all of them at once: the closures of the bodies point
      back to the cells), SETFIELD writes the atom of a mapped block
      ([Repr.store_inv_set_atom]); the other blocks are untouched, so
      every represented value stays represented ([Repr.repr_val_heap]).
      ACCUMULATE on a cofixpoint accumulator is the handler of Model.v
      ([Sim.handler_refine], [Repr.alloc_accu_repr]): the L3 block is the
      same whether the L2 value is a cell or an immutable accumulator.
    - [step_co_refine], [vm_star_co_refine], [vm_run_co_refine]: steps and
      runs of the machine with cofixpoints, with the hypotheses of
      [SimSwitch.vm_run_full_refine]: L2 safety and [Sim.accu_ok]. No
      hypothesis excludes cofixpoints. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelCofix.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimExt SimFix SimSwitch.
Local Open Scope Z_scope.


Section sim_cofix.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  Local Abbreviation repr_cp := (repr_cp acc_pc).

  (** ** Reading the atom of an accumulator *)

  (** A value represented by a pointer to a block with the tag of a
      cofixpoint atom is a block of L2 with the same tag and fields. *)
  Lemma cofix_atom_repr {m} h st v b t fa t' :
    store_inv m h st → repr_val m h v (WPtr b) → h !! b = Some (Block t fa) →
    t = Atom_cofix_tag ∨ t = Atom_cofixevaluated_tag → tag_of v = Some t' →
    ∃ fs, v = Vblock t fs ∧ Forall2 (repr_val m h) fs fa.
  Proof using Type.
    move=> Hs Hv Hb Ht Htag.
    have Htn : t ≠ Closure_tag ∧ t ≠ abstract_tag by case: Ht => ->; split; compute; congruence.
    inversion Hv; subst; simpl in Htag; try discriminate Htag.
    all: try match goal with H : ptr_word _ _ = WPtr _ |- _ =>
           move: H; rw /ptr_word; case_bool_decide => // -[?]; subst end.
    all: try match goal with Hs' : store_inv ?m0 _ _, H : ?m0 !! _ = Some _ |- _ =>
           let Hb' := fresh "Hb'" in
           have [? [? [? [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hs' _ _ H end.
    all: match goal with Hb0 : ?h0 !! ?b0 = Some _, H : ?h0 !! ?b0 = Some _ |- _ =>
           rw Hb0 in H; case: H end.
    all: move=> E1 E2;
         first [by subst; eexists; split | by exfalso; subst; case: Htn; congruence].
  Qed.

  (** A value represented by a pointer to a block of tag [Closure_tag] is
      an accumulator for [Is_accu]. *)
  Lemma is_accu_closure {m} h v b fm :
    repr_val m h v (WPtr b) → h !! b = Some (Block Closure_tag fm) → M.is_accu v = true.
  Proof using Type.
    move=> Hv Hb. inversion Hv; subst; try done.
    all: try match goal with H : ptr_word _ (3 * Z.of_nat ?i) = WPtr _ |- _ =>
           move: H; rw /ptr_word; case_bool_decide => // -[?]; subst;
           have -> : i = 0%nat by lia end; try done.
    all: try match goal with H : fw _ = WPtr _, Hk : fgn_ok _ _ _ |- _ =>
           rw ?H /= in Hk; case: Hk => -[bl [Hbl Ht]] _;
           match goal with Hb0 : _ !! _ = Some (Block Closure_tag _) |- _ => rw Hb0 in Hbl end;
           case: Hbl => E; rw -E in Ht; by case: Ht end.
    all: match goal with Hb0 : ?h0 !! ?b0 = Some _, H : ?h0 !! ?b0 = Some _ |- _ =>
           rw Hb0 in H; case: H end.
    all: move=> E1 E2; first [by move: E1; compute | by subst].
  Qed.

  (** ** The blocks of CLOSURECOFIX *)

  Lemma zmap_lookup {K V} `{Countable K} (ks : list K) (vs : list V) j k v :
    NoDup ks → length ks = length vs → ks !! j = Some k → vs !! j = Some v →
    (list_to_map (zip ks vs) : gmap K V) !! k = Some v.
  Proof using Type.
    move=> Hnd Hlen Hk Hv. apply: elem_of_list_to_map_1.
    - rw fst_zip //. lia.
    - apply/list_elem_of_lookup. exists j. apply/lookup_zip_with_Some. by exists k, v.
  Qed.

  Lemma zmap_none {K V} `{Countable K} (ks : list K) (vs : list V) k :
    k ∉ ks → (list_to_map (zip ks vs) : gmap K V) !! k = None.
  Proof using Type.
    move=> Hk. apply: not_elem_of_list_to_map_1 => /list_elem_of_fmap [[k' v'] [/= E Hin]].
    apply: Hk. rw E. exact: elem_of_zip_l Hin.
  Qed.

  Lemma zmap_inv {K V} `{Countable K} (ks : list K) (vs : list V) k v :
    (list_to_map (zip ks vs) : gmap K V) !! k = Some v → ∃ j, ks !! j = Some k ∧ vs !! j = Some v.
  Proof using Type.
    move=> Hl. have Hin : (k, v) ∈ zip ks vs by apply: elem_of_list_to_map_2 Hl.
    have [j Hj] := proj1 (list_elem_of_lookup _ _) Hin.
    have [k' [v' [E [? ?]]]] := proj1 (lookup_zip_with_Some pair ks vs j _) Hj.
    case: E => -> ->. by exists j.
  Qed.

  Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count M.fetch_labels
          M.code_val M.block_index field sfield tag_of accu_args set_atom M.fields_from
          M.saved_stack M.is_accu proj_atom
          Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb Z.shiftr Z.land Z.modulo Z.pow].

  (** ** CLOSURECOFIX

      The collection after the allocation of the type vector restricts
      the location map ([GC.restrict_locs]); then the new cells
      [length sto + j] are mapped to the accumulators [bas]. The closures
      of the bodies are represented by [RClos] over the [RRef]s of the
      new cells: the cycle is in [store_inv] only. *)
  Lemma refine_closurecofix {m} pc stk accu3 env3 x h nf nv st bt h1 bas bfs bxs ba :
    operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
    0 < nf → 0 ≤ nv → 0 ≤ st < nf →
    let stk' := if bool_decide (0 < nv) then accu3 :: stk else stk in
    (Z.to_nat nv ≤ length stk')%nat →
    let ts := lbls_at prog (pc + 3) (Z.to_nat nf) in
    let cs := lbls_at prog (pc + 3 + nf) (Z.to_nat nf) in
    h !! bt = None →
    collect (WPtr bt :: env3 :: WPtr bt :: stk' ++ ir_list gdp)
      (<[bt := Block Abstract_tag (WCode <$> ts)]> h) h1 →
    length bas = Z.to_nat nf → length bfs = Z.to_nat nf → length bxs = Z.to_nat nf →
    NoDup (bas ++ bfs ++ bxs) → Forall (λ b, h1 !! b = None) (bas ++ bfs ++ bxs) →
    bas !! Z.to_nat st = Some ba →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog CLOSURECOFIX pc2 pc →
    Forall2 (repr_item m h) sp stk → repr_val m h accu accu3 → repr_val m h env env3 →
    x = Z.of_nat extra → repr_gd m h → store_inv m h sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧
      repr_state m' (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) stk') (WPtr ba) env3 x
                       (cofix_heap acc_pc cs (take (Z.to_nat nv) stk') bt bas bfs bxs h1)) s' ∧
      repr_gd m' (cofix_heap acc_pc cs (take (Z.to_nat nv) stk') bt bas bfs bxs h1).
  Proof.
    move=> Hnf Hnv Hst0 Hnf0 Hnv0 Hst1 stk' Hlen ts cs Hbt HC Hlas Hlfs Hlxs Hnd Hfresh Hba
           pc2 sp accu env extra sto o Hpc Hst Ha He Hx Hgd Hs Hstep.
    subst x. case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
    rw (fetch_count_of _ _ _ Hnf); last lia. simpl_exec.
    rw (fetch_count_of _ _ _ Hnv Hnv0); simpl_exec.
    rw (fetch_count_of _ _ _ Hst0); last lia. simpl_exec.
    case El1: M.fetch_labels => [typl|] //. case El2: M.fetch_labels => [lbls|] //. simpl_exec.
    move: (fetch_labels_lbls_at _ _ _ _ El1) (fetch_labels_lbls_at _ _ _ _ El2) => Et El.
    have Ec : pc + 3 + Z.of_nat (Z.to_nat nf) = pc + 3 + nf by lia.
    rw Ec in El. change (lbls = cs) in El. change (typl = ts) in Et. subst lbls typl.
    have Ellen : length cs = Z.to_nat nf by rw /cs /lbls_at length_fmap length_seq.
    rw Ellen. have -> : (Z.to_nat st <? Z.to_nat nf)%nat = true by apply Nat.ltb_lt; lia.
    have Hst' : Forall2 (repr_item m h) (if Z.to_nat nv is O then sp else SVal accu :: sp) stk'.
    { rw /stk'. case: (decide (nv = 0)) => [->|?].
      - by rw bool_decide_false //; lia.
      - have Hpos : 0 < nv by lia. rw bool_decide_true //.
        have [k ->] : ∃ k, Z.to_nat nv = S k by exists (Z.to_nat nv - 1)%nat; lia.
        by constructor. }
    case Ep: M.pop_vals => [[fvs sp']|] // [<-].
    case: (pop_vals_inv _ _ _ _ Ep) => Esp Hl.
    rw Esp in Hst'. case: (repr_stack_app acc_pc fw _ _ _ _ Hst'); rw Hl => Hfs Hsp'.
    set n := Z.to_nat nf in Hlas Hlfs Hlxs Ellen *.
    set fvs3 := take (Z.to_nat nv) stk' in Hfs *.
    set BT := Block Abstract_tag (WCode <$> ts) in HC.
    set RR := WPtr bt :: env3 :: WPtr bt :: stk' ++ ir_list gdp in HC.
    set h' := cofix_heap _ _ _ _ _ _ _ _.
    (* the collection *)
    case: HC => R [HR [Hcl Eh1]].
    set m1 := GC.restrict_locs R m.
    have Hnbt : not_cell m bt := store_inv_fresh _ _ _ _ _ _ Hs Hbt.
    have Hsub0 : h ⊆ <[bt := BT]> h by exact: insert_subseteq.
    have Hs1 : store_inv m1 h1 sto.
    { rw Eh1. apply: GC.store_inv_restrict => //. exact: store_inv_weaken Hsub0 Hs. }
    have T1 : ∀ v w, w ∈ RR → repr_val m h v w → repr_val m1 h1 v w.
    { move=> v w Hw Hv. rw Eh1. apply: GC.repr_val_restrict => //.
      - move=> b' Hb'. exact: HR Hw Hb'.
      - exact: repr_val_weaken Hsub0 Hv. }
    have Hh1bt : h1 !! bt = Some BT.
    { rw Eh1. apply/GC.restrict_lookup. split; first exact: lookup_insert_eq.
      apply: (HR (WPtr bt)) => //. rw /RR. by left. }
    (* the new blocks *)
    move: Hnd => /NoDup_app [Hnda [Hdis1 /NoDup_app [Hndf [Hdis2 Hndx]]]].
    move: Hfresh => /Forall_app [Hfra /Forall_app [Hfrf Hfrx]].
    have Hfa : ∀ b, b ∈ bas → h1 !! b = None by move=> b; exact: (proj1 (Forall_forall _ _) Hfra).
    have Hff : ∀ b, b ∈ bfs → h1 !! b = None by move=> b; exact: (proj1 (Forall_forall _ _) Hfrf).
    have Hfx : ∀ b, b ∈ bxs → h1 !! b = None by move=> b; exact: (proj1 (Forall_forall _ _) Hfrx).
    have Hna_f : ∀ b, b ∈ bfs → b ∉ bas.
    { move=> b Hb Hb'. apply: (Hdis1 _ Hb'). apply/elem_of_app. by left. }
    have Hna_x : ∀ b, b ∈ bxs → b ∉ bas.
    { move=> b Hb Hb'. apply: (Hdis1 _ Hb'). apply/elem_of_app. by right. }
    have Hnf_x : ∀ b, b ∈ bxs → b ∉ bfs by move=> b Hb Hb'; exact: (Hdis2 _ Hb').
    have La : ∀ j b bx, bas !! j = Some b → bxs !! j = Some bx →
              h' !! b = Some (cofix_accu acc_pc bx).
    { move=> j b bx Hb Hbx. apply: lookup_union_Some_l.
      apply: (zmap_lookup _ _ j) => //; first by rw length_fmap Hlas Hlxs.
      by rw list_lookup_fmap Hbx. }
    have Lf : ∀ j b c, bfs !! j = Some b → cs !! j = Some c →
              h' !! b = Some (cofix_clos bas fvs3 bt c).
    { move=> j b c Hb Hc. rw /h' /cofix_heap lookup_union_r; last first.
      { apply: zmap_none. apply: Hna_f. exact: list_elem_of_lookup_2 Hb. }
      apply: lookup_union_Some_l.
      apply: (zmap_lookup _ _ j) => //; first by rw length_fmap Hlfs Ellen.
      by rw list_lookup_fmap Hc. }
    have Lx : ∀ j b bf, bxs !! j = Some b → bfs !! j = Some bf →
              h' !! b = Some (cofix_atom bf).
    { move=> j b bf Hb Hbf. have Hin := list_elem_of_lookup_2 _ _ _ Hb.
      rw /h' /cofix_heap lookup_union_r; last by apply: zmap_none; apply: Hna_x.
      rw lookup_union_r; last by apply: zmap_none; apply: Hnf_x.
      apply: lookup_union_Some_l.
      apply: (zmap_lookup _ _ j) => //; first by rw length_fmap Hlxs Hlfs.
      by rw list_lookup_fmap Hbf. }
    have Hsub1 : h1 ⊆ h'.
    { apply/map_subseteq_spec => b bl Hb.
      have Hnone : ∀ bs (vs : list block), (∀ b', b' ∈ bs → h1 !! b' = None) →
                   (list_to_map (zip bs vs) : gmap blk block) !! b = None.
      { move=> bs vs Hbs. apply: zmap_none => Hin. by rw (Hbs _ Hin) in Hb. }
      rw /h' /cofix_heap !lookup_union_r //; exact: Hnone. }
    (* the new location map *)
    set mn : locmap := list_to_map (zip (seq (length sto) n) bas).
    set m' : locmap := m1 ∪ mn.
    have Hm1 : m1 ⊆ m' by exact: map_union_subseteq_l.
    have Hmn_inv : ∀ l b, mn !! l = Some b → ∃ j, l = (length sto + j)%nat ∧ bas !! j = Some b.
    { move=> l b Hml. have [j [Hj Hb]] := zmap_inv _ _ _ _ Hml.
      have [-> _] := proj1 (lookup_seq _ _ _ _) Hj. by exists j. }
    have Hm'_inv : ∀ l b, m' !! l = Some b →
                   m1 !! l = Some b ∨ ∃ j, l = (length sto + j)%nat ∧ bas !! j = Some b.
    { move=> l b Hml. case: (proj1 (lookup_union_Some_raw _ _ _ _) Hml) => [?|[_ /Hmn_inv ?]];
        [by left|by right]. }
    have Hm'_new : ∀ j b, bas !! j = Some b → m' !! (length sto + j)%nat = Some b.
    { move=> j b Hb. have Hj : (j < n)%nat by rw -Hlas; exact: lookup_lt_Some Hb.
      rw /m' lookup_union_r; last first.
      { case E: (m1 !! (length sto + j)%nat) => [b'|] //.
        have := store_inv_lt _ _ _ _ _ _ _ Hs1 E. lia. }
      apply: (zmap_lookup _ _ j) => //; [exact: NoDup_seq|by rw length_seq Hlas|].
      by apply/lookup_seq. }
    have Hnc : ∀ b, not_cell m1 b → b ∉ bas → not_cell m' b.
    { move=> b Hn1 Hnb l /Hm'_inv [Hml|[j [_ Hb]]]; first exact: Hn1 Hml.
      apply: Hnb. exact: list_elem_of_lookup_2 Hb. }
    have Hncf : ∀ b, h1 !! b = None → b ∉ bas → not_cell m' b.
    { move=> b Hb. apply: Hnc. exact: store_inv_fresh Hs1 Hb. }
    have T2 : ∀ v w, repr_val m1 h1 v w → repr_val m' h' v w.
    { move=> v w Hv. apply: (repr_val_weaken Hsub1). apply: repr_val_locs Hv => // l b Hml Hn.
      case: (Hm'_inv _ _ Hml) => [Hl1|[j [_ Hb]]]; first by rw Hl1 in Hn.
      apply: Hfa. exact: list_elem_of_lookup_2 Hb. }
    have T : ∀ v w, w ∈ RR → repr_val m h v w → repr_val m' h' v w.
    { move=> v w Hw Hv. exact: T2 (T1 _ _ Hw Hv). }
    have Hstk : ∀ w, w ∈ stk' → w ∈ RR.
    { move=> w Hw. rw /RR. do 3 apply: list_elem_of_further. apply/elem_of_app. by left. }
    (* the environment of the closures of the bodies *)
    have Henv : Forall2 (repr_val m' h')
                  (map Vref (seq (length sto) n) ++ fvs ++ [Vcodes (map Cpos ts)])
                  ((WPtr <$> bas) ++ fvs3 ++ [WPtr bt]).
    { apply: Forall2_app; last apply: Forall2_app.
      - apply/(Forall2_fmap Vref WPtr). apply: Forall2_same_length_lookup_2; first by rw length_seq Hlas.
        move=> j l b /lookup_seq [-> _] Hb. apply: RRef. exact: Hm'_new Hb.
      - apply: (GC.Forall2_mem_impl _ (λ w, w ∈ RR)).
        + apply: Forall2_impl; first exact: Hfs. move=> v w Hv Hw. exact: T Hw Hv.
        + move=> w Hw. apply: Hstk. exact: subseteq_take _ _ _ Hw.
      - constructor; last done. apply: RCodes.
        + exact: lookup_weaken Hh1bt Hsub1.
        + exact: repr_cps_lbls.
        + apply: Hnc; first exact: GC.not_cell_restrict.
          move=> Hin. by rw (Hfa _ Hin) in Hh1bt. }
    have Hs' : store_inv m' h'
                 (sto ++ map (λ lbl, mkCell (Vblock atom_cofix_tag
                    [Vclos (Cpos lbl) closure_info
                       (map Vref (seq (length sto) n) ++ fvs ++ [Vcodes (map Cpos ts)])]) []) cs).
    { split.
      - move=> l1 l2 b /Hm'_inv [H1|[j1 [-> Hb1]]] /Hm'_inv [H2|[j2 [-> Hb2]]].
        + exact: si_inj Hs1 _ _ _ H1 H2.
        + have [? [? [? [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hs1 _ _ H1.
          by rw (Hfa _ (list_elem_of_lookup_2 _ _ _ Hb2)) in Hb.
        + have [? [? [? [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hs1 _ _ H2.
          by rw (Hfa _ (list_elem_of_lookup_2 _ _ _ Hb1)) in Hb.
        + by rw (NoDup_lookup _ _ _ _ Hnda Hb1 Hb2).
      - move=> l b /Hm'_inv [Hml|[j [-> Hb]]].
        + have [c [wa [ws [Hn [Hbl [Hwa Hws]]]]]] := si_cell _ _ _ _ _ Hs1 _ _ Hml.
          exists c, wa, ws. split_and!.
          * rw nth_error_lookup. apply: lookup_app_l_Some. by rw -nth_error_lookup.
          * exact: lookup_weaken Hbl Hsub1.
          * exact: T2.
          * apply: Forall2_impl; first exact: Hws. exact: T2.
        + have Hj : (j < n)%nat by rw -Hlas; exact: lookup_lt_Some Hb.
          have [bx Hbx] : is_Some (bxs !! j) by apply: lookup_lt_is_Some_2; rw Hlxs.
          have [bf Hbf] : is_Some (bfs !! j) by apply: lookup_lt_is_Some_2; rw Hlfs.
          have [c Hc] : is_Some (cs !! j) by apply: lookup_lt_is_Some_2; rw Ellen.
          eexists _, (WPtr bx), []. split_and!.
          * rw nth_error_lookup lookup_app_r; last lia.
            have -> : (length sto + j - length sto = j)%nat by lia.
            by rw list_lookup_fmap Hc.
          * exact: La Hb Hbx.
          * rw /=. apply: RBlock; first exact: Lx Hbx Hbf.
            { constructor; last done. apply: RClos; [exact: Lf Hbf Hc|done|exact: Henv|].
              apply: Hncf; [apply: Hff|apply: Hna_f]; exact: list_elem_of_lookup_2 Hbf. }
            apply: Hncf; [apply: Hfx|apply: Hna_x]; exact: list_elem_of_lookup_2 Hbx.
          * done. }
    exists (M.mkState (Cpos (pc + 3 + 2 * Z.of_nat n)) sp'
              (Vref (length sto + Z.to_nat st)) env extra
              (sto ++ map (λ lbl, mkCell (Vblock atom_cofix_tag
                    [Vclos (Cpos lbl) closure_info
                       (map Vref (seq (length sto) n) ++ fvs ++ [Vcodes (map Cpos ts)])]) []) cs)), m'.
    split; first done. split.
    - split=> //=.
      + rw /n. lia.
      + apply: (GC.Forall2_mem_impl _ (λ w, w ∈ RR)).
        * apply: Forall2_impl; first exact: Hsp'. case=> [v|cp] w //= Hv Hw. exact: T Hw Hv.
        * move=> w Hw. apply: Hstk. exact: subseteq_drop _ _ _ Hw.
      + apply: RRef. exact: Hm'_new Hba.
      + apply: T He. rw /RR. apply: list_elem_of_further. exact: list_elem_of_here.
    - apply: (repr_gd_ext gd acc_pc fw gdp) Hgd => v r Hr. apply: T.
      rw /RR. do 3 apply: list_elem_of_further. apply/elem_of_app. by right.
  Qed.

  (** ** One handler of [handler_z] *)

  Theorem handler_z_refine {m} op σ0 σ' : handler_z prog acc_pc gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    case=> {op σ0 σ'}.
    (* CLOSURECOFIX *)
    - move=> pc stk accu3 env3 x h nf nv st bt h1 bas bfs bxs ba Hnf Hnv Hst0 Hnf0 Hnv0 Hst1 _
             stk' Hlen ts cs Hbt HC Hlas Hlfs Hlxs Hnd Hfresh Hba pc2 sp accu env extra sto o /=.
      exact: refine_closurecofix.
    (* SETFIELD: a write into the block of a cell *)
    - move=> pc stk accu3 env3 x h n b [t fs] w rest Hn Hn0 -> Hb Hlen ->
             pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep.
      case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
      rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case: accu Ha => [?|? ?|? ? ?|?|?|?|? ? ?|?|l] Ha; cbn beta iota => //.
      case En: (Z.to_nat n) => [|[|[|?]]]; cbn beta iota => //.
      case: sp Hst => [|[a|?] sp] Hst; cbn beta iota => //.
      case Esa: (set_atom sto l a) => [sto'|] //= [<-].
      have Hl : m !! l = Some b by inversion Ha.
      have [Haw Hsp] : repr_val m h a w ∧ Forall2 (repr_item m h) sp rest by inversion Hst.
      have Hext := repr_ext_set_cell acc_pc fw m h l b (Block t (<[2%nat := w]> fs)) Hl.
      eexists _, m. split; first done. split.
      + split=> //=.
        * apply: Forall2_impl; first exact: Hsp. case=> [v|cp] u //=. exact: Hext.
        * exact: Hext.
        * exact: Hext.
        * exact: store_inv_set_atom Hs Hl Hb Esa Haw.
      + rw /=. apply: (repr_gd_ext gd acc_pc fw gdp) Hgd => v r _. exact: Hext.
    (* MAKESWITCHBLOCK, forcing a cofixpoint *)
    - move=> pc stk accu3 env3 x h sofs bm tm fm ba fa f c Hsofs -> Hbm Hfm Hba Hfa Hcode
             pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep.
      subst x. case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
      rw !fetch_operand Hsofs. case Etofs: (operand prog pc) => [tofs|] //; simpl_exec.
      case Ean: M.fetch_count => [annot|] //; simpl_exec.
      case Esz: M.fetch_count => [sz|] //; simpl_exec.
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      have [w [Hw Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
      move: Hw; rw /= Hfm => -[?]; subst w.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [fs [? Hfs]] := cofix_atom_repr _ _ _ _ _ _ _ Hs Hat Hba (or_introl eq_refl) Etg.
      subst atom. have -> : (t =? atom_cofix_tag) = true by move: Etg => /= -[<-].
      case Ef0: (field _ 0) => [f2|] //; simpl_exec.
      have {}Ef0 : fs !! 0%nat = Some f2 by rw -nth_error_lookup; exact: Ef0.
      have Hf2 := Forall2_lookup_lr _ _ _ _ _ _ Hfs Ef0 Hfa.
      case Ecv: (M.code_val f2) => [cp|] //; simpl_exec.
      have Hcp := code_val_repr acc_pc fw (St pc stk (WPtr bm) env3 (Z.of_nat extra) h) _ _ _ _ _
                    Hs Hcode Hf2 Ecv.
      case Eargs: (accu_args sto accu) => [args|] // [<-].
      have Hargs := accu_args_repr acc_pc fw _ _ _ _ _ _ _ Hs Ha Hbm Eargs.
      have Hlfm : (2 < length fm)%nat := lookup_lt_Some _ _ _ Hfm.
      eexists _, m. split; first done. split; last done. split=> //=.
      + constructor; first done. apply: Forall2_app; first by apply/repr_stack_vals.
        constructor; first done. constructor; first exact: He.
        constructor; [exact: RInt|exact: Hst].
      + have := Forall2_length _ _ _ Hargs. rw /= length_drop. lia.
    (* MAKESWITCHBLOCK on an evaluated cofixpoint *)
    - move=> pc stk accu3 env3 x h sofs bm tm fm ba fa r Hsofs -> Hbm Hfm Hba Hfa
             pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep.
      subst x. case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
      rw !fetch_operand Hsofs. case Etofs: (operand prog pc) => [tofs|] //; simpl_exec.
      case Ean: M.fetch_count => [annot|] //; simpl_exec.
      case Esz: M.fetch_count => [sz|] //; simpl_exec.
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      have [w [Hw Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
      move: Hw; rw /= Hfm => -[?]; subst w.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [fs [? Hfs]] := cofix_atom_repr _ _ _ _ _ _ _ Hs Hat Hba (or_intror eq_refl) Etg.
      subst atom. have -> : (t =? atom_cofix_tag) = false by move: Etg => /= -[<-].
      have -> : (t =? atom_cofixevaluated_tag) = true by move: Etg => /= -[<-].
      case Ef1: (field _ 1) => [r2|] // [<-].
      have {}Ef1 : fs !! 1%nat = Some r2 by rw -nth_error_lookup; exact: Ef1.
      have Hr2 := Forall2_lookup_lr _ _ _ _ _ _ Hfs Ef1 Hfa.
      eexists _, m. split; first done. split; last done. by split.
    (* PROJ, forcing a cofixpoint *)
    - move=> pc stk accu3 env3 x h bm fm ba fa f c -> Hbm Hfm Hba Hfa Hcode
             pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep.
      subst x. case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
      case En: M.fetch_count => [n|] //; simpl_exec.
      rw (is_accu_closure _ _ _ _ Ha Hbm).
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      have [w [Hw Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
      move: Hw; rw /= Hfm => -[?]; subst w.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [fs [? Hfs]] := cofix_atom_repr _ _ _ _ _ _ _ Hs Hat Hba (or_introl eq_refl) Etg.
      subst atom. have -> : (t =? atom_cofix_tag) = true by move: Etg => /= -[<-].
      case Ef0: (field _ 0) => [f2|] //; simpl_exec.
      have {}Ef0 : fs !! 0%nat = Some f2 by rw -nth_error_lookup; exact: Ef0.
      have Hf2 := Forall2_lookup_lr _ _ _ _ _ _ Hfs Ef0 Hfa.
      case Ecv: (M.code_val f2) => [cp|] //; simpl_exec.
      have Hcp := code_val_repr acc_pc fw (St pc stk (WPtr bm) env3 (Z.of_nat extra) h) _ _ _ _ _
                    Hs Hcode Hf2 Ecv.
      case Eargs: (accu_args sto accu) => [args|] // [<-].
      have Hargs := accu_args_repr acc_pc fw _ _ _ _ _ _ _ Hs Ha Hbm Eargs.
      have Hlfm : (2 < length fm)%nat := lookup_lt_Some _ _ _ Hfm.
      eexists _, m. split; first done. split; last done. split=> //=.
      + constructor; first done. apply: Forall2_app; first by apply/repr_stack_vals.
        constructor; first by rw /=; lia. constructor; first exact: He.
        constructor; [exact: RInt|exact: Hst].
      + have := Forall2_length _ _ _ Hargs. rw /= length_drop. lia.
    (* PROJ on an evaluated cofixpoint: back on the PROJ instruction *)
    - move=> pc stk accu3 env3 x h bm fm ba fa r -> Hbm Hfm Hba Hfa
             pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep.
      subst x. case: Hpc Hstep => [[-> Hf] Hstep|[_ //]]. move: Hstep; dec Hf.
      case En: M.fetch_count => [n|] //; simpl_exec.
      rw (is_accu_closure _ _ _ _ Ha Hbm).
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      have [w [Hw Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
      move: Hw; rw /= Hfm => -[?]; subst w.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [fs [? Hfs]] := cofix_atom_repr _ _ _ _ _ _ _ Hs Hat Hba (or_intror eq_refl) Etg.
      subst atom. have -> : (t =? atom_cofix_tag) = false by move: Etg => /= -[<-].
      have -> : (t =? atom_cofixevaluated_tag) = true by move: Etg => /= -[<-].
      case Ef1: (field _ 1) => [r2|] // [<-].
      have {}Ef1 : fs !! 1%nat = Some r2 by rw -nth_error_lookup; exact: Ef1.
      have Hr2 := Forall2_lookup_lr _ _ _ _ _ _ Hfs Ef1 Hfa.
      eexists _, m. split; first done. split; last done. split=> //=. lia.
  Qed.

  (** ** One step of the machine with cofixpoints *)

  Theorem step_co_refine {m} σ σ' s o :
    repr_state m σ s → repr_gd m (st_heap σ) → step_co prog acc_pc gdp σ σ' →
    M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd [op [Hop [Hh|Hh]]] Hstep Hat.
    - exact: (step_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd
                (ex_intro _ op (conj Hop Hh)) Hstep Hat).
    - case: s Hr Hstep {Hat} => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] Hstep.
      exact: (handler_z_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop)
                Hst Ha He Hx Hgd Hs Hstep).
  Qed.

  Corollary step_co_refine_rel {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → step_co prog acc_pc gdp σ σ' →
    (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hs [o /M.step_sound Ho] Hat.
    case: (step_co_refine _ _ _ _ Hr Hgd Hs Ho Hat) => s' [m' [? Hr']]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  (** ** Runs of the machine with cofixpoints (handlers and collections) *)

  Theorem vm_star_co_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_co prog acc_pc gdp) σ σ' →
    safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hrtc.
    elim: Hrtc m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - case: (step_co_refine_rel _ _ _ Hr Hgd H12 (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _)))
        => s2 [m2 [Hs2 [Hr2 Hgd2]]].
      case: (IH m2 s2 Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
      exact: IH Hr2 Hgd2 Hsafe Hacc.
  Qed.

  Theorem vm_run_co_refine {m} σ σ' s r :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_co prog acc_pc gdp) σ σ' →
    final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hgd Hrtc Hfin Hsafe Hacc.
    case: (vm_star_co_refine _ _ _ Hr Hgd Hrtc Hsafe Hacc) => s' [m' [Hs' [Hr' _]]].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim_cofix.
