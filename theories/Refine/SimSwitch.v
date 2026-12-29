(** * Forward simulation of L2 by L3: MAKESWITCHBLOCK, BRANCH,
      PUSHENVACCMANY, ENSURESTACKCAPACITY, and runs of the full machine

    - [handler_y_refine]: every handler of [handler_y] (Model.v) is matched
      by the L2 step, as [handler_x_refine] (SimExt.v) does for [handler_x].
    - [step_full_refine]: the same for [step_full] (all three handler
      relations).
    - [gc_step_full_refine]: a collection of the full machine is a
      stuttering step.
    - [vm_star_full_refine], [vm_run_full_refine]: runs of [vm_step_full]
      are matched by L2 runs.

    The L3 relations of the full machine take the word [gdp] of
    [rocq_global_data] and the code pointer [acc] of [accumulate]; here
    [acc] is the position [acc_pc] that represents [Caccumulate]
    ([repr_cp]). The L2 global data [gd] is represented by [gdp]:
    [repr_gd m h], i.e. [gdp] points to a block whose fields represent [gd]
    (the OCaml array [rocq_global_data]). The handlers only add fresh
    blocks to the heap, and [gc_step_full] roots [gdp], so this invariant
    is kept along runs.

    Hypotheses, besides those of Sim.v ([prog_acc], [prog_int32], L2
    safety):
    - [gd_tailcall]: field 1 of a global datum is never a foreign value.
      MAKESWITCHBLOCK reads [Is_tailrec_switch(annot)], the word comparison
      [Field(annot, 1) == Val_true]; L2 decides it on values
      ([Machine.is_tailrec_switch]: true exactly on [Vint 1], stuck on a
      saved count [Vextra n], whose word [WInt n] the C would compare). A foreign
      value is a word [fw k] the VM never inspects, which could be the
      word [Val_int(1)]: then the two would disagree. The VM relies on the
      annotation being an [annot_switch] record, whose field 1 is the
      boolean [tailcall] (vmvalues.ml:64-65); the compiled global data
      ([Compile/Emit.v], [globals]) hold such records ([value_of_annot],
      field 1 is a [Vint]) and integers (no field 1). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Repr Require GC.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Repr Sim SimExt SimFix.
Local Open Scope Z_scope.

(** ** Heaps only grow in a handler step *)

(** The blocks allocated by MAKESWITCHBLOCK after the saved stack. *)
Lemma switch_heap_sub (h1 : gmap blk block) bt bw bz ba bc blt blw blz bla blc :
  Forall (λ b, h1 !! b = None) [bt; bw; bz; ba; bc] →
  h1 ⊆ <[bc := blc]> (<[ba := bla]> (<[bz := blz]> (<[bw := blw]> (<[bt := blt]> h1)))).
Proof.
  rw !Forall_cons => -[? [? [? [? [? _]]]]].
  do 5 (apply: insert_fresh_subseteq; last done). reflexivity.
Qed.

(** The heap grows in a handler step, except at the collections inside the
    handlers of CLOSUREREC and GRABREC (see [handler_y_gd] below). *)
Section sim_switch.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation field_repr' := (field_repr' acc_pc fw).
  Local Abbreviation fields_from_repr := (fields_from_repr acc_pc fw).
  Local Abbreviation pc_ok := (pc_ok prog).

  (** [rocq_atom_tbl] is the atom table of vm.ml ([get_atom_rel ()],
      vmvalues.ml:528-556): an array whose entry [k] is the atom
      [Aid (RelKey k)] of the variable of level [k] ([rel_atom k]), of
      some length [N] at least [na]. *)
  Definition repr_atbl (na : nat) m (h : gmap blk block) : Prop :=
    ∃ N, (na ≤ N)%nat ∧ repr_val m h (Vblock default_tag (map rel_atom (seq 0 N))) (ir_atoms gdp).

  (** [rocq_global_data] represents the global data [gd], and
      [rocq_atom_tbl] an atom table of at least [na] entries. *)
  Definition repr_gd_n (na : nat) m (h : gmap blk block) : Prop :=
    repr_val m h (Vblock default_tag gd) (ir_gdata gdp) ∧ repr_atbl na m h.

  (** A lower bound [na] on the length of the atom table, for the runs that
      execute MAKEACCU; [0] for the others. *)
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n na).

  (** The words of the roots [ir_list gdp] survive every handler step: the
      handlers add fresh blocks, and the collections inside the handlers of
      CLOSUREREC and GRABREC root [rocq_global_data] and
      [rocq_atom_tbl]. *)
  Lemma handler_y_root {m} op σ σ' v r :
    handler_y prog acc_pc gdp op σ σ' → r ∈ ir_list gdp →
    repr_val m (st_heap σ) v r → repr_val m (st_heap σ') v r.
  Proof using Type.
    clear prog_acc prog_int32 gd_tailcall.
    move=> H Hr Hgd; destruct H; simpl in *; try exact Hgd.
    all: repeat match goal with
      | |- repr_val _ (<[_ := _]> _) _ _ =>
          eapply repr_val_weaken; [apply: insert_subseteq; eassumption|]
      | Hc : collect _ (<[_ := _]> ?h0) ?h1' |- repr_val _ ?h1' _ _ =>
          apply: (repr_val_ins_kept acc_pc fw _ _ _ _ _ _ _ _ Hc);
            [eassumption|apply: kept_root; set_solver|]
      end; try exact Hgd.
    (* PROJ on an accumulator: two fresh blocks *)
    all: try (match goal with
      | Nab : ?ba ≠ ?bc, Ha : ?h !! ?ba = None, Hc : ?h !! ?bc = None
        |- repr_val _ (<[?bc := ?B2]> (<[?ba := ?B1]> ?h)) _ _ =>
          apply: (repr_val_weaken _ Hgd); transitivity (<[ba := B1]> h);
            [exact: insert_subseteq|apply: insert_subseteq; by rw lookup_insert_ne]
      end).
    (* MAKESWITCHBLOCK *)
    match goal with Hs : save_stack _ _ _ _ _ ?h1, Hf : Forall _ _ |- _ =>
      apply: (repr_val_weaken _ Hgd); transitivity h1; [exact: save_stack_sub Hs|exact: switch_heap_sub Hf] end.
  Qed.

  Lemma repr_gd_ext {m} h m' h' :
    (∀ v r, r ∈ ir_list gdp → repr_val m h v r → repr_val m' h' v r) → repr_gd m h → repr_gd m' h'.
  Proof using Type.
    move=> Hm [Hg [N [HN Ha]]]. split; first by apply: Hm Hg; apply: list_elem_of_here.
    exists N. split=> //. apply: Hm Ha. apply: list_elem_of_further. exact: list_elem_of_here.
  Qed.

  Lemma repr_gd_mono {m} h h' :
    (∀ v r, r ∈ ir_list gdp → repr_val m h v r → repr_val m h' v r) → repr_gd m h → repr_gd m h'.
  Proof using Type.
    move=> Hm [Hg [N [HN Ha]]]. split; first by apply: Hm Hg; apply: list_elem_of_here.
    exists N. split=> //. apply: Hm Ha. apply: list_elem_of_further. exact: list_elem_of_here.
  Qed.

  Lemma repr_gd_weaken {m} h h' : h ⊆ h' → repr_gd m h → repr_gd m h'.
  Proof using Type.
    move=> Hs. apply: repr_gd_mono => v r _. exact: repr_val_weaken Hs.
  Qed.

  Lemma handler_y_gd {m} op σ σ' :
    handler_y prog acc_pc gdp op σ σ' → repr_gd m (st_heap σ) → repr_gd m (st_heap σ').
  Proof using Type.
    move=> H. apply: repr_gd_mono => v r Hr. exact: handler_y_root H Hr.
  Qed.

  Lemma handler_full_gd {m} op σ σ' :
    handler_full prog acc_pc gdp op σ σ' → repr_gd m (st_heap σ) → repr_gd m (st_heap σ').
  Proof using Type.
    case=> [[H|H]|H]; last exact: handler_y_gd H.
    all: apply: repr_gd_mono => v r _.
    - exact: repr_val_weaken (handler_heap_sub _ _ _ _ H).
    - exact: repr_val_weaken (handler_x_heap_sub _ _ _ _ H).
  Qed.

  (** The atom table has at least [na] entries. *)
  Lemma atbl_block {m} h : repr_gd m h → (0 < na)%nat →
    ∃ ba abl, ir_atoms gdp = WPtr ba ∧ h !! ba = Some abl ∧ (na ≤ length abl.(blk_fields))%nat.
  Proof using Type.
    move=> [_ [[|N] [HN Hr]]] Hna; first lia.
    inversion Hr as [| |t fs b ws Hb Htg Hfs| | | | | | | | | | ]; subst.
    exists b, (Block default_tag ws). split=> //. split=> //=.
    rw -(Forall2_length _ _ _ Hfs) /= length_map length_seq. done.
  Qed.

  (** The entry [n] of the atom table represents [rel_atom n]. *)
  Lemma atbl_entry {m} h n ba abl w :
    repr_gd m h → ir_atoms gdp = WPtr ba → h !! ba = Some abl → abl.(blk_fields) !! n = Some w →
    repr_val m h (rel_atom n) w.
  Proof using Type.
    move=> [_ [N [_ HN]]] Eat Hba Hw. rw Eat in HN.
    inversion HN as [| |t fs b ws Hb Htg Hfs| | | | | | | | | | ]; subst.
    rw Hba in Hb. case: Hb => Eabl; subst abl. simpl in Hw.
    have [u Hu] : is_Some (map rel_atom (seq 0 N) !! n).
    { apply/lookup_lt_is_Some. rw (Forall2_length _ _ _ Hfs). exact: lookup_lt_Some Hw. }
    have := Forall2_lookup_lr _ _ _ _ _ _ Hfs Hu Hw.
    move: Hu. rw list_lookup_fmap. case E: (seq 0 N !! n) => [k|] //= [<-].
    move: E => /lookup_seq [-> _]. done.
  Qed.

  (** [Is_accu] at both levels: L2's [is_accu] on a value represented by a
      pointer to a block is the comparison of its tag with [Closure_tag]. *)
  Lemma is_accu_block {m} h st v b bl :
    store_inv acc_pc fw m h st →
    repr_val m h v (WPtr b) → h !! b = Some bl → M.is_accu v = (bl.(blk_tag) =? Closure_tag).
  Proof.
    move=> Hsi Hv Hb.
    inversion Hv as [|t|t fs b' ws Hb' _ _ _|cp info env b' c ws Hb' _ _ _|k Hk|cp b' c Hb' _ _|
                    |cps env i b' cs ws Hb' _ _ _ _ _|cps b' cs Hb' _ _|l b' Hl| |? ? b' ? ? Hb' _ _ _|? b' Hb' _]; subst;
      try (rw Hb' in Hb; case: Hb => <-); rw /M.is_accu.
    - done.
    - done.
    - match goal with E : _ = WPtr _ |- _ => rw E in Hk end.
      move: Hk => /= [[bl' []]]. rw Hb => -[<-] Ht _. symmetry. by apply/Z.eqb_neq.
    - done.
    - match goal with E : ptr_word _ _ = WPtr _ |- _ => move: E end.
      rw /ptr_word. case_bool_decide => // -[?]. subst.
      rw Hb' in Hb. case: Hb => <-. have -> : i = 0%nat by lia. done.
    - done.
    - have [c [wa [ws [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl.
      rw Hb' in Hb. by case: Hb => <-.
    - done.
    - done.
  Qed.

  Lemma word_tag_repr {m} h st v w t t' :
    store_inv acc_pc fw m h st →
    repr_val m h v w → word_tag h w = Some t → tag_of v = Some t' → t = t'.
  Proof.
    move=> Hsi.
    case=> [n|t0|tg fs b ws Hb _ _ _|cp info env b c ws Hb _ _ _|k Hk|cp b c Hb _ _|cp c _
           |cps env i b cs ws Hb _ _ _ _ _|cps b cs Hb _ _|l b Hl|n|es d b ws wd Hb _ _ _|op b Hb _] /=;
      rw ?Hb /=; try congruence.
    - by move=> [<-] [<-].
    - rw /ptr_word. case_bool_decide => /=; rw ?Hb /=; try congruence.
      move=> [<-] [<-]. have -> : i = 0%nat by lia. done.
    - have [c [wa [ws [_ [-> _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl. by move=> /= [<-] [<-].
  Qed.

  Lemma repr_items_vals {m} h sp ws :
    Forall2 (repr_item m h) sp ws → Forall2 (repr_val m h) (map M.item_value sp) ws.
  Proof.
    elim=> [|i w sp' ws' Hi _ IH] /=; constructor => //.
    case: i Hi => [v Hv|cp|n]; first exact Hv.
    - case: w => // c Hc. by constructor.
    - case: w => // x ->. exact: RExtra.
  Qed.

  (** [Is_tailrec_switch] at both levels. *)
  Lemma saved_ofs_repr {m} h u f1 tc :
    repr_val m h u f1 → (∀ k, u ≠ Vforeign k) → M.tailrec_field u = Some tc →
    saved_ofs f1 = if tc then 0%nat else 3%nat.
  Proof.
    move=> Hr; case: Hr => [n|t|t fs b ws _ _ _ _|cp info env b c ws _ _ _ _|k _|cp b c _ _ _|cp c _
             |cps env i b cs ws _ _ _ _ _ _|cps b cs _ _ _|l b _|n|es d b ws wd _ _ _ _|op b _ _] Hk //= [<-] //;
      try by rw /ptr_word; case_bool_decide.
    - case En: (PrimInt63.eqb n 1).
      + by move/Uint63.eqb_spec: En => ->.
      + case: Z.eqb_spec => // E. have E1 : n = 1%uint63 by apply: imm_of_int_inj.
        by move/Uint63.eqb_spec: E1; rw En.
    - by case: (Hk k).
  Qed.

  Lemma save_stack_repr {m} h st a stk n sv h1 a2 sp saved2 :
    store_inv acc_pc fw m h st →
    save_stack h a stk n sv h1 → repr_val m h a2 a → Forall2 (repr_item m h) sp stk →
    (∀ k, field a2 1 ≠ Some (Vforeign k)) →
    M.saved_stack a2 sp n = Some saved2 → repr_val m h1 saved2 sv.
  Proof.
    move=> Hsi. case=> [|sz ba abl f1 bs Hsz -> Hba Hbo Hf1 Hlen Hbs] Ha Hst Hnf /=.
    - case=> <-. exact: RAtom.
    - case: sz Hsz Hlen Hbs => [|sz] Hsz Hlen Hbs; first lia.
      rw /M.saved_stack /M.is_tailrec_switch.
      case Ef: (field a2 1) => [u|] //=.
      have Hu := field_repr' _ _ _ _ _ _ _ Ha Hba Hf1 Ef.
      case Etc: M.tailrec_field => [tc|] //=.
      have Hofs := saved_ofs_repr _ _ _ _ Hu (λ k E, Hnf k (eq_trans Ef (f_equal Some E))) Etc.
      case Es: M.slice => [ws|] // [<-]. case: (M.slice_inv _ _ _ _ Es) => -> _.
      rw -Hofs.
      apply: RBlock; [exact: lookup_insert_eq|done| |].
      apply: (repr_vals_weaken (insert_subseteq _ _ _ Hbs)). apply: repr_items_vals.
      apply: Forall2_take. exact: Forall2_drop.
      exact: store_inv_fresh Hsi Hbs.
  Qed.

  Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count
          M.code_val M.block_index field sfield tag_of M.fields_from M.saved_stack M.is_accu proj_atom
          Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb Z.shiftr Z.land Z.modulo Z.pow].

  (** The lookup of the block inserted [n] levels below the top. *)
  Local Ltac lookup_at :=
    match goal with hf := _ |- _ => rw /hf end;
    repeat (rw lookup_insert_eq; done) || (rw lookup_insert_ne; last set_solver).

  Local Ltac same :=
    match goal with Hgd : repr_gd _ _ |- _ =>
      eexists _, _; split; first done; split; last exact: Hgd end.

  Local Ltac fix_case L :=
    move=> *;
    match goal with H : refines _ _ _ _ _ _ _ _ _ → _ |- _ =>
      eapply H; [eapply L; eassumption|eassumption..] end.

  Theorem handler_y_refine {m} op σ0 σ' : handler_y prog acc_pc gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) →
    repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra →
    repr_gd m (st_heap σ0) →
    store_inv acc_pc fw m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hh.
    have Hfix : refines prog gd acc_pc fw gdp m op σ0 σ' →
      ∀ pc2 sp accu env extra sto o,
      pc_ok op pc2 (st_pc σ0) →
      Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
      repr_val m (st_heap σ0) accu (st_accu σ0) →
      repr_val m (st_heap σ0) env (st_env σ0) →
      st_extra σ0 = Z.of_nat extra →
      repr_gd m (st_heap σ0) →
      store_inv acc_pc fw m (st_heap σ0) sto →
      M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
      ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
    { move=> Hr pc2 sp accu env extra sto o Hpc Hst Ha He Hx Hgd Hsi Hstep.
      have [s' [m' [Eo [Hr' Hroot]]]] := Hr _ _ _ _ _ _ _ Hpc Hst Ha He Hx Hsi Hstep.
      exists s', m'. split=> //. split=> //. exact: repr_gd_ext Hroot Hgd. }
    case: Hh Hfix => {op σ0 σ'}
      [pc stk accu3 env3 x h tofs sofs annot sz bm tm fm atom t bg gbl a sv h1 bt bw bz ba bc
         Htofs Hsofs Hannot Hsz Hannot0 Hsz0 -> Hbm Htm Hatom Ht Ht6 Ht7 Egd Hbg Hgo Hann Hsave Hnd Hfresh _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h ofs Hofs _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h first size be bl w Hfirst Hsize Hfirst0 Hsize1 -> Hbe Hbo Hw Hlen _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h size Hsize _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h n bg gbl w Hn Hn0 Egd Hbg Hgo Hw _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h n bg gbl w Hn Hn0 Egd Hbg Hgo Hw _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h n ba abl w b c e x' rest Hn Hn0 Hx0 Eat Hba Hbo Hw Hdrop Hb
         Hfix pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h n b bl w Hn Hn0 -> Hb Hbo Htg Hw _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |pc stk accu3 env3 x h n bm fm atom t ba bc Hn Hn0 -> Hbm Hatom Ht Ht6 Ht7 Nab Hba Hbc
         _ pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep
      |||||||||||||| |]; try subst x.
    (* MAKESWITCHBLOCK *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf.
      rw fetch_operand Htofs; simpl_exec. rw fetch_operand Hsofs; simpl_exec.
      rw (fetch_count_of _ _ _ Hannot Hannot0); simpl_exec.
      rw (fetch_count_of _ _ _ Hsz Hsz0); simpl_exec.
      case Ef: (sfield sto accu 2) => [atom2|] //=.
      have [w' [Hw' Hat]] := sfield_repr _ _ _ _ _ _ _ _ _ _ Hsi Ha Hbm Ef.
      move: Hw'; rw /= Hatom => -[?]; subst w'.
      case Et: (tag_of atom2) => [t2|] //=.
      have Et2 := word_tag_repr _ _ _ _ _ _ Hsi Hat Ht Et. subst t2.
      have -> : (t =? atom_cofix_tag) = false by apply/Z.eqb_neq.
      have -> : (t =? atom_cofixevaluated_tag) = false by apply/Z.eqb_neq.
      simpl_exec.
      case Eg: (nth_error gd (Z.to_nat annot)) => [a2|] //=.
      case: (Hgd) => Hgd0 _. rw Egd in Hgd0.
      have Ha2 := field_repr' _ _ _ _ _ _ _ Hgd0 Hbg Hann Eg.
      case Es: M.saved_stack => [saved2|] // [<-].
      have Hsv := save_stack_repr _ _ _ _ _ _ _ _ _ _ Hsi Hsave Ha2 Hst
                    (λ k, gd_tailcall _ _ k Eg) Es.
      have Hs1 := save_stack_sub _ _ _ _ _ _ Hsave.
      set hf := <[bc := _]> _.
      have Hs2 : h1 ⊆ hf by exact: switch_heap_sub Hfresh.
      have Hsub : h ⊆ hf by transitivity h1.
      rw !NoDup_cons in Hnd. case: Hnd => Nt [Nw [Nz [Na _]]].
      have Hsi1 : store_inv acc_pc fw m h1 sto by exact: store_inv_weaken Hs1 Hsi.
      have Nc b : h1 !! b = None → not_cell m b by exact: store_inv_fresh Hsi1.
      move: (Hfresh); rw !Forall_cons => -[Ft [Fw [Fz [Fa [Fc _]]]]].
      eexists _, m; split; first done; split; last exact: repr_gd_weaken Hsub Hgd.
      split => //=.
      + exact: repr_stack_weaken Hsub Hst.
      + apply: RClos; [by lookup_at|done| |exact: Nc Fc].
        constructor; last done.
        apply: RBlock; [by lookup_at|done| |exact: Nc Fa].
        constructor; first exact: repr_val_weaken Hsub Ha.
        constructor; last done.
        apply: RBlock; [by lookup_at|done| |exact: Nc Fz].
        constructor; first by apply: RCode; [lookup_at| |exact: Nc Ft].
        constructor; first by apply: RCode; [lookup_at| |exact: Nc Fw].
        constructor; first exact: repr_val_weaken Hsub Ha2.
        constructor; first exact: repr_val_weaken Hs2 Hsv.
        constructor; [exact: repr_val_weaken Hsub He|done].
      + exact: repr_val_weaken Hsub He.
      + exact: store_inv_weaken Hsub Hsi.
    (* BRANCH *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hofs; simpl_exec => -[<-].
      same. by split.
    (* PUSHENVACCMANY *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf.
      rw (fetch_count_of _ _ _ Hfirst Hfirst0); simpl_exec.
      rw (fetch_count_of _ _ _ Hsize); last lia. simpl_exec.
      have -> : (1 <=? Z.to_nat size)%nat = true by apply Nat.leb_le; lia.
      simpl_exec.
      case Ev: field => [v|] //. case Evs: M.fields_from => [vs|] // [<-].
      have E2 : Z.to_nat (first + 2) = (Z.to_nat first + 2)%nat by lia.
      have E3 : Z.to_nat (first + 3) = (Z.to_nat first + 3)%nat by lia.
      rw E2 in Hw. rw E3.
      same. split => //=.
      + apply: Forall2_app; last by constructor.
        apply/repr_stack_vals. exact: fields_from_repr He Hbe Evs.
      + exact: field_repr' He Hbe Hw Ev.
    (* ENSURESTACKCAPACITY *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hsize; simpl_exec => -[<-].
      same. by split.
    (* GETGLOBAL *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Eg: (nth_error gd (Z.to_nat n)) => [v|] // [<-].
      case: (Hgd) => Hgd0 _. rw Egd in Hgd0.
      have Hv := field_repr' _ _ _ _ _ _ _ Hgd0 Hbg Hw Eg.
      same. by split.
    (* PUSHGETGLOBAL *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Eg: (nth_error gd (Z.to_nat n)) => [v|] // [<-].
      case: (Hgd) => Hgd0 _. rw Egd in Hgd0.
      have Hv := field_repr' _ _ _ _ _ _ _ Hgd0 Hbg Hw Eg.
      same. split => //=. by constructor.
    (* MAKEACCU (SimFix.v) *)
    - have Hwa := atbl_entry _ _ _ _ _ Hgd Eat Hba Hw.
      apply: (Hfix _ _ _ _ _ _ _ _ Hpc Hst Ha He eq_refl Hgd Hsi Hstep).
      eapply refine_makeaccu; eassumption.
    (* PROJ, not on an accumulator *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      rw (is_accu_block _ _ _ _ _ Hsi Ha Hb). have -> : (blk_tag bl =? Closure_tag) = false by apply/Z.eqb_neq.
      case Ef: (field accu (Z.to_nat n)) => [v|] // [<-].
      have Hv := field_repr' _ _ _ _ _ _ _ Ha Hb Hw Ef.
      same. by split.
    (* PROJ, on an accumulator: [proj_atom] is the atom block *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      rw (is_accu_block _ _ _ _ _ Hsi Ha Hbm) /=.
      case Ef: (sfield sto accu 2) => [atom2|] //=.
      have [w' [Hw' Hat]] := sfield_repr _ _ _ _ _ _ _ _ _ _ Hsi Ha Hbm Ef.
      move: Hw'; rw /= Hatom => -[?]; subst w'.
      case Et: (tag_of atom2) => [t2|] //=.
      have Et2 := word_tag_repr _ _ _ _ _ _ Hsi Hat Ht Et. subst t2.
      have -> : (t =? atom_cofix_tag) = false by apply/Z.eqb_neq.
      have -> : (t =? atom_cofixevaluated_tag) = false by apply/Z.eqb_neq.
      move=> [<-].
      have Hbc' : <[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h !! bc = None.
      { rw lookup_insert_ne //. }
      have Hs1 : h ⊆ <[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h by exact: insert_subseteq.
      have Hs2 : <[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h ⊆
                 <[bc := Block Closure_tag [WCode acc_pc; WInt 2; WPtr ba]]>
                   (<[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h) by exact: insert_subseteq.
      have Hsub : h ⊆ <[bc := Block Closure_tag [WCode acc_pc; WInt 2; WPtr ba]]>
                        (<[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h).
      { transitivity (<[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h); [exact Hs1|exact Hs2]. }
      have Nca : not_cell m ba by exact: store_inv_fresh Hsi Hba.
      have Ncc : not_cell m bc by exact: store_inv_fresh Hsi Hbc.
      eexists _, m; split; first done; split; last exact: repr_gd_weaken Hsub Hgd.
      split => //=.
      + exact: repr_stack_weaken Hsub Hst.
      + apply: RClos; [exact: lookup_insert_eq|done| |exact: Ncc].
        constructor; last done.
        rw /proj_atom. apply: RBlock; [|done| |exact: Nca].
        * rw lookup_insert_ne; last by move=> E; apply: Nab; rw E.
          rw lookup_insert_eq. reflexivity.
        * constructor.
          { have Hb31 := Sim.operand_int32 _ prog_int32 _ _ Hn.
            have Hv := repr_val_nat acc_pc fw m (<[bc := Block Closure_tag [WCode acc_pc; WInt 2; WPtr ba]]>
                         (<[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h)) (Z.to_nat n) ltac:(lia).
            by rw Z2Nat.id in Hv. }
          constructor; [exact: repr_val_weaken Hsub Ha|done].
      + exact: repr_val_weaken Hsub He.
      + exact: store_inv_weaken Hsub Hsi.
    (* the fixpoint handlers (SimFix.v) *)
    - fix_case refine_closurerec.
    - fix_case refine_grabrec.
    - fix_case refine_grabrec_partial.
    - fix_case refine_grabrec_accu.
    - fix_case refine_offsetclosure0.
    - fix_case refine_pushoffsetclosure0.
    - fix_case refine_offsetclosure1.
    - fix_case refine_pushoffsetclosure1.
    - fix_case refine_offsetclosure.
    - fix_case refine_pushoffsetclosure.
    - fix_case refine_envacc_n_ptr.
    - fix_case refine_envacc_ptr.
    - fix_case refine_pushenvacc_n_ptr.
    - fix_case refine_pushenvacc_ptr.
    - fix_case refine_pushenvaccmany_ptr.
  Qed.

  (** ** One step of the full machine *)

  Theorem step_full_refine {m} σ σ' s o :
    repr_state m σ s → repr_gd m (st_heap σ) → step_full prog acc_pc gdp σ σ' → no_adopt prog σ →
    M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd [op [Hop Hh]] Hna Hstep Hat.
    case: Hh => [Hh|Hh].
    - case: (step_all_refine prog gd acc_pc fw prog_acc prog_int32 σ σ' s o Hr
               (ex_intro _ op (conj Hop Hh)) Hna Hstep Hat) => s' [m' [? [? He]]].
      exists s', m'. split=> //. split=> //.
      apply: repr_gd_ext Hgd => v r _. exact: He.
    - case: s Hr Hstep {Hat} => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] Hstep.
      exact: (handler_y_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop)
               Hst Ha He Hx Hgd Hs Hstep).
  Qed.

  Corollary step_full_refine_rel {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → step_full prog acc_pc gdp σ σ' → no_adopt prog σ →
    (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hs Hna [o /M.step_sound Ho] Hat.
    case: (step_full_refine _ _ _ _ Hr Hgd Hs Hna Ho Hat) => s' [m' [? Hr']]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  (** ** Collections of the full machine *)

  Theorem gc_step_full_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → gc_step_full gdp σ σ' →
    ∃ m', m' ⊆ m ∧ repr_state m' σ' s ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd [[R [Hroots [Hcl Eh]]] Eσ]. exists (GC.restrict_locs R m).
    split; first exact: GC.restrict_locs_subseteq.
    split.
    - have Hr' : repr_state (GC.restrict_locs R m) (GC.restrict R σ) s.
      { apply: (GC.repr_state_restrict acc_pc fw m σ s [] R Hcl _ Hr) => w b.
        rw /GC.roots app_nil_r => Hw. apply: Hroots. apply/elem_of_app. by left. }
      by rw Eσ Eh.
    - rw Eh. apply: repr_gd_ext Hgd => v u Hu Hv.
      apply: GC.repr_val_restrict => // b Hb. apply: (Hroots u) => //.
      apply/elem_of_app; by right.
  Qed.

  (** ** Runs of the full machine (handlers and collections) *)

  Theorem vm_star_full_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_full prog acc_pc gdp) σ σ' →
    adopt_free prog (vm_step_full prog acc_pc gdp) σ → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hrtc.
    elim: Hrtc m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hna Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - have Hna' := adopt_free_step _ _ _ _ (or_introl H12) Hna.
      case: (step_full_refine_rel _ _ _ Hr Hgd H12 (adopt_free_here _ _ _ Hna) (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _)))
        => s2 [m2 [Hs2 [Hr2 Hgd2]]].
      case: (IH m2 s2 Hr2 Hgd2 Hna' (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - have Hna' := adopt_free_step _ _ _ _ (or_intror H12) Hna.
      case: (gc_step_full_refine _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
      exact: IH Hr2 Hgd2 Hna' Hsafe Hacc.
  Qed.

  Theorem vm_run_full_refine {m} σ σ' s r :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_full prog acc_pc gdp) σ σ' →
    adopt_free prog (vm_step_full prog acc_pc gdp) σ → final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hgd Hrtc Hna Hfin Hsafe Hacc.
    case: (vm_star_full_refine _ _ _ Hr Hgd Hrtc Hna Hsafe Hacc) => s' [m' [Hs' [Hr' _]]].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim_switch.

Abbreviation repr_gd gd acc_pc fw gdp := (repr_gd_n gd acc_pc fw gdp 0).
