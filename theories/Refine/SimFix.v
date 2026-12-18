(** * Forward simulation of L2 by L3: the fixpoint handlers

    The handlers of [handler_y] (Model.v) for CLOSUREREC, GRABREC (three
    cases), (PUSH)OFFSETCLOSURE0/1/n and the environment accesses through a
    pointer into a block of mutually recursive closures, matched by the L2
    step, as [handler_y_refine] (SimSwitch.v) needs them, one lemma per
    constructor. Helpers: the label tables ([fetch_labels_lbls]), the
    collections inside a handler ([kept_by], [repr_val_kept]), [Is_accu]
    ([is_accu_repr]) and pointer arithmetic in a block of closures
    ([offset_closure_repr]). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelExt.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimExt.
Local Open Scope Z_scope.

(** ** Label tables *)

Lemma fetch_labels_lbls c org i n ls :
  M.fetch_labels c org i n = Some ls → ls = lbl_at c org <$> seq i n ∧
  ∀ j, (i ≤ j < i + n)%nat → is_Some (operand c (org + Z.of_nat j)).
Proof.
  elim: n i ls => [|n IH] i ls /=; first by case=> <-; split=> // j ?; lia.
  case Ef: M.fetch => [ofs|] //. case El: M.fetch_labels => [ls'|] // [<-].
  case: (IH _ _ El) => -> Hin. rw fetch_operand in Ef. split.
  - f_equal. rw /lbl_at. case: (operand_inv _ _ _ Ef) => ? Hl.
    by rw (list_lookup_total_correct _ _ _ Hl).
  - move=> j Hj. case: (decide (j = i)) => [->|?]; first by eexists.
    apply: Hin. lia.
Qed.

Lemma fetch_labels_lbls_at c org n ls :
  M.fetch_labels c org 0 n = Some ls → ls = lbls_at c org n.
Proof. by case/fetch_labels_lbls. Qed.

Lemma repr_cps_lbls acc_pc ls : Forall2 (repr_cp acc_pc) (map Cpos ls) ls.
Proof. elim: ls => [|l ls IH] /=; by constructor. Qed.

(** ** Words kept by a collection *)

(** [w] points into the kept set of every collection with roots [ws]. *)
Definition kept_by (ws : list word) (H : gmap blk block) (w : word) : Prop :=
  ∀ R b, roots_in R ws → heap_closed H R → word_blk w = Some b → b ∈ R.

Lemma kept_root ws H w : w ∈ ws → kept_by ws H w.
Proof. move=> Hw R b HR _ Hb. exact: HR Hw Hb. Qed.

Lemma kept_imm ws H w : word_blk w = None → kept_by ws H w.
Proof. move=> Hw R b _ _. by rw Hw. Qed.

Lemma kept_field ws H r bb bl w :
  kept_by ws H r → word_blk r = Some bb → H !! bb = Some bl → w ∈ blk_fields bl → kept_by ws H w.
Proof.
  move=> Hr Hb Hbl Hw R b HR Hc Ew. have := Hr R bb HR Hc Hb => HbR.
  exact: Hc HbR Hbl Hw Ew.
Qed.

Lemma kept_lookup ws H H' r b :
  collect ws H H' → kept_by ws H r → word_blk r = Some b → H' !! b = H !! b.
Proof.
  move=> [R [HR [Hc ->]]] Hr Hb. have HbR := Hr R b HR Hc Hb.
  case E: (H !! b) => [bl|].
  - exact: map_lookup_filter_Some_2.
  - apply map_lookup_filter_None_2. by left.
Qed.

(** A smaller location map has fewer cells. *)
Lemma not_cell_sub (m m' : locmap) b : m' ⊆ m → not_cell m b → not_cell m' b.
Proof. move=> Hs Hn l Hl. apply: (Hn l). exact: lookup_weaken Hl Hs. Qed.

Lemma Forall2_tr {A B} (C : B → Prop) (P Q : A → B → Prop) vs us :
  (∀ v u, C u → P v u → Q v u) → (∀ u, u ∈ us → C u) → Forall2 P vs us → Forall2 Q vs us.
Proof.
  move=> F Hk Hvs. elim: Hvs Hk => [|v u vs' us' Hv _ IH] Hk; constructor.
  - apply: F Hv. apply: Hk. exact: list_elem_of_here.
  - apply: IH => u' Hu'. apply: Hk. exact: list_elem_of_further.
Qed.

Section kept.
  Context (acc_pc : Z) (fw : nat → word).
  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).

  (** The location map is kept: the cells whose block is collected stay
      in it (a [Vref] is represented by the map alone); it is the store
      invariant that asks for the restricted map ([GC.restrict_locs]). *)
  Lemma repr_val_kept {m} ws H H' v w :
    collect ws H H' → kept_by ws H w → repr_val m H v w → repr_val m H' v w.
  Proof.
    move=> [R [HR [Hc ->]]] Hk Hv.
    apply: (repr_val_locs acc_pc fw (GC.restrict_locs R m)).
    - exact: GC.restrict_locs_subseteq.
    - move=> l b Hl Hn. apply: map_lookup_filter_None_2. right => bl _ /= HbR.
      move: Hn. have -> // : GC.restrict_locs R m !! l = Some b.
      by apply/GC.restrict_locs_lookup.
    - apply: GC.repr_val_restrict => //.
      move=> b Hb. exact: Hk R b HR Hc Hb.
  Qed.

  Lemma repr_vals_kept {m} ws H H' vs us :
    collect ws H H' → (∀ u, u ∈ us → kept_by ws H u) →
    Forall2 (repr_val m H) vs us → Forall2 (repr_val m H') vs us.
  Proof.
    move=> Hcol Hk Hvs. elim: Hvs Hk => [|v u vs' us' Hv _ IH] Hk; constructor.
    - apply: repr_val_kept Hcol _ Hv. apply: Hk. exact: list_elem_of_here.
    - apply: IH => u' Hu'. apply: Hk. exact: list_elem_of_further.
  Qed.

  Lemma repr_stack_kept {m} ws H H' sp stk :
    collect ws H H' → (∀ u, u ∈ stk → kept_by ws H u) →
    Forall2 (repr_item m H) sp stk → Forall2 (repr_item m H') sp stk.
  Proof.
    move=> Hcol Hk Hst. elim: Hst Hk => [|i u sp' stk' Hi _ IH] Hk; constructor.
    - case: i Hi => [v|cp] //= Hv. apply: repr_val_kept Hcol _ Hv. apply: Hk. exact: list_elem_of_here.
    - apply: IH => u' Hu'. apply: Hk. exact: list_elem_of_further.
  Qed.

  (** A collection keeps the store invariant, for the location map
      restricted to the cells whose block is kept, and the values of
      the kept words. *)
  Lemma collect_repr {m} ws H H' st :
    collect ws H H' → store_inv acc_pc fw m H st →
    ∃ m', m' ⊆ m ∧ store_inv acc_pc fw m' H' st ∧
      ∀ v w, kept_by ws H w → repr_val m H v w → repr_val m' H' v w.
  Proof.
    move=> [R [HR [Hc ->]]] Hsi. exists (GC.restrict_locs R m).
    split; first exact: GC.restrict_locs_subseteq.
    split; first exact: GC.store_inv_restrict.
    move=> v w Hk. apply: GC.repr_val_restrict => // b Hb. exact: Hk R b HR Hc Hb.
  Qed.

  Lemma repr_item_tr m h m' h' (C : word → Prop) :
    (∀ v u, C u → repr_val m h v u → repr_val m' h' v u) →
    ∀ i u, C u → repr_item m h i u → repr_item m' h' i u.
  Proof. move=> F [v|cp] u Hu //=. exact: F. Qed.

  (** ** [Is_accu] *)
  Lemma is_accu_repr {m} h st v w b :
    store_inv acc_pc fw m h st →
    repr_val m h v w → is_accu_word h w = Some b → M.is_accu v = b.
  Proof.
    move=> Hsi.
    case=> [n|t|t fs bb ws Hb _ _|cp info env bb c ws Hb _ _ _|k Hk|cp bb c Hb _ _|cp c _
           |cps env i bb cs ws Hb _ _ Hi _|cps bb cs Hb _ _|l bb Hl] /=.
    - by case=> <-.
    - done.
    - rw Hb /= => -[<-]. rw /M.is_accu /=. case: (Z.eqb_spec t closure_tag); case_bool_decide => //.
    - rw Hb /=. by move=> [<-].
    - move: Hk. case: (fw k) => //=.
      + by move=> n _ [<-].
      + move=> b' [[bl [Hb' Ht]] _]. rw Hb' /= => -[<-]. by rw bool_decide_false.
    - rw Hb /=. by move=> [<-].
    - done.
    - rw /ptr_word. case_bool_decide as E => //=.
      have Ei : i = 0%nat by lia. subst i.
      rw Hb /=. by move=> [<-].
    - rw Hb /=. by move=> [<-].
    - have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl.
      rw Hb /=. by move=> [<-].
  Qed.

  (** ** Pointers into a block of mutually recursive closures *)
  Lemma offset_closure_repr {m} h v b k d v' :
    repr_val m h v (ptr_word b k) → M.offset_closure v d = Some v' → repr_val m h v' (ptr_word b (k + d)).
  Proof.
    move=> Hv. rw /M.offset_closure. case: (Z.eqb_spec d 0) => [->|Hd].
    - rw Z.add_0_r. case: v Hv => //= *; congruence.
    - remember (ptr_word b k) as pw eqn:E.
      case: Hv E => // cps env i bb cs ws Hb Hcs Hws Hi Hnc E.
      case: (ptr_word_inj _ _ _ _ (eq_sym E)) => ??; subst.
      case: (Z.eqb_spec (d mod 3) 0) => //= Hm.
      case: (Z.leb_spec 0 (Z.of_nat i + d / 3)) => //= H0.
      case: (Z.ltb_spec (Z.of_nat i + d / 3) (Z.of_nat (length cps))) => //= Hlt [<-].
      have -> : 3 * Z.of_nat i + d = 3 * Z.of_nat (Z.to_nat (Z.of_nat i + d / 3)).
      { rw Z2Nat.id //. have := Z.div_mod d 3 ltac:(lia). lia. }
      apply: RInfix; try eassumption. lia.
  Qed.

  (** An allocation followed by a collection (inside a handler). *)
  Lemma collect_ins_repr {m} h b bl ws H' st :
    h !! b = None → collect ws (<[b := bl]> h) H' → store_inv acc_pc fw m h st →
    ∃ m', m' ⊆ m ∧ store_inv acc_pc fw m' H' st ∧ not_cell m' b ∧
      ∀ v w, kept_by ws (<[b := bl]> h) w → repr_val m h v w → repr_val m' H' v w.
  Proof.
    move=> Hb Hc Hsi. have Hsub : h ⊆ <[b := bl]> h by exact: insert_subseteq.
    case: (collect_repr _ _ _ _ Hc (store_inv_weaken _ _ _ _ _ _ Hsub Hsi)) => m' [Hm [Hsi' Hk]].
    exists m'. split=> //. split=> //. split.
    - apply: not_cell_sub Hm _. exact: store_inv_fresh Hsi Hb.
    - move=> v w Hw Hv. apply: Hk Hw _. exact: repr_val_weaken Hsub Hv.
  Qed.

  Lemma repr_val_ins_kept {m} h b bl ws H' v u :
    h !! b = None → collect ws (<[b := bl]> h) H' → kept_by ws (<[b := bl]> h) u →
    repr_val m h v u → repr_val m H' v u.
  Proof.
    move=> Hb Hc Hk Hv. apply: repr_val_kept Hc Hk _. exact: repr_val_weaken (insert_subseteq _ _ _ Hb) Hv.
  Qed.

  Lemma repr_vals_ins_kept {m} h b bl ws H' vs us :
    h !! b = None → collect ws (<[b := bl]> h) H' → (∀ u, u ∈ us → kept_by ws (<[b := bl]> h) u) →
    Forall2 (repr_val m h) vs us → Forall2 (repr_val m H') vs us.
  Proof.
    move=> Hb Hc Hk Hv. apply: repr_vals_kept Hc Hk _. exact: repr_vals_weaken (insert_subseteq _ _ _ Hb) Hv.
  Qed.

  Lemma repr_stack_ins_kept {m} h b bl ws H' sp us :
    h !! b = None → collect ws (<[b := bl]> h) H' → (∀ u, u ∈ us → kept_by ws (<[b := bl]> h) u) →
    Forall2 (repr_item m h) sp us → Forall2 (repr_item m H') sp us.
  Proof.
    move=> Hb Hc Hk Hv. apply: repr_stack_kept Hc Hk _. exact: repr_stack_weaken (insert_subseteq _ _ _ Hb) Hv.
  Qed.
End kept.

(** ** The refinement of one handler step *)

Section sim_fix.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_cp := (repr_cp acc_pc).
  Local Abbreviation pc_ok := (pc_ok prog).
  Local Abbreviation repr_stack_app := (repr_stack_app acc_pc fw).
  Local Abbreviation nth_val_repr := (nth_val_repr acc_pc fw).

  (** The L2 step from a state represented by [σ0] is represented by [σ']. *)
  Definition refines (m : locmap) (op : opcode) (σ0 σ' : state) : Prop :=
    ∀ pc2 sp accu env extra sto o,
    pc_ok op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) →
    repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra →
    store_inv acc_pc fw m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧
      (* the words of [rocq_global_data] and [rocq_atom_tbl] represent the
         same values: the collections inside the handlers root them *)
      ∀ v r, r ∈ ir_list gdp → repr_val m (st_heap σ0) v r → repr_val m' (st_heap σ') v r.

  Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.

  Ltac split_mem H :=
    move/list_elem_of_In: H => /= H;
    repeat (destruct H as [H|H]; [injection H as <- <-|]); try contradiction.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count M.fetch_labels
          M.code_val M.block_index field M.fields_from M.offset_closure M.is_accu
          Nat.leb Nat.ltb Z.leb Z.ltb Z.shiftr Z.land Z.modulo Z.pow].

  Local Ltac start Hpc Hstep Hf :=
    case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].

  Lemma field_repr_ptr' {m} h v b k bl n j u w :
    repr_val m h v (ptr_word b k) → 0 ≤ k → h !! b = Some bl → blk_fields bl !! j = Some w →
    j = (Z.to_nat k + n)%nat → field v n = Some u → repr_val m h u w.
  Proof.
    move=> Hv Hk Hb Hw Em Hu. subst j.
    case: (field_repr_ptr _ _ _ _ _ _ _ _ _ _ Hv Hk Hb Hu) => w' [Hw' ?]. congruence.
  Qed.

  (** ** ENVACC0..3, ENVACC, PUSHENVACC0..3, PUSHENVACC, PUSHENVACCMANY *)
  Lemma refine_envacc_n_ptr {m} op n pc stk accu3 env3 x h be k bl w :
    (op, n) ∈ [(ENVACC0, 0%nat); (ENVACC1, 1%nat); (ENVACC2, 2%nat); (ENVACC3, 3%nat)] →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! (Z.to_nat k + 2 + n)%nat = Some w →
    refines m op (St pc stk accu3 env3 x h) (St pc stk w env3 x h).
  Proof.
    move=> Hmem -> Hk Hbe Hw pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
    { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
    split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
      (case Ev: field => [v|] // [<-]; eexists _, m; split; first done; split; last done;
       split => //=; apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hw _ Ev); lia).
  Qed.

  Lemma refine_pushenvacc_n_ptr {m} op n pc stk accu3 env3 x h be k bl w :
    (op, n) ∈ [(PUSHENVACC0, 0%nat); (PUSHENVACC1, 1%nat); (PUSHENVACC2, 2%nat); (PUSHENVACC3, 3%nat)] →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! (Z.to_nat k + 2 + n)%nat = Some w →
    refines m op (St pc stk accu3 env3 x h) (St pc (accu3 :: stk) w env3 x h).
  Proof.
    move=> Hmem -> Hk Hbe Hw pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
    { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
    split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
      (case Ev: field => [v|] // [<-]; eexists _, m; split; first done; split; last done;
       split => //=; [by constructor|apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hw _ Ev); lia]).
  Qed.

  Lemma refine_envacc_ptr {m} pc stk accu3 env3 x h n be k bl w :
    operand prog pc = Some n → 0 ≤ n →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! Z.to_nat (k + 2 + n) = Some w →
    refines m ENVACC (St pc stk accu3 env3 x h) (St (pc + 1) stk w env3 x h).
  Proof.
    move=> Hn Hn0 -> Hk Hbe Hw pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
    case Ev: field => [v|] // [<-]; eexists _, m; split; first done. split; last done.
    split => //=. apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hw _ Ev); lia.
  Qed.

  Lemma refine_pushenvacc_ptr {m} pc stk accu3 env3 x h n be k bl w :
    operand prog pc = Some n → 0 ≤ n →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! Z.to_nat (k + 2 + n) = Some w →
    refines m PUSHENVACC (St pc stk accu3 env3 x h) (St (pc + 1) (accu3 :: stk) w env3 x h).
  Proof.
    move=> Hn Hn0 -> Hk Hbe Hw pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
    case Ev: field => [v|] // [<-]; eexists _, m; split; first done. split; last done.
    split => //=; [by constructor|apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hw _ Ev); lia].
  Qed.

  Lemma fields_from_repr_ptr {m} h v b k bl kk n vs :
    repr_val m h v (ptr_word b k) → 0 ≤ k → h !! b = Some bl → M.fields_from v kk n = Some vs →
    Forall2 (repr_val m h) vs (take n (drop (Z.to_nat k + kk) (blk_fields bl))).
  Proof.
    move=> Hv Hk Hb. elim: n kk vs => [|n IH] kk vs /=; first by case=> <-.
    case Ef: field => [u|] //. case Er: M.fields_from => [us|] // [<-].
    case: (field_repr_ptr _ _ _ _ _ _ _ _ _ _ Hv Hk Hb Ef) => w [Hw Huw].
    rw (drop_S _ _ _ Hw) /=. constructor; first done.
    have E : (S (Z.to_nat k + kk) = Z.to_nat k + S kk)%nat by lia. rw E. exact: IH Er.
  Qed.

  Lemma refine_pushenvaccmany_ptr {m} pc stk accu3 env3 x h first size be k bl w :
    operand prog pc = Some first → operand prog (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl →
    bl.(blk_fields) !! Z.to_nat (k + first + 2) = Some w →
    (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat →
    refines m PUSHENVACCMANY (St pc stk accu3 env3 x h)
      (St (pc + 2) (take (Z.to_nat size - 1) (drop (Z.to_nat (k + first + 3)) bl.(blk_fields)) ++
                    accu3 :: stk) w env3 x h).
  Proof.
    move=> Hfirst Hsize Hfirst0 Hsize1 -> Hk Hbe Hw Hlen pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf.
    rw (fetch_count_of _ _ _ Hfirst Hfirst0); simpl_exec.
    rw (fetch_count_of _ _ _ Hsize); last lia. simpl_exec.
    have -> : (1 <=? Z.to_nat size)%nat = true by apply Nat.leb_le; lia.
    simpl_exec.
    case Ev: field => [v|] //. case Evs: M.fields_from => [vs|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=.
    - apply: Forall2_app; last by constructor.
      apply/repr_stack_vals. have := fields_from_repr_ptr _ _ _ _ _ _ _ _ He Hk Hbe Evs.
      have E : (Z.to_nat k + (Z.to_nat first + 3) = Z.to_nat (k + first + 3))%nat by lia. by rw E.
    - apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hw _ Ev); lia.
  Qed.

  (** ** OFFSETCLOSURE0/1/n, PUSHOFFSETCLOSURE0/1/n *)
  Lemma offset_closure_0 v v' : M.offset_closure v 0 = Some v' → v' = v.
  Proof. rw /M.offset_closure /=. case: v => //= *; congruence. Qed.

  Lemma refine_offsetclosure0 {m} pc stk accu3 env3 x h :
    refines m OFFSETCLOSURE0 (St pc stk accu3 env3 x h) (St pc stk env3 env3 x h).
  Proof.
    move=> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf; simpl_exec. rw /M.closure_ofs /=.
    case Ev: M.offset_closure => [v|] // [<-]. rw (offset_closure_0 _ _ Ev).
    eexists _, m; split; first done. split; last done. by split.
  Qed.

  Lemma refine_pushoffsetclosure0 {m} pc stk accu3 env3 x h :
    refines m PUSHOFFSETCLOSURE0 (St pc stk accu3 env3 x h) (St pc (accu3 :: stk) env3 env3 x h).
  Proof.
    move=> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf; simpl_exec. rw /M.closure_ofs /=.
    case Ev: M.offset_closure => [v|] // [<-]. rw (offset_closure_0 _ _ Ev).
    eexists _, m; split; first done. split; last done. split => //=. by constructor.
  Qed.

  Lemma refine_offsetclosure1 {m} pc stk accu3 env3 x h be k :
    env3 = ptr_word be k →
    refines m OFFSETCLOSURE1 (St pc stk accu3 env3 x h) (St pc stk (ptr_word be (k - 3)) env3 x h).
  Proof.
    move=> -> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf; simpl_exec. rw /M.closure_ofs /=.
    case Ev: M.offset_closure => [v|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=.
    have := offset_closure_repr _ _ _ _ _ _ _ _ He Ev. have E : k + -3 = k - 3 by lia. by rw E.
  Qed.

  Lemma refine_pushoffsetclosure1 {m} pc stk accu3 env3 x h be k :
    env3 = ptr_word be k →
    refines m PUSHOFFSETCLOSURE1 (St pc stk accu3 env3 x h) (St pc (accu3 :: stk) (ptr_word be (k - 3)) env3 x h).
  Proof.
    move=> -> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf; simpl_exec. rw /M.closure_ofs /=.
    case Ev: M.offset_closure => [v|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=; first by constructor.
    have := offset_closure_repr _ _ _ _ _ _ _ _ He Ev. have E : k + -3 = k - 3 by lia. by rw E.
  Qed.

  Lemma refine_offsetclosure {m} pc stk accu3 env3 x h n be k :
    operand prog pc = Some n → env3 = ptr_word be k →
    refines m OFFSETCLOSURE (St pc stk accu3 env3 x h) (St (pc + 1) stk (ptr_word be (k - 3 * n)) env3 x h).
  Proof.
    move=> Hn -> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf.
    case: (Z.leb_spec 0 n) => Hn0; last by rw (fetch_count_neg _ _ _ Hn).
    rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec. rw /M.closure_ofs.
    case Ev: M.offset_closure => [v|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=.
    have := offset_closure_repr _ _ _ _ _ _ _ _ He Ev.
    have E : k + -3 * Z.of_nat (Z.to_nat n) = k - 3 * n by lia. by rw E.
  Qed.

  Lemma refine_pushoffsetclosure {m} pc stk accu3 env3 x h n be k :
    operand prog pc = Some n → env3 = ptr_word be k →
    refines m PUSHOFFSETCLOSURE (St pc stk accu3 env3 x h)
      (St (pc + 1) (accu3 :: stk) (ptr_word be (k - 3 * n)) env3 x h).
  Proof.
    move=> Hn -> pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    start Hpc Hstep Hf. move: Hstep; dec Hf.
    case: (Z.leb_spec 0 n) => Hn0; last by rw (fetch_count_neg _ _ _ Hn).
    rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec. rw /M.closure_ofs.
    case Ev: M.offset_closure => [v|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=; first by constructor.
    have := offset_closure_repr _ _ _ _ _ _ _ _ He Ev.
    have E : k + -3 * Z.of_nat (Z.to_nat n) = k - 3 * n by lia. by rw E.
  Qed.

  (** ** GRABREC *)
  Lemma refine_grabrec {m} pc stk accu3 env3 x h rp w be k bl info :
    operand prog pc = Some rp → 0 ≤ rp ≤ x →
    stk !! Z.to_nat rp = Some w → is_accu_word h w = Some false →
    env3 = ptr_word be k → 0 ≤ k → h !! be = Some bl →
    bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) →
    refines m GRABREC (St pc stk accu3 env3 x h) (St (pc + 2) stk accu3 (ptr_word be (k + info - 2)) x h).
  Proof.
    move=> Hrp Hrx Hw Hacc -> Hk Hbe Hinfo pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep. subst x.
    start Hpc Hstep Hf. move: Hstep; dec Hf.
    rw (fetch_count_of _ _ _ Hrp); last lia. simpl_exec.
    have -> : (Z.to_nat rp <=? extra)%nat = true by apply Nat.leb_le; lia.
    case Ev: M.nth_val => [v|] //.
    have Hv := nth_val_repr _ _ _ _ _ _ Hst Hw Ev.
    rw (is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hv Hacc).
    case Ei: field => [u|] //.
    have Hu : repr_val m h u (WInt info).
    { apply: (field_repr_ptr' _ _ _ _ _ _ _ _ _ He Hk Hbe Hinfo _ Ei). lia. }
    case: u Ei Hu => // ofs Ei Hu. have Eo : ofs = info by inversion Hu.
    subst ofs. case Eo: M.offset_closure => [env'|] // [<-].
    eexists _, m; split; first done. split; last done. split => //=; first lia.
    have := offset_closure_repr _ _ _ _ _ _ _ _ He Eo.
    have E : k + (info - 2) = k + info - 2 by lia. by rw E.
  Qed.

  Lemma refine_grabrec_partial {m} pc stk accu3 env3 x h rp b c e x' rest :
    operand prog pc = Some rp → x < rp → 0 ≤ x →
    drop (Z.to_nat (1 + x)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    refines m GRABREC (St pc stk accu3 env3 x h)
      (St c rest (WPtr b) e x'
          (<[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: env3 :: take (Z.to_nat (1 + x)) stk)]> h)).
  Proof.
    move=> Hrp Hrx Hx0 Hdrop Hb pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep. subst x.
    start Hpc Hstep Hf.
    have Hr0 : 0 ≤ rp by lia.
    have E1 : Z.to_nat (1 + Z.of_nat extra) = S extra by lia.
    rw E1 in Hdrop *.
    have Hsub : h ⊆ <[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: env3 ::
                                              take (S extra) stk)]> h
      by exact: insert_subseteq.
    move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hrp Hr0); simpl_exec.
    have -> : (Z.to_nat rp <=? extra)%nat = false by apply Nat.leb_gt; lia.
    case Ep: M.pop_vals => [[args sp1]|] //.
    case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] // [<-].
    case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app _ _ _ _ Hst); rw Hl Hdrop (pop_frame_inv _ _ _ _ _ Ef).
    move=> Hargs /(repr_frame acc_pc fw) [Hra [He2 [-> Hsp2]]].
    have Hnb : not_cell m b := store_inv_fresh _ _ _ _ _ _ Hsi Hb.
    eexists _, m; split; first done. split; last by move=> v r _; exact: repr_val_weaken Hsub.
    split => //=.
    + exact: repr_stack_weaken Hsub Hsp2.
    + apply: RClos; first exact: lookup_insert_eq.
      * rw /=. have E : pc + 1 - 3 = pc - 2 by lia. by rw E.
      * constructor; [exact: repr_val_weaken Hsub He|exact: repr_vals_weaken Hsub Hargs].
      * exact Hnb.
    + exact: repr_val_weaken Hsub He2.
    + exact: store_inv_weaken Hsub Hsi.
  Qed.

  (** ** MAKEACCU: the word read from the atom table represents the atom
      of the variable of level [n] ([rel_atom n], which is what L2 reads,
      SimSwitch.v's [repr_atbl]). *)
  Lemma refine_makeaccu {m} pc stk accu3 env3 x h n w b c e x' rest :
    operand prog pc = Some n → 0 ≤ n → 0 ≤ x →
    repr_val m h (rel_atom (Z.to_nat n)) w →
    drop (Z.to_nat (x + 1)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    refines m MAKEACCU (St pc stk accu3 env3 x h)
      (St c rest (WPtr b) e x'
         (<[b := Block Closure_tag (WCode acc_pc :: WInt 2 :: w :: take (Z.to_nat (x + 1)) stk)]> h)).
  Proof.
    move=> Hn Hn0 Hx0 Hw Hdrop Hb pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep. subst x.
    start Hpc Hstep Hf.
    have E1 : Z.to_nat (Z.of_nat extra + 1) = S extra by lia.
    rw E1 in Hdrop *.
    have Hsub : h ⊆ <[b := Block Closure_tag (WCode acc_pc :: WInt 2 :: w :: take (S extra) stk)]> h
      by exact: insert_subseteq.
    move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
    case Ep: M.pop_vals => [[args sp1]|] //.
    case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] // [<-].
    case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app _ _ _ _ Hst); rw Hl Hdrop (pop_frame_inv _ _ _ _ _ Ef).
    move=> Hargs /(repr_frame acc_pc fw) [Hra [He2 [-> Hsp2]]].
    have Hnb : not_cell m b := store_inv_fresh _ _ _ _ _ _ Hsi Hb.
    eexists _, m; split; first done. split; last by move=> v r _; exact: repr_val_weaken Hsub.
    split => //=.
    + exact: repr_stack_weaken Hsub Hsp2.
    + apply: RClos; first exact: lookup_insert_eq.
      * done.
      * constructor; [exact: repr_val_weaken Hsub Hw|exact: repr_vals_weaken Hsub Hargs].
      * exact Hnb.
    + exact: repr_val_weaken Hsub He2.
    + exact: store_inv_weaken Hsub Hsi.
  Qed.

  Ltac elem := repeat (apply list_elem_of_here || apply list_elem_of_further).

  (** Words of a list of roots. *)
  Ltac kept_roots := move=> ? ?; apply: kept_root; set_solver.

  Lemma refine_grabrec_accu {m} pc stk accu3 env3 x h rp w args rest c e x' stk3 b1 b2 b3 h1 h2 :
    operand prog pc = Some rp → 0 ≤ rp ≤ x →
    stk = args ++ w :: rest ++ WRet c :: e :: WInt x' :: stk3 →
    length args = Z.to_nat rp → length rest = Z.to_nat (x - rp) →
    is_accu_word h w = Some true →
    h !! b1 = None →
    collect (WPtr b1 :: env3 :: (w :: rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp)
      (<[b1 := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: env3 :: args)]> h) h1 →
    h1 !! b2 = None →
    collect (WPtr b2 :: env3 :: (rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp)
      (<[b2 := Block Atom_fix_tag [w; WPtr b1]]> h1) h2 →
    h2 !! b3 = None →
    refines m GRABREC (St pc stk accu3 env3 x h)
      (St c stk3 (WPtr b3) e x'
          (<[b3 := Block Closure_tag (WCode acc_pc :: WInt 2 :: WPtr b2 :: rest)]> h2)).
  Proof.
    move=> Hrp Hrx Estk Hla Hlr Hacc Hb1 HC1 Hb2 HC2 Hb3 pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    subst x stk. start Hpc Hstep Hf. move: Hstep; dec Hf.
    rw (fetch_count_of _ _ _ Hrp); last lia. simpl_exec.
    have -> : (Z.to_nat rp <=? extra)%nat = true by apply Nat.leb_le; lia.
    have Hw : (args ++ w :: rest ++ WRet c :: e :: WInt x' :: stk3) !! Z.to_nat rp = Some w.
    { rw lookup_app_r; last lia. by rw Hla Nat.sub_diag. }
    case Ev: M.nth_val => [v|] //.
    have Hv := nth_val_repr _ _ _ _ _ _ Hst Hw Ev.
    rw (is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hv Hacc).
    case Ep1: M.pop_vals => [[args2 sp1]|] //.
    case Ep2: M.pop_vals => [[ws1 sp2]|] //.
    case Ep3: M.pop_vals => [[rest2 sp3]|] //.
    case Ef: M.pop_frame => [[[[ra e2] x2] sp4]|] // [<-].
    case: (pop_vals_inv _ _ _ _ Ep1) => ? Hl1; subst sp.
    case: (pop_vals_inv _ _ _ _ Ep2) => ? Hl2; subst sp1.
    case: (pop_vals_inv _ _ _ _ Ep3) => ? Hl3; subst sp2.
    rw (pop_frame_inv _ _ _ _ _ Ef) in Hst.
    case: (repr_stack_app _ _ _ _ Hst). rw Hl1 -Hla take_app_length drop_app_length => Hargs Hst1.
    clear Ep1 Ep2 Ep3 Ef Ev Hst. case: ws1 Hl2 Hst1 => [|v1 [|? ?]] // _ Hst1. inversion Hst1 as [|? ? ? ? _ Hst2]; subst.
    have Er : (extra - Z.to_nat rp)%nat = length rest by lia.
    case: (repr_stack_app _ _ _ _ Hst2). rw Hl3 Er take_app_length drop_app_length => Hrest /(repr_frame acc_pc fw) [Hra [He2 [Ex2 Hsp4]]].
    (* the heaps *)
    set B1 := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: env3 :: args).
    set B2 := Block Atom_fix_tag [w; WPtr b1].
    set B3 := Block Closure_tag (WCode acc_pc :: WInt 2 :: WPtr b2 :: rest).
    set R1 := (WPtr b1 :: env3 :: (w :: rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp).
    set R2 := (WPtr b2 :: env3 :: (rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp).
    case: (collect_ins_repr acc_pc fw _ _ _ _ _ _ Hb1 HC1 Hsi) => m1 [Hm1 [Hsi1 [Hn1 K1]]].
    case: (collect_ins_repr acc_pc fw _ _ _ _ _ _ Hb2 HC2 Hsi1) => m2 [Hm2 [Hsi2 [Hn2 K2]]].
    have Hn3 : not_cell m2 b3 := store_inv_fresh _ _ _ _ _ _ Hsi2 Hb3.
    have Hn21 : not_cell m2 b1 by exact: not_cell_sub Hm2 Hn1.
    have Hs3 : h2 ⊆ <[b3 := B3]> h2 by exact: insert_subseteq.
    (* transport through the two collections *)
    have T : ∀ v0 u, u ∈ R1 → u ∈ R2 → repr_val m h v0 u → repr_val m2 (<[b3 := B3]> h2) v0 u.
    { move=> v0 u Hu1 Hu2 H0. eapply repr_val_weaken; first exact Hs3.
      apply: K2; first exact: kept_root. apply: K1; first exact: kept_root. exact H0. }
    have Ts : ∀ sp0 us, (∀ u, u ∈ us → u ∈ R1 ∧ u ∈ R2) → Forall2 (repr_item m h) sp0 us →
              Forall2 (repr_item m2 (<[b3 := B3]> h2)) sp0 us.
    { move=> sp0 us Hus H0. apply: (Forall2_tr (λ u, u ∈ R1 ∧ u ∈ R2) _ _ _ _ _ Hus H0).
      apply: (repr_item_tr acc_pc fw) => v0 u [? ?]. exact: T. }
    have Tv : ∀ vs us, (∀ u, u ∈ us → u ∈ R1 ∧ u ∈ R2) → Forall2 (repr_val m h) vs us →
              Forall2 (repr_val m2 (<[b3 := B3]> h2)) vs us.
    { move=> vs us Hus H0. apply: (Forall2_tr (λ u, u ∈ R1 ∧ u ∈ R2) _ _ _ _ _ Hus H0) => v0 u [? ?].
      exact: T. }
    (* the lookups of the new blocks *)
    have HB2 : <[b2 := B2]> h1 !! b2 = Some B2 by rw lookup_insert_eq.
    have Hk2 : kept_by R2 (<[b2 := B2]> h1) (WPtr b2) by apply: kept_root; elem.
    have Hh2b2 : h2 !! b2 = Some B2 by rw (kept_lookup _ _ _ _ _ HC2 Hk2 eq_refl) HB2.
    have HB1 : <[b1 := B1]> h !! b1 = Some B1 by rw lookup_insert_eq.
    have Hk1 : kept_by R1 (<[b1 := B1]> h) (WPtr b1) by apply: kept_root; elem.
    have Hh1b1 : h1 !! b1 = Some B1 by rw (kept_lookup _ _ _ _ _ HC1 Hk1 eq_refl) HB1.
    have Hne12 : b1 ≠ b2 by move=> E; subst; congruence.
    have HB2b1 : <[b2 := B2]> h1 !! b1 = Some B1 by rw lookup_insert_ne.
    have Hk21 : kept_by R2 (<[b2 := B2]> h1) (WPtr b1).
    { apply: (kept_field _ _ (WPtr b2) b2 B2) => //. rw /B2 /=. elem. }
    have Hh2b1 : h2 !! b1 = Some B1 by rw (kept_lookup _ _ _ _ _ HC2 Hk21 eq_refl) HB2b1.
    have Hne3 : ∀ b, is_Some (h2 !! b) → b3 ≠ b by move=> b [? ?] E; subst; congruence.
    have N2 : b3 ≠ b2 by apply: Hne3; rw Hh2b2; eexists.
    have N1 : b3 ≠ b1 by apply: Hne3; rw Hh2b1; eexists.
    eexists _, m2; split; first done. split; last first.
    { move=> v0 r Hr /= H0. apply: T H0; rw /R1 /R2; clear -Hr; set_solver. }
    split => //=.
    - apply: Ts; last exact Hsp4. move=> u Hu; rw /R1 /R2 /ir_list; clear -Hu; split; set_solver.
    - apply: RClos; first exact: lookup_insert_eq.
      + rw /=. done.
      + constructor.
        * apply: RBlock; first by rw lookup_insert_ne.
          { constructor.
            { eapply repr_val_weaken; first exact Hs3.
              apply: K2.
              { apply: (kept_field _ _ (WPtr b2) b2 B2) => //. rw /B2 /=. elem. }
              apply: K1; first by apply: kept_root; rw /R1; elem.
              exact Hv. }
            constructor; last done.
            apply: RClos; first by rw lookup_insert_ne.
            { done. }
            { constructor; first by apply: T He; rw /R1 /R2; elem.
              eapply repr_vals_weaken; first exact Hs3.
              apply: (Forall2_tr _ _ _ _ _ K2).
              { move=> u Hu. apply: (kept_field _ _ (WPtr b1) b1 B1) => //. rw /B1 /=. by elem. }
              apply: (Forall2_tr _ _ _ _ _ K1).
              { move=> u Hu. apply: (kept_field _ _ (WPtr b1) b1 B1) => //. rw /B1 /=. by elem. }
              exact Hargs. }
            exact Hn21. }
          exact Hn2.
        * apply: Tv; last exact Hrest. move=> u Hu. rw /R1 /R2 /ir_list. clear -Hu. split; set_solver.
      + exact Hn3.
    - apply: T He2; rw /R1 /R2 /ir_list; clear; set_solver.
    - exact: store_inv_weaken Hs3 Hsi2.
  Qed.

  (** ** CLOSUREREC *)
  Lemma refine_closurerec {m} pc stk accu3 env3 x h nf nv st bt bc h1 :
    operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
    0 < nf → 0 ≤ nv → 0 ≤ st < nf →
    (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then accu3 :: stk else stk))%nat →
    h !! bt = None →
    collect (WPtr bt :: env3 :: WPtr bt :: (if bool_decide (0 < nv)%Z then accu3 :: stk else stk) ++ ir_list gdp)
      (<[bt := Block Abstract_tag (WCode <$> lbls_at prog (pc + 3) (Z.to_nat nf))]> h) h1 →
    h1 !! bc = None →
    refines m CLOSUREREC (St pc stk accu3 env3 x h)
      (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) (if bool_decide (0 < nv)%Z then accu3 :: stk else stk))
         (ptr_word bc (3 * st)) env3 x
         (<[bc := Block Closure_tag (rec_funs (lbls_at prog (pc + 3 + nf) (Z.to_nat nf)) ++
                   take (Z.to_nat nv) (if bool_decide (0 < nv)%Z then accu3 :: stk else stk) ++ [WPtr bt])]> h1)).
  Proof.
    set stk' := (if bool_decide (0 < nv)%Z then accu3 :: stk else stk).
    move=> Hnf Hnv Hst0 Hnf0 Hnv0 Hst1 Hlen Hbt HC Hbc pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep.
    subst x. start Hpc Hstep Hf. move: Hstep; dec Hf.
    rw (fetch_count_of _ _ _ Hnf); last lia. simpl_exec.
    rw (fetch_count_of _ _ _ Hnv Hnv0); simpl_exec.
    rw (fetch_count_of _ _ _ Hst0); last lia. simpl_exec.
    case El1: M.fetch_labels => [typl|] //. case El2: M.fetch_labels => [lbls|] //. simpl_exec.
    move: (fetch_labels_lbls_at _ _ _ _ El1) (fetch_labels_lbls_at _ _ _ _ El2) => Et El.
    have Ellen : length lbls = Z.to_nat nf by rw El /lbls_at length_fmap length_seq.
    rw Ellen. have -> : (Z.to_nat st <? Z.to_nat nf)%nat = true by apply Nat.ltb_lt; lia.
    have Hst' : Forall2 (repr_item m h) (if Z.to_nat nv is O then sp else SVal accu :: sp) stk'.
    { rw /stk'. case: (decide (nv = 0)) => [->|?].
      - by rw bool_decide_false //; lia.
      - have Hpos : 0 < nv by lia. rw bool_decide_true //.
        have [k ->] : ∃ k, Z.to_nat nv = S k by exists (Z.to_nat nv - 1)%nat; lia.
        by constructor. }
    case Ep: M.pop_vals => [[fvs sp']|] // [<-].
    case: (pop_vals_inv _ _ _ _ Ep) => Esp Hl.
    rw Esp in Hst'. case: (repr_stack_app _ _ _ _ Hst'); rw Hl => Hfs Hsp'.
    set BT := Block Abstract_tag (WCode <$> lbls_at prog (pc + 3) (Z.to_nat nf)).
    set BC := Block Closure_tag _.
    set RR := WPtr bt :: env3 :: WPtr bt :: stk' ++ ir_list gdp.
    have Hs : h1 ⊆ <[bc := BC]> h1 by exact: insert_subseteq.
    have Hkst : ∀ u, u ∈ stk' → kept_by RR (<[bt := BT]> h) u.
    { move=> u Hu. apply: kept_root. rw /RR. set_solver. }
    have Hkbt : kept_by RR (<[bt := BT]> h) (WPtr bt) by apply: kept_root; rw /RR; set_solver.
    have Hh1bt : h1 !! bt = Some BT by rw (kept_lookup _ _ _ _ _ HC Hkbt eq_refl) lookup_insert_eq.
    have N : bc ≠ bt by move=> E; subst; congruence.
    have Es : 3 * Z.of_nat (Z.to_nat st) = 3 * st by lia.
    have Ep' : pc + 3 + 2 * Z.of_nat (Z.to_nat nf) = pc + 3 + 2 * nf by lia.
    have Ec : pc + 3 + Z.of_nat (Z.to_nat nf) = pc + 3 + nf by lia.
    rw Ec in El.
    case: (collect_ins_repr acc_pc fw _ _ _ _ _ _ Hbt HC Hsi) => m1 [Hm1 [Hsi1 [Hnt K]]].
    have Hnc : not_cell m1 bc := store_inv_fresh _ _ _ _ _ _ Hsi1 Hbc.
    eexists _, m1; split; first done. split; last first.
    { move=> v0 r Hr /= H0. eapply repr_val_weaken; first exact Hs.
      apply: K H0. apply: kept_root. rw /RR. clear -Hr. set_solver. }
    split => //=.
    - eapply repr_stack_weaken; first exact Hs.
      apply: (Forall2_tr _ _ _ _ _ (repr_item_tr acc_pc fw _ _ _ _ _ K)); last exact Hsp'.
      move=> u Hu. apply: Hkst. exact: subseteq_drop _ _ _ Hu.
    - rw -Es. apply: RInfix.
      + exact: lookup_insert_eq.
      + rw El. exact: repr_cps_lbls.
      + apply: Forall2_app.
        * eapply repr_vals_weaken; first exact Hs.
          apply: (Forall2_tr _ _ _ _ _ K); last exact Hfs.
          move=> u Hu. apply: Hkst. exact: subseteq_take _ _ _ Hu.
        * constructor; last done. apply: RCodes; first by rw lookup_insert_ne.
          { rw Et. exact: repr_cps_lbls. }
          exact Hnt.
      + rw length_map Ellen. lia.
      + exact Hnc.
    - eapply repr_val_weaken; first exact Hs.
      apply: K He. apply: kept_root. rw /RR. set_solver.
    - exact: store_inv_weaken Hs Hsi1.
  Qed.
End sim_fix.
