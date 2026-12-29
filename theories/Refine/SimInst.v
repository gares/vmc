(** * L3 to L2 for SUBSTINSTANCE

    The statements of Refine/SimInt63.v for the handler [handler_u] of
    Repr/ModelInst.v:

    - [inst_words_repr]: the words of an instance represent the levels of
      the L2 instance block ([M.inst_levels]); [wlevel_index_repr]: L3's
      reading of a level ([wlevel_index]) is L2's ([M.level_index]) when
      L2 can tell; [wsubst_levels_repr]: the substituted levels of L3
      represent those of L2 ([M.subst_inst_levels]). The layout is the
      OCaml one on both sides (Machine/Values.v), so no hypothesis on the
      foreign words is needed.
    - [handler_u_refine]: a step of [handler_u] matches the L2 step of
      [Isubstinstance]: [hu_same] returns the instance of the global data
      (no level changes), [hu_fresh] a fresh pair under the same location
      map.
    - [progress_u]: L2 progress at SUBSTINSTANCE gives a step of
      [handler_u] (fresh blocks are picked for [hu_fresh]).
    - [c_ok_pi_inst]: the conditions [c_ok_pi] are trivial there. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelCofix ModelInst ModelInt63.
From VMC.Repr Require Loop.
From VMC.Refine Require Import Repr Sim SimSwitch.
Local Open Scope Z_scope.

Local Instance word_eq_dec : EqDecision word.
Proof. solve_decision. Defined.

Section sim_inst.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).

  Lemma warray_repr {m} h fs w : repr_val m h (Vblock default_tag fs) w →
    ∃ ws, warray h w = Some ws ∧ Forall2 (repr_val m h) fs ws.
  Proof.
    move=> Hv; inversion Hv as [|t|t fs' b ws Hb Htg Hfs| | | | | | | | | | ]; subst => /=.
    - by exists [].
    - rw Hb /=. by exists ws.
  Qed.

  Lemma inst_words_repr {m} h v w ls :
    repr_val m h v w → M.inst_levels v = Some ls →
    ∃ q ws, inst_words h w = Some (q, ws) ∧ Forall2 (repr_val m h) ls ws.
  Proof.
    move=> Hv /M.inst_levels_inv E; subst v.
    inversion Hv as [| |t fs b ws Hb Htg Hfs| | | | | | | | | | ]; subst.
    inversion Hfs as [|? ? ? ? Hq Hl1]; subst. inversion Hl1 as [|? ? ? ? Hl Hn2]; subst.
    inversion Hn2; subst.
    have [? [Eq Hwq]] := warray_repr _ _ _ Hq. have [wl [El Hwl]] := warray_repr _ _ _ Hl.
    inversion Hwq; subst. eexists _, wl. split=> //=. by rw Hb /= Eq El.
  Qed.

  Lemma wlevel_index_repr {m} h v w r :
    repr_val m h v w → M.level_index v = Some r → wlevel_index h w = Some r.
  Proof.
    move=> Hv. rw /M.level_index.
    inversion Hv as [| |t fs b ws Hb Htg Hfs Hn| | | | | | | | | | ]; subst => //.
    destruct fs as [|x [|d [|? ?]]] => //.
    inversion Hfs as [|? ? ? ? Hx Hl1]; subst. inversion Hl1 as [|? ? ? ? Hd Hn2]; subst.
    inversion Hn2; subst. rw /= Hb.
    inversion Hd as [|t'|t' fs' bd ws' Hbd Htg2 Hfs' Hnd| | | | | | | | | | ]; subst => //=.
    - rw /var_level_tag. by case: Z.eqb_spec; case_bool_decide.
    - rw Hbd /var_level_tag. case: Z.eqb_spec; case_bool_decide => // _.
      clear Hv Hfs Hl1 Hd.
      destruct fs' as [|v [|? ?]] => //=; last by destruct v.
      destruct v => //=. inversion Hfs' as [|? ? ? ? Hy Hz]; subst.
      inversion Hz; subst. by inversion Hy; subst.
  Qed.

  Lemma wsubst_levels_repr {m} h li lu lr wi wu :
    Forall2 (repr_val m h) li wi → Forall2 (repr_val m h) lu wu →
    M.subst_inst_levels li lu = Some lr →
    ∃ wr, wsubst_levels h wi wu = Some wr ∧ Forall2 (repr_val m h) lr wr.
  Proof.
    move=> Hi Hu. elim: Hu lr => [|l w lu' wu' Hl Hu IH] lr /=; first by move=> [<-]; exists [].
    case El: M.subst_level => [l'|] //. case Er: M.subst_inst_levels => [lr'|] // [<-].
    have [wr [Ewr Hwr]] := IH _ Er.
    have [w' [Ew' Hw']] : ∃ w', wsubst_level h wi w = Some w' ∧ repr_val m h l' w'.
    { move: El; rw /M.subst_level /wsubst_level.
      case Ei: M.level_index => [[n|]|] //; rw (wlevel_index_repr _ _ _ _ Hl Ei).
      - case: Z.leb_spec => // Hn. rw bool_decide_true // StdppLists.nth_error_lookup => Hn'.
        have [w' [? ?]] := Forall2_lookup_l _ _ _ _ _ Hi Hn'. by exists w'.
      - move=> [<-]. by exists w. }
    exists (w' :: wr). by rw Ew' Ewr; split=> //; constructor.
  Qed.

  Lemma inst_words_inv {m} h ls w q ws :
    repr_val m h (inst_block ls) w → inst_words h w = Some (q, ws) →
    ∃ b l, w = WPtr b ∧ h !! b = Some (Block default_tag [q; l]) ∧
      repr_val m h (Vblock default_tag []) q ∧ repr_val m h (Vblock default_tag ls) l ∧
      warray h l = Some ws ∧ not_cell m b.
  Proof.
    move=> Hv. inversion Hv as [| |t fs b ws0 Hb Htg Hfs Hn| | | | | | | | | | ]; subst.
    inversion Hfs as [|? ? ? ? Hq Hl1]; subst. inversion Hl1 as [|? ? ? ? Hl Hn2]; subst.
    inversion Hn2; subst. rw /= Hb /=.
    have [? [Eq Hwq]] := warray_repr _ _ _ Hq. have [wl [El Hwl]] := warray_repr _ _ _ Hl.
    inversion Hwq; subst. rw Eq El => -[<- <-]. eexists _, _. by split_and!.
  Qed.

  Lemma warray_repr_inv {m} h fs fs' w ws :
    repr_val m h (Vblock default_tag fs) w → warray h w = Some ws → Forall2 (repr_val m h) fs' ws →
    repr_val m h (Vblock default_tag fs') w.
  Proof.
    move=> Hv; inversion Hv as [|t|t fs0 b ws0 Hb Htg Hfs Hn| | | | | | | | | | ]; subst => /=.
    - move=> [<-] H. inversion H; subst. by constructor.
    - rw Hb /= => -[<-] H. exact: RBlock Hb Htg H Hn.
  Qed.

  Lemma step_subst q sp accu env extra sto o :
    operand prog q = Some (Z.of_nat (opcode_number SUBSTINSTANCE)) →
    M.step prog gd (M.mkState (Cpos q) sp accu env extra sto) = Some o →
    ∃ n g li lu lr, operand prog (q + 1) = Some (Z.of_nat n) ∧ nth_error gd n = Some g ∧
      M.inst_levels accu = Some li ∧ M.inst_levels g = Some lu ∧
      M.subst_inst_levels li lu = Some lr ∧
      o = M.Continue (M.mkState (Cpos (q + 1 + 1)) sp (inst_block lr) env extra sto).
  Proof.
    move=> Hf. rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota. rw fetch_operand Hf; cbn beta iota.
    rw M.opcode_of_word_number; cbn beta iota zeta.
    case Ec: M.fetch_count => [n|] //=. case Eg: nth_error => [g|] //=.
    case Ei: M.inst_levels => [li|] //=. case Eu: M.inst_levels => [lu|] //=.
    case Er: M.subst_inst_levels => [lr|] //= [<-]. exists n, g, li, lu, lr. split_and! => //.
    move: Ec. rw /M.fetch_count fetch_operand. case: operand => [w|] //=.
    case: Z.ltb_spec => // ? [<-]. by rw Z2Nat.id.
  Qed.

  Lemma gd_slot {m} h n g bg gbl wu :
    repr_gd m h → ir_gdata gdp = WPtr bg → h !! bg = Some gbl → blk_fields gbl !! n = Some wu →
    nth_error gd n = Some g → repr_val m h g wu.
  Proof.
    move=> [Hg _] E Hb Hw Hn. rw E in Hg.
    inversion Hg as [| |t fs b ws Hb' Htg Hfs| | | | | | | | | | ]; subst.
    move: Hb'; rw Hb => -[?]; subst gbl. rw StdppLists.nth_error_lookup in Hn.
    have [w [Hw' Hr]] := Forall2_lookup_l _ _ _ _ _ Hfs Hn.
    move: Hw; rw /= Hw' => -[<-]. exact Hr.
  Qed.

  Theorem handler_u_refine {m} op σ0 σ' : handler_u prog gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32.
    move=> H. have Hsub := handler_u_heap_sub _ _ _ _ _ H.
    case: H Hsub => [pc stk a3 e3 x h n bg gbl wu qi li qu lu Hn Hn0 Hg Hbg Hgo Hwu Hia Hiu Hs
                    |pc stk a3 e3 x h n bg gbl wu qi li qu lu lr bp bl Hn Hn0 Hg Hbg Hgo Hwu Hia Hiu Hs Hne Hbp Hbl Hpl]
      Hsub pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hsi Hstep.
    all: case: Hpc => [[? Hf]|[_ ?]] //; subst pc2.
    all: have [n' [g [li2 [lu2 [lr2 [Hf' [Eg [Ei [Eu [Er ->]]]]]]]]]] := step_subst _ _ _ _ _ _ _ Hf Hstep.
    all: rw Z.sub_add Hn in Hf'; case: Hf' => ?; subst n; rw Nat2Z.id in Hwu.
    all: have Hgw := gd_slot _ _ _ _ _ _ Hgd Hg Hbg Hwu Eg.
    all: have [qi' [li' [Eia Hli]]] := inst_words_repr _ _ _ _ Ha Ei.
    all: rw Hia in Eia; case: Eia => ??; subst qi' li'.
    all: have [qu' [lu' [Eiu Hlu]]] := inst_words_repr _ _ _ _ Hgw Eu.
    all: rw Hiu in Eiu; case: Eiu => ??; subst qu' lu'.
    all: have [wr [Ewr Hwr]] := wsubst_levels_repr _ _ _ _ _ _ Hli Hlu Er.
    all: rw Hs in Ewr; case: Ewr => ?; subst wr.
    all: move/M.inst_levels_inv: Eu => ?; subst g.
    all: have [b [l [Ewu [Hb [Hq [Hl [El Hnb]]]]]]] := inst_words_inv _ _ _ _ _ Hgw Hiu.
    all: simpl in Hsub; eexists _, m; split; first done; split; last exact: repr_gd_weaken Hsub Hgd.
    all: split=> /=; [rw /repr_cp; lia|exact: repr_stack_weaken Hst| |exact: repr_val_weaken He|done
                     |exact: store_inv_weaken Hsi].
    - (* hu_same: the slot of the global data *)
      subst wu. apply: RBlock Hb _ _ Hnb; first done. constructor=> //. constructor=> //.
      exact: warray_repr_inv Hl El Hwr.
    - (* hu_fresh *)
      rw /inst_block. apply: RBlock; [exact: lookup_insert_eq|done| |].
      + constructor; first exact: repr_val_weaken Hq. constructor=> //. apply: RBlock.
        * by simplify_map_eq.
        * done.
        * exact: repr_vals_weaken Hwr.
        * exact: store_inv_fresh Hsi Hbl.
      + exact: store_inv_fresh Hsi Hbp.
  Qed.

  Lemma progress_u {m} σ s o p :
    repr_state m σ s → repr_gd m (st_heap σ) →
    M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number SUBSTINSTANCE)) →
    M.step prog gd s = Some o →
    ∃ s' σ', o = M.Continue s' ∧ handler_u prog gdp SUBSTINSTANCE (Loop.fetched σ) σ'.
  Proof using prog_acc prog_int32.
    case: σ => pc stk a e x h; case: s => pc2 sp accu env extra sto [/= Hpc _ Ha _ _ _] [Hg _] /= Epc Hf Hstep.
    subst pc2. rw /repr_cp in Hpc; subst pc.
    have [n [g [li2 [lu2 [lr2 [Hf' [Eg [Ei [Eu [Er ->]]]]]]]]]] := step_subst _ _ _ _ _ _ _ Hf Hstep.
    have Hfg : field (Vblock default_tag gd) n = Some g by [].
    case: (field_inv acc_pc fw _ _ _ _ _ Hg Hfg ltac:(by move=> ???)) => bg [gbl [wu [Egdp [Hbg [Hwu Hgw]]]]].
    have [qi [li [Eia Hli]]] := inst_words_repr _ _ _ _ Ha Ei.
    have [qu [lu [Eiu Hlu]]] := inst_words_repr _ _ _ _ Hgw Eu.
    have [wr [Ewr _]] := wsubst_levels_repr _ _ _ _ _ _ Hli Hlu Er.
    have Hn : Z.to_nat (Z.of_nat n) = n by lia. rw -Hn in Hwu. rw /Loop.fetched /=.
    have Hgo : ordinary_block gbl.
    { apply: (repr_block_ordinary _ _ _ _ _ _ _ _ _ Hg _ Hbg). by rw Egdp. }
    case: (decide (wr = lu)) => [?|Hne].
    - subst wr. eexists _, _; split; first done.
      exact: (hu_same _ _ _ _ _ _ _ _ _ bg gbl wu qi li qu lu Hf' ltac:(lia) Egdp Hbg Hgo Hwu Eia Eiu Ewr).
    - have [bp Hbp] := StdppLists.fresh_key h.
      have [bl Hbl] := StdppLists.fresh_key (<[bp := Block 0 []]> h).
      have Hpl : bp ≠ bl by move=> E; subst; rw lookup_insert_eq in Hbl.
      rw lookup_insert_ne // in Hbl. eexists _, _; split; first done.
      exact: (hu_fresh _ _ _ _ _ _ _ _ _ bg gbl wu qi li qu lu wr bp bl Hf' ltac:(lia) Egdp Hbg Hgo Hwu Eia Eiu
                Ewr Hne Hbp Hbl Hpl).
  Qed.

  Lemma c_ok_pi_inst σ : c_ok_pi prog SUBSTINSTANCE σ.
  Proof. by split_and!; try done; move=> [? E]. Qed.
End sim_inst.
