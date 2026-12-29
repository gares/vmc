(** * L2 to L3 progress for the machine with primitive arrays

    The converse of Refine/SimParray.v: when L2 steps, the machine with
    arrays [ModelParrayStep.vm_step_pa] has a handler step.
    - [progress_ccall]: CHECKCAMLCALL* ([hpa_call]), when the arguments the
      handler tests are read by [Is_accu] ([ccall_ok], a condition L2 does
      not check: L3's [is_accu_word] reads integers and heap blocks only).
    - [progress_adopt]: MAKEBLOCK1 0 at a literal ([hpa_adopt]), when the
      blocks of the literal are reached from nothing else
      ([ModelParrayStep.adopt_inv], an invariant of the L3 runs).
    - [progress_pa]: every instruction, the others by
      [SimInt63.progress_pi] ([hpa_pi]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values PrimArray Capacity StackCheck.
From VMC.Machine Require Machine Dyn.
From VMC.Repr Require Import Model ParrayWords RulesParraySpec ModelParrayStep.
From VMC.Repr Require Loop LoopCofix Types.
From VMC.Repr Require Import ModelCofix ModelInt63.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Repr Sim SimFix SimSwitch Progress Safe SafeCofix SimInt63 SimInst SimParray.
Local Open Scope Z_scope.

(** The arguments that a CHECKCAMLCALL* of kind [k] tests are such values. *)
Definition ccall_ok (k : camlcall) (s : M.state) : Prop :=
  ∀ ys sp', M.pop_vals (camlcall_nargs k - 1) (M.st_sp s) = Some (ys, sp') →
    Forall Dyn.ccall_tst (take (camlcall_ntested k) (M.st_accu s :: ys)).

(** The conditions of [progress_pa] that L2 does not check: [ccall_ok] at
    a call, those of [l2_instr_pi] elsewhere. *)
Definition l2_instr_pa (prog : M.code) (op : opcode) (p : Z) (s : M.state) : Prop :=
  if camlcall_of_opcode op is Some k then ccall_ok k s else l2_instr_pi prog op p s.

Definition l2_pa_ok (prog : M.code) (s : M.state) : Prop :=
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr_pa prog op p s.

Lemma arr_set_out_dec op h ws : arr_set_out op h ws ∨ ¬ arr_set_out op h ws.
Proof.
  rw /arr_set_out. case: op; try (right; tauto).
  case: ws => [|t [|i [|z [|? ?]]]]; try (right; tauto).
  case Eh: (arr_handle h t) => [[l d]|]; last by right=> -[? [? [? [E _]]]]; congruence.
  case Ei: (word_int i) => [n|]; last by right=> -[? [? [? [_ [E _]]]]]; congruence.
  case: (le_lt_dec (length l) (int_nat n)) => H; first by left; exists l, d, n.
  right=> -[l' [d' [n' [E1 [E2 H']]]]]. case: E1 => ? _. case: E2 => ?. subst. lia.
Qed.

Lemma arr_call_result_ex op h ws r :
  arr_eval_words op h ws = Some r → ∃ w h2, arr_call_result op h ws w h2.
Proof.
  rw arr_call_result_unseal /arr_call_result_def => ->.
  case: r => [v|i|l d]; [by exists v, h|by eexists _, h|].
  case: (arr_set_out_dec op h ws) => H; first by exists (head_or ws), h; left.
  have [b Hb] := fresh_key h. exists (WPtr b), (<[b := Block parray_tag (d :: l)]> h).
  right. split=> //. by exists b.
Qed.

Section safe_parray.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  Context {na : nat}.
  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_gd := (SimSwitch.repr_gd_n gd acc_pc fw gdp na).

  Lemma is_accu_word_tst {m} h st v w :
    store_inv m h st → repr_val m h v w → Dyn.ccall_tst v → is_accu_word h w = Some (M.is_accu v).
  Proof using.
    move=> Hsi Hv Ht.
    have [b Hb] : ∃ b, is_accu_word h w = Some b.
    { inversion Hv; subst; rw /=;
        first [ (eexists; reflexivity)
              | by exfalso; apply: Ht
              | by case: Ht
              | match goal with H : h !! _ = Some _ |- _ => rw H; eexists; reflexivity end
              | match goal with H : h !! ?b = Some _ |- context [ptr_word ?b (3 * Z.of_nat ?i)] =>
                  destruct i as [|i]; [|by case: Ht]; rw /ptr_word /= H; eexists; reflexivity end
              | case: Hsi => _ Hc;
                match goal with H : _ !! _ = Some _ |- _ =>
                  case: (Hc _ _ H) => ? [? [? [_ [Hb _]]]]; rw Hb; eexists; reflexivity end ]. }
    by rw Hb (is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hv Hb).
  Qed.

  (** The words that the handlers of the calls test. *)
  Lemma arr_tested_tst {m} h st v w :
    store_inv m h st → repr_val m h v w → Dyn.ccall_tst v → arr_tested h w.
  Proof using.
    move=> Hsi Hv Ht. case: Hv Ht => /=.
    all: try (by move=> *).
    - move=> t fs b ws Hb Ht' _ _ Hfs. eexists. split; first exact: Hb.
      have Ht0 : 0 ≤ t.
      { admit. (* INTERFACE: to remove, [Dyn.ccall_tst] with a byte tag *) }
      rw /= /parray_tag in Ht' |- *. lia.
    - move=> cp info env b c ws Hb _ _ _ _. eexists. split; first exact: Hb. done.
    - move=> cps env [|i] b cs ws Hb _ _ _ _ _ //= _. rw /ptr_word /=.
      eexists. split; first exact: Hb. done.
    - move=> l b Hl _. case: Hsi => _ Hc. case: (Hc _ _ Hl) => ? [? [? [_ [Hb _]]]].
      eexists. split; first exact: Hb. done.
    - move=> es d b ws wd Hb _ _ _ _. eexists. split; first exact: Hb. done.
  Admitted. (* INTERFACE: to remove *)

  (** CHECKCAMLCALL*: the jump or the call. *)
  Lemma progress_ccall {m} op kk p sp accu env extra sto stk a e h o :
    camlcall_of_opcode op = Some kk → operand prog p = Some (Z.of_nat (opcode_number op)) →
    store_inv m h sto → Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_gd m h →
    ccall_ok kk (M.mkState (Cpos p) sp accu env extra sto) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    (∃ s', o = M.Continue s') ∧
    ∃ σ', handler_pa prog (M.clit prog) acc_pc gdp op (St (p + 1) stk a e (Z.of_nat extra) h) σ'.
  Proof using.
    move=> Ekk Hop Hsi Hst Ha Hgd Hok.
    rw /M.step; cbn [M.st_pc]. rw (decode_camlcall_pos _ _ _ _ Hop Ekk).
    case Eo: (M.fetch prog (p + 1)) => [ofs|] //; case En: (M.fetch_count prog (p + 1 + 1)) => [n|] //;
      cbn iota.
    rw /M.exec. case Ep: M.pop_vals => [[ys sp']|] //; cbn iota.
    have Htst := Hok _ _ Ep. cbn [M.st_accu] in Htst.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst). rw Hl => Hys Hsp'.
    have Hk1 : camlcall_nargs kk = S (camlcall_nargs kk - 1) by case: (kk).
    have Hargs : Forall2 (repr_val m h) (accu :: ys) (take (camlcall_nargs kk) (a :: stk))
      by rw Hk1 /=; constructor.
    have Hnt : (camlcall_ntested kk ≤ camlcall_nargs kk)%nat by case: (kk) => /=; lia.
    have Htw : Forall2 (repr_val m h) (take (camlcall_ntested kk) (accu :: ys))
        (take (camlcall_ntested kk) (a :: stk)).
    { have := Forall2_take _ _ _ (camlcall_ntested kk) Hargs. rw take_take.
      by have -> : (camlcall_ntested kk `min` camlcall_nargs kk = camlcall_ntested kk)%nat by lia. }
    have Hkn := camlcall_kn_of _ _ Ekk.
    have Hlen : (camlcall_nargs kk - 1 ≤ length stk)%nat.
    { have := Forall2_length _ _ _ Hys. rw length_take Hl. lia. }
    case Eacc: existsb.
    - move=> [<-]. split; first by eexists.
      move: Eacc => /existsb_exists [v [/list_elem_of_In /list_elem_of_lookup [j Hj] Hacc]].
      have [w [Hwj Hvw]] := Forall2_lookup_l _ _ _ _ _ Htw Hj.
      have Hw := is_accu_word_tst _ _ _ _ Hsi Hvw (proj1 (Forall_lookup _ _) Htst _ _ Hj).
      rw Hacc in Hw.
      eexists. apply: hpa_call; first exact: Hkn.
      apply: cc_accu; [exact: list_elem_of_lookup_2 Hwj|exact Hw|by rw -fetch_operand].
    - case Eg: (nth_error gd n) => [g|] //. case: g Eg => // op0 Eg.
      case: Nat.eqb_spec => Hna //. case Er: arr_exec => [r|] // [<-]. split; first by eexists.
      have Hall : Forall (λ w, is_accu_word h w = Some false) (take (camlcall_ntested kk) (a :: stk)).
      { apply/Forall_lookup => j w Hwj. have [v [Hvj Hvw]] := Forall2_lookup_r _ _ _ _ _ Htw Hwj.
        rw (is_accu_word_tst _ _ _ _ Hsi Hvw (proj1 (Forall_lookup _ _) Htst _ _ Hvj)).
        f_equal. apply: Bool.not_true_is_false => Hv.
        have : existsb M.is_accu (take (camlcall_ntested kk) (accu :: ys)) = true.
        { apply/existsb_exists. exists v. split=> //. apply/list_elem_of_In. exact: list_elem_of_lookup_2 Hvj. }
        by rw Eacc. }
      case: (Hgd) => Hgd0 _.
      have Hg : field (Vblock default_tag gd) n = Some (Vcamlprim op0) by [].
      case: (field_inv acc_pc fw _ _ _ _ _ Hgd0 Hg ltac:(by move=> ???))
        => bg [gbl [wf [Egdp [Hbg [Hwf Hrw]]]]].
      have Hpw : ocaml_prim_word h wf op0.
      { inversion Hrw; subst. rw /ocaml_prim_word. by eexists. }
      move: Er. rw /arr_exec. case E: arr_eval => [r0|] // _.
      have Hview : ∀ x y l d, repr_val m h x y →
          (match op0 with Arrayset => val_handle | _ => val_arr_ro end) x = Some (l, d) →
          ∃ l' d', arr_view op0 h y = Some (l', d') ∧ Forall2 (repr_val m h) l l' ∧ repr_val m h d d'.
      { move=> x y l d Hxy; case: (op0) => /=; try exact: arr_ro_repr; exact: arr_handle_repr. }
      have [r' [E' _]] := arr_eval_rel _ _ _ _ _ op0 _ _ _ (word_int_repr acc_pc fw m h) Hview Hargs E.
      rw -Hna in E'.
      have [w [h2 Hres]] := arr_call_result_ex _ _ _ _ E'.
      eexists. apply: hpa_call; first exact: Hkn. apply: cc_call; first exact: Hall.
      apply: (ccall_call_intro _ _ _ _ _ _ _ _ _ (Z.of_nat n) bg gbl wf op0 h w h2).
      + exact: fetch_count_inv En.
      + lia.
      + exact: Egdp.
      + exact: Hbg.
      + exact: (repr_block_ordinary _ _ _ _ _ _ _ _ _ Hgd0 ltac:(by rw Egdp) Hbg).
      + by rw Nat2Z.id.
      + exact: Hpw.
      + exact: Hna.
      + exact: Hlen.
      + exact: collect_id.
      + by rw -Hna.
  Qed.

  (** MAKEBLOCK1 0 at a literal: the adoption. *)
  Lemma progress_adopt {m} p sp accu env extra sto stk a e h o :
    p ∈ M.clit prog → operand prog p = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
    operand prog (p + 1) = Some 0 →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a →
    adopt_inv prog (M.clit prog) gdp (St p stk a e (Z.of_nat extra) h) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    (∃ s', o = M.Continue s') ∧
    ∃ σ', handler_pa prog (M.clit prog) acc_pc gdp MAKEBLOCK1 (St (p + 1) stk a e (Z.of_nat extra) h) σ'.
  Proof using.
    move=> Hlit Hop Htag Hst Ha Hinv.
    rw /M.step; cbn [M.st_pc]. rw (decode_mkparray _ _ Hlit Hop Htag).
    cbn beta iota zeta. rw /M.exec. cbn iota.
    case: accu Ha => // - [|tp|tp] // [|vel [|dv [|? ?]]] Ha //; case: vel Ha => // - [|?|?] // es Ha [<-].
    split; first by eexists.
    inversion Ha as [| |? ? k ws Hk _ Hfs _| | | | | | | | | |]; subst.
    inversion Hfs as [|? war ? ? Hel Hfs1]; subst. inversion Hfs1 as [|? wd ? ? _ Hnil]; subst.
    inversion Hnil; subst.
    have [l [El _]] := arr_elems_repr acc_pc fw _ _ _ _ Hel.
    have Hat : adopt_at prog (M.clit prog) MAKEBLOCK1 (Loop.fetched (St p stk (WPtr k) e (Z.of_nat extra) h)).
    { rw /adopt_at /Loop.fetched /= Z.add_simpl_r. by []. }
    have Hok := Hinv Hat _ _ _ eq_refl Hk. cbn in Hok.
    have [b Hb] := fresh_key h.
    eexists. apply: (hpa_adopt _ _ _ _ (p + 1) stk e (Z.of_nat extra) h k war wd l b).
    - by rw Z.add_simpl_r.
    - exact: Htag.
    - exact: Hk.
    - exact: El.
    - exact: Hok.
    - exact: Hb.
  Qed.

  Theorem progress_pa {m} σ s o :
    repr_state m σ s → repr_gd m (st_heap σ) → adopt_inv prog (M.clit prog) gdp σ →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_instr_n prog gd na op p s ∧ l2_instr_pa prog op p s) →
    M.step prog gd s = Some o →
    match o with
    | M.Halt _ => final prog σ (st_accu σ)
    | M.Continue _ =>
        ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
          handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ'
    end.
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hinv Hl Hstep.
    (* neither a call nor an adoption: [progress_pi] *)
    have Hgen : (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
                   camlcall_of_opcode op = None) →
                (∀ p, M.st_pc s = Cpos p →
                   ¬ (operand prog p = Some (Z.of_nat (opcode_number MAKEBLOCK1)) ∧ p ∈ M.clit prog ∧
                      operand prog (p + 1) = Some 0)) →
      match o with
      | M.Halt _ => final prog σ (st_accu σ)
      | M.Continue _ =>
          ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
            handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ'
      end.
    { move=> Hnc Hna.
      have Hl' : ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
          l2_instr_n prog gd na op p s ∧ l2_instr_pi prog op p s.
      { move=> op p E1 E2. have [H1 H2] := Hl op p E1 E2. move: H2. by rw /l2_instr_pa (Hnc _ _ E1 E2). }
      have Hp := progress_pi prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd Hl' Hstep.
      destruct o as [s'|s']; last exact: Hp.
      case: Hp => op [σ' [Hop Hh]]. exists op, σ'. split; first exact: Hop. apply: hpa_pi Hh.
      move=> [Eop [Hlit Ht]]. subst op. move: Hlit Ht; rw /= Z.add_simpl_r => Hlit Ht.
      have := rs_pc _ _ _ _ Hr. case Epc: (M.st_pc s) => [p|] /= Hpc.
      - subst p. exact: (Hna _ Epc (conj Hop (conj Hlit Ht))).
      - move: Hop. rw Hpc prog_acc => -[E]. discriminate E. }
    case Epc: (M.st_pc s) Hgen => [p|] Hgen; last by apply: Hgen => [? ? E|? E]; discriminate E.
    have [op Hf] : ∃ op, operand prog p = Some (Z.of_nat (opcode_number op)).
    { move: Hstep. rw /M.step Epc; cbn beta iota; rw /M.decode; cbn beta iota.
      case Ef: (M.fetch prog p) => [w|]; last by move=> /= E; discriminate E.
      case Eo: (M.opcode_of_word w) => [op|]; last by move=> /= E; discriminate E.
      move=> _. exists op. rw -fetch_operand Ef. by rw (M.opcode_of_word_number_inv _ _ Eo). }
    have Hop' : ∀ op' p', Cpos p = Cpos p' → operand prog p' = Some (Z.of_nat (opcode_number op')) →
                op' = op ∧ p' = p.
    { move=> op' p' [<-]. rw Hf => -[/Nat2Z.inj E]. by rw (opcode_number_inj _ _ E). }
    case: σ Hr Hgd Hinv Hgen => pc stk a e x h Hr Hgd Hinv Hgen.
    case: s Hr Hl Hstep Epc Hgen => pc2 sp accu env extra sto Hr Hl Hstep /= Epc Hgen. subst pc2.
    case: (Hr) => /= Hpc Hst Ha He Hx Hs. subst pc x.
    case Ek: (camlcall_of_opcode op) => [kk|].
    { have Hok : ccall_ok kk (M.mkState (Cpos p) sp accu env extra sto).
      { have := proj2 (Hl _ _ eq_refl Hf). by rw /l2_instr_pa Ek. }
      have [[s' ->] [σ' Hh]] := progress_ccall _ _ _ _ _ _ _ _ _ _ e _ _ Ek Hf Hs Hst Ha Hgd Hok Hstep.
      by exists op, σ'. }
    case: (Nat.eq_dec (opcode_number op) (opcode_number MAKEBLOCK1)) => Eop; last first.
    { apply: Hgen.
      - move=> op' p' E1 E2. by have [-> _] := Hop' _ _ E1 E2.
      - move=> p' E1 [E2 _]. have [E _] := Hop' MAKEBLOCK1 _ E1 E2. apply: Eop. by rw -E. }
    have {}Eop := opcode_number_inj _ _ Eop. subst op.
    case Elit: (M.is_lit prog p); last first.
    { apply: Hgen.
      - move=> op' p' E1 E2. by have [-> _] := Hop' _ _ E1 E2.
      - move=> p' [<-] [_ [Hlit _]]. move: Elit. rw /M.is_lit. move/Bool.not_true_iff_false => Hn.
        apply: Hn. apply/existsb_exists. exists p. split; [exact/list_elem_of_In|exact: Z.eqb_refl]. }
    case Et: (operand prog (p + 1)) => [[|t|t]|];
      try (apply: Hgen; [move=> op' p' E1 E2; by have [-> _] := Hop' _ _ E1 E2
                        |move=> p' [<-] [_ [_ E]]; by rw Et in E]).
    have Hlit := is_lit_elem prog _ Elit.
    have [[s' ->] [σ' Hh]] := progress_adopt _ _ _ _ _ _ _ _ _ _ _ Hlit Hf Et Hst Ha Hinv Hstep.
    by exists MAKEBLOCK1, σ'.
  Qed.

  (** ** The hypothesis of a loop with the handlers of primitive arrays *)

  Lemma cap_run_pa_refine {m} x y s :
    rtc (cap_step_pa prog (M.clit prog) acc_pc gdp) x y →
    repr_state m x.1 s → repr_gd m (st_heap x.1) → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', cstar prog gd s x.2 s' y.2 ∧ repr_state m' y.1 s' ∧ repr_gd m' (st_heap y.1).
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hrtc. elim: Hrtc m s => {x y} [[σ c]|x y z Hxy _ IH] m s Hr Hgd Hsafe Hacc.
    - exists s, m. split; [exact: cstar_refl|done].
    - case: Hxy IH Hr Hgd => [σ σ' op c Hop Hh|σ σ' c Hgc] IH /= Hr Hgd.
      + have Hsf : step_pa prog (M.clit prog) acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
        case: (step_pa_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd Hsf
                 (Hsafe s (M.star_refl _ _ _)) (Hacc s (M.star_refl _ _ _)))
          => s2 [m2 [Hs2 [Hr2 Hgd2]]].
        case: (IH m2 s2 Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
          => s3 [m3 [Hcs [Hr3 Hgd3]]].
        exists s3, m3. split=> //. apply: (cstar_step _ _ _ _ s2) => //; first exact: M.step_sound.
        have E : l2_bump prog s s2 c =
                 check_bump op (default 0 (operand prog (st_pc σ + 1))) (length (st_stack σ))
                   (length (st_stack σ')) c.
        { have Hst := M.step_sound _ _ _ _ Hs2. move: Hst. rw /M.step /l2_bump.
          case Hd: M.decode => [[i p]|] // _.
          rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr)) (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr2)).
          exact: (proj1 (decode_repr prog acc_pc prog_acc _ _ _ _ _ _ _ _ (rs_pc _ _ _ _ Hr) Hop Hd)). }
        by rw E.
      + case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd Hgc) => m2 [_ [Hr2 Hgd2]].
        exact: IH Hr2 Hgd2 Hsafe Hacc.
  Qed.

  Lemma handler_pa_op op σ σ' : handler_pa prog (M.clit prog) acc_pc gdp op σ σ' → op ∈ loop_ops_pa.
  Proof using Type.
    rw /loop_ops_pa. case=> [{}op {}σ {}σ' _ Hh| |{}op k nt {}σ {}σ' Hk _].
    - apply/elem_of_app. left. exact: handler_pi_op Hh.
    - move=> *. apply/elem_of_app. left. rw /loop_ops_pi /LoopCofix.loop_ops_co /Loop.loop_ops.
      repeat (first [apply list_elem_of_here | apply list_elem_of_further | apply/elem_of_app; left]).
    - apply/elem_of_app. right.
      case: op Hk => // _; repeat (first [apply list_elem_of_here | apply list_elem_of_further]).
  Qed.

  Lemma c_ok_pi_ccall op k σ : camlcall_of_opcode op = Some k → c_ok_pi prog op σ.
  Proof using Type.
    case: op => // _. all: split; [split|split; [by move=> [? E]|by move=> ? E]]; done.
  Qed.

  Lemma c_ok_pa_ccall {m} op kk p sp accu env extra sto stk a e x h o :
    camlcall_of_opcode op = Some kk → operand prog p = Some (Z.of_nat (opcode_number op)) →
    store_inv m h sto → Forall2 (repr_item m h) sp stk → repr_val m h accu a →
    ccall_ok kk (M.mkState (Cpos p) sp accu env extra sto) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    c_ok_pa prog op (St (p + 1) stk a e x h).
  Proof using.
    move=> Ekk Hop Hsi Hst Ha Hok Hstep. split; first exact: c_ok_pi_ccall Ekk.
    move=> k nt. rw (camlcall_kn_of _ _ Ekk) => -[<- <-] /=.
    move: Hstep. rw /M.step; cbn [M.st_pc]. rw (decode_camlcall_pos _ _ _ _ Hop Ekk).
    case: (M.fetch prog (p + 1)) => [ofs|] //; case: (M.fetch_count prog (p + 1 + 1)) => [n|] //;
      cbn iota.
    rw /M.exec. case Ep: M.pop_vals => [[ys sp']|] //; cbn iota => _.
    have Htst := Hok _ _ Ep. cbn [M.st_accu] in Htst.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst). rw Hl => Hys Hsp'.
    have Hk1 : camlcall_nargs kk = S (camlcall_nargs kk - 1) by case: (kk).
    have Hargs : Forall2 (repr_val m h) (accu :: ys) (take (camlcall_nargs kk) (a :: stk))
      by rw Hk1 /=; constructor.
    have Hnt : (camlcall_ntested kk ≤ camlcall_nargs kk)%nat by case: (kk) => /=; lia.
    have Htw : Forall2 (repr_val m h) (take (camlcall_ntested kk) (accu :: ys))
        (take (camlcall_ntested kk) (a :: stk)).
    { have := Forall2_take _ _ _ (camlcall_ntested kk) Hargs. rw take_take.
      by have -> : (camlcall_ntested kk `min` camlcall_nargs kk = camlcall_ntested kk)%nat by lia. }
    split; first by have := Forall2_length _ _ _ Hys; rw length_take Hl; lia.
    apply/Forall_lookup => j w Hwj. have [v [Hvj Hvw]] := Forall2_lookup_r _ _ _ _ _ Htw Hwj.
    exact: arr_tested_tst Hsi Hvw (proj1 (Forall_lookup _ _) Htst _ _ Hvj).
  Qed.

  Theorem vm_safe_pa_of_l2 {m} cap σ0 s0 :
    repr_state m σ0 s0 → repr_gd m (st_heap σ0) → safe prog gd s0 → stack_ok prog gd = true → inv (need_table prog) s0 cap →
    (∀ s, M.star prog gd s0 s → l2_ok_n prog gd na s) →
    (∀ s s', M.star prog gd s0 s → M.step_rel prog gd s (M.Continue s') → l2_pending s) →
    (∀ s, M.star prog gd s0 s → l2_pa_ok prog s) →
    (∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ) →
    accu_ok prog gd s0 →
    vm_safe_pa prog (M.clit prog) acc_pc gdp cap σ0.
  Proof using prog_acc prog_int32 gd_tailcall.
    rw vm_safe_pa_unseal /vm_safe_pa_def.
    move=> Hr Hgd Hsafe Hstk Hinit Hok Hpend Hcok Hinv Hacc σ c Hrun Hb.
    have Hinvσ : adopt_inv prog (M.clit prog) gdp σ.
    { apply: Hinv. exact: (rtc_congruence fst _ _ _ (cap_step_pa_vm_step prog (M.clit prog) acc_pc gdp) Hrun). }
    case: (cap_run_pa_refine (σ0, cap) (σ, c) s0 Hrun Hr Hgd Hsafe Hacc) => /= s [ms [Hcs [Hrs Hgds]]].
    have Hs := cstar_star _ _ _ _ _ _ Hcs.
    have [Hcap Hpost] := stack_cap_run prog gd s0 cap s c Hstk Hinit (λ t Ht, proj1 (Hok t Ht)) Hcs.
    case: (Hok _ Hs) => _ Hl. have Hca := Hcok _ Hs.
    have Hco : ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
        camlcall_of_opcode op = None → l2_instr_pi prog op p s.
    { move=> op p E1 E2 Ek. have := Hca op p E1 E2. by rw /l2_instr_pa Ek. }
    have [o /M.step_sound Ho] := Hsafe _ Hs.
    have Hlen := Forall2_length _ _ _ (rs_stack _ _ _ _ Hrs).
    split; first by clear -Hcap Hlen; move: Hcap; rw /margin; lia.
    (* the L2 step of a handler step *)
    have Href : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ'' →
        ∃ s'' m'', o = M.Continue s'' ∧ repr_state m'' σ'' s''.
    { move=> op Hop σ'' Hh.
      have Hsf : step_pa prog (M.clit prog) acc_pc gdp σ σ'' := ex_intro _ op (conj Hop Hh).
      case: (step_pa_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hrs Hgds Hsf Ho
               (Hacc _ Hs)) => s'' [m'' [Eo [Hr'' _]]].
      by exists s'', m''. }
    (* the capacity after the handler *)
    have Hnext : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
        ∀ σ'', handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ'' →
        ¬ grows op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat.
    { move=> op Hop Hne σ'' Hh Hnf.
      case: (Href _ Hop _ Hh) => s'' [m'' [Eo Hr'']]. subst o.
      move: Ho. rw /M.step. case Hd: M.decode => [[i p]|] // Hex.
      have Hi : i ≠ M.Irestart.
      { move=> Ei. apply: Hne.
        exact: (proj1 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ 0%nat 0%nat 0%nat
                                (rs_pc _ _ _ _ Hrs) Hop Hd)) Ei). }
      have Hfc : is_force i (length (M.st_sp s)) (length (M.st_sp s'')) = false.
      { case Ef: is_force => //. exfalso. apply: Hnf. left. split.
        - exact: (proj2 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ _ _ 0%nat
                                  (rs_pc _ _ _ _ Hrs) Hop Hd)) Ef).
        - rw -Hlen -(Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')).
          move: Ef. rw /is_force. case: i {Hd Hex Hi} => //= *; by apply/Nat.ltb_lt. }
      have := Hpost _ _ _ Hd Hex Hi Hfc. rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')) /margin. lia. }
    (* the pc after the handler: the next L2 state is safe *)
    have Hpcn : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ'' →
        0 ≤ st_pc σ'' ∧ (Z.to_nat (st_pc σ'') < length prog)%nat.
    { move=> op Hop σ'' Hh.
      case: (Href _ Hop _ Hh) => s'' [m'' [Eo Hr'']]. subst o.
      have Hs'' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                 (M.star_refl _ _ _)).
      case: (Hsafe _ Hs'') => o'' /M.step_sound. rw /M.step.
      have := rs_pc _ _ _ _ Hr''. case: (M.st_pc s'') => [q|] /= -> Hd.
      - move: Hd. rw /M.decode /M.fetch. case: Z.ltb_spec => Hq //=.
        case E: nth_error => [w|] //= _. split; first lia. apply/nth_error_Some. by rw E.
      - case: (operand_inv _ _ _ prog_acc) => ? Hla. split; [done|exact: lookup_lt_Some Hla]. }
    have Hprog := progress_pa _ _ _ Hrs Hgds Hinvσ (λ op p E1 E2, conj (Hl op p E1 E2) (Hca op p E1 E2)) Ho.
    clear Href Hinvσ.
    case: o Ho Hprog => s' Ho /=; last by left.
    have Hpd := Hpend _ _ Hs (M.step_complete _ _ _ _ Ho).
    move=> [op [σ' [Hop Hh]]]. right. exists op, σ'.
    split; first exact: handler_pa_op Hh.
    split; first exact Hop. split; first exact Hh.
    have Hpc := rs_pc _ _ _ _ Hrs.
    split; last split; last (split; [exact: Hnext Hop | exact: Hpcn Hop]).
    - case Ek: (camlcall_of_opcode op) => [kk|].
      { case Epc: (M.st_pc s) Hpc => [p|] /= Hpc; last first.
        { move: Hop. rw Hpc prog_acc => -[/Nat2Z.inj E].
          have Eo : op = ACCUMULATE by apply: opcode_number_inj; rw -E.
          by subst op. }
        have Hop' : operand prog p = Some (Z.of_nat (opcode_number op)) by rw -Hpc.
        have Hok' : ccall_ok kk s by have := Hca op p Epc Hop'; rw /l2_instr_pa Ek.
        have Es : s = M.mkState (Cpos p) (M.st_sp s) (M.st_accu s) (M.st_env s) (M.st_extra s) (M.st_store s).
        { by case: (s) Epc => /= ? ? ? ? ? ? ->. }
        have Ef : Loop.fetched σ = St (p + 1) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) (st_heap σ).
        { by rw -Hpc; case: (σ). }
        rw Ef. rw Es in Hok' Ho.
        exact: c_ok_pa_ccall Ek Hop' (rs_store _ _ _ _ Hrs) (rs_stack _ _ _ _ Hrs) (rs_accu _ _ _ _ Hrs) Hok' Ho. }
      have Hnc : ∀ k nt, camlcall_kn op = Some (k, nt) → False.
      { move=> k nt. by case: op Ek {Hop Hh}. }
      rw /c_ok_pa. apply: (fun H => conj H (λ k nt E, False_ind _ (Hnc k nt E))).
      have Hnx : ∃ o', M.step prog gd s' = Some o'.
      { have Hs' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                  (M.star_refl _ _ _)).
        case: (Hsafe _ Hs') => o' /M.step_sound Ho'. by exists o'. }
      case Epc: (M.st_pc s) Hpc => [p|] /= Hpc; last first.
      { have Eop : op = ACCUMULATE.
        { move: Hop. rw Hpc prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
        subst op. split; first by split. split; [by move=> [? E] | by move=> ? E]. }
      have Hx : l2_extra s.
      { have := Hpd _ Epc. have := Types.stack_max_tagged. rw /l2_extra. move: Hcap Hb. rw /margin. lia. }
      case Epop: (PrimInt.prim_op_of_opcode op) => [pop|].
      + apply: (progress_c_ok_i prog gd acc_pc fw prog_acc prog_int32 _ _ _ _ _ Hrs Hop Epop Hx _ Ho).
        have := Hco op _ Epc. rw -Hpc => /(_ Hop Ek). rw /l2_instr_pi Epop. by case.
      + case Epg: (PrimInt.prim_op_of_opcode_g op) => [pg|].
        { apply: (progress_c_ok_ig prog gd acc_pc fw prog_acc prog_int32 _ _ _ _ _ Hrs Hop Epg Hx _ Ho).
          have := Hco op _ Epc. rw -Hpc => /(_ Hop Ek). rw /l2_instr_pi Epop Epg. by case. }
        case: (Nat.eq_dec (opcode_number op) (opcode_number SUBSTINSTANCE)) => Eu.
        { rw (opcode_number_inj _ _ Eu). exact: c_ok_pi_inst. }
        have Hu : op ≠ SUBSTINSTANCE by move=> E; apply: Eu; rw E.
        split; last (split; [by move=> [? E]; rw Epop in E | by move=> ? E; rw Epg in E]).
        apply: (progress_c_ok_co prog gd acc_pc fw prog_acc prog_int32 _ _ _ _ Hrs Hop _ Hx Ho Hnx).
        move=> p' Hp'. have ? : p' = p by congruence. subst p'. rw Hpc in Hop.
        split; [exact: Hl _ _ Epc Hop | exact: l2_instr_pi_co _ _ _ _ Epop Epg Hu (Hco _ _ Epc Hop Ek)].
    - move=> ? nf Hnf. subst op.
      case Epc: (M.st_pc s) Hpc => [p|] /= Hpc; last first.
      { move: Hop. rw Hpc prog_acc => -[E].
        vm_compute in E. discriminate E. }
      move: Ho. rw /M.step. case Hd: M.decode => [[i p']|] // _.
      have [nvars [start [typlbls [lbls [Ei Hll]]]]] :
        ∃ nvars start typlbls lbls, i = M.Iclosurecofix nvars start typlbls lbls ∧
          length lbls = Z.to_nat nf.
      { move: Hd. rw Epc /M.decode; cbn beta iota. rw fetch_operand -Hpc Hop; cbn beta iota.
        rw M.opcode_of_word_number; cbn beta iota zeta.
        case Enf: M.fetch_count => [nfn|] //; cbn beta iota zeta.
        case: M.fetch_count => [nvn|] //; cbn beta iota zeta.
        case: M.fetch_count => [stn|] //; cbn beta iota zeta.
        case: M.fetch_labels => [typl|] //; cbn beta iota zeta.
        case El2: M.fetch_labels => [lbls|] //; cbn beta iota zeta.
        move=> [<- _]. eexists _, _, _, _. split; first reflexivity.
        have [-> _] := fetch_labels_lbls _ _ _ _ _ El2. rw length_fmap length_seq.
        have := fetch_count_inv _ _ _ Enf. rw Hnf => -[->]. by rw Nat2Z.id. }
      subst i.
      have := stack_cap_closurecofix prog gd s0 cap s c _ _ _ _ _ Hstk Hinit
                (λ t Ht, proj1 (Hok t Ht)) Hcs Hd.
      rw Hll Hlen /margin. lia.
  Qed.
End safe_parray.
