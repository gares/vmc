(** * Progress and stack capacity for the machine with cofixpoints

    Refine/Progress.v and Refine/Safe.v give L2 → L3 progress and the
    precondition [Loop.vm_safe_full] of the verified C loop for the full
    machine [vm_step_full], on the L2 runs that execute no cofixpoint
    instruction ([Progress.l2_nocofix]). This file states the same for
    the machine with cofixpoints ([vm_step_co], Repr/ModelCofix.v),
    without that restriction:

    - [progress_co], [progress_c_ok_co]: if L2 steps from [s], an L3 state
      representing [s] is [final] or makes a handler step of [handler_co],
      within [c_ok_co]. Besides [Progress.l2_instr], the conditions that
      L2 safety does not give are [l2_instr_co]: static ones, the [int]
      bound and the labels of CLOSURECOFIX, and a dynamic one, the [int]
      bound on the number of arguments of a forced accumulator. For
      compiled code they are discharged as those of [l2_instr]: the
      static ones by the code bounds of Machine/CodeBound.v, the dynamic
      one by the L1–L2 simulation, which gives [Dyn.co_args_code] (the
      arguments of a forced cofixpoint fill the arity of its body, the
      operand of the GRAB of its code) on the runs of compiled code
      (Main/SliceSafe.v, [l2_pi_ok_of_bound]). The other premises of the
      cofixpoint handlers come from the L2 step and the store invariant
      ([Repr.store_inv]: the block of a cell has the fields SETFIELD
      writes and MAKESWITCHBLOCK / PROJ read).
    - [cap_run_co_refine]: L3 runs with the ghost capacity
      ([ModelCofix.cap_step_co]) are matched by L2 runs with the ghost
      capacity ([StackCheck.cstar]): [Capacity.check_bump] and
      [StackCheck.instr_bump] agree on every instruction, forcing
      included.
    - [vm_safe_co_of_l2]: [LoopCofix.vm_safe_co] from L2 safety, with the
      hypotheses of [Safe.vm_safe_full_of_l2] other than
      [Safe.l2_nocofix_ok]. The capacity facts are those of
      Machine/StackCheck.v: [stack_cap_run] (six free words, also after a
      handler that is neither RESTART nor a forcing step) and
      [stack_cap_closurecofix] ([nfuncs + 2] more words before
      CLOSURECOFIX). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values Capacity StackCheck.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelExt ModelCofix.
From VMC.Repr Require Types Loop LoopCofix.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Repr Sim SimExt SimFix SimSwitch SimCofix Progress Boundary Safe.
Local Open Scope Z_scope.

(** The conditions of the cofixpoint handlers ([c_ok_z]) that L2 does
    not check: the C computes [nfunc + nvars + 3] in an [int]; the labels
    of the type and body tables are in the code; forcing a cofixpoint
    passes [nargs + 1] to [rocq_ensure_stack] as an [int]. [p] is the
    position of the opcode, [s] the state. *)
Definition l2_instr_co (prog : M.code) (op : opcode) (p : Z) (s : M.state) : Prop :=
  let pc := p + 1 in
  let len := Z.of_nat (length prog) in
  match op with
  (* the accumulator of a forced cofixpoint has fewer than [2^31 - 1]
     arguments: the C passes [nargs + 1] to its stack check as an [int] *)
  | MAKESWITCHBLOCK | PROJ => ∀ atom args, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
      tag_of atom = Some atom_cofix_tag → accu_args (M.st_store s) (M.st_accu s) = Some args →
      Z.of_nat (length args) ≤ 2 ^ 31 - 2
  | CLOSURECOFIX => ∀ nf nv st, operand prog pc = Some nf → operand prog (pc + 1) = Some nv →
      operand prog (pc + 2) = Some st →
      nf + nv + 3 < 2 ^ 31 ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ len ∧ 0 ≤ lbl_at prog (pc + 3 + nf) j ≤ len
  (* the machine with cofixpoints has no handler for the instructions of
     primitive integers (they are those of Repr/ModelInt63.v) *)
  | CHECKADDINT63 | CHECKSUBINT63 | CHECKMULINT63 | CHECKDIVINT63 | CHECKMODINT63 | CHECKDIVSINT63 | CHECKMODSINT63 | CHECKLXORINT63 | CHECKLORINT63 | CHECKLANDINT63 | CHECKLSLINT63 | CHECKLSRINT63 | CHECKASRINT63 | CHECKEQINT63 | CHECKLTINT63 | CHECKLEINT63 | CHECKLTSINT63 | CHECKLESINT63 | CHECKCOMPAREINT63 | CHECKCOMPARESINT63
  | CHECKADDCINT63 | CHECKSUBCINT63 | CHECKADDCARRYCINT63 | CHECKSUBCARRYCINT63 | CHECKMULCINT63
  | CHECKDIVEUCLINT63 | CHECKDIV21INT63 | CHECKHEAD0INT63 | CHECKTAIL0INT63 | CHECKADDMULDIVINT63 => False
  (* nor for SUBSTINSTANCE (Repr/ModelInst.v), nor for the calls of
     primitive arrays (Repr/ModelParrayStep.v) *)
  | SUBSTINSTANCE => False
  | CHECKCAMLCALL1 | CHECKCAMLCALL2 | CHECKCAMLCALL2_1 | CHECKCAMLCALL3_1 => False
  | _ => True
  end.

Definition l2_co_ok (prog : M.code) (s : M.state) : Prop :=
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr_co prog op p s.

(** The opcodes of [handler_z]; the others ask nothing of the cofixpoint
    conditions. *)
Lemma op_cofix_cases prog op :
  op = MAKESWITCHBLOCK ∨ op = PROJ ∨ op = CLOSURECOFIX ∨ op = SETFIELD ∨
  (∀ p s, ¬ l2_instr_co prog op p s) ∨
  ((∀ s, l2_nocofix op s) ∧ (∀ σ, c_ok_z prog op σ)).
Proof. case: op; first [by do 5 right | by do 4 right; left=> ? ? /= [] | tauto]. Qed.

Section safe_cofix.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).

  (** ** Values with a tag are blocks of the heap *)

  Lemma tag_word_inv {m} h st v w t :
    store_inv m h st → repr_val m h v w → tag_of v = Some t →
    (∀ t, v ≠ Vblock t []) → (∀ cps env i, v ≠ Vinfix cps env i) →
    ∃ b fs, w = WPtr b ∧ h !! b = Some (Block t fs).
  Proof using Type.
    move=> Hs Hv Ht Hna Hni. inversion Hv; subst; simpl in Ht; try discriminate Ht.
    all: try (by case: (Hna _ eq_refl)); try (by case: (Hni _ _ _ eq_refl)).
    all: try match goal with Hs' : store_inv ?m0 _ _, H : ?m0 !! _ = Some _ |- _ =>
           have [? [? [? [_ [? _]]]]] := si_cell _ _ _ _ _ Hs' _ _ H end.
    all: case: Ht => <-; by eexists _, _; split; [reflexivity|eassumption].
  Qed.

  (** The atom of a cofixpoint, in the heap. *)
  Lemma cofix_atom_inv {m} h st accu a atom t :
    store_inv m h st → repr_val m h accu a → sfield st accu 2 = Some atom →
    (∀ cps env i, accu ≠ Vinfix cps env i) →
    tag_of atom = Some t → (∀ t, atom ≠ Vblock t []) → (∀ cps env i, atom ≠ Vinfix cps env i) →
    t = atom_cofix_tag ∨ t = atom_cofixevaluated_tag →
    ∃ bm tm fm ba fa fs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧
      fm !! 2%nat = Some (WPtr ba) ∧ h !! ba = Some (Block t fa) ∧ atom = Vblock t fs ∧
      Forall2 (repr_val m h) fs fa ∧ (M.is_accu accu = true → tm = Closure_tag).
  Proof using Type.
    move=> Hs Ha Hf Hni Ht Hna Hni2 Ht67.
    have [bm [[tm fm] [wa [? [Hbm [Hwa Hat]]]]]] := sfield_inv acc_pc fw _ _ _ _ _ _ Hs Ha Hf Hni. subst a.
    have Hacc : M.is_accu accu = true → tm = Closure_tag.
    { rw (is_accu_block acc_pc fw _ _ _ _ _ Hs Ha Hbm). by move/Z.eqb_eq. }
    have [ba [fa [? Hba]]] := tag_word_inv _ _ _ _ _ Hs Hat Ht Hna Hni2. subst wa.
    have [fs [? Hfs]] := cofix_atom_repr acc_pc fw _ _ _ _ _ _ _ Hs Hat Hba Ht67 Ht.
    exists bm, tm, fm, ba, fa, fs. by split_and!.
  Qed.

  (** The condition of [c_ok] on the atom of a matched or projected
      accumulator. *)
  Lemma atom_c_ok {m} h st accu bm tm fm atw atom t :
    store_inv m h st → repr_val m h accu (WPtr bm) → h !! bm = Some (Block tm fm) →
    fm !! 2%nat = Some atw → sfield st accu 2 = Some atom → tag_of atom = Some t →
    (∀ t, atom ≠ Vblock t []) → (∀ cps env i, atom ≠ Vinfix cps env i) → 0 ≤ t < 256 →
    ∃ b t fs, atw = WPtr b ∧ h !! b = Some (Block t fs) ∧ 0 ≤ t < 256.
  Proof using Type.
    move=> Hs Ha Hbm Hatw Ef Etg Hna Hni2 Htb.
    have [wa [Hwa Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
    move: Hwa; rw /= Hatw => -[?]; subst wa.
    have [b [fs [-> Hb]]] := tag_word_inv _ _ _ _ _ Hs Hat Etg Hna Hni2.
    by exists b, t, fs.
  Qed.

  (** The atom of an accumulator whose field 2 points to a block of tag
      [Atom_cofix_tag] has the tag [atom_cofix_tag]. *)
  Lemma cofix_atom_tag {m} h st accu bm tm fm ba fa atom t :
    store_inv m h st → repr_val m h accu (WPtr bm) → h !! bm = Some (Block tm fm) →
    fm !! 2%nat = Some (WPtr ba) → h !! ba = Some (Block Atom_cofix_tag fa) →
    sfield st accu 2 = Some atom → tag_of atom = Some t → (∀ cps env i, atom ≠ Vinfix cps env i) →
    t = atom_cofix_tag.
  Proof using Type.
    move=> Hs Ha Hbm Hfm Hba Ef Etg Hni.
    have [wa [Hwa Hat]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hs Ha Hbm Ef.
    move: Hwa; rw /= Hfm => -[?]; subst wa.
    have := word_tag_of acc_pc fw _ _ _ _ _ Hs Hat Etg Hni. rw /= Hba /=. by case=> <-.
  Qed.

  (** The bound of [c_ok_z] on the arguments of a forced accumulator, from
      [l2_instr_co]. *)
  Lemma cofix_nargs_bound {m} h st accu bm bl args :
    store_inv m h st → repr_val m h accu (WPtr bm) → h !! bm = Some bl →
    accu_args st accu = Some args → Z.of_nat (length args) ≤ 2 ^ 31 - 2 →
    (2 < length bl.(blk_fields))%nat →
    Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1.
  Proof using Type.
    move=> Hs Ha Hbm Eargs Hb H2.
    have := Forall2_length _ _ _ (accu_args_repr acc_pc fw _ _ _ _ _ _ _ Hs Ha Hbm Eargs).
    rw length_drop. lia.
  Qed.

  (** An accumulator with arguments is a block of tag [Closure_tag]. *)
  Lemma accu_args_tag {m} h st v b bl args :
    store_inv m h st → repr_val m h v (WPtr b) → h !! b = Some bl → accu_args st v = Some args →
    bl.(blk_tag) = Closure_tag.
  Proof using Type.
    move=> Hs Hv Hb. inversion Hv; subst => //=.
    - match goal with H : h !! b = Some (Block Closure_tag _) |- _ => rw Hb in H; case: H => ? end.
      by subst bl.
    - have [c [wa [ws [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hs _ _ ltac:(eassumption).
      rw Hb in Hb'. case: Hb' => ?. by subst bl.
  Qed.

  Local Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count M.fetch_labels
          M.code_val M.block_index field sfield tag_of accu_args set_atom M.fields_from
          M.saved_stack M.is_accu proj_atom
          Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb Z.shiftr Z.land Z.modulo Z.pow].

  (** ** Progress *)

  Theorem progress_co {m} σ s o :
    repr_state m σ s → repr_gd m (st_heap σ) →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_instr_n prog gd na op p s ∧ l2_instr_co prog op p s) →
    M.step prog gd s = Some o →
    match o with
    | M.Halt _ => final prog σ (st_accu σ)
    | M.Continue _ =>
        ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
          handler_co prog acc_pc gdp op (Loop.fetched σ) σ'
    end.
  Proof.
    move=> Hr Hgd Hl Hstep.
    (* the states that run no cofixpoint instruction: [Progress.progress] *)
    have Hfull : (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
                    l2_nocofix op s) →
      match o with
      | M.Halt _ => final prog σ (st_accu σ)
      | M.Continue _ =>
          ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
            handler_co prog acc_pc gdp op (Loop.fetched σ) σ'
      end.
    { move=> Hnc.
      have Hp : match o with
                | M.Halt _ => final prog σ (st_accu σ)
                | M.Continue _ =>
                    ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
                      handler_full prog acc_pc gdp op
                        (St (st_pc σ + 1) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) (st_heap σ)) σ'
                end
        := Progress.progress prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall
             _ _ _ Hr Hgd (λ op p E1 E2, proj1 (Hl op p E1 E2)) Hnc Hstep.
      destruct o as [s'|s'];
        first [exact: Hp
              |case: Hp => op [σ' [Hop Hh]]; exists op, σ'; split; [exact Hop|left; exact Hh]]. }
    case: σ Hr Hgd Hfull => pc stk a e x h Hr Hgd Hfull.
    case: s Hr Hl Hstep Hfull => pc2 sp accu env extra sto Hr Hl Hstep Hfull.
    case: (Hr) => /= Hpc Hst Ha He Hx Hs. subst x.
    case: pc2 Hpc Hr Hl Hstep Hfull => [p|] /= Hpc Hr Hl Hstep Hfull; last by apply: Hfull.
    subst pc.
    have [op Hf] : ∃ op, operand prog p = Some (Z.of_nat (opcode_number op)).
    { move: Hstep. rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota.
      case Ef: (M.fetch prog p) => [w|]; last by move=> /= E; discriminate E.
      case Eo: (M.opcode_of_word w) => [op|]; last by move=> /= E; discriminate E.
      move=> _.
      exists op. rw -fetch_operand Ef. by rw (M.opcode_of_word_number_inv _ _ Eo). }
    have Hop' : ∀ op' p', Cpos p = Cpos p' → operand prog p' = Some (Z.of_nat (opcode_number op')) →
                op' = op.
    { move=> op' p' [<-]. rw Hf => -[/Nat2Z.inj E]. by rw (opcode_number_inj _ _ E). }
    have [Hl0 Hlco] := Hl _ _ eq_refl Hf.
    have Hnco : l2_nocofix op (M.mkState (Cpos p) sp accu env extra sto) →
      match o with
      | M.Halt _ => final prog (St p stk a e (Z.of_nat extra) h) a
      | M.Continue _ =>
          ∃ op σ', operand prog p = Some (Z.of_nat (opcode_number op)) ∧
            handler_co prog acc_pc gdp op (Loop.fetched (St p stk a e (Z.of_nat extra) h)) σ'
      end.
    { move=> Hn. apply: Hfull => op' p' Hp' Ho'. by rw (Hop' _ _ Hp' Ho'). }
    case: (op_cofix_cases prog op) => [?|[?|[?|[?|[Hi|[Hn _]]]]]];
      last (by apply: Hnco); try (by case: (Hi _ _ Hlco)); subst op.
    (* MAKESWITCHBLOCK *)
    - case: Hl0 => _ [Hat [Hni _]]. move: Hstep; dec Hf; simpl_exec.
      case Etofs: M.fetch => [tofs|] //; simpl_exec. case Esofs: M.fetch => [sofs|] //; simpl_exec.
      case Ean: M.fetch_count => [annot|] //; simpl_exec.
      case Esz: M.fetch_count => [sz|] //; simpl_exec.
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [Hna [Hni2 _]] := Hat _ Ef.
      have Hsofs : operand prog (p + 1 + 1) = Some sofs by rw -fetch_operand.
      case: (Z.eqb_spec t atom_cofix_tag) => [E6|N6]; simpl_exec.
      + case Ef0: (field atom 0) => [f2|] //; simpl_exec.
        case Ecv: (M.code_val f2) => [cp|] //; simpl_exec.
        case Eargs: (accu_args sto accu) => [args|] // [<-].
        have [bm [tm [fm [ba [fa [fs [? [Hbm [Hfm [Hba [? [Hfs _]]]]]]]]]]]] :=
          cofix_atom_inv _ _ _ _ _ _ Hs Ha Ef Hni Etg Hna Hni2 (or_introl E6).
        subst a atom t.
        have Htm : ordinary_block (Block tm fm).
        { eapply repr_val_ordinary; [exact Hs|exact Ha|done|exact Hbm|..]; move=> * ?; subst; simpl in *; congruence. }
        have Ef0' : fs !! 0%nat = Some f2 by rw -nth_error_lookup; exact: Ef0.
        have [f [Hfa Hf2]] := Forall2_lookup_l _ _ _ _ _ Hfs Ef0'.
        have [c Hc] : ∃ c, ∀ pc stk a e x, closure_code (St pc stk a e x h) f = Some c
          by eapply code_val_inv'; eassumption.
        eexists MAKESWITCHBLOCK, _. split; first done. right.
        exact: (hz_makeswitchblock_cofix prog acc_pc gdp (p + 1) stk (WPtr bm) e (Z.of_nat extra) h
                  sofs bm tm fm ba fa f c Hsofs eq_refl Hbm Htm Hfm Hba Hfa (Hc _ _ _ _ _)).
      + case: (Z.eqb_spec t atom_cofixevaluated_tag) => [E7|N7]; simpl_exec.
        * case Ef1: (field atom 1) => [r|] // [<-].
          have [bm [tm [fm [ba [fa [fs [? [Hbm [Hfm [Hba [? [Hfs _]]]]]]]]]]]] :=
            cofix_atom_inv _ _ _ _ _ _ Hs Ha Ef Hni Etg Hna Hni2 (or_intror E7).
          subst a atom t.
          have Htm : ordinary_block (Block tm fm).
          { eapply repr_val_ordinary; [exact Hs|exact Ha|done|exact Hbm|..]; move=> * ?; subst; simpl in *; congruence. }
          have Ef1' : fs !! 1%nat = Some r by rw -nth_error_lookup; exact: Ef1.
          have [r3 [Hr3 _]] := Forall2_lookup_l _ _ _ _ _ Hfs Ef1'.
          eexists MAKESWITCHBLOCK, _. split; first done. right.
          exact: (hz_makeswitchblock_cofixeval prog acc_pc gdp (p + 1) stk (WPtr bm) e
                    (Z.of_nat extra) h sofs bm tm fm ba fa r3 Hsofs eq_refl Hbm Htm Hfm Hba Hr3).
        * move=> _.
          have Hno : l2_nocofix MAKESWITCHBLOCK (M.mkState (Cpos p) sp accu env extra sto).
          { move=> atom' Ef' t' Et'.
            have Ef'' : sfield sto accu 2 = Some atom' := Ef'. rw Ef in Ef''. case: Ef'' => ?; subst atom'.
            rw Etg in Et'. case: Et' => ?; subst t'. by split. }
          have := Hnco Hno. rw Hf => H. exact: H.
    (* PROJ *)
    - case: Hl0 => Hat [Hni _]. move: Hstep; dec Hf; simpl_exec.
      case En: M.fetch_count => [n|] //; simpl_exec.
      case Eacc: (M.is_accu accu); simpl_exec; last first.
      { move=> _.
        have Hno : l2_nocofix PROJ (M.mkState (Cpos p) sp accu env extra sto).
        { move=> Eacc'. have E : M.is_accu accu = true := Eacc'. by rw Eacc in E. }
        have := Hnco Hno. rw Hf => H. exact: H. }
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      case Etg: (tag_of atom) => [t|] //; simpl_exec.
      have [Hna [Hni2 _]] := Hat Eacc _ Ef.
      case: (Z.eqb_spec t atom_cofix_tag) => [E6|N6]; simpl_exec.
      + case Ef0: (field atom 0) => [f2|] //; simpl_exec.
        case Ecv: (M.code_val f2) => [cp|] //; simpl_exec.
        case Eargs: (accu_args sto accu) => [args|] // [<-].
        have [bm [tm [fm [ba [fa [fs [? [Hbm [Hfm [Hba [? [Hfs Htm]]]]]]]]]]]] :=
          cofix_atom_inv _ _ _ _ _ _ Hs Ha Ef Hni Etg Hna Hni2 (or_introl E6).
        have ? := Htm Eacc. subst a atom t tm.
        have Ef0' : fs !! 0%nat = Some f2 by rw -nth_error_lookup; exact: Ef0.
        have [f [Hfa Hf2]] := Forall2_lookup_l _ _ _ _ _ Hfs Ef0'.
        have [c Hc] : ∃ c, ∀ pc stk a e x, closure_code (St pc stk a e x h) f = Some c
          by eapply code_val_inv'; eassumption.
        eexists PROJ, _. split; first done. right.
        exact: (hz_proj_cofix prog acc_pc gdp (p + 1) stk (WPtr bm) e (Z.of_nat extra) h
                  bm fm ba fa f c eq_refl Hbm Hfm Hba Hfa (Hc _ _ _ _ _)).
      + case: (Z.eqb_spec t atom_cofixevaluated_tag) => [E7|N7]; simpl_exec.
        * case Ef1: (field atom 1) => [r|] // [<-].
          have [bm [tm [fm [ba [fa [fs [? [Hbm [Hfm [Hba [? [Hfs Htm]]]]]]]]]]]] :=
            cofix_atom_inv _ _ _ _ _ _ Hs Ha Ef Hni Etg Hna Hni2 (or_intror E7).
          have ? := Htm Eacc. subst a atom t tm.
          have Ef1' : fs !! 1%nat = Some r by rw -nth_error_lookup; exact: Ef1.
          have [r3 [Hr3 _]] := Forall2_lookup_l _ _ _ _ _ Hfs Ef1'.
          eexists PROJ, _. split; first done. right.
          exact: (hz_proj_cofixeval prog acc_pc gdp (p + 1) stk (WPtr bm) e (Z.of_nat extra) h
                    bm fm ba fa r3 eq_refl Hbm Hfm Hba Hr3).
        * move=> _.
          have Hno : l2_nocofix PROJ (M.mkState (Cpos p) sp accu env extra sto).
          { move=> _ atom' Ef' t' Et'.
            have Ef'' : sfield sto accu 2 = Some atom' := Ef'. rw Ef in Ef''. case: Ef'' => ?; subst atom'.
            rw Etg in Et'. case: Et' => ?; subst t'. by split. }
          have := Hnco Hno. rw Hf => H. exact: H.
    (* CLOSURECOFIX: fresh blocks, and a collection that frees nothing *)
    - move: Hstep; dec Hf; simpl_exec.
      case Hnf: M.fetch_count => [nf|] //; simpl_exec.
      case Hnv: M.fetch_count => [nv|] //; simpl_exec.
      case Hst0: M.fetch_count => [st|] //; simpl_exec.
      case El1: M.fetch_labels => [typl|] //; simpl_exec.
      case El2: M.fetch_labels => [lbls|] //; simpl_exec.
      case: (Nat.ltb_spec st (length lbls)) => Hlt //=.
      case Ep: M.pop_vals => [[fvs sp']|] //= [<-] /=.
      have [Elbls Hin] := fetch_labels_lbls _ _ _ _ _ El2.
      have Lnf : length lbls = nf by rw Elbls length_fmap length_seq.
      have Hst' : Forall2 (repr_item m h) (if nv is O then sp else SVal accu :: sp)
                    (if bool_decide (0 < Z.of_nat nv) then a :: stk else stk).
      { destruct nv; [rw bool_decide_false; [done|lia] | rw bool_decide_true; [by constructor|lia]]. }
      have Hnvl : (Z.to_nat (Z.of_nat nv) ≤
                   length (if bool_decide (0 < Z.of_nat nv)%Z then a :: stk else stk))%nat.
      { have := Forall2_length _ _ _ Hst'. case: (M.pop_vals_inv _ _ _ _ Ep) => -> <-.
        rw length_app length_map. lia. }
      have Hlen : (Z.to_nat (p + 1 + 3 + 2 * Z.of_nat nf) ≤ length prog)%nat.
      { have [w Hw] := Hin (nf - 1)%nat ltac:(lia). case: (operand_inv _ _ _ Hw) => _ Hl'.
        have := lookup_lt_Some _ _ _ Hl'. lia. }
      have [bt Hbt] := fresh_key h.
      set BT := Block Abstract_tag (WCode <$> lbls_at prog (p + 1 + 3) (Z.to_nat (Z.of_nat nf))).
      have [bs [Hbl [Hbnd Hbfr]]] := fresh_keys (<[bt := BT]> h) (nf + (nf + nf)).
      set bas := take nf bs. set bfs := take nf (drop nf bs). set bxs := drop nf (drop nf bs).
      have Ebs : bs = bas ++ bfs ++ bxs by rw /bas /bfs /bxs !take_drop.
      have Hlas : length bas = Z.to_nat (Z.of_nat nf) by rw /bas length_take; lia.
      have Hlfs : length bfs = Z.to_nat (Z.of_nat nf) by rw /bfs length_take length_drop; lia.
      have Hlxs : length bxs = Z.to_nat (Z.of_nat nf) by rw /bxs !length_drop; lia.
      have [ba Hba] : is_Some (bas !! Z.to_nat (Z.of_nat st)) by apply: lookup_lt_is_Some_2; lia.
      rw Ebs in Hbnd Hbfr.
      have Hnf' := fetch_count_inv _ _ _ Hnf. have Hnv' := fetch_count_inv _ _ _ Hnv.
      have Hst0' := fetch_count_inv _ _ _ Hst0.
      eexists CLOSURECOFIX, _. split; first done. right.
      apply: (hz_closurecofix prog acc_pc gdp (p + 1) stk a e (Z.of_nat extra) h
                (Z.of_nat nf) (Z.of_nat nv) (Z.of_nat st) bt (<[bt := BT]> h) bas bfs bxs ba).
      all: first [exact: collect_id | eassumption | lia].
    (* SETFIELD *)
    - clear Hfull Hnco Hl Hl0 Hlco Hr. move: Hstep; dec Hf; simpl_exec.
      case En: M.fetch_count => [n|] //; simpl_exec.
      case: accu Ha => [?|? ?|? ? ?|?|?|?|? ? ?|?|l|?|? ?|?] Ha; cbn beta iota => //.
      case: n En => [|[|[|?]]] En; cbn beta iota => //.
      case: sp Hst => [|[v|?|?] sp] Hst; cbn beta iota => //.
      case Esa: (set_atom sto l v) => [sto'|] //= [<-].
      have [b [Hml ?]] : ∃ b, m !! l = Some b ∧ a = WPtr b
        by inversion Ha; subst; eexists; split; [eassumption|reflexivity].
      subst a.
      have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hs _ _ Hml.
      have [w [rest ?]] : ∃ w rest, stk = w :: rest by inversion Hst; subst; eexists _, _.
      subst stk.
      have Hop2 : operand prog (p + 1) = Some 2 := fetch_count_inv _ _ _ En.
      eexists SETFIELD, _. split; first done. right.
      apply: (hz_setfield prog acc_pc gdp (p + 1) (w :: rest) (WPtr b) e (Z.of_nat extra) h 2 b _
                w rest Hop2 _ eq_refl Hb _ _ eq_refl); [lia|done|rw /=; lia].
  Qed.

  Theorem progress_c_ok_co {m} σ s s' op :
    repr_state m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    (∀ p, M.st_pc s = Cpos p → l2_instr_n prog gd na op p s ∧ l2_instr_co prog op p s) →
    l2_extra s →
    M.step prog gd s = Some (M.Continue s') → (∃ o', M.step prog gd s' = Some o') →
    c_ok_co prog op (Loop.fetched σ).
  Proof.
    case: σ => pc stk a e x h. case: s => pc2 sp accu env extra sto.
    move=> [/= Hpc Hst Ha He Hx Hs] Hop Hl Hex Hstep Hnext. subst x.
    case: pc2 Hpc Hl Hex Hstep => [p|] /= Hpc Hl Hex Hstep; subst pc; last first.
    { have Eop : op = ACCUMULATE.
      { move: Hop. rw prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
      subst op. by split. }
    case: (Hl _ eq_refl) => Hl1 Hl2.
    have Hxb : 0 ≤ Z.of_nat extra ≤ tagged_max by move: Hex; rw /l2_extra /=; lia.
    case: (op_cofix_cases prog op) => [?|[?|[?|[?|[Hi|[Hn Hz]]]]]]; try subst op;
      try (by case: (Hi _ _ Hl2)).
    (* MAKESWITCHBLOCK *)
    - split; [|split].
      2: { move=> sofs /= Hsofs. case: Hl1 => Hs1 _.
        move: Hstep; dec Hop; simpl_exec.
        case Et: M.fetch => [tofs|] //; simpl_exec. case Es: M.fetch => [sofs'|] //; simpl_exec.
        case: M.fetch_count => [?|] //; simpl_exec. case Esz: M.fetch_count => [sz|] // _.
        have Ht : operand prog (p + 1) = Some tofs by rw -fetch_operand.
        have Hs' : operand prog (p + 1 + 1) = Some sofs' by rw -fetch_operand.
        have Hz := fetch_count_inv _ _ _ Esz.
        rw Hsofs in Hs'. case: Hs' => ?. subst sofs'.
        have Hz' : operand prog (p + 1 + 3) = Some (Z.of_nat sz) by rw -Hz; f_equal; lia.
        case: (Hs1 _ _ _ Ht Hsofs Hz') => _ [? _]. lia. }
      2: { move=> bm tm fm ba fa /= Ea Hbm Hfm Hba. subst a.
        case: Hl1 => _ [Hat _].
        move: Hstep; dec Hop; simpl_exec.
        case: M.fetch => [?|] //; simpl_exec. case: M.fetch => [?|] //; simpl_exec.
        case: M.fetch_count => [?|] //; simpl_exec. case: M.fetch_count => [?|] //; simpl_exec.
        case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
        case Etg: (tag_of atom) => [t|] //; simpl_exec.
        have [_ [Hni2 _]] := Hat _ Ef.
        have ? := cofix_atom_tag _ _ _ _ _ _ _ _ _ _ Hs Ha Hbm Hfm Hba Ef Etg Hni2. subst t.
        rw Z.eqb_refl; simpl_exec.
        case: (field atom 0) => [?|] //; simpl_exec. case: M.code_val => [?|] //; simpl_exec.
        case Eargs: (accu_args sto accu) => [args|] // _.
        split; first exact: Hxb.
        split; first exact: (accu_args_tag _ _ _ _ (Block tm fm) _ Hs Ha Hbm Eargs).
        apply: (cofix_nargs_bound _ _ _ _ (Block tm fm) _ Hs Ha Hbm Eargs (Hl2 _ _ Ef Etg Eargs)).
        have := lookup_lt_Some _ _ _ Hfm. rw /=. lia. }
      case: Hl1 => Hs1 [Hat Hni]. split; first exact: Hs1.
      move=> bm tm fm atw /= Ea Hbm Hatw. subst a.
      move: Hstep; dec Hop; simpl_exec.
      case: M.fetch => [?|] //; simpl_exec. case: M.fetch => [?|] //; simpl_exec.
      case: M.fetch_count => [?|] //; simpl_exec. case: M.fetch_count => [?|] //; simpl_exec.
      case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
      case Etg: (tag_of atom) => [t|] // _.
      have [Hna [Hni2 Htb]] := Hat _ Ef.
      exact: atom_c_ok Hs Ha Hbm Hatw Ef Etg Hna Hni2 (Htb _ Etg).
    (* PROJ *)
    - split; [|split].
      2: { move: Hstep; dec Hop; simpl_exec.
        case Ef: M.fetch_count => [n|] // _. exists (Z.of_nat n). split; last lia.
        exact: (fetch_count_inv _ _ _ Ef). }
      2: { move=> bm fm ba fa /= Ea Hbm Hfm Hba. subst a.
        case: Hl1 => Hat _.
        have Eacc : M.is_accu accu = true := is_accu_block acc_pc fw _ _ _ _ _ Hs Ha Hbm.
        move: Hstep; dec Hop; simpl_exec.
        case: M.fetch_count => [?|] //; simpl_exec. rw Eacc; simpl_exec.
        case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
        case Etg: (tag_of atom) => [t|] //; simpl_exec.
        have [_ [Hni2 _]] := Hat Eacc _ Ef.
        have ? := cofix_atom_tag _ _ _ _ _ _ _ _ _ _ Hs Ha Hbm Hfm Hba Ef Etg Hni2. subst t.
        rw Z.eqb_refl; simpl_exec.
        case: (field atom 0) => [?|] //; simpl_exec. case: M.code_val => [?|] //; simpl_exec.
        case Eargs: (accu_args sto accu) => [args|] // _.
        split; first exact: Hxb.
        apply: (cofix_nargs_bound _ _ _ _ (Block Closure_tag fm) _ Hs Ha Hbm Eargs (Hl2 _ _ Ef Etg Eargs)).
        have := lookup_lt_Some _ _ _ Hfm. rw /=. lia. }
      case: Hl1 => Hat [Hni Htag].
      move: Hstep; dec Hop; simpl_exec.
      case En: M.fetch_count => [n|] //; simpl_exec. move=> Hstep.
      split.
      + move=> b bl /= Eb Hb. subst a.
        have [t Ht] : ∃ t, tag_of accu = Some t.
        { case Et: (tag_of accu) => [t|]; first by exists t.
          move: Hstep. have -> : M.is_accu accu = false by rw /M.is_accu Et.
          simpl_exec. case Ev: (field accu n) => [v|] // _.
          have [t Ht] := field_tag_of _ _ _ Ev. by rw Et in Ht. }
        have := word_tag_of acc_pc fw _ _ _ _ _ Hs Ha Ht Hni. rw /= Hb /= => -[->].
        exact: Htag Ht.
      + move=> bm fm atw /= Ea Hbm Hatw. subst a.
        have Eacc : M.is_accu accu = true := is_accu_block acc_pc fw _ _ _ _ _ Hs Ha Hbm.
        move: Hstep. rw Eacc; simpl_exec.
        case Ef: (sfield sto accu 2) => [atom|] //; simpl_exec.
        case Etg: (tag_of atom) => [t|] // _.
        have [Hna [Hni2 Htb]] := Hat Eacc _ Ef.
        exact: atom_c_ok Hs Ha Hbm Hatw Ef Etg Hna Hni2 (Htb _ Etg).
    (* CLOSURECOFIX *)
    - split; [done|exact: Hl2].
    (* SETFIELD *)
    - by split.
    (* the other opcodes: [Progress.progress_c_ok] *)
    - split; last exact: Hz.
      change (c_ok prog op (St (p + 1) stk a e (Z.of_nat extra) h)).
      exact: (progress_c_ok prog gd acc_pc fw prog_acc prog_int32
                _ _ _ _ _ _ _ _ _ _ _ _ Hop Hs Hst Ha He Hl1 (Hn _) Hex Hstep Hnext).
  Qed.

  (** ** The ghost capacity *)

  Lemma cap_run_co_refine {m} x y s :
    rtc (cap_step_co prog acc_pc gdp) x y → adopt_free prog (vm_step_co prog acc_pc gdp) x.1 →
    repr_state m x.1 s → repr_gd m (st_heap x.1) → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', cstar prog gd s x.2 s' y.2 ∧ repr_state m' y.1 s' ∧ repr_gd m' (st_heap y.1).
  Proof.
    move=> Hrtc. elim: Hrtc m s => {x y} [[σ c]|x y z Hxy _ IH] m s Hna Hr Hgd Hsafe Hacc.
    - exists s, m. split; [exact: cstar_refl|done].
    - have Hna' := adopt_free_step _ _ _ _ (cap_step_co_vm_step _ _ _ _ _ Hxy) Hna.
      case: Hxy IH Hr Hgd Hna Hna' => [σ σ' op c Hop Hh|σ σ' c Hgc] IH /= Hr Hgd Hna Hna'.
      + have Hsf : step_co prog acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
        case: (step_co_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _
                 Hr Hgd Hsf (adopt_free_here _ _ _ Hna) (Hsafe s (M.star_refl _ _ _)) (Hacc s (M.star_refl _ _ _)))
          => s2 [m2 [Hs2 [Hr2 Hgd2]]].
        case: (IH m2 s2 Hna' Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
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
        exact: IH Hna' Hr2 Hgd2 Hsafe Hacc.
  Qed.

  (** ** The hypothesis of a loop with the cofixpoint handlers *)

  Theorem vm_safe_co_of_l2 {m} cap σ0 s0 :
    repr_state m σ0 s0 → repr_gd m (st_heap σ0) → adopt_free prog (vm_step_co prog acc_pc gdp) σ0 →
    safe prog gd s0 → stack_ok prog gd = true → inv (need_table prog) s0 cap →
    (∀ s, M.star prog gd s0 s → l2_ok_n prog gd na s) →
    (∀ s, M.star prog gd s0 s → l2_pending s) →
    (∀ s, M.star prog gd s0 s → l2_co_ok prog s) →
    accu_ok prog gd s0 →
    LoopCofix.vm_safe_co prog acc_pc gdp cap σ0.
  Proof.
    rw LoopCofix.vm_safe_co_unseal /LoopCofix.vm_safe_co_def. move=> Hr Hgd Hna Hsafe Hstk Hinit Hok Hpend Hcok Hacc σ c Hrun Hb.
    have Hnaσ : no_adopt prog σ.
    { apply: Hna. exact: (rtc_congruence fst _ _ _ (cap_step_co_vm_step prog acc_pc gdp) Hrun). }
    case: (cap_run_co_refine (σ0, cap) (σ, c) s0 Hrun Hna Hr Hgd Hsafe Hacc) => /= s [ms [Hcs [Hrs Hgds]]].
    have Hs := cstar_star _ _ _ _ _ _ Hcs.
    have [Hcap Hpost] := stack_cap_run prog gd s0 cap s c Hstk Hinit (λ t Ht, proj1 (Hok t Ht)) Hcs.
    case: (Hok _ Hs) => _ Hl. have Hpd := Hpend _ Hs. have Hco := Hcok _ Hs.
    have [o /M.step_sound Ho] := Hsafe _ Hs.
    have Hlen := Forall2_length _ _ _ (rs_stack _ _ _ _ Hrs).
    split; first by clear -Hcap Hlen; move: Hcap; rw /margin; lia.
    (* the L2 step of a handler step *)
    have Href : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_co prog acc_pc gdp op (Loop.fetched σ) σ'' →
        ∃ s'' m'', o = M.Continue s'' ∧ repr_state m'' σ'' s''.
    { move=> op Hop σ'' Hh.
      have Hsf : step_co prog acc_pc gdp σ σ'' := ex_intro _ op (conj Hop Hh).
      case: (step_co_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hrs Hgds
               Hsf Hnaσ Ho (Hacc _ Hs)) => s'' [m'' [Eo [Hr'' _]]]. by exists s'', m''. }
    (* the capacity after the handler *)
    have Hnext : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
        ∀ σ'', handler_co prog acc_pc gdp op (Loop.fetched σ) σ'' →
        ¬ LoopCofix.forces op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat.
    { move=> op Hop Hne σ'' Hh Hnf.
      case: (Href _ Hop _ Hh) => s'' [m'' [Eo Hr'']]. subst o.
      move: Ho. rw /M.step. case Hd: M.decode => [[i p]|] // Hex.
      have Hi : i ≠ M.Irestart.
      { move=> Ei. apply: Hne.
        exact: (proj1 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ 0%nat 0%nat 0%nat
                                (rs_pc _ _ _ _ Hrs) Hop Hd)) Ei). }
      have Hfc : is_force i (length (M.st_sp s)) (length (M.st_sp s'')) = false.
      { case Ef: is_force => //. exfalso. apply: Hnf. split.
        - exact: (proj2 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ _ _ 0%nat
                                  (rs_pc _ _ _ _ Hrs) Hop Hd)) Ef).
        - rw -Hlen -(Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')).
          move: Ef. rw /is_force. case: i {Hd Hex Hi} => //= *; by apply/Nat.ltb_lt. }
      have := Hpost _ _ _ Hd Hex Hi Hfc. rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')) /margin. lia. }
    (* the pc after the handler: the next L2 state is safe *)
    have Hpcn : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_co prog acc_pc gdp op (Loop.fetched σ) σ'' →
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
    have Hprog := progress_co _ _ _ Hrs Hgds (λ op p E1 E2, conj (Hl op p E1 E2) (Hco op p E1 E2)) Ho.
    clear Href Hnaσ.
    case: o Ho Hprog => s' Ho /=; last by left.
    move=> [op [σ' [Hop Hh]]]. right. exists op, σ'.
    split.
    { case: (Hh) => [Hf|Hz].
      - apply/elem_of_app. left. exact: Loop.handler_full_op Hf.
      - rw /LoopCofix.loop_ops_co /Loop.loop_ops. apply/elem_of_app.
        inversion Hz; subst;
          first [solve [left; repeat (first [apply list_elem_of_here | apply list_elem_of_further])]
                |solve [right; repeat (first [apply list_elem_of_here | apply list_elem_of_further])]]. }
    split; first exact Hop. split; first exact Hh.
    have Hpc := rs_pc _ _ _ _ Hrs.
    split; last split; last (split; [exact: Hnext Hop | exact: Hpcn Hop]).
    - have Hnx : ∃ o', M.step prog gd s' = Some o'.
      { have Hs' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                  (M.star_refl _ _ _)).
        case: (Hsafe _ Hs') => o' /M.step_sound Ho'. by exists o'. }
      case Epc: (M.st_pc s) Hpc => [p|] /= Hpc.
      + apply: (progress_c_ok_co _ _ _ _ Hrs Hop _ _ Ho Hnx).
        * move=> p' Hp'. have ? : p' = p by congruence. subst p'. rw Hpc in Hop.
          split; [exact: Hl _ _ Epc Hop | exact: Hco _ _ Epc Hop].
        * have := Hpd _ Epc. have := Types.stack_max_tagged. rw /l2_extra. move: Hcap Hb. rw /margin. lia.
      + have Eop : op = ACCUMULATE.
        { move: Hop. rw Hpc prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
        subst op. by split.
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
End safe_cofix.
