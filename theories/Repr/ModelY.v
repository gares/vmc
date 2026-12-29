(** * The preconditions of the C handlers of [handler_y] (c/src/vm_ext.c:
    GETGLOBAL, PUSHGETGLOBAL, BRANCH, ENSURESTACKCAPACITY, PUSHENVACCMANY,
    MAKESWITCHBLOCK, MAKEACCU, PROJ), derived from the L3 handler relation ([Repr/Model.v])
    and [c_ok], and the handler steps in the shape of their C
    postconditions. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt.
Local Open Scope Z_scope.

(** [False], as the precondition of the [default] case of the dispatch
    loop and of unreachable cases: an empty inductive, so that the generic
    side-condition solvers leave it to the tactics of the loop. *)
Inductive vm_unreachable : Prop := .

Ltac pre_inv_y :=
  match goal with
  | H : handler_y _ _ _ _ _ _ |- _ => inversion H; subst; clear H
  end;
  repeat match goal with
  | H : (_, _) ∈ _ |- _ => mem_inv H
  | H : operand _ _ = Some _ |- _ => apply operand_inv in H; destruct H
  end; simpl in *.

Section y.
  Context (prog : list Z) (acc : Z) (gdp : iroots).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  (** ** GETGLOBAL, PUSHGETGLOBAL *)
  Lemma pre_GETGLOBAL pc stk a e x h σ' :
    handler_y prog acc gdp GETGLOBAL (St pc stk a e x h) σ' →
    ∃ n b bl, operand prog pc = Some n ∧ 0 ≤ n ∧
      ir_gdata gdp = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat.
  Proof. move=> Hh. pre_inv_y. do 3 eexists; split_and!; try operand_done; by apply: lookup_lt_Some. Qed.

  Lemma pre_PUSHGETGLOBAL pc stk a e x h σ' :
    handler_y prog acc gdp PUSHGETGLOBAL (St pc stk a e x h) σ' →
    ∃ n b bl, operand prog pc = Some n ∧ 0 ≤ n ∧
      ir_gdata gdp = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat.
  Proof. move=> Hh. pre_inv_y. do 3 eexists; split_and!; try operand_done; by apply: lookup_lt_Some. Qed.

  Lemma handler_getglobal pc stk a e x h n b bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr b → h !! b = Some bl →
    ordinary_block bl → bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp GETGLOBAL (St pc stk a e x h) (St (pc + 1) stk w e x h).
  Proof. move=> ? ? ? ? ? ? ?. apply: hy_getglobal; try eassumption. by apply: operand_lookup. Qed.

  Lemma handler_pushgetglobal pc stk a e x h n b bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr b → h !! b = Some bl →
    ordinary_block bl → bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp PUSHGETGLOBAL (St pc stk a e x h) (St (pc + 1) (a :: stk) w e x h).
  Proof. move=> ? ? ? ? ? ? ?. apply: hy_pushgetglobal; try eassumption. by apply: operand_lookup. Qed.

  (** ** BRANCH: the target is in the bytecode, as the [pc] of a
      reachable state ([Loop.safe_step_y]). *)
  Lemma pre_BRANCH pc stk a e x h σ' :
    handler_y prog acc gdp BRANCH (St pc stk a e x h) σ' →
    0 ≤ σ'.(st_pc) → (Z.to_nat σ'.(st_pc) < length prog)%nat →
    ∃ ofs, operand prog pc = Some ofs ∧ 0 ≤ pc + ofs ≤ Z.of_nat (length prog).
  Proof. move=> Hh. pre_inv_y => ? ?. eexists; split_and!; try operand_done; lia. Qed.

  Lemma handler_branch pc stk a e x h ofs :
    0 ≤ pc → prog !! Z.to_nat pc = Some ofs →
    handler_y prog acc gdp BRANCH (St pc stk a e x h) (St (pc + ofs) stk a e x h).
  Proof. move=> ? ?. apply: hy_branch. by apply: operand_lookup. Qed.

  (** ** ENSURESTACKCAPACITY *)
  Lemma pre_ENSURESTACKCAPACITY pc stk a e x h σ' :
    handler_y prog acc gdp ENSURESTACKCAPACITY (St pc stk a e x h) σ' →
    c_ok prog ENSURESTACKCAPACITY (St pc stk a e x h) →
    ∃ n, operand prog pc = Some n ∧ 0 ≤ n.
  Proof.
    move=> Hh Hc. pre_inv_y. eexists; split_and!; try operand_done.
    apply: Hc. exact: operand_lookup.
  Qed.

  Lemma handler_ensurestackcapacity pc stk a e x h n :
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    handler_y prog acc gdp ENSURESTACKCAPACITY (St pc stk a e x h) (St (pc + 1) stk a e x h).
  Proof. move=> ? ?. apply: hy_ensurestackcapacity. by apply: operand_lookup. Qed.

  (** ** PUSHENVACCMANY *)
  Lemma pre_PUSHENVACCMANY pc stk a e x h σ' :
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk a e x h) σ' →
    c_ok prog PUSHENVACCMANY (St pc stk a e x h) →
    ∃ first size be k bl, operand prog pc = Some first ∧
      operand prog (pc + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧
      e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧
      (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat.
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
    match goal with H1 : operand _ _ = Some ?f, H2 : operand _ (_ + 1) = Some ?z |- _ =>
      have ? := Hc _ _ H1 H2; case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ? end.
    - exists first, size, be, 0, bl; split_and!; first [operand_done|eassumption|lia].
    - do 5 eexists; split_and!; first [operand_done|eassumption|lia].
  Qed.

  (** The stack after the step. *)
  Definition penv_stk (first size : Z) (fs : list word) (a : word) (stk : list word) : list word :=
    take (Z.to_nat size - 1) (drop (Z.to_nat (first + 3)) fs) ++ a :: stk.

  (** For env a pointer to field [k] of its block: the fields from [k]. *)
  Lemma handler_pushenvaccmany pc stk a e x h first size be k bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some first → prog !! Z.to_nat (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size → e = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl →
    bl.(blk_fields) !! Z.to_nat (k + first + 2) = Some w →
    (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat →
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk a e x h)
      (St (pc + 2) (penv_stk (k + first) size bl.(blk_fields) a stk) w e x h).
  Proof.
    move=> ? ? ? ? ? ? ? ? ? ? ?. apply: hy_pushenvaccmany_ptr; try eassumption.
    - by apply: operand_lookup.
    - apply: operand_lookup; [lia|done].
  Qed.

  (** ** MAKESWITCHBLOCK *)
  Lemma pre_MAKESWITCHBLOCK pc stk a e x h σ' :
    handler_y prog acc gdp MAKESWITCHBLOCK (St pc stk a e x h) σ' →
    c_ok prog MAKESWITCHBLOCK (St pc stk a e x h) →
    ∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,
      operand prog pc = Some tofs ∧ operand prog (pc + 1) = Some sofs ∧
      operand prog (pc + 2) = Some annot ∧ operand prog (pc + 3) = Some sz ∧
      0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧
      0 ≤ pc + tofs ≤ Z.of_nat (length prog) ∧ 0 ≤ pc + 1 + sofs ≤ Z.of_nat (length prog) ∧
      a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧ fm !! 2%nat = Some (WPtr bat) ∧
      h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧
      ir_gdata gdp = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧
      (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
         (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat).
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. case: Hc => Hc1 Hc2. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with
    | H1 : operand _ _ = Some ?to, H2 : operand _ (_ + 1) = Some ?so, H4 : operand _ (_ + 3) = Some ?z,
      H3 : operand _ (_ + 2) = Some ?an |- _ =>
      have [? [? ?]] := Hc1 _ _ _ H1 H2 H4;
      case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ?;
      case: (operand_inv _ _ _ H3) => ? ?; case: (operand_inv _ _ _ H4) => ? ?
    end.
    match goal with H : _ !! 2%nat = Some ?atm |- _ =>
      case: (Hc2 _ _ _ _ eq_refl ltac:(eassumption) H) => bat [t' [afs [Eat [Hbat Ht]]]] end.
    subst. match goal with H : word_tag _ _ = Some _ |- _ => move: H; rw /= Hbat => -[?]; subst end.
    match goal with H : blk_fields _ !! Z.to_nat _ = Some ?an |- _ =>
      exists tofs, sofs, annot, sz, bm, tm, fm, bat, t, afs, bg, gbl, an end.
    split_and!; try eassumption; try lia; try operand_done.
    move=> Hsz. match goal with H : save_stack _ _ _ _ _ _ |- _ => inversion H; subst end; [lia|].
    do 3 eexists. split_and!; try eassumption; try operand_done; lia.
  Qed.

  (** ** MAKEACCU *)
  Lemma pre_MAKEACCU pc stk a e x h σ' :
    handler_y prog acc gdp MAKEACCU (St pc stk a e x h) σ' →
    c_ok prog MAKEACCU (St pc stk a e x h) →
    ∃ n ba abl c e' x' rest, operand prog pc = Some n ∧ 0 ≤ n ∧
      ir_atoms gdp = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat ∧
      0 ≤ x ≤ tagged_max ∧ drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest.
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. pre_inv_y.
    do 7 eexists; split_and!; try first [eassumption|operand_done]; try lia. exact: lookup_lt_Some.
  Qed.

  (** The atom the C stores in field 2, [Field(rocq_atom_tbl, *pc)], as a
      function of the heap [h] before the allocation (a root keeps its
      block, [collect_root]). *)
  Definition makeaccu_atom (h : gmap blk block) (pc : Z) : word :=
    env_fields h (ir_atoms gdp) !!! Z.to_nat (prog !!! Z.to_nat pc).

  Lemma makeaccu_atom_eq h pc n ba abl :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → ir_atoms gdp = WPtr ba → h !! ba = Some abl →
    makeaccu_atom h pc = abl.(blk_fields) !!! Z.to_nat n.
  Proof.
    move=> _ Hn Hat Hba. rw /makeaccu_atom Hat /env_fields /= Hba /=.
    by rw (list_lookup_total_correct _ _ _ Hn).
  Qed.

  (** The step, in the shape of the C postcondition: [h2] the heap after
      the allocation's collection, whose roots are those of the state and
      the [CAMLparam] roots. *)
  Lemma handler_makeaccu2 pc stk a e x h h2 n ba abl b c e' x' rest m :
    m = Z.to_nat (x + 1) → 0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n →
    ir_atoms gdp = WPtr ba → h !! ba = Some abl → ordinary_block abl → (Z.to_nat n < length abl.(blk_fields))%nat →
    0 ≤ x → drop m stk = WRet c :: e' :: WInt x' :: rest →
    collect (a :: e :: stk ++ ir_list gdp) h h2 → h2 !! b = None →
    handler_y prog acc gdp MAKEACCU (St pc stk a e x h2)
      (St c (drop (m + 3) stk) (WPtr b) e' x'
         (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom h pc :: take m stk)]> h2)).
  Proof.
    move=> -> Hpc Hn Hn0 Hat Hba Hbo Hlen Hx Hd Hc Hb.
    have Hba2 : h2 !! ba = Some abl.
    { rw (collect_root _ _ _ _ Hc); [|exact Hba].
      rw -Hat /ir_list. do 2 apply list_elem_of_further. apply elem_of_app; right.
      apply list_elem_of_further. exact: list_elem_of_here. }
    rw (makeaccu_atom_eq h pc n ba abl Hpc Hn Hat Hba) -drop_drop Hd /=.
    apply: (hy_makeaccu _ _ _ pc stk a e x h2 n ba abl);
      first [eassumption | exact: operand_lookup | exact: list_lookup_lookup_total_lt].
  Qed.

  Lemma gc_makeaccu pc stk a e x h h2 :
    collect (a :: e :: stk ++ ir_list gdp) h h2 →
    rtc (gc_step_full gdp) (St pc stk a e x h) (St pc stk a e x h2).
  Proof. move=> Hc. apply: rtc_once. by split. Qed.
  (** ** PROJ *)
  (** What the two cases of PROJ need of the block [Block tg fs] of [accu],
      by case on [Is_accu]: the field read, or the atom of the accumulator
      (a heap block, not a cofix). *)
  Definition proj_pre (h : gmap blk block) (tg : Z) (fs : list word) (n : Z) : Prop :=
    (tg ≠ Closure_tag → (Z.to_nat n < length fs)%nat) ∧
    (tg = Closure_tag → ∃ bat t afs, fs !! 2%nat = Some (WPtr bat) ∧ h !! bat = Some (Block t afs) ∧
       0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag).

  Lemma pre_PROJ pc stk a e x h σ' :
    handler_y prog acc gdp PROJ (St pc stk a e x h) σ' →
    c_ok prog PROJ (St pc stk a e x h) →
    ∃ n b tg fs, operand prog pc = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧
      h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre h tg fs n.
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. case: Hc => Hc1 Hc2. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - match goal with H : operand _ _ = Some _ |- _ => case: (operand_inv _ _ _ H) => ? ? end.
      match goal with H : _ !! ?b = Some ?bl, H' : blk_tag ?bl ≠ _ |- _ =>
        have Htg := Hc1 _ _ eq_refl H; destruct bl as [tg fs]; exists n, b, tg, fs end.
      simpl in *. split_and!; try operand_done; try lia.
      split; first by move=> _; exact: lookup_lt_Some.
      by move=> ?.
    - match goal with H : operand _ _ = Some _ |- _ => case: (operand_inv _ _ _ H) => ? ? end.
      match goal with H : _ !! ?bm = Some (Block Closure_tag ?fm) |- _ => exists n, bm, Closure_tag, fm end.
      split_and!; try operand_done; try lia; try (rw /Closure_tag; lia).
      split=> // _.
        case: (Hc2 _ _ _ eq_refl ltac:(eassumption) ltac:(eassumption)) => bat [t' [afs [Eat [Hbat Ht']]]].
        subst. match goal with H : word_tag _ _ = Some _ |- _ => move: H; rw /= Hbat => -[?]; subst end.
        exists bat, t, afs. repeat split; (assumption || lia || operand_done).
  Qed.

  (** The case of a non-accumulator, in the shape of the C postcondition. *)
  Lemma handler_proj pc stk e x h n b tg fs w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → h !! b = Some (Block tg fs) → tg < 256 → tg ≠ Closure_tag →
    fs !! Z.to_nat n = Some w →
    ∃ h0, rtc (gc_step_full gdp) (St pc stk (WPtr b) e x h) (St pc stk (WPtr b) e x h0) ∧
      handler_y prog acc gdp PROJ (St pc stk (WPtr b) e x h0) (St (pc + 1) stk w e x h).
  Proof.
    move=> ? ? ? ? ? ? ?. exists h. split; first exact: rtc_refl.
    apply: hy_proj; try eassumption. all: first [exact: operand_lookup|done|rw /ordinary_block /parray_tag /=; lia].
  Qed.
End y.
Arguments makeaccu_atom : simpl never.
