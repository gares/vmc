(** * The preconditions of the C handlers of [handler_y] (c/src/vm_ext.c:
    GETGLOBAL, PUSHGETGLOBAL, BRANCH, ENSURESTACKCAPACITY, PUSHENVACCMANY,
    MAKESWITCHBLOCK), derived from the L3 handler relation ([Repr/Model.v])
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
  Context (prog : list Z) (acc : Z) (gdp : word).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  (** ** GETGLOBAL, PUSHGETGLOBAL *)
  Lemma pre_GETGLOBAL pc stk a e x h σ' :
    handler_y prog acc gdp GETGLOBAL (St pc stk a e x h) σ' →
    ∃ n b bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      gdp = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat.
  Proof. move=> Hh. pre_inv_y. do 3 eexists; split_and!; try done; by apply: lookup_lt_Some. Qed.

  Lemma pre_PUSHGETGLOBAL pc stk a e x h σ' :
    handler_y prog acc gdp PUSHGETGLOBAL (St pc stk a e x h) σ' →
    ∃ n b bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      gdp = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat.
  Proof. move=> Hh. pre_inv_y. do 3 eexists; split_and!; try done; by apply: lookup_lt_Some. Qed.

  Lemma handler_getglobal pc stk a e x h n b bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → gdp = WPtr b → h !! b = Some bl →
    bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp GETGLOBAL (St pc stk a e x h) (St (pc + 1) stk w e x h).
  Proof. move=> ? ? ? ? ? ?. apply: hy_getglobal; try eassumption. by apply: operand_lookup. Qed.

  Lemma handler_pushgetglobal pc stk a e x h n b bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → gdp = WPtr b → h !! b = Some bl →
    bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp PUSHGETGLOBAL (St pc stk a e x h) (St (pc + 1) (a :: stk) w e x h).
  Proof. move=> ? ? ? ? ? ?. apply: hy_pushgetglobal; try eassumption. by apply: operand_lookup. Qed.

  (** ** BRANCH: the target is in the bytecode, as the [pc] of a
      reachable state ([Loop.safe_step_y]). *)
  Lemma pre_BRANCH pc stk a e x h σ' :
    handler_y prog acc gdp BRANCH (St pc stk a e x h) σ' →
    0 ≤ σ'.(st_pc) → (Z.to_nat σ'.(st_pc) < length prog)%nat →
    ∃ ofs, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some ofs ∧ 0 ≤ pc + ofs ≤ Z.of_nat (length prog).
  Proof. move=> Hh. pre_inv_y => ? ?. eexists; split_and!; try done; lia. Qed.

  Lemma handler_branch pc stk a e x h ofs :
    0 ≤ pc → prog !! Z.to_nat pc = Some ofs →
    handler_y prog acc gdp BRANCH (St pc stk a e x h) (St (pc + ofs) stk a e x h).
  Proof. move=> ? ?. apply: hy_branch. by apply: operand_lookup. Qed.

  (** ** ENSURESTACKCAPACITY *)
  Lemma pre_ENSURESTACKCAPACITY pc stk a e x h σ' :
    handler_y prog acc gdp ENSURESTACKCAPACITY (St pc stk a e x h) σ' →
    c_ok prog ENSURESTACKCAPACITY (St pc stk a e x h) →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n.
  Proof.
    move=> Hh Hc. pre_inv_y. eexists; split_and!; try done.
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
    ∃ first size be k bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some first ∧
      prog !! Z.to_nat (pc + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧
      e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧
      (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat.
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
    match goal with H1 : operand _ _ = Some ?f, H2 : operand _ (_ + 1) = Some ?z |- _ =>
      have ? := Hc _ _ H1 H2; case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ? end.
    - exists first, size, be, 0, bl; split_and!; first [done|eassumption|lia].
    - do 5 eexists; split_and!; first [done|eassumption|lia].
  Qed.

  (** The stack after the step. *)
  Definition penv_stk (first size : Z) (fs : list word) (a : word) (stk : list word) : list word :=
    take (Z.to_nat size - 1) (drop (Z.to_nat (first + 3)) fs) ++ a :: stk.

  (** For env a pointer to field [k] of its block: the fields from [k]. *)
  Lemma handler_pushenvaccmany pc stk a e x h first size be k bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some first → prog !! Z.to_nat (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size → e = ptr_word be k → 0 ≤ k → h !! be = Some bl →
    bl.(blk_fields) !! Z.to_nat (k + first + 2) = Some w →
    (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat →
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk a e x h)
      (St (pc + 2) (penv_stk (k + first) size bl.(blk_fields) a stk) w e x h).
  Proof.
    move=> ? ? ? ? ? ? ? ? ? ?. apply: hy_pushenvaccmany_ptr; try eassumption.
    - by apply: operand_lookup.
    - apply: operand_lookup; [lia|done].
  Qed.

  (** ** MAKESWITCHBLOCK *)
  Lemma pre_MAKESWITCHBLOCK pc stk a e x h σ' :
    handler_y prog acc gdp MAKESWITCHBLOCK (St pc stk a e x h) σ' →
    c_ok prog MAKESWITCHBLOCK (St pc stk a e x h) →
    ∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,
      0 ≤ pc ∧ prog !! Z.to_nat pc = Some tofs ∧ prog !! Z.to_nat (pc + 1) = Some sofs ∧
      prog !! Z.to_nat (pc + 2) = Some annot ∧ prog !! Z.to_nat (pc + 3) = Some sz ∧
      0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧
      0 ≤ pc + tofs ≤ Z.of_nat (length prog) ∧ 0 ≤ pc + 1 + sofs ≤ Z.of_nat (length prog) ∧
      a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧
      h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧
      gdp = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧
      (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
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
    split_and!; try eassumption; try lia; try done.
    move=> Hsz. match goal with H : save_stack _ _ _ _ _ _ |- _ => inversion H; subst end; [lia|].
    do 3 eexists. split_and!; try eassumption; try done; lia.
  Qed.
End y.
