(** * Progress of L3 from L2: an L3 state representing an L2 state that
      steps can make a handler step (or is final)

    The converse direction of Sim.v, SimExt.v and SimSwitch.v: there, every
    L3 step is matched by the L2 step; here, if L2 makes a step from [s],
    then an L3 state [σ] representing [s] makes a step of [step_full] (or is
    [final], when L2 executes STOP), within the conditions [c_ok] of the C
    code. With L2 safety, this gives the precondition of the C dispatch loop
    (Main/Safe.v).

    L3 is a little more partial than L2 on two instructions. Both are
    hypotheses on the L2 state ([l2_instr]), not checks added to a model:
    - SWITCH: L3 indexes the jump table with the operand word [sizes] read
      as a signed integer ([Z.shiftr sizes 8], rocq_interp.c:1049 reads it
      into a [uint32_t]; the C proof uses the signed word), L2 with
      [sizes mod 2^32]; they agree when [0 ≤ sizes], i.e. fewer than
      [2^23] constant constructors (vmemitcodes.ml:523-532 builds
      [sizes = nconst lsl 8 lor nblock]);
    - PUSHFIELDS [n]: L3 requires [accu] to be a pointer to a block, even for
      [n = 0], when L2 reads no field; the compiler emits PUSHFIELDS only for
      constructors with arguments ([n ≥ 1]).

    The conditions [c_ok] (Model.v) of the C code are partly consequences of
    the L2 step (MAKEBLOCK tags at most [max_block_tag], APPLY with [n > 0],
    SWITCH on block tags below 256), or of L2 safety of the successor state
    (the SWITCH target is an instruction); the others are not, and are
    hypotheses on the L2 state ([l2_instr], [l2_extra]):
    - static properties of the compiled code at the instruction executed:
      the SWITCH [sizes] operand is non-negative; CLOSURE has fewer than
      [2^31 - 2] free variables (the C computes [2 + nvars] in an [int])
      and its label is in the code;
      the label of PUSH_RETADDR is in the code; GRAB is not at position 0
      (it follows RESTART); CONSTINT/PUSHCONSTINT operands are
      non-negative, and so are ENSURESTACKCAPACITY operands;
      ENVACC/PUSHENVACC operands are below [2^31 - 2]; PUSHACC
      operands are at least 1; PUSHFIELDS operands are at least 1;
      PUSHACCMANY [first + size ≤ 2^31];
    - dynamic properties of the L2 state: [rocq_extra_args] is at most
      [tagged_max] ([l2_extra]); SWITCH is never applied to an atom ([Vblock t []],
      i.e. the static [Atom(t)]: the verified C handler reads the tag of a
      heap block); at RESTART, the environment closure has at most
      [2^31 - 2] free variables, i.e. [Wosize_val(env) ≤ 2^31]. The L1–L2 simulation is where these are expected to be
      discharged.

    Fixpoints (CLOSUREREC, GRABREC, (PUSH)OFFSETCLOSURE0/1/n): the static
    conditions of [c_ok] (the [int] arithmetic of the C, the labels of
    CLOSUREREC in the code, GRABREC between two RESTARTs), and two dynamic
    ones on GRABREC (its recursive argument is an integer, a block with
    fields or a closure; the info word of the environment is an [int]).
    PUSHFIELDS, GETFIELD* and MAKESWITCHBLOCK are not applied to a pointer
    into a block of mutually recursive closures ([Vinfix]), nor is the atom
    of MAKESWITCHBLOCK such a pointer (compiled code reads fields of
    constructor blocks and accumulators only). PROJ: the same conditions as
    GETFIELD and, on an accumulator, as MAKESWITCHBLOCK, and the tag of
    [accu] is below 256 ([Is_accu] reads a header byte). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Repr Require ModelExt.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch SimFix.
Local Open Scope Z_scope.

(** ** Conditions on the L2 state not implied by L2 safety *)

(** At the instruction [op] at position [p], in L2 state [s]. Stated, as
    [c_ok], on the position [pc = p + 1] of the first operand. *)
Definition l2_instr (prog : list Z) (op : opcode) (p : Z) (s : M.state) : Prop :=
  let pc := p + 1 in
  let len := Z.of_nat (length prog) in
  match op with
  | SWITCH => (∀ sizes, operand prog pc = Some sizes → 0 ≤ sizes) ∧
      (∀ t, M.st_accu s ≠ Vblock t [])
  (* [accu] is a block, not a pointer to a function of a block of mutually
     recursive closures (the L3 handlers of PUSHFIELDS and GETFIELD read
     the fields of the block [accu] points to the start of) *)
  | PUSHFIELDS => (∀ n, operand prog pc = Some n → 1 ≤ n) ∧ (∀ cps env i, M.st_accu s ≠ Vinfix cps env i)
  | GETFIELD0 | GETFIELD1 | GETFIELD => ∀ cps env i, M.st_accu s ≠ Vinfix cps env i
  | GRAB => 2 ≤ pc
  | CLOSURE => ∀ nvars ofs, operand prog pc = Some nvars → operand prog (pc + 1) = Some ofs →
      2 + nvars < 2 ^ 31 ∧ 0 ≤ pc + 1 + ofs ≤ len
  | PUSH_RETADDR => ∀ ofs, operand prog pc = Some ofs → 0 ≤ pc + ofs ≤ len
  | CONSTINT | PUSHCONSTINT => ∀ n, operand prog pc = Some n → 0 ≤ n
  | ENSURESTACKCAPACITY => ∀ n, operand prog pc = Some n → 0 ≤ n
  | ENVACC | PUSHENVACC => ∀ n, operand prog pc = Some n → 2 + n < 2 ^ 31
  | PUSHACC => ∀ n, operand prog pc = Some n → 1 ≤ n
  (* [first] and [size] are offsets in the current stack segment, far below
     [2^30]; the C computes [first + i] in an [int]. *)
  | PUSHACCMANY => ∀ first size, operand prog pc = Some first → operand prog (pc + 1) = Some size →
      first + size ≤ 2 ^ 31
  (* The environment is the closure of a partial application built by GRAB
     (one field per argument, plus three); the C computes
     [Wosize_val(env) - 3] in an [int]. *)
  | RESTART => ∀ cp info fvs, M.st_env s = Vclos cp info fvs →
      Z.of_nat (length fvs) + 2 ≤ 2 ^ 31
  (* [first] is an index in the current closure's environment, [size] a
     number of its free variables; the C computes [first + 2 + i] in an
     [int]. *)
  | PUSHENVACCMANY => ∀ first size, operand prog pc = Some first → operand prog (pc + 1) = Some size →
      first + size + 2 ≤ 2 ^ 31
  (* The labels of the return-type and switch code are in the code; [sz] is
     a stack depth (the C copies with [int] indices [i + 5]); the atom of
     the matched accumulator is not a static atom (the C reads its tag in
     the heap block) and its tag is below 256 (a header byte). *)
  | MAKESWITCHBLOCK =>
      (∀ tofs sofs sz, operand prog pc = Some tofs → operand prog (pc + 1) = Some sofs →
         operand prog (pc + 3) = Some sz →
         0 ≤ pc + tofs ≤ len ∧ 0 ≤ pc + 1 + sofs ≤ len ∧ sz + 5 ≤ 2 ^ 31) ∧
      (∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
         (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
         ∀ t, tag_of atom = Some t → 0 ≤ t < 256) ∧
      (∀ cps env i, M.st_accu s ≠ Vinfix cps env i)
  (* Fixpoints. CLOSUREREC: the C computes [nfuncs * 3 + nvars] in an
     [int]; the labels of the type and body tables are in the code. *)
  | CLOSUREREC => ∀ nf nv st, operand prog pc = Some nf → operand prog (pc + 1) = Some nv →
      operand prog (pc + 2) = Some st →
      nf * 3 + nv < 2 ^ 31 ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ len ∧ 0 ≤ lbl_at prog (pc + 3 + nf) j ≤ len
  (* GRABREC follows a RESTART and is followed by one ([add_grabrec]); the
     [int] [rec_pos + 3]; the info word of the environment is an [int];
     the recursive argument, when present ([rec_pos <= rocq_extra_args]:
     the C reads [sp[rec_pos]] only then), is a value of an inductive type
     or an accumulator: an integer, a block with fields or a closure (the C
     reads the header of a block, not the atom table; L2's [is_accu] reads
     no tag on a foreign value or an interior pointer). *)
  | GRABREC => 2 ≤ pc ∧ pc + 2 ≤ len ∧ (∀ rp, operand prog pc = Some rp → rp + 3 < 2 ^ 31) ∧
      (∀ ofs, field (M.st_env s) 1 = Some (Vint ofs) → - 2 ^ 31 + 2 ≤ ofs < 2 ^ 31) ∧
      (∀ rp v, operand prog pc = Some rp → 0 ≤ rp → rp ≤ Z.of_nat (M.st_extra s) →
         M.nth_val (M.st_sp s) (Z.to_nat rp) = Some v →
         (∃ n, v = Vint n) ∨ (∃ t f fs, v = Vblock t (f :: fs) ∧ 0 ≤ t < 256) ∨ (∃ cp info env, v = Vclos cp info env))
  (* the [int] [*pc * 3] *)
  | OFFSETCLOSURE | PUSHOFFSETCLOSURE => ∀ n, operand prog pc = Some n → 3 * n < 2 ^ 31
  (* MAKEACCU reads the entry [n] of the atom table [rocq_atom_tbl], whose
     length L2 does not know (its MAKEACCU reads [rel_atom n] for every
     [n]): the runs covered here do not execute it. The compiler never
     emits MAKEACCU; vm.ml runs [MAKEACCU n] fragments only in the
     re-entries of the conversion ([mk_fix_body]), whose runs are
     hypotheses (Main/ConvM.v), refined by [SimSwitch.handler_y_refine]
     without this lemma. [progress_makeaccu] below is the L3 step when the
     entry exists. *)
  | MAKEACCU => False
  (* PROJ: [Is_accu(accu)] reads the tag of the block [accu] (a header
     byte): it is below 256, and [accu] is not a pointer into a block of
     mutually recursive closures (as GETFIELD); on an accumulator, the atom
     is as for MAKESWITCHBLOCK (a heap block, not a static atom, with a tag
     below 256). *)
  | PROJ =>
      (M.is_accu (M.st_accu s) = true → ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
         (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
         ∀ t, tag_of atom = Some t → 0 ≤ t < 256) ∧
      (∀ cps env i, M.st_accu s ≠ Vinfix cps env i) ∧
      (∀ t, tag_of (M.st_accu s) = Some t → 0 ≤ t < 256)
  | _ => True
  end.

(** The handlers of the full machine [handler_full] (those of the C loop,
    Repr/Loop.v) do not cover the cofixpoint cases of MAKESWITCHBLOCK and
    PROJ (forcing a cofixpoint, reading an evaluated one), nor
    CLOSURECOFIX and SETFIELD, which L2 executes: they are the handlers
    [handler_z] of Repr/ModelCofix.v. [l2_nocofix] states that an L2 state
    runs none of them: it does not match or project an accumulator whose
    atom (read through the store, [sfield]: the accumulator of a
    cofixpoint is a cell) is a cofixpoint atom, and does not execute
    CLOSURECOFIX or SETFIELD. The statements of this file about
    [handler_full] assume it; Refine/SafeCofix.v states progress for the
    machine with cofixpoints without it. *)
Definition l2_nocofix (op : opcode) (s : M.state) : Prop :=
  let no atom := ∀ t, tag_of atom = Some t → t ≠ atom_cofix_tag ∧ t ≠ atom_cofixevaluated_tag in
  match op with
  | MAKESWITCHBLOCK => ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom → no atom
  | PROJ => M.is_accu (M.st_accu s) = true →
      ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom → no atom
  | CLOSURECOFIX | SETFIELD => False
  | _ => True
  end.

(** [rocq_extra_args] fits in a tagged integer. *)
Definition l2_extra (s : M.state) : Prop := Z.of_nat (M.st_extra s) ≤ tagged_max.

(** ** Facts about represented stacks and values, in the L2 → L3 direction *)

Lemma fresh_blk (h : gmap blk block) : ∃ b, h !! b = None.
Proof. exists (fresh (dom h)). apply/not_elem_of_dom. exact: is_fresh. Qed.

Lemma fresh_blk5 (h : gmap blk block) :
  ∃ b1 b2 b3 b4 b5, NoDup [b1; b2; b3; b4; b5] ∧ Forall (λ b, h !! b = None) [b1; b2; b3; b4; b5].
Proof.
  have [l [Hl [Hnd Hf]]] : ∃ l, length l = 5%nat ∧ NoDup l ∧ ∀ b, b ∈ l → h !! b = None.
  { exists (fresh_list 5 (dom h)). split; first exact: length_fresh_list.
    split; first exact: NoDup_fresh_list.
    move=> b Hb. apply/not_elem_of_dom. exact: fresh_list_is_fresh Hb. }
  case: l Hl Hnd Hf => [|b1 [|b2 [|b3 [|b4 [|b5 [|? ?]]]]]] //= _ Hnd Hf.
  exists b1, b2, b3, b4, b5. split=> //. apply/Forall_forall => b Hb.
  exact: Hf.
Qed.

Lemma opcode_of_number_inv n op : opcode_of_number n = Some op → opcode_number op = n.
Proof.
  have Hall : forallb (λ i, match opcode_of_number i with
                            | Some o => Nat.eqb (opcode_number o) i | None => true end)
                (seq 0 141) = true by vm_compute.
  move=> H. have Hn : (n < 141)%nat.
  { have : nth_error all_opcodes n ≠ None by rw /opcode_of_number in H; rw H.
    rw nth_error_Some. by rw all_opcodes_length. }
  move/forallb_forall: Hall => /(_ n). rw in_seq H => /(_ ltac:(lia)). by move/Nat.eqb_eq.
Qed.

Lemma opcode_of_word_inv w op : M.opcode_of_word w = Some op → w = Z.of_nat (opcode_number op).
Proof. rw /M.opcode_of_word. case: Z.ltb_spec => // Hw /opcode_of_number_inv ->. lia. Qed.

Section progress.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  (** No global datum is a pointer into a block of mutually recursive
      closures (the annotations of MAKESWITCHBLOCK are blocks). *)
  Hypothesis gd_noinfix : ∀ i a, nth_error gd i = Some a → ∀ cps env j, a ≠ Vinfix cps env j.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_cp := (repr_cp acc_pc).
  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  Lemma nth_val_inv {m} h sp stk n v :
    Forall2 (repr_item m h) sp stk → M.nth_val sp n = Some v → ∃ w, stk !! n = Some w.
  Proof.
    move=> Hst. rw /M.nth_val nth_error_lookup. case E: (sp !! n) => [[v'|]|] // _.
    case: (Forall2_lookup_l _ _ _ _ _ Hst E) => w [? _]. by exists w.
  Qed.

  Lemma pop_vals_le {m} h n sp stk vs sp' :
    Forall2 (repr_item m h) sp stk → M.pop_vals n sp = Some (vs, sp') →
    (n ≤ length stk)%nat ∧ Forall2 (repr_item m h) sp' (drop n stk).
  Proof.
    move=> Hst /pop_vals_inv [? <-]; subst.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst) => _ H2. split=> //.
    have := Forall2_length _ _ _ Hst. rw length_app length_map. lia.
  Qed.

  Lemma drop_le {m} h n sp stk sp' :
    Forall2 (repr_item m h) sp stk → M.drop n sp = Some sp' →
    (n ≤ length stk)%nat ∧ Forall2 (repr_item m h) sp' (drop n stk).
  Proof.
    move=> Hst /drop_inv [-> Hle]. split; last exact: Forall2_drop.
    have := Forall2_length _ _ _ Hst. lia.
  Qed.

  Lemma frame_inv {m} h sp stk ra e x sp' :
    Forall2 (repr_item m h) sp stk → M.pop_frame sp = Some (ra, e, x, sp') →
    ∃ c e3 rest, stk = WRet c :: e3 :: WInt (Z.of_nat x) :: rest.
  Proof.
    move=> Hst /pop_frame_inv ?; subst.
    inversion_clear Hst as [|? w1 ? stk1 H1 Hst1].
    inversion_clear Hst1 as [|? w2 ? stk2 H2 Hst2].
    inversion_clear Hst2 as [|? w3 ? rest H3 Hst3].
    case: w1 H1 => // c _. inversion H3; subst. by exists c, w2, rest.
  Qed.

  Lemma code_val_inv {m} σ st v w cp :
    store_inv acc_pc fw m (st_heap σ) st → repr_val m (st_heap σ) v w → M.code_val v = Some cp → ∃ c, closure_code σ w = Some c.
  Proof.
    move=> Hsi. case: v => //= [cp' info env|cps env i|l] Hv Hcp.
    - inversion Hv as [| | |? ? ? b c ws Hb Hc Hfs| | | | | |]; subst.
      exists c. by rw /closure_code Hb.
    - inversion Hv as [| | | | | | |? ? ? b cs ws Hb Hcs Hws Hi| |]; subst.
      exists (cs !!! i). apply: (closure_code_ptr_word σ b _ _ _ _ Hb); first lia.
      have E : Z.to_nat (3 * Z.of_nat i) = (3 * i)%nat by lia. rw E.
      apply: rec_funs_code. by rw -(Forall2_length _ _ _ Hcs).
    - inversion Hv as [| | | | | | | | |? ? Hl]; subst.
      have [cl [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl.
      exists acc_pc. move: Hb. by rw /closure_code /= => ->.
  Qed.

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
    case: (field_repr acc_pc fw _ _ _ _ _ _ Hv Hb Hu) => wf [? ?]. by exists b, bl, wf.
  Qed.

  (** A field read through the store ([sfield]): of a block or closure, or
      of the block of a cell. *)
  Lemma sfield_inv {m} h st v w n u :
    store_inv acc_pc fw m h st → repr_val m h v w → sfield st v n = Some u →
    (∀ cps env i, v ≠ Vinfix cps env i) →
    ∃ b bl wf, w = WPtr b ∧ h !! b = Some bl ∧ blk_fields bl !! n = Some wf ∧ repr_val m h u wf.
  Proof.
    move=> Hsi Hv Hu Hni.
    have [[l El]|Hnr] : (∃ l, v = Vref l) ∨ sfield st v n = field v n.
    { case: (v) => *; by [left; eexists | right]. }
    - subst v. inversion Hv as [| | | | | | | | |? b Hlb]; subst.
      have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb.
      have [wf [? ?]] := sfield_repr acc_pc fw _ _ _ _ _ _ _ _ Hsi Hv Hb Hu.
      by eexists b, _, wf.
    - rw Hnr in Hu. exact: field_inv Hv Hu Hni.
  Qed.

  (** The environment of ACCUMULATE is a pointer to a block. *)
  Lemma closure_words_inv {m} h st v w r :
    store_inv acc_pc fw m h st → repr_val m h v w → closure_words st v = Some r →
    ∃ b bl, w = WPtr b ∧ h !! b = Some bl.
  Proof.
    move=> Hsi Hv. case: v Hv => //= [cp info env|l] Hv _.
    - inversion Hv; subst. by eexists _, _.
    - inversion Hv as [| | | | | | | | |? b Hlb]; subst.
      have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb. by eexists _, _.
  Qed.

  (** [Is_accu] of a value represented by a pointer to a block reads the
      tag of the block. *)
  Lemma is_accu_blk {m} h st v b bl :
    store_inv acc_pc fw m h st →
    repr_val m h v (WPtr b) → h !! b = Some bl → M.is_accu v = (bl.(blk_tag) =? Closure_tag).
  Proof.
    move=> Hsi Hv Hb.
    inversion Hv as [|t|t fs b' ws Hb' _ _|cp info env b' c ws Hb' _ _ _|k Hk|cp b' c Hb' _ _|
                    |cps env i b' cs ws Hb' _ _ _ _|cps b' cs Hb' _ _|l b' Hlb]; subst;
      try (rw Hb' in Hb; case: Hb => <-); rw /M.is_accu.
    - done.
    - done.
    - match goal with E : _ = WPtr _ |- _ => rw E in Hk end.
      move: Hk => /= [[bl' []]]. rw Hb => -[<-] Ht _. symmetry. by apply/Z.eqb_neq.
    - done.
    - match goal with E : ptr_word _ _ = WPtr _ |- _ => move: E end.
      rw /ptr_word. case_bool_decide as E0 => // -[?]; subst b'.
      move: Hb; rw Hb' => -[<-] /=. have -> : i = 0%nat by lia. done.
    - done.
    - have [c [wa [ws [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb.
      move: Hb; rw Hb' => -[<-]. done.
  Qed.

  (** A field of a value represented by a pointer to field [k] of a block. *)
  Lemma field_inv_ptr {m} h v w n u :
    repr_val m h v w → field v n = Some u →
    ∃ b k bl wf, w = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧
      blk_fields bl !! (Z.to_nat k + n)%nat = Some wf ∧ repr_val m h u wf.
  Proof.
    move=> Hv Hu.
    have [b [k [bl [Ew [Hk Hb]]]]] : ∃ b k bl, w = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl.
    { inversion Hv; subst => //=.
      - by case: n Hu.
      - eexists b, 0, _. rw /ptr_word bool_decide_true //; try (split_and!; [done|lia|eassumption]).
      - eexists b, 0, _. rw /ptr_word bool_decide_true //; try (split_and!; [done|lia|eassumption]).
      - eexists b, (3 * Z.of_nat i), _. split_and!; [done|lia|eassumption]. }
    subst w.
    case: (field_repr_ptr acc_pc fw _ _ _ _ _ _ _ _ Hv Hk Hb Hu) => wf [? ?]. by exists b, k, bl, wf.
  Qed.

  (** Pointer arithmetic in a block of closures stays in the block. *)
  Lemma offset_closure_inv {m} h v w d v' :
    repr_val m h v w → M.offset_closure v d = Some v' →
    ∃ b k bl, w = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ k < Z.of_nat (length bl.(blk_fields)) ∧
      0 ≤ k + d < Z.of_nat (length bl.(blk_fields)).
  Proof.
    rw /M.offset_closure => Hv. case: (Z.eqb_spec d 0) => [->|Hd].
    - case: v Hv => //= [cp info env|cps env i] Hv _.
      + inversion Hv as [| | |? ? ? b c ws Hb Hc Hfs| | | | | |]; subst.
        exists b, 0, (Block Closure_tag (WCode c :: WInt info :: ws)).
        rw /ptr_word bool_decide_true //=; try (split_and!; try done; lia).
      + inversion Hv as [| | | | | | |? ? ? b cs ws Hb Hcs Hws Hi| |]; subst.
        have := Forall2_length _ _ _ Hcs => El.
        exists b, (3 * Z.of_nat i), (Block Closure_tag (rec_funs cs ++ ws)).
        split_and!; try done; try lia; rw /= length_app length_rec_funs; lia.
    - case: v Hv => //= cps env i Hv.
      case: (Z.eqb_spec (d mod 3) 0) => //= Hm.
      case: (Z.leb_spec 0 (Z.of_nat i + d / 3)) => //= H0.
      case: (Z.ltb_spec (Z.of_nat i + d / 3) (Z.of_nat (length cps))) => //= Hlt _.
      inversion Hv as [| | | | | | |? ? ? b cs ws Hb Hcs Hws Hi| |]; subst.
      have := Forall2_length _ _ _ Hcs => El.
      have := Z.div_mod d 3 ltac:(lia) => Edm.
      exists b, (3 * Z.of_nat i), (Block Closure_tag (rec_funs cs ++ ws)).
      split_and!; try done; try lia; rw /= length_app length_rec_funs; lia.
  Qed.

  (** A collection that frees nothing. *)
  Lemma collect_id ws h : collect ws h h.
  Proof.
    exists (dom h ∪ list_to_set (omap word_blk (ws ++ (map_to_list h ≫= λ kv, blk_fields kv.2)))).
    split_and!.
    - move=> w b Hw Hb. apply elem_of_union_r, elem_of_list_to_set, list_elem_of_omap.
      exists w. split=> //. apply elem_of_app. by left.
    - move=> b bl w b' _ Hbl Hw Hb'. apply elem_of_union_r, elem_of_list_to_set, list_elem_of_omap.
      exists w. split=> //. apply elem_of_app. right. apply list_elem_of_bind.
      exists (b, bl). split=> //. exact/elem_of_map_to_list.
    - symmetry. apply map_filter_id => b bl Hb /=. apply elem_of_union_l, elem_of_dom. by eexists.
  Qed.

  Lemma fields_from_last v k n vs :
    M.fields_from v k n = Some vs → (0 < n)%nat → ∃ u, field v (k + n - 1) = Some u.
  Proof.
    move=> + Hn. elim: n Hn k vs => [|n IH] Hn k vs; first lia.
    rw /=. case Ef: field => [u|] //. case Er: M.fields_from => [us|] // _.
    case: n IH Hn Er => [|n] IH Hn Er.
    - exists u. by rw Nat.add_1_r Nat.sub_1_r.
    - case: (IH ltac:(lia) _ _ Er) => u' Hu'. exists u'.
      by have -> : (k + S (S n) - 1 = S k + S n - 1)%nat by lia.
  Qed.

  Lemma fetch_count_inv c q k : M.fetch_count c q = Some k → operand c q = Some (Z.of_nat k).
  Proof.
    rw /M.fetch_count fetch_operand. case: operand => [w|] //=.
    case: Z.ltb_spec => // ? [<-]. by rw Z2Nat.id.
  Qed.

  (** [Tag_val] of a represented value. *)
  Lemma word_tag_of {m} h st v w t :
    store_inv acc_pc fw m h st → repr_val m h v w → tag_of v = Some t → (∀ cps env i, v ≠ Vinfix cps env i) → word_tag h w = Some t.
  Proof.
    move=> Hsi Hv.
    case: Hv Hsi => //= [tg fs b ws Hb _ _|cp info env b c ws Hb _ _ _|cp b c Hb _ _
                        |cps env i b cs ws Hb _ _ _ _|cps b cs Hb _ _|l b Hlb] Hsi; last first.
    { have [c [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb. by rw Hb /= => -[<-]. }
    all: rw ?Hb /= => -[<-] //.
    move=> Hni. by case: (Hni cps env i).
  Qed.

  Lemma code_val_inv' {m} h st v w cp :
    store_inv acc_pc fw m h st → repr_val m h v w → M.code_val v = Some cp →
    ∃ c, ∀ pc stk a e x, closure_code (St pc stk a e x h) w = Some c.
  Proof.
    move=> Hsi Hv Hc. have [c Hc'] := code_val_inv (St 0 [] w w 0 h) _ _ _ _ Hsi Hv Hc.
    exists c => pc stk a e x. move: Hc'. by rw /closure_code.
  Qed.

  Lemma lookup_sig {A} (l : list A) i : (i < length l)%nat → {w | l !! i = Some w}.
  Proof.
    move=> H. case E: (l !! i) => [w|]; first by exists w.
    exfalso. move/lookup_ge_None_1: E. lia.
  Qed.

  Local Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw opcode_of_word_number; cbn beta iota zeta.

  (** The fields of an accumulator are read through the store ([sfield]):
      [Repr.sfield_repr]. *)
  Local Ltac no_store := idtac.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count
          M.code_val M.block_index field sfield closure_words accu_args alloc_accu tag_of M.fields_from M.saved_stack
          M.pushaccmany_fill
          Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb Z.shiftr Z.land Z.modulo Z.pow]; no_store.

  Local Ltac mem := repeat (first [apply list_elem_of_here | apply list_elem_of_further]).
  Local Ltac fin := move=> -[<-] /=.
  Local Ltac hA := left; left.
  Local Ltac hX := left; right.
  Local Ltac hY := right.
  Local Ltac fcount E := move/fetch_count_inv: E => E.

  (** ** The fixpoint instructions *)

  Lemma is_accu_word_of {m} h v w :
    repr_val m h v w →
    (∃ n, v = Vint n) ∨ (∃ t f fs, v = Vblock t (f :: fs)) ∨ (∃ cp info env, v = Vclos cp info env) →
    is_accu_word h w = Some (M.is_accu v).
  Proof.
    move=> Hv Hs. destruct Hs as [[n En]|[[t [f [fs En]]]|[cp [info [env En]]]]]; subst v;
      inversion Hv; subst => /=.
    - done.
    - match goal with Hb : h !! _ = Some _ |- _ => rw Hb end.
      rw /= /M.is_accu /=. f_equal. case: (Z.eqb_spec t closure_tag); case_bool_decide => //.
    - match goal with Hb : h !! _ = Some _ |- _ => by rw Hb end.
  Qed.

  Local Ltac simpl_exec' :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count M.fetch_labels
          M.code_val M.block_index field sfield closure_words accu_args alloc_accu tag_of M.fields_from M.offset_closure
          M.is_accu
          Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb Z.shiftr Z.land Z.modulo Z.pow]; no_store.

  Lemma progress_grabrec {m} p sp accu env extra sto stk a e h n o :
    M.fetch_count prog (p + 1) = Some n →
    store_inv acc_pc fw m h sto →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_val m h env e →
    l2_instr prog GRABREC p (M.mkState (Cpos p) sp accu env extra sto) →
    M.exec prog gd (M.Igrabrec n) (p + 1 + 1) (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    match o with
    | M.Halt _ => False
    | M.Continue _ => ∃ σ', handler_y prog acc_pc gdp GRABREC (St (p + 1) stk a e (Z.of_nat extra) h) σ'
    end.
  Proof.
    move=> Hn Hsi Hst Ha He Hl. have Hop := fetch_count_inv _ _ _ Hn.
    rw /l2_instr in Hl. case: Hl => _ [_ [_ [Hinfo Hshape]]]. set pc := p + 1.
    simpl_exec'. case: (Nat.leb_spec n extra) => Hle /=.
    - case Ev: M.nth_val => [v|] //.
      have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev.
      have Hv : repr_val m h v w by exact: (nth_val_repr acc_pc fw _ _ _ _ _ _ Hst Hw Ev).
      have Hacc : is_accu_word h w = Some (M.is_accu v).
      { apply: (is_accu_word_of _ _ _ Hv).
        case: (Hshape _ _ Hop ltac:(lia) ltac:(simpl; lia) ltac:(by rw Nat2Z.id)) => [?|[[t [f [fs [? _]]]]|?]];
          [by left|right; left; by exists t, f, fs|by right; right]. }
      case Ea: (M.is_accu v) Hacc => Hacc.
      + (* the recursive argument is an accumulator *)
        case Ep1: M.pop_vals => [[args sp1]|] //.
        case Ep2: M.pop_vals => [[ws1 sp2]|] //.
        case Ep3: M.pop_vals => [[rest sp3]|] //.
        case Ef: M.pop_frame => [[[[ra e2] x2] sp4]|] //= [<-] /=.
        case: (pop_vals_inv _ _ _ _ Ep1) => ? Hl1; subst sp.
        case: (pop_vals_inv _ _ _ _ Ep2) => ? Hl2; subst sp1.
        case: (pop_vals_inv _ _ _ _ Ep3) => ? Hl3; subst sp2.
        rw (pop_frame_inv _ _ _ _ _ Ef) in Hst.
        case: (proj1 (Forall2_app_inv_l _ _ _ _) Hst) => sa [st1 [Hsa [Hst1 Es1]]].
        case: (proj1 (Forall2_app_inv_l _ _ _ _) Hst1) => sw [st2 [Hsw [Hst2 Es2]]].
        case: (proj1 (Forall2_app_inv_l _ _ _ _) Hst2) => sr [st3 [Hsr [Hst3 Es3]]]. subst stk st1 st2.
        have Lsa := Forall2_length _ _ _ Hsa. have Lsw := Forall2_length _ _ _ Hsw.
        have Lsr := Forall2_length _ _ _ Hsr. rw length_map in Lsa Lsw Lsr.
        clear Ep1 Ep2 Ep3 Ef Hst1 Hst Hshape Ev Hinfo. case: ws1 Hl2 Hsw Lsw => [|v1 [|? ?]] //= _ Hsw _.
        inversion Hsw as [|? w1 ? sw' Hv1 Hsw']; subst. inversion Hsw'; subst.
        (* the word of the recursive argument *)
        have Ew1 : w = w1.
        { move: Hw. rw lookup_app_r; last lia. have E : (length args - length sa)%nat = 0%nat by lia.
          by rw E => -[]. }
        subst w1. clear Hw.
        inversion Hst3 as [|? c ? st4 Hc Hst4]; subst. clear Hst3 Hst2. case: c Hc => // c _.
        inversion Hst4 as [|? e3 ? st5 He3 Hst5]; subst.
        inversion Hst5 as [|? x3 ? stk3 Hx3 Hst6]; subst.
        inversion Hx3; subst.
        have [b1 Hb1] := fresh_blk h.
        set H1 := <[b1 := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: e :: sa)]> h.
        have [b2 Hb2] := fresh_blk H1.
        set H2 := <[b2 := Block Atom_fix_tag [w; WPtr b1]]> H1.
        have [b3 Hb3] := fresh_blk H2.
        eexists. apply: (hy_grabrec_accu prog acc_pc gdp pc _ _ _ _ _ (Z.of_nat (length args)) w sa sr c e3
                           (Z.of_nat x2) stk3 b1 b2 b3 H1 H2).
        all: first [exact Hop | exact: collect_id | eassumption | done | (rw ?length_map in Lsr; lia)].
      + (* not an accumulator *)
        case Ef: field => [[ofs| | | | | | | |]|] //. case Eo: M.offset_closure => [env'|] //= [<-] /=.
        case: (field_inv_ptr _ _ _ _ _ He Ef) => be [k [bl [wf [Ee [Hk [Hbe [Hwf Hr]]]]]]].
        inversion Hr; subst wf.
        case: (offset_closure_inv _ _ _ _ _ He Eo) => be' [k' [bl' [Ee' [_ [Hbe' [_ Hk']]]]]].
        rw Ee in Ee'. case: (ptr_word_inj _ _ _ _ Ee') => ??; subst be' k'.
        rw Hbe in Hbe'. case: Hbe' => ?; subst bl'.
        have := Hinfo _ Ef => Hi.
        eexists. apply: (hy_grabrec prog acc_pc gdp pc _ _ _ _ _ (Z.of_nat n) w be k bl ofs).
        all: first [exact Hop | eassumption | done | lia | (by rw Nat2Z.id)
                   | (have E : Z.to_nat (k + 1) = (Z.to_nat k + 1)%nat by lia); by rw E].
    - (* partial application *)
      case Ep: M.pop_vals => [[args sp1]|] //. case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //= [<-] /=.
      case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => _ Hst1.
      case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c [e3 [rest Hd]].
      have [b Hb] := fresh_blk h.
      eexists. apply: (hy_grabrec_partial prog acc_pc gdp pc _ _ _ _ _ (Z.of_nat n) b c e3 (Z.of_nat x2) rest Hop).
      all: first [eassumption | lia | (have E : Z.to_nat (1 + Z.of_nat extra) = S extra by lia); by rw E].
  Qed.

  Lemma progress_closurerec {m} p sp accu env extra sto stk a e h nf nv st typl lbls o :
    M.fetch_count prog (p + 1) = Some nf → M.fetch_count prog (p + 1 + 1) = Some nv →
    M.fetch_count prog (p + 1 + 2) = Some st →
    M.fetch_labels prog (p + 1 + 3) 0 nf = Some typl →
    M.fetch_labels prog (p + 1 + 3 + Z.of_nat nf) 0 nf = Some lbls →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a →
    M.exec prog gd (M.Iclosurerec nv st typl lbls) (p + 1 + 3 + 2 * Z.of_nat nf)
      (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    match o with
    | M.Halt _ => False
    | M.Continue _ => ∃ σ', handler_y prog acc_pc gdp CLOSUREREC (St (p + 1) stk a e (Z.of_nat extra) h) σ'
    end.
  Proof.
    move=> Hnf Hnv Hst0 El1 El2 Hst Ha. simpl_exec'.
    case: (Nat.ltb_spec st (length lbls)) => Hlt //=.
    case Ep: M.pop_vals => [[fvs sp']|] //= [<-] /=.
    have [Elbls Hin] := fetch_labels_lbls _ _ _ _ _ El2.
    have Lnf : length lbls = nf by rw Elbls length_fmap length_seq.
    have Hst' : Forall2 (repr_item m h) (if nv is O then sp else SVal accu :: sp)
                  (if bool_decide (0 < Z.of_nat nv) then a :: stk else stk).
    { destruct nv; [rw bool_decide_false; [done|lia] | rw bool_decide_true; [by constructor|lia]]. }
    case: (pop_vals_le _ _ _ _ _ _ Hst' Ep) => Hnvl _.
    have Hlen : (Z.to_nat (p + 1 + 3 + 2 * Z.of_nat nf) ≤ length prog)%nat.
    { have [w Hw] := Hin (nf - 1)%nat ltac:(lia). case: (ModelExt.operand_inv _ _ _ Hw) => _ Hl.
      have := lookup_lt_Some _ _ _ Hl. lia. }
    have [bt Hbt] := fresh_blk h.
    set h1 := <[bt := Block Abstract_tag (WCode <$> lbls_at prog (p + 1 + 3) (Z.to_nat (Z.of_nat nf)))]> h.
    have [bc Hbc] := fresh_blk h1.
    eexists. apply: (hy_closurerec prog acc_pc gdp (p + 1) _ _ _ _ _ (Z.of_nat nf) (Z.of_nat nv) (Z.of_nat st)
                       bt bc h1).
    all: first [ exact (fetch_count_inv _ _ _ Hnf) | exact (fetch_count_inv _ _ _ Hnv)
               | exact (fetch_count_inv _ _ _ Hst0) | exact: collect_id | eassumption
               | lia | (rw Nat2Z.id; exact Hnvl) ].
  Qed.

  Lemma closure_ofs_eq n : M.closure_ofs n = - 3 * Z.of_nat n.
  Proof. done. Qed.


  (** [clr] drops [l2_instr] in the cases that do not use it. In
      [progress_pos], one case per opcode (in the order of [opcode]): the
      L2 step is unfolded, and the premises of the L3 handler are built
      from the represented stack ([Hst]), accumulator ([Ha]), environment
      ([He]) and global data ([Hgd]). *)
  (** MAKEACCU, excluded by [l2_instr]: L3 steps whenever the atom table
      has the entry read. *)
  Lemma progress_makeaccu {m} p sp accu env extra sto stk a e h ba abl o :
    operand prog p = Some (Z.of_nat (opcode_number MAKEACCU)) →
    Forall2 (repr_item m h) sp stk → ir_atoms gdp = WPtr ba → h !! ba = Some abl →
    (∀ k, operand prog (p + 1) = Some k → (Z.to_nat k < length abl.(blk_fields))%nat) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    ∃ σ', handler_y prog acc_pc gdp MAKEACCU (St (p + 1) stk a e (Z.of_nat extra) h) σ'.
  Proof.
    move=> Hf Hst Eat Hba Hlen. dec Hf. simpl_exec.
    case Ec: M.fetch_count => [k|] //. case Ep: M.pop_vals => [[args sp1]|] //.
    case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] // _. fcount Ec.
    case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => _ Hst1.
    case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c [e3 [rest Hd]].
    have [w Hw] : is_Some (abl.(blk_fields) !! Z.to_nat (Z.of_nat k)) by apply/lookup_lt_is_Some; exact: Hlen Ec.
    have [b Hb] := fresh_blk h.
    eexists. apply: (hy_makeaccu prog acc_pc gdp _ _ _ _ _ _ _ ba abl w b c e3 (Z.of_nat x2) rest Ec);
      [lia|lia|exact Eat|exact Hba|exact Hw| |exact Hb].
    have -> : Z.to_nat (Z.of_nat extra + 1) = S extra by lia. exact Hd.
  Qed.

  (** ** PROJ *)

  (** The L2 step of PROJ, by case on [is_accu]. *)
  Lemma proj_step_inv {m} p sp accu env extra sto h a o :
    operand prog p = Some (Z.of_nat (opcode_number PROJ)) →
    repr_val m h accu a → l2_nocofix PROJ (M.mkState (Cpos p) sp accu env extra sto) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    ∃ k, operand prog (p + 1) = Some (Z.of_nat k) ∧
      ((M.is_accu accu = true ∧ ∃ atom t, sfield sto accu 2 = Some atom ∧ tag_of atom = Some t ∧
          t ≠ atom_cofix_tag ∧ t ≠ atom_cofixevaluated_tag) ∨
       (M.is_accu accu = false ∧ ∃ v, field accu k = Some v)).
  Proof.
    move=> Hf Ha Hnc. dec Hf. simpl_exec'.
    case Ec: M.fetch_count => [k|] //. fcount Ec. case Eacc: M.is_accu.
    - case Eat: sfield => [atom|] //. case Et: tag_of => [t|] //.
      have [Ht6 Ht7] := Hnc Eacc _ Eat _ Et.
      have -> : (t =? atom_cofix_tag) = false by apply/Z.eqb_neq.
      have -> : (t =? atom_cofixevaluated_tag) = false by apply/Z.eqb_neq.
      move=> _. exists k. split=> //. left. split=> //. by exists atom, t.
    - case Ev: field => [v|] // _. exists k. split=> //. right. split=> //. by exists v.
  Qed.

  (** A value with a field has a tag. *)
  Lemma field_tag_of v k u : field v k = Some u → ∃ t, tag_of v = Some t.
  Proof. case: v => //= *; by eexists. Qed.

  Lemma proj_tag_of accu k :
    (M.is_accu accu = true ∨ (M.is_accu accu = false ∧ ∃ v, field accu k = Some v)) →
    ∃ t, tag_of accu = Some t.
  Proof.
    case=> [|[_ [v Hv]]]; last exact: field_tag_of Hv.
    rw /M.is_accu. case: tag_of => [t|] // _. by exists t.
  Qed.

  Lemma progress_proj {m} p sp accu env extra sto stk a e h k :
    store_inv acc_pc fw m h sto →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_val m h env e →
    l2_instr prog PROJ p (M.mkState (Cpos p) sp accu env extra sto) →
    operand prog (p + 1) = Some (Z.of_nat k) →
    ((M.is_accu accu = true ∧ ∃ atom t, sfield sto accu 2 = Some atom ∧ tag_of atom = Some t ∧
        t ≠ atom_cofix_tag ∧ t ≠ atom_cofixevaluated_tag) ∨
     (M.is_accu accu = false ∧ ∃ v, field accu k = Some v)) →
    ∃ σ', handler_y prog acc_pc gdp PROJ (St (p + 1) stk a e (Z.of_nat extra) h) σ'.
  Proof.
    move=> Hsi Hst Ha He [Hat [Hni _]] Ec.
    case=> [[Eacc [atom [t [Eat [Et [Ht6 Ht7]]]]]]|[Eacc [v Ev]]]; rw /= in Hat Hni.
    - case: (sfield_inv _ _ _ _ _ _ Hsi Ha Eat Hni) => b [[tg fs] [wf [Ea [Hb [Hwf Hr]]]]]. subst a.
      have := is_accu_blk _ _ _ _ _ Hsi Ha Hb. rw Eacc /= => E; symmetry in E; move/Z.eqb_eq: E => Etg. subst tg.
      have Htw := word_tag_of _ _ _ _ _ Hsi Hr Et (proj1 (proj2 (Hat Eacc _ Eat))).
      have [b1 [b2 [b3 [b4 [b5 [Hnd Hfr]]]]]] := fresh_blk5 h.
      move: Hnd Hfr. rw !NoDup_cons !Forall_cons !not_elem_of_cons => - [[N12 _] _] [F1 [F2 _]].
      eexists. apply: (hy_proj_accu prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat k) b fs wf t b1 b2 Ec);
        try eassumption; [lia|done].
    - case: (field_inv _ _ _ _ _ Ha Ev Hni) => b [bl [w [Ea [Hb [Hw _]]]]]. subst a.
      have := is_accu_blk _ _ _ _ _ Hsi Ha Hb. rw Eacc => E; symmetry in E; move/Z.eqb_neq: E => Etg.
      eexists. apply: (hy_proj prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat k) b bl w Ec); [lia|done|exact Hb|exact Etg|].
      by rw Nat2Z.id.
  Qed.

  Local Ltac clr :=
    match goal with H : l2_instr _ _ _ _ |- _ => clear H end;
    match goal with H : l2_nocofix _ _ |- _ => clear H end.

  (** One instruction at position [p]: if L2 steps, L3 makes the handler
      step of the same opcode (L2 halts only on STOP). *)
  Lemma progress_pos {m} op p sp accu env extra sto stk a e h o :
    operand prog p = Some (Z.of_nat (opcode_number op)) →
    store_inv acc_pc fw m h sto →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_val m h env e → repr_gd m h →
    l2_instr prog op p (M.mkState (Cpos p) sp accu env extra sto) →
    l2_nocofix op (M.mkState (Cpos p) sp accu env extra sto) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some o →
    match o with
    | M.Halt _ => op = STOP
    | M.Continue _ => ∃ σ', handler_full prog acc_pc gdp op (St (p + 1) stk a e (Z.of_nat extra) h) σ'
    end.
  Proof.
    move=> Hf Hsi Hst Ha He [Hgd _] Hl Hnc. dec Hf.
    case: op Hf Hl Hnc => Hf Hl Hnc.
    - (* ACC0 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC0 0%nat); [mem|exact Hw].
    - (* ACC1 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC1 1%nat); [mem|exact Hw].
    - (* ACC2 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC2 2%nat); [mem|exact Hw].
    - (* ACC3 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC3 3%nat); [mem|exact Hw].
    - (* ACC4 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC4 4%nat); [mem|exact Hw].
    - (* ACC5 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC5 5%nat); [mem|exact Hw].
    - (* ACC6 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC6 6%nat); [mem|exact Hw].
    - (* ACC7 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; eexists; hA; apply: (h_acc_n _ ACC7 7%nat); [mem|exact Hw].
    - (* ACC *) clr; simpl_exec; case Ec: M.fetch_count => [k|] //; case Ev: M.nth_val => [v|] //; fin; have [w Hw] := nth_val_inv _ _ _ _ _ Hst Ev; fcount Ec; eexists; hA; apply: (h_acc prog _ _ _ _ _ _ (Z.of_nat k) w Ec); [by rw Nat2Z.id|lia].
    - (* PUSH *) clr; simpl_exec; fin; eexists; hA; exact: h_push.
    - (* PUSHACC1 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC1 1%nat); [mem|exact Hw].
    - (* PUSHACC2 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC2 2%nat); [mem|exact Hw].
    - (* PUSHACC3 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC3 3%nat); [mem|exact Hw].
    - (* PUSHACC4 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC4 4%nat); [mem|exact Hw].
    - (* PUSHACC5 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC5 5%nat); [mem|exact Hw].
    - (* PUSHACC6 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC6 6%nat); [mem|exact Hw].
    - (* PUSHACC7 *) clr; simpl_exec; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; eexists; hX; apply: (hx_pushacc_n _ PUSHACC7 7%nat); [mem|exact Hw].
    - (* PUSHACC *) clr; simpl_exec; case Ec: M.fetch_count => [k|] //; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have [w Hw] := nth_val_inv _ _ _ _ _ Hst' Ev; fcount Ec; eexists; hX; apply: (hx_pushacc prog _ _ _ _ _ _ (Z.of_nat k) w Ec); [lia|by rw Nat2Z.id].
    - (* PUSHACCMANY *) clr; simpl_exec; case Ec1: M.fetch_count => [f|] //; case Ec2: M.fetch_count => [z|] //; case: (Nat.leb_spec 1 z) => Hz //=; case Ef: M.pushaccmany_fill => [sp'|] //; case Ev: M.nth_val => [v|] //; fin; (have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (a :: stk) by constructor); have Hst2 := pushaccmany_fill_repr acc_pc fw _ _ _ _ _ _ Hst' Ef; have [w0 Hw0] := nth_val_inv _ _ _ _ _ Hst2 Ev; have Hfl := M.pushaccmany_fill_bound _ _ _ _ Ef ltac:(by move: Ev; rw /M.nth_val; case: nth_error); (have Hfl' : (f ≤ length stk)%nat by have := Forall2_length _ _ _ Hst; rw /= in Hfl; lia); fcount Ec1; fcount Ec2; eexists; hX; apply: (hx_pushaccmany prog _ _ _ _ _ _ (Z.of_nat f) (Z.of_nat z) w0 Ec1 Ec2); [lia|lia|lia|rw /pushaccmany_stk !Nat2Z.id; exact Hw0].
    - (* POP *) clr; simpl_exec; case Ec: M.fetch_count => [k|] //; case Ed: M.drop => [sp1|] //; fin; case: (drop_le _ _ _ _ _ Hst Ed) => Hk _; fcount Ec; eexists; hX; apply: (hx_pop prog _ _ _ _ _ _ (Z.of_nat k) Ec); [lia|by rw Nat2Z.id].
    - (* ENVACC0 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_envacc_n_ptr prog acc_pc gdp ENVACC0 0%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* ENVACC1 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_envacc_n_ptr prog acc_pc gdp ENVACC1 1%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* ENVACC2 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_envacc_n_ptr prog acc_pc gdp ENVACC2 2%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* ENVACC3 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_envacc_n_ptr prog acc_pc gdp ENVACC3 3%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* ENVACC *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; fcount Ec; eexists; hY; apply: (hy_envacc_ptr prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) be k bl w Ec); [lia|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACC0 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_pushenvacc_n_ptr prog acc_pc gdp PUSHENVACC0 0%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACC1 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_pushenvacc_n_ptr prog acc_pc gdp PUSHENVACC1 1%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACC2 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_pushenvacc_n_ptr prog acc_pc gdp PUSHENVACC2 2%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACC3 *) clr; simpl_exec; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; eexists; hY; apply: (hy_pushenvacc_n_ptr prog acc_pc gdp PUSHENVACC3 3%nat _ _ _ _ _ _ be k bl w); [mem|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACC *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Ev: field => [v|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [-> [Hk [Hbe [Hw _]]]]]]]; fcount Ec; eexists; hY; apply: (hy_pushenvacc_ptr prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) be k bl w Ec); [lia|done|exact Hk|exact Hbe|]; rw -Hw; f_equal; lia.
    - (* PUSHENVACCMANY *) clr; simpl_exec; case Ec1: M.fetch_count => [f|] //; case Ec2: M.fetch_count => [z|] //; case: (Nat.leb_spec 1 z) => Hz //=; case Ev: field => [v|] //; case Evs: M.fields_from => [vs|] //; fin; case: (field_inv_ptr _ _ _ _ _ He Ev) => be [k [bl [w [Ee [Hk [Hbe [Hw _]]]]]]]; have Hlen : (Z.to_nat k + (f + 2 + z) ≤ length (blk_fields bl))%nat; [ case: (Nat.eq_dec z 1%nat) => [Ez|Hz1]; [ have := lookup_lt_Some _ _ _ Hw; lia | case: (fields_from_last _ _ _ _ Evs) => [|u Hu]; first lia; case: (field_inv_ptr _ _ _ _ _ He Hu) => b' [k' [bl' [w' [Ee' [_ [Hb' [Hw' _]]]]]]]; rw Ee in Ee'; case: (ptr_word_inj _ _ _ _ Ee') => ??; subst b' k'; move: Hb'; rw Hbe => -[Ebl]; subst bl'; have := lookup_lt_Some _ _ _ Hw'; lia ] | ]; subst e; fcount Ec1; fcount Ec2; eexists; hY; apply: (hy_pushenvaccmany_ptr prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat f) (Z.of_nat z) be k bl w Ec1 Ec2); [lia|lia|done|exact Hk|exact Hbe| |lia]; rw -Hw; f_equal; lia.
    - (* PUSH_RETADDR *) clr; simpl_exec; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand in Eo; eexists; hX; exact: hx_push_retaddr Eo.
    - (* APPLY *) clr; simpl_exec; case Ec: M.fetch_count => [[|k]|] //; case Ecv: M.code_val => [cp|] //; fin; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; fcount Ec; eexists; hA; exact: h_apply Ec (Hc _ _ _ _ _).
    - (* APPLY1 *) clr; simpl_exec; case Ep: M.pop_vals => [[args sp1]|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn _; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; eexists; hA; apply: (h_apply_k _ APPLY1 1%nat _ _ _ _ _ _ c); [mem|exact Hn|exact: Hc].
    - (* APPLY2 *) clr; simpl_exec; case Ep: M.pop_vals => [[args sp1]|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn _; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; eexists; hA; apply: (h_apply_k _ APPLY2 2%nat _ _ _ _ _ _ c); [mem|exact Hn|exact: Hc].
    - (* APPLY3 *) clr; simpl_exec; case Ep: M.pop_vals => [[args sp1]|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn _; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; eexists; hA; apply: (h_apply_k _ APPLY3 3%nat _ _ _ _ _ _ c); [mem|exact Hn|exact: Hc].
    - (* APPLY4 *) clr; simpl_exec; case Ep: M.pop_vals => [[args sp1]|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn _; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; eexists; hA; apply: (h_apply_k _ APPLY4 4%nat _ _ _ _ _ _ c); [mem|exact Hn|exact: Hc].
    - (* APPTERM *) clr; simpl_exec; case Ec1: M.fetch_count => [[|n]|] //; case Ec2: M.fetch_count => [sl|] //; case: (Nat.leb_spec (S n) sl) => Hns //=; case Ep: M.pop_vals => [[args sp1]|] //; case Ed: M.drop => [sp2|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn Hst1; case: (drop_le _ _ _ _ _ Hst1 Ed) => Hd _; rw length_drop in Hd; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; fcount Ec1; fcount Ec2; eexists; hX; apply: (hx_appterm prog _ _ _ _ _ _ _ _ c Ec1 Ec2); [lia|rw Nat2Z.id; lia|exact: Hc].
    - (* APPTERM1 *) clr; simpl_exec; case Ec: M.fetch_count => [sl|] //; case: (Nat.leb_spec 1%nat sl) => Hns //=; case Ep: M.pop_vals => [[args sp1]|] //; case Ed: M.drop => [sp2|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn Hst1; case: (drop_le _ _ _ _ _ Hst1 Ed) => Hd _; rw length_drop in Hd; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; fcount Ec; eexists; hX; apply: (hx_appterm_k _ APPTERM1 1%nat _ _ _ _ _ _ (Z.of_nat sl) c); [mem|exact Ec|rw Nat2Z.id; lia|exact: Hc].
    - (* APPTERM2 *) clr; simpl_exec; case Ec: M.fetch_count => [sl|] //; case: (Nat.leb_spec 2%nat sl) => Hns //=; case Ep: M.pop_vals => [[args sp1]|] //; case Ed: M.drop => [sp2|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn Hst1; case: (drop_le _ _ _ _ _ Hst1 Ed) => Hd _; rw length_drop in Hd; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; fcount Ec; eexists; hX; apply: (hx_appterm_k _ APPTERM2 2%nat _ _ _ _ _ _ (Z.of_nat sl) c); [mem|exact Ec|rw Nat2Z.id; lia|exact: Hc].
    - (* APPTERM3 *) clr; simpl_exec; case Ec: M.fetch_count => [sl|] //; case: (Nat.leb_spec 3%nat sl) => Hns //=; case Ep: M.pop_vals => [[args sp1]|] //; case Ed: M.drop => [sp2|] //; case Ecv: M.code_val => [cp|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hn Hst1; case: (drop_le _ _ _ _ _ Hst1 Ed) => Hd _; rw length_drop in Hd; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; fcount Ec; eexists; hX; apply: (hx_appterm_k _ APPTERM3 3%nat _ _ _ _ _ _ (Z.of_nat sl) c); [mem|exact Ec|rw Nat2Z.id; lia|exact: Hc].
    - (* RETURN *) clr; case: extra => [|x]; simpl_exec; case Ec: M.fetch_count => [n|] //; case Ed: M.drop => [sp1|] //; case: (drop_le _ _ _ _ _ Hst Ed) => Hn Hst1; fcount Ec; [ case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //; fin; case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c [e3 [rest Hd]]; eexists; hA; apply: (h_return prog _ _ _ _ _ _ (Z.of_nat n) c e3 (Z.of_nat x2) rest Ec); [lia|lia|by rw Nat2Z.id] | case Ecv: M.code_val => [cp|] //; fin; have [c Hc] := code_val_inv' _ _ _ _ _ Hsi Ha Ecv; eexists; hA; apply: (h_return_extra prog _ _ _ _ _ _ (Z.of_nat n) c Ec); [lia|rw Nat2Z.id; lia|lia|exact: Hc] ].
    - (* RESTART *) clr; simpl_exec; case: env He => // cp info [|e0 args] He //; fin; inversion He as [| | |? ? ? be c ws Hbe Hc Hfs ?| | | | | |]; subst; inversion Hfs as [|? e3 ? ws' He0 Hfs']; subst; eexists; hX; eapply hx_restart; [reflexivity|exact Hbe].
    - (* GRAB *) clr; simpl_exec; case Ew: M.fetch => [w|] //; rw fetch_operand in Ew; rw ?/M.grab_instr; case: (Z.ltb_spec w 0) => Hw0 /=;
      first by fin; eexists; hA; apply: (h_grab_enough prog _ _ _ _ _ _ w Ew); lia.
      move: Ew; rw -[w in Some w](Z2Nat.id w); last lia; move: (Z.to_nat w) => req Ec; case: (Nat.leb_spec req extra) => Hr /=; [ fin; eexists; hA; apply: (h_grab_enough prog _ _ _ _ _ _ (Z.of_nat req) Ec); lia | case Ep: M.pop_vals => [[args sp1]|] //; case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => _ Hst1; case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c [e3 [rest Hd]]; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_grab_partial prog _ _ _ _ _ _ (Z.of_nat req) b c e3 (Z.of_nat x2) rest Ec); [lia|lia| |exact Hb]; (have -> : Z.to_nat (1 + Z.of_nat extra) = S extra by lia); exact Hd ].
    - (* GRABREC *) case Ec: M.fetch_count => [n|] //=; move=> Hex; have := progress_grabrec _ _ _ _ _ _ _ _ _ _ _ _ Ec Hsi Hst Ha He Hl Hex; case: o {Hex} => // s' [σ' Hh]; eexists; hY; exact Hh.
    - (* CLOSURE *) clr; simpl_exec; case Ec: M.fetch_count => [nv|] //; case Eo: M.fetch => [ofs|] //; case Ep: M.pop_vals => [[fvs sp1]|] //; fin; fcount Ec; rw fetch_operand in Eo; have Hst' : Forall2 (repr_item m h) (if nv is O then sp else SVal accu :: sp) (if bool_decide (0 < Z.of_nat nv) then a :: stk else stk); [ destruct nv; [rw bool_decide_false; [done|lia] | rw bool_decide_true; [by constructor|lia]] | ]; case: (pop_vals_le _ _ _ _ _ _ Hst' Ep) => Hnv _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_closure prog _ _ _ _ _ _ (Z.of_nat nv) ofs b Ec Eo); [lia| |exact Hb]; by rw Nat2Z.id.
    - (* CLOSUREREC *) clr; case E1: M.fetch_count => [nf|] //=; case E2: M.fetch_count => [nv|] //=; case E3: M.fetch_count => [st|] //=; case E4: M.fetch_labels => [typl|] //=; case E5: M.fetch_labels => [lbls|] //=; move=> Hex; have := progress_closurerec p sp accu env extra sto stk a e h _ _ _ _ _ _ E1 E2 E3 E4 E5 Hst Ha Hex; case: o {Hex} => // s' [σ' Hh]; eexists; hY; exact Hh.
    - (* CLOSURECOFIX *) by case: Hnc.
    - (* OFFSETCLOSURE0 *) clr; simpl_exec; case Eo: M.offset_closure => [v|] //; fin; eexists; hY; exact: hy_offsetclosure0.
    - (* OFFSETCLOSURE1 *) clr; simpl_exec; case Eo: M.offset_closure => [v|] //; fin; case: (offset_closure_inv _ _ _ _ _ He Eo) => be [k [bl [-> [Hk [Hbe [Hlt Hr]]]]]]; rw closure_ofs_eq in Hr; eexists; hY; apply: (hy_offsetclosure1 prog acc_pc gdp _ _ _ _ _ _ be k bl); [done|exact Hbe|lia|lia].
    - (* OFFSETCLOSURE *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Eo: M.offset_closure => [v|] //; fin; fcount Ec; case: (offset_closure_inv _ _ _ _ _ He Eo) => be [k [bl [-> [Hk [Hbe [Hlt Hr]]]]]]; rw closure_ofs_eq in Hr; eexists; hY; apply: (hy_offsetclosure prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) be k bl Ec); [done|exact Hbe|lia|lia].
    - (* PUSHOFFSETCLOSURE0 *) clr; simpl_exec; case Eo: M.offset_closure => [v|] //; fin; eexists; hY; exact: hy_pushoffsetclosure0.
    - (* PUSHOFFSETCLOSURE1 *) clr; simpl_exec; case Eo: M.offset_closure => [v|] //; fin; case: (offset_closure_inv _ _ _ _ _ He Eo) => be [k [bl [-> [Hk [Hbe [Hlt Hr]]]]]]; rw closure_ofs_eq in Hr; eexists; hY; apply: (hy_pushoffsetclosure1 prog acc_pc gdp _ _ _ _ _ _ be k bl); [done|exact Hbe|lia|lia].
    - (* PUSHOFFSETCLOSURE *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Eo: M.offset_closure => [v|] //; fin; fcount Ec; case: (offset_closure_inv _ _ _ _ _ He Eo) => be [k [bl [-> [Hk [Hbe [Hlt Hr]]]]]]; rw closure_ofs_eq in Hr; eexists; hY; apply: (hy_pushoffsetclosure prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) be k bl Ec); [done|exact Hbe|lia|lia].
    - (* GETGLOBAL *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Eg: nth_error => [v|] //; fin; fcount Ec; (have Hg : field (Vblock default_tag gd) n = Some v by []); case: (field_inv _ _ _ _ _ Hgd Hg ltac:(by move=> ???)) => bg [gbl [w [Egdp [Hbg [Hw _]]]]]; eexists; hY; apply: (hy_getglobal prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) bg gbl w Ec); [lia|exact Egdp|exact Hbg|rw Nat2Z.id; exact Hw].
    - (* PUSHGETGLOBAL *) clr; simpl_exec; case Ec: M.fetch_count => [n|] //; case Eg: nth_error => [v|] //; fin; fcount Ec; (have Hg : field (Vblock default_tag gd) n = Some v by []); case: (field_inv _ _ _ _ _ Hgd Hg ltac:(by move=> ???)) => bg [gbl [w [Egdp [Hbg [Hw _]]]]]; eexists; hY; apply: (hy_pushgetglobal prog acc_pc gdp _ _ _ _ _ _ (Z.of_nat n) bg gbl w Ec); [lia|exact Egdp|exact Hbg|rw Nat2Z.id; exact Hw].
    - (* MAKEBLOCK *) clr; simpl_exec; case Ec: M.fetch_count => [[|k]|] //; case Et: M.fetch => [tag|] //; fcount Ec; rw fetch_operand in Et; case: (_ && _) => //; [ fin; eexists; hA; exact: h_makeblock_0 Ec Et | case Ep: M.pop_vals => [[fs sp1]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hk _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_makeblock prog _ _ _ _ _ _ (Z.of_nat (S k)) tag b Ec Et); [lia|lia|exact Hb] ].
    - (* MAKEBLOCK1 *) clr; simpl_exec; case Et: M.fetch => [tag|] //; rw fetch_operand in Et; case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp1]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hk _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_makeblock_n prog MAKEBLOCK1 1%nat _ _ _ _ _ _ tag b); [mem|exact Et|simpl; lia|exact Hb].
    - (* MAKEBLOCK2 *) clr; simpl_exec; case Et: M.fetch => [tag|] //; rw fetch_operand in Et; case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp1]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hk _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_makeblock_n prog MAKEBLOCK2 2%nat _ _ _ _ _ _ tag b); [mem|exact Et|simpl; lia|exact Hb].
    - (* MAKEBLOCK3 *) clr; simpl_exec; case Et: M.fetch => [tag|] //; rw fetch_operand in Et; case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp1]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hk _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_makeblock_n prog MAKEBLOCK3 3%nat _ _ _ _ _ _ tag b); [mem|exact Et|simpl; lia|exact Hb].
    - (* MAKEBLOCK4 *) clr; simpl_exec; case Et: M.fetch => [tag|] //; rw fetch_operand in Et; case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp1]|] //; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => Hk _; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_makeblock_n prog MAKEBLOCK4 4%nat _ _ _ _ _ _ tag b); [mem|exact Et|simpl; lia|exact Hb].
    - (* SWITCH *) simpl_exec; case Ew: M.fetch => [w|] //; rw fetch_operand in Ew; case: Hl => /(_ _ Ew) Hw0 _; rw (sizes_mod prog prog_int32 _ _ Ew Hw0); inversion Ha as [n0|t|t fs b ws Hb Hfs ?|cp info env' b c ws Hb Hc Hfs ?|k|cp b c Hb Hc ?|cp c Hc| | |l b Hlb]; subst; simpl_exec => //; [ (* integer *) case: (_ && _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand in Eo; eexists; hA; exact: (h_switch_int prog _ _ _ _ _ _ w n0 ofs Ew eq_refl Eo) | (* atom *) case: (_ && _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand Z.add_assoc in Eo; eexists; hA; exact: (h_switch_atom prog _ _ _ _ _ _ w t _ ofs Ew Hw0 eq_refl (block_index_idx t) Eo) | (* block *) case: (_ && _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand Z.add_assoc in Eo; eexists; hA; exact: (h_switch_block prog _ _ _ _ _ _ w b t ws _ ofs Ew Hw0 eq_refl Hb (block_index_idx t) Eo) | (* closure: block entry 0 *) case: (0 <? _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand in Eo; eexists; hA; apply: (h_switch_block prog _ _ _ _ _ _ w b Closure_tag _ 0 ofs Ew Hw0 eq_refl Hb); [by rw bool_decide_true|by rw Z.add_0_r] | (* bytecode wrapper: block entry [abstract_tag] *) case: (_ <? _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand Z.add_assoc in Eo; eexists; hA; apply: (h_switch_block prog _ _ _ _ _ _ w b abstract_tag _ abstract_tag ofs Ew Hw0 eq_refl Hb); [by rw bool_decide_false|exact Eo] | (* cell: block entry 0 *) have [cl [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb; case: (0 <? _) => //; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand in Eo; eexists; hA; apply: (h_switch_block prog _ _ _ _ _ _ w b Closure_tag _ 0 ofs Ew Hw0 eq_refl Hb); [by rw bool_decide_true|by rw Z.add_0_r] ].
    - (* PUSHFIELDS *) simpl_exec; case Ec: M.fetch_count => [n|] //; case Evs: M.fields_from => [vs|] //; fin; fcount Ec; have Hn := (proj1 Hl) _ Ec; case: (fields_from_last _ _ _ _ Evs) => [|u Hu]; first lia; case: (field_inv _ _ _ _ _ Ha Hu (proj2 Hl)) => b [bl [w [-> [Hb [Hw _]]]]]; eexists; hX; apply: (hx_pushfields prog _ _ _ _ _ _ (Z.of_nat n) b bl Ec); [lia|done|exact Hb|]; rw Nat2Z.id; have := lookup_lt_Some _ _ _ Hw; lia.
    - (* GETFIELD0 *) simpl_exec; case Ev: sfield => [v|] //; fin; case: (sfield_inv _ _ _ _ _ _ Hsi Ha Ev Hl) => b [bl [w [-> [Hb [Hw _]]]]]; eexists; hX; apply: (hx_getfield_n _ GETFIELD0 0%nat _ _ _ _ _ _ b bl w); [mem|done|exact Hb|exact Hw].
    - (* GETFIELD1 *) simpl_exec; case Ev: sfield => [v|] //; fin; case: (sfield_inv _ _ _ _ _ _ Hsi Ha Ev Hl) => b [bl [w [-> [Hb [Hw _]]]]]; eexists; hX; apply: (hx_getfield_n _ GETFIELD1 1%nat _ _ _ _ _ _ b bl w); [mem|done|exact Hb|exact Hw].
    - (* GETFIELD *) simpl_exec; case Ec: M.fetch_count => [k|] //; case Ev: sfield => [v|] //; fin; case: (sfield_inv _ _ _ _ _ _ Hsi Ha Ev Hl) => b [bl [w [-> [Hb [Hw _]]]]]; fcount Ec; eexists; hX; apply: (hx_getfield prog _ _ _ _ _ _ (Z.of_nat k) b bl w Ec); [lia|done|exact Hb|by rw Nat2Z.id].
    - (* SETFIELD *) by case: Hnc.
    - (* PROJ *) simpl_exec'; case Ec: M.fetch_count => [k|] //; fcount Ec; case Eacc: M.is_accu;
        [ case Eat: sfield => [atom|] //; case Et: tag_of => [t|] //;
          have [Ht6 Ht7] := Hnc Eacc _ Eat _ Et;
          (have -> : (t =? atom_cofix_tag) = false by apply/Z.eqb_neq);
          (have -> : (t =? atom_cofixevaluated_tag) = false by apply/Z.eqb_neq); fin;
          have [σ' Hh] := progress_proj _ _ _ _ _ _ _ _ _ _ _ Hsi Hst Ha He Hl Ec (or_introl (conj Eacc (ex_intro _ atom (ex_intro _ t (conj Eat (conj Et (conj Ht6 Ht7)))))))
        | case Ev: field => [v|] //; fin;
          have [σ' Hh] := progress_proj _ _ _ _ _ _ _ _ _ _ _ Hsi Hst Ha He Hl Ec (or_intror (conj Eacc (ex_intro _ v Ev))) ];
        exists σ'; hY; exact Hh.
    - (* ENSURESTACKCAPACITY *) clr; simpl_exec; case Eo: M.fetch => [sz|] //; fin; rw fetch_operand in Eo; eexists; hY; exact: hy_ensurestackcapacity Eo.
    - (* CONST0 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_const_n _ CONST0 0); mem.
    - (* CONST1 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_const_n _ CONST1 1); mem.
    - (* CONST2 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_const_n _ CONST2 2); mem.
    - (* CONST3 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_const_n _ CONST3 3); mem.
    - (* CONSTINT *) clr; simpl_exec; case Eo: M.fetch => [n|] //; fin; rw fetch_operand in Eo; eexists; hX; exact: hx_constint Eo.
    - (* PUSHCONST0 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_pushconst_n _ PUSHCONST0 0); mem.
    - (* PUSHCONST1 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_pushconst_n _ PUSHCONST1 1); mem.
    - (* PUSHCONST2 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_pushconst_n _ PUSHCONST2 2); mem.
    - (* PUSHCONST3 *) clr; simpl_exec; fin; eexists; hX; apply: (hx_pushconst_n _ PUSHCONST3 3); mem.
    - (* PUSHCONSTINT *) clr; simpl_exec; case Eo: M.fetch => [n|] //; fin; rw fetch_operand in Eo; eexists; hX; exact: hx_pushconstint Eo.
    - (* ACCUMULATE *) clr; simpl_exec; case Ecw: closure_words => [[[cp0 info0] fs0]|] //; have [be [benv [Ee Hbe]]] := closure_words_inv _ _ _ _ _ Hsi He Ecw; case Ep: M.pop_vals => [[args sp1]|] //; case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //; case Eal: alloc_accu => [v' sto']; fin; case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => _ Hst1; case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c' [e3 [rest Hd]]; have [b Hb] := fresh_blk h; eexists; hA; apply: (h_accumulate prog _ _ _ _ _ _ be _ b c' e3 (Z.of_nat x2) rest Ee Hbe); [lia| |exact Hb]; (have -> : Z.to_nat (Z.of_nat extra + 1) = S extra by lia); exact Hd.
    - (* MAKESWITCHBLOCK *) simpl_exec; case E1: M.fetch => [tofs|] //; case E2: M.fetch => [sofs|] //; case E3: M.fetch_count => [an|] //; case E4: M.fetch_count => [z|] //; case Eat: sfield => [atom|] //; case Et: tag_of => [t|] //; have [Ht6 Ht7] := Hnc _ Eat _ Et; (have -> : (t =? atom_cofix_tag) = false by apply/Z.eqb_neq); (have -> : (t =? atom_cofixevaluated_tag) = false by apply/Z.eqb_neq); case Eg: nth_error => [a2|] //; case Es: M.saved_stack => [sv2|] //; fin; rw fetch_operand in E1; rw fetch_operand in E2; fcount E3; fcount E4; case: (sfield_inv _ _ _ _ _ _ Hsi Ha Eat (proj2 (proj2 Hl))) => bm [[tm fm] [atw [-> [Hbm [Hatw Hat]]]]]; have Htw := word_tag_of _ _ _ _ _ Hsi Hat Et (proj1 (proj2 ((proj1 (proj2 Hl)) _ Eat))); (have Hg : field (Vblock default_tag gd) an = Some a2 by []); case: (field_inv _ _ _ _ _ Hgd Hg ltac:(by move=> ???)) => bg [gbl [aw [Egdp [Hbg [Haw Ha2]]]]]; have [sv [h1 Hsave]] : ∃ sv h1, save_stack h aw stk z sv h1; [ destruct z as [|z]; [ exists (WAtom 0), h; exact: ss_atom | move: Es; rw /M.saved_stack /M.is_tailrec_switch; case Ef1: (field a2 1) => [u|] //=; case Esl: M.slice => [ws|] // _; case: (field_inv _ _ _ _ _ Ha2 Ef1 (gd_noinfix _ _ Eg)) => ba [abl [f1 [Eaw [Hba [Hf1 Hu]]]]]; have Hofs := saved_ofs_repr _ _ _ _ _ Hu (λ k E, gd_tailcall _ _ k Eg (eq_trans Ef1 (f_equal Some E))); case: (slice_inv _ _ _ _ Esl) => Ews Hlen; have [bs Hbs] := fresh_blk h; have Hl1 := Forall2_length _ _ _ Hst; eexists _, _; apply: (ss_block h aw stk (S z) ba abl f1 bs); [lia|exact Eaw|exact Hba|exact Hf1| |exact Hbs]; rw Hofs; rw Ews length_take length_drop in Hlen; lia ] | ]; have [bt [bw [bz [ba [bc [Hnd Hfr]]]]]] := fresh_blk5 h1; eexists; hY; apply: (hy_makeswitchblock prog acc_pc gdp _ _ _ _ _ _ tofs sofs (Z.of_nat an) (Z.of_nat z) bm tm fm atw t bg gbl aw sv h1 bt bw bz ba bc E1 E2 E3 E4); [lia|lia|done|exact Hbm|exact Hatw|exact Htw|exact Ht6|exact Ht7|exact Egdp|exact Hbg |rw Nat2Z.id; exact Haw|rw Nat2Z.id; exact Hsave|exact Hnd|exact Hfr].
    - (* MAKEACCU *) by case: Hl.
    - (* SUBSTINSTANCE *) simpl_exec; by move=> E; discriminate E.
    - (* BRANCH *) clr; simpl_exec; case Eo: M.fetch => [ofs|] //; fin; rw fetch_operand in Eo; eexists; hY; exact: hy_branch Eo.
    - (* CHECKADDINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKADDCINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKADDCARRYCINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKSUBINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKSUBCINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKSUBCARRYCINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKMULINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKMULCINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKDIVINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKMODINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKDIVSINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKMODSINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKDIVEUCLINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKDIV21INT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLXORINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLORINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLANDINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLSLINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLSRINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKASRINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKADDMULDIVINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKEQINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLTINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLEINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLTSINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLESINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCOMPAREINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCOMPARESINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKHEAD0INT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKTAIL0INT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKOPPFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKABSFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKEQFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLTFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLEFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCOMPAREFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKEQUALFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCLASSIFYFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKADDFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKSUBFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKMULFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKDIVFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKSQRTFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKFLOATOFINT63 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKFLOATNORMFRMANTISSA *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKFRSHIFTEXP *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKLDSHIFTEXP *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKNEXTUPFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKNEXTDOWNFLOAT *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKNEXTUPFLOATINPLACE *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKNEXTDOWNFLOATINPLACE *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCAMLCALL2_1 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCAMLCALL1 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCAMLCALL2 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCAMLCALL3 *) simpl_exec; by move=> E; discriminate E.
    - (* CHECKCAMLCALL3_1 *) simpl_exec; by move=> E; discriminate E.
    - (* STOP *) simpl_exec; by move=> [<-].
  Qed.

  (** The case of the static [accumulate] code ([Caccumulate], at [acc_pc]). *)
  Lemma progress_acc {m} sp accu env extra sto stk a e h o :
    store_inv acc_pc fw m h sto →
    Forall2 (repr_item m h) sp stk → repr_val m h env e →
    M.step prog gd (M.mkState Caccumulate sp accu env extra sto) = Some o →
    match o with
    | M.Halt _ => False
    | M.Continue _ => ∃ σ', handler prog ACCUMULATE (St (acc_pc + 1) stk a e (Z.of_nat extra) h) σ'
    end.
  Proof.
    move=> Hsi Hst He. rw /M.step. simpl_exec.
    case Ecw: closure_words => [[[cp0 info0] fs0]|] //.
    have [be [benv [Ee Hbe]]] := closure_words_inv _ _ _ _ _ Hsi He Ecw.
    case Ep: M.pop_vals => [[args sp1]|] //. case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //.
    case Eal: alloc_accu => [v' sto']. fin.
    case: (pop_vals_le _ _ _ _ _ _ Hst Ep) => _ Hst1.
    case: (frame_inv _ _ _ _ _ _ _ Hst1 Ef) => c' [e3 [rest Hd]].
    have [b Hb] := fresh_blk h.
    eexists. apply: (h_accumulate prog _ _ _ _ _ _ be _ b c' e3 (Z.of_nat x2) rest Ee Hbe);
      [lia| |exact Hb].
    have -> : Z.to_nat (Z.of_nat extra + 1) = S extra by lia. exact Hd.
  Qed.

  (** ** Progress

      If L2 steps from [s], an L3 state representing [s] is [final] (L2
      halts) or makes a handler step of the full machine. *)
  Theorem progress {m} σ s o :
    repr_state m σ s → repr_gd m (st_heap σ) →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_instr prog op p s) →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_nocofix op s) →
    M.step prog gd s = Some o →
    match o with
    | M.Halt _ => final prog σ (st_accu σ)
    | M.Continue _ =>
        ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
          handler_full prog acc_pc gdp op
            (St (st_pc σ + 1) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) (st_heap σ)) σ'
    end.
  Proof.
    case: σ => pc stk a e x h. case: s => pc2 sp accu env extra sto.
    case=> /= Hpc Hst Ha He Hx Hsi Hgd Hl Hnc Hstep. subst x.
    case: pc2 Hpc Hl Hnc Hstep => [p|] /= Hpc Hl Hnc Hstep; subst pc.
    - have [op Hf] : ∃ op, operand prog p = Some (Z.of_nat (opcode_number op)).
      { move: Hstep. rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota.
        case Ef: (M.fetch prog p) => [w|]; last by move=> /= E; discriminate E.
        case Eo: (M.opcode_of_word w) => [op|]; last by move=> /= E; discriminate E.
        move=> _.
        exists op. rw -fetch_operand Ef. by rw (opcode_of_word_inv _ _ Eo). }
      have := progress_pos _ _ _ _ _ _ _ _ _ _ _ _ Hf Hsi Hst Ha He Hgd (Hl _ _ eq_refl Hf)
                (Hnc _ _ eq_refl Hf) Hstep.
      case: o {Hstep} => s' /=.
      + move=> [σ' Hh]. by exists op, σ'.
      + move=> ?; subst op. by split.
    - have := progress_acc _ _ _ _ _ _ a _ _ _ Hsi Hst He Hstep.
      case: o {Hstep} => s' //= [σ' Hh]. exists ACCUMULATE, σ'. split; first exact: prog_acc.
      by left; left.
  Qed.

  (** A successor that steps has its [pc] in the bytecode. *)
  Lemma step_pc_range s c o :
    M.step prog gd s = Some o → repr_cp (M.st_pc s) c → 0 ≤ c < Z.of_nat (length prog).
  Proof.
    case: s => [[q|] sp accu env extra sto] /=.
    - rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota.
      case Ef: (M.fetch prog q) => [w|]; last by move=> /= E; discriminate E.
      move=> _ ->.
      move: Ef. rw fetch_operand /operand. case_bool_decide as Hq; last done.
      move=> H. have := lookup_lt_Some _ _ _ H. lia.
    - move=> _ ->. move: prog_acc. rw /operand. case_bool_decide as Hq; last done.
      move=> H. have := lookup_lt_Some _ _ _ H. lia.
  Qed.

  (** ** The conditions [c_ok] of the C code

      From the L2 step at [p] ([MAKEBLOCK*] tags, [APPLY] counts, [SWITCH]
      tags), from L2 safety of the successor (the [SWITCH] target), and
      from [l2_instr] and [l2_extra]. *)
  Theorem progress_c_ok {m} op p sp accu env extra sto stk a e h s' :
    operand prog p = Some (Z.of_nat (opcode_number op)) →
    store_inv acc_pc fw m h sto →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_val m h env e →
    l2_instr prog op p (M.mkState (Cpos p) sp accu env extra sto) →
    l2_nocofix op (M.mkState (Cpos p) sp accu env extra sto) →
    l2_extra (M.mkState (Cpos p) sp accu env extra sto) →
    M.step prog gd (M.mkState (Cpos p) sp accu env extra sto) = Some (M.Continue s') →
    (∃ o', M.step prog gd s' = Some o') →
    c_ok prog op (St (p + 1) stk a e (Z.of_nat extra) h).
  Proof using prog_acc prog_int32 gd_tailcall gd_noinfix gdp.
    (* All the section hypotheses, as [progress] (the proof uses the first two only). *)
    move=> Hf Hsi Hst Ha He Hl Hnc Hx Hstep Hnext.
    case: op Hf Hl Hnc Hstep => Hf Hl Hnc Hstep;
      (match type of Hnc with l2_nocofix PROJ _ => idtac | _ => clear Hnc end); rw /c_ok; cbn beta iota zeta delta [st_pc st_extra st_accu st_heap].
    - (* ACC0 *) done.
    - (* ACC1 *) done.
    - (* ACC2 *) done.
    - (* ACC3 *) done.
    - (* ACC4 *) done.
    - (* ACC5 *) done.
    - (* ACC6 *) done.
    - (* ACC7 *) done.
    - (* ACC *) done.
    - (* PUSH *) done.
    - (* PUSHACC1 *) done.
    - (* PUSHACC2 *) done.
    - (* PUSHACC3 *) done.
    - (* PUSHACC4 *) done.
    - (* PUSHACC5 *) done.
    - (* PUSHACC6 *) done.
    - (* PUSHACC7 *) done.
    - (* PUSHACC *) exact Hl.
    - (* PUSHACCMANY *) exact Hl.
    - (* POP *) done.
    - (* ENVACC0 *) done.
    - (* ENVACC1 *) done.
    - (* ENVACC2 *) done.
    - (* ENVACC3 *) done.
    - (* ENVACC *) exact Hl.
    - (* PUSHENVACC0 *) done.
    - (* PUSHENVACC1 *) done.
    - (* PUSHENVACC2 *) done.
    - (* PUSHENVACC3 *) done.
    - (* PUSHENVACC *) exact Hl.
    - (* PUSHENVACCMANY *) exact Hl.
    - (* PUSH_RETADDR *) split; [split; [lia|exact Hx]|exact Hl].
    - (* APPLY *) move=> n Hn; move: Hstep; dec Hf; simpl_exec; case: (Z.leb_spec 0 n) => Hn0; [rw (fetch_count_of _ _ _ Hn Hn0); case E: (Z.to_nat n) => [|k] // _; lia | by rw (fetch_count_neg _ _ _ Hn Hn0)].
    - (* APPLY1 *) split; [lia|exact Hx].
    - (* APPLY2 *) split; [lia|exact Hx].
    - (* APPLY3 *) split; [lia|exact Hx].
    - (* APPLY4 *) split; [lia|exact Hx].
    - (* APPTERM *) split; [lia|exact Hx].
    - (* APPTERM1 *) split; [lia|exact Hx].
    - (* APPTERM2 *) split; [lia|exact Hx].
    - (* APPTERM3 *) split; [lia|exact Hx].
    - (* RETURN *) done.
    - (* RESTART *)
      split; first by split; [lia|exact Hx].
      move=> be bl Ee Hb. move: Hstep; dec Hf; simpl_exec.
      case: env He Hl Hx => // cp info [|e0 args] He Hl _ // _.
      inversion He as [| | |? ? ? b' c ws Hb' Hc Hfs ?| | | | | |]; subst.
      move: Ee Hb => [<-]; rw Hb' => -[<-] /=.
      have := Forall2_length _ _ _ Hfs. have := Hl _ _ _ eq_refl. move=> /= ? ?. lia.
    - (* GRAB *) split; [exact Hl|split; [lia|exact Hx]].
    - (* GRABREC *) case: Hl => H1 [H2 [H3 [_ Hsh]]]. split_and!; [exact H1|exact H2|lia|exact Hx|exact H3|].
      move=> rp b tag fs Hop Hrp Hrx Hw Hb.
      case: (Forall2_lookup_r _ _ _ _ _ Hst Hw) => i [Hi Hiw].
      case: i Hi Hiw => [v|cp] Hi Hiw; last done.
      have Hv : M.nth_val sp (Z.to_nat rp) = Some v by rw /M.nth_val nth_error_lookup Hi.
      case: (Hsh _ _ Hop Hrp ltac:(simpl in Hrx |- *; lia) Hv) => [[n ?]|[[t [f [fs' [? Ht]]]]|[cp [info [env' ?]]]]]; subst v;
        inversion Hiw; subst;
        simplify_map_eq; first [done|rw /Closure_tag; lia].
    - (* CLOSURE *) exact Hl.
    - (* CLOSUREREC *) exact Hl.
    - (* CLOSURECOFIX *) done.
    - (* OFFSETCLOSURE0 *) done.
    - (* OFFSETCLOSURE1 *) done.
    - (* OFFSETCLOSURE *) move=> n Hn; have := Hl _ Hn; move: Hstep; dec Hf; simpl_exec; case: (Z.leb_spec 0 n) => Hn0; [lia | by rw (fetch_count_neg _ _ _ Hn Hn0)].
    - (* PUSHOFFSETCLOSURE0 *) done.
    - (* PUSHOFFSETCLOSURE1 *) done.
    - (* PUSHOFFSETCLOSURE *) move=> n Hn; have := Hl _ Hn; move: Hstep; dec Hf; simpl_exec; case: (Z.leb_spec 0 n) => Hn0; [lia | by rw (fetch_count_neg _ _ _ Hn Hn0)].
    - (* GETGLOBAL *) done.
    - (* PUSHGETGLOBAL *) done.
    - (* MAKEBLOCK *) move=> tag Ht; move: Hstep; dec Hf; simpl_exec; case: M.fetch_count => [sz|] //; rw fetch_operand Ht; case E: (_ && _) => // _; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2; rw /max_block_tag in E2; lia.
    - (* MAKEBLOCK1 *) move=> tag Ht; move: Hstep; dec Hf; simpl_exec; rw fetch_operand Ht; case E: (_ && _) => // _; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2; rw /max_block_tag in E2; lia.
    - (* MAKEBLOCK2 *) move=> tag Ht; move: Hstep; dec Hf; simpl_exec; rw fetch_operand Ht; case E: (_ && _) => // _; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2; rw /max_block_tag in E2; lia.
    - (* MAKEBLOCK3 *) move=> tag Ht; move: Hstep; dec Hf; simpl_exec; rw fetch_operand Ht; case E: (_ && _) => // _; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2; rw /max_block_tag in E2; lia.
    - (* MAKEBLOCK4 *) move=> tag Ht; move: Hstep; dec Hf; simpl_exec; rw fetch_operand Ht; case E: (_ && _) => // _; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2; rw /max_block_tag in E2; lia.
    - (* SWITCH *)
      case: Hl => Hsz Hna. have Hstep' := Hstep.
      move: Hstep; dec Hf; simpl_exec; case Ew: M.fetch => [w|] //; rw fetch_operand in Ew.
      have Hw0 := Hsz _ Ew. rw (sizes_mod prog prog_int32 _ _ Ew Hw0) => Hs.
      split; first exact Hsz. split; [|split].
      + move=> t Et. subst a.
        inversion Ha as [n0|t'|t' fs' b' ws Hb' Hfs ?|cp info env' b' c ws Hb' Hc Hfs ?|k|cp b' c Hb' Hc ?|cp c Hc| | |l b' Hlb];
          subst.
        all: first [by exfalso; exact: (Hna _ eq_refl) | by move: Hs; simpl_exec => E; discriminate E].
      + move=> b tag fs Eb Hb. subst a.
        inversion Ha as [n0|t'|t' fs' b' ws Hb' Hfs ?|cp info env' b' c ws Hb' Hc Hfs ?|k|cp b' c Hb' Hc ?|cp c Hc| | |l b' Hlb];
          subst.
        all: first
          [ by move: Hs; simpl_exec => E; discriminate E
          | move: Hb; rw Hb' => -[<- _]; first
              [ by rw /Closure_tag; lia
              | by rw /abstract_tag; lia
              | move: Hs; simpl_exec; case E: (_ && _); last (by move=> /= E'; discriminate E');
                move=> _;
                apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1; apply Z.ltb_lt in E2;
                (have E255 : Z.land w 255 = w mod 256 by exact: (Z.land_ones w 8 ltac:(lia))); rw E255 in E2; move: E1 E2;
                rw /M.block_index; case: Z.eqb_spec => [->|_]; [rw /closure_tag; lia|lia] ]
          | have [? [? [? [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb;
            move: Hb; rw Hb' => -[<- _]; by rw /Closure_tag; lia ].
      + move=> σ' Hh.
        have Hpc : pc_ok prog SWITCH (Cpos p) (p + 1) by left; rw /= Z.add_simpl_r.
        have HR : ∃ s'' m', M.Continue s' = M.Continue s'' ∧ repr_state m' σ' s'' ∧
                    repr_ext acc_pc fw m h m' (st_heap σ').
        { (* [handler_refine] depends on [prog_acc] while it is admitted *)
          first [ exact: (handler_refine prog gd acc_pc fw prog_int32 (m:=m) _ _ _ Hh (Cpos p) sp accu env
                            extra sto _ Hpc Hst Ha He eq_refl Hsi Hstep' ltac:(done))
                | exact: (handler_refine prog gd acc_pc fw prog_acc prog_int32 (m:=m) _ _ _ Hh (Cpos p) sp
                            accu env extra sto _ Hpc Hst Ha He eq_refl Hsi Hstep' ltac:(done)) ]. }
        case: HR => s'' [m' [[<-] [Hr _]]].
        case: Hnext => o' Ho'. have := step_pc_range _ _ _ Ho' (rs_pc _ _ _ _ Hr). lia.
    - (* PUSHFIELDS *) done.
    - (* GETFIELD0 *) done.
    - (* GETFIELD1 *) done.
    - (* GETFIELD *) done.
    - (* SETFIELD *) done.
    - (* PROJ *) case: Hl => Hat [Hni Htag].
      case: (proj_step_inv _ _ _ _ _ _ _ _ _ Hf Ha Hnc Hstep) => k [_ Hcase].
      split.
      + move=> b bl Eb Hb. subst a.
        have [t Ht] : ∃ t, tag_of accu = Some t.
        { apply: (proj_tag_of _ k). case: Hcase => [[? _]|[? ?]]; by [left|right]. }
        have := word_tag_of _ _ _ _ _ Hsi Ha Ht Hni. rw /= Hb /= => -[->]. exact: Htag Ht.
      + move=> bm fm atw Ea Hbm Hatw. subst a.
        have Eacc : M.is_accu accu = true by rw (is_accu_blk _ _ _ _ _ Hsi Ha Hbm).
        case: Hcase => [[_ [atom [t [Eat [Et _]]]]]|[E _]]; last by rw Eacc in E.
        case: (sfield_inv _ _ _ _ _ _ Hsi Ha Eat Hni) => bm' [bl [atw' [Ea' [Hbm' [Hatw' Hr]]]]].
        case: Ea' => ?; subst bm'. rw Hbm in Hbm'. case: Hbm' => ?; subst bl.
        rw /= Hatw in Hatw'. case: Hatw' => ?; subst atw'.
        case: (Hat Eacc _ Eat) => Hna [Hni2 Htg]. have Ht := Htg _ Et.
        inversion Hr as [n0|t'|t' fs' b' ws Hb' Hfs ?|cp info env' b' c ws Hb' Hc Hfs ?|k'|cp b' c Hb' Hc ?|cp c Hc| | |l b' Hlb];
          subst.
        all: move: Et Ht => /=; try discriminate; move=> -[?] ?; subst.
        all: first [ by case: (Hna _ eq_refl) | by case: (Hni2 _ _ _ eq_refl)
                   | by eexists _, _, _; split_and!; [reflexivity|eassumption|cbv [Closure_tag abstract_tag]; lia..]
                   | by have [? [? [? [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb;
                        eexists _, _, _; split_and!; [reflexivity|exact Hb'|cbv [Closure_tag]; lia..] ].
    - (* ENSURESTACKCAPACITY *) exact Hl.
    - (* CONST0 *) done.
    - (* CONST1 *) done.
    - (* CONST2 *) done.
    - (* CONST3 *) done.
    - (* CONSTINT *) exact Hl.
    - (* PUSHCONST0 *) done.
    - (* PUSHCONST1 *) done.
    - (* PUSHCONST2 *) done.
    - (* PUSHCONST3 *) done.
    - (* PUSHCONSTINT *) exact Hl.
    - (* ACCUMULATE *) done.
    - (* MAKESWITCHBLOCK *)
      case: Hl => Hs [Hat Hni]. split; first exact Hs.
      move=> bm tm fm atw Ea Hbm Hatw. move: Hstep; dec Hf; simpl_exec.
      case: M.fetch => [?|] //; case: M.fetch => [?|] //; case: M.fetch_count => [?|] //;
        case: M.fetch_count => [?|] //.
      case Eat: sfield => [atom|] //; case Et: tag_of => [t|] // _.
      case: (sfield_inv _ _ _ _ _ _ Hsi Ha Eat Hni) => bm' [bl [atw' [Ea' [Hbm' [Hatw' Hr]]]]].
      subst a. case: Ea' => ?; subst bm'. rw Hbm in Hbm'. case: Hbm' => ?; subst bl.
      rw /= Hatw in Hatw'. case: Hatw' => ?; subst atw'.
      case: (Hat _ Eat) => Hna [Hni2 Htg]. have Ht := Htg _ Et.
      inversion Hr as [n0|t'|t' fs' b' ws Hb' Hfs ?|cp info env' b' c ws Hb' Hc Hfs ?|k|cp b' c Hb' Hc ?|cp c Hc| | |l b' Hlb];
        subst.
      all: move: Et Ht => /=; try discriminate; move=> -[?] ?; subst.
      all: first [ by case: (Hna _ eq_refl) | by case: (Hni2 _ _ _ eq_refl)
                 | by eexists _, _, _; split_and!; [reflexivity|eassumption|cbv [Closure_tag abstract_tag]; lia..]
                   | by have [? [? [? [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hlb;
                        eexists _, _, _; split_and!; [reflexivity|exact Hb'|cbv [Closure_tag]; lia..] ].
    - (* MAKEACCU *) by case: Hl.
    - (* SUBSTINSTANCE *) done.
    - (* BRANCH *) done.
    - (* CHECKADDINT63 *) done.
    - (* CHECKADDCINT63 *) done.
    - (* CHECKADDCARRYCINT63 *) done.
    - (* CHECKSUBINT63 *) done.
    - (* CHECKSUBCINT63 *) done.
    - (* CHECKSUBCARRYCINT63 *) done.
    - (* CHECKMULINT63 *) done.
    - (* CHECKMULCINT63 *) done.
    - (* CHECKDIVINT63 *) done.
    - (* CHECKMODINT63 *) done.
    - (* CHECKDIVSINT63 *) done.
    - (* CHECKMODSINT63 *) done.
    - (* CHECKDIVEUCLINT63 *) done.
    - (* CHECKDIV21INT63 *) done.
    - (* CHECKLXORINT63 *) done.
    - (* CHECKLORINT63 *) done.
    - (* CHECKLANDINT63 *) done.
    - (* CHECKLSLINT63 *) done.
    - (* CHECKLSRINT63 *) done.
    - (* CHECKASRINT63 *) done.
    - (* CHECKADDMULDIVINT63 *) done.
    - (* CHECKEQINT63 *) done.
    - (* CHECKLTINT63 *) done.
    - (* CHECKLEINT63 *) done.
    - (* CHECKLTSINT63 *) done.
    - (* CHECKLESINT63 *) done.
    - (* CHECKCOMPAREINT63 *) done.
    - (* CHECKCOMPARESINT63 *) done.
    - (* CHECKHEAD0INT63 *) done.
    - (* CHECKTAIL0INT63 *) done.
    - (* CHECKOPPFLOAT *) done.
    - (* CHECKABSFLOAT *) done.
    - (* CHECKEQFLOAT *) done.
    - (* CHECKLTFLOAT *) done.
    - (* CHECKLEFLOAT *) done.
    - (* CHECKCOMPAREFLOAT *) done.
    - (* CHECKEQUALFLOAT *) done.
    - (* CHECKCLASSIFYFLOAT *) done.
    - (* CHECKADDFLOAT *) done.
    - (* CHECKSUBFLOAT *) done.
    - (* CHECKMULFLOAT *) done.
    - (* CHECKDIVFLOAT *) done.
    - (* CHECKSQRTFLOAT *) done.
    - (* CHECKFLOATOFINT63 *) done.
    - (* CHECKFLOATNORMFRMANTISSA *) done.
    - (* CHECKFRSHIFTEXP *) done.
    - (* CHECKLDSHIFTEXP *) done.
    - (* CHECKNEXTUPFLOAT *) done.
    - (* CHECKNEXTDOWNFLOAT *) done.
    - (* CHECKNEXTUPFLOATINPLACE *) done.
    - (* CHECKNEXTDOWNFLOATINPLACE *) done.
    - (* CHECKCAMLCALL2_1 *) done.
    - (* CHECKCAMLCALL1 *) done.
    - (* CHECKCAMLCALL2 *) done.
    - (* CHECKCAMLCALL3 *) done.
    - (* CHECKCAMLCALL3_1 *) done.
    - (* STOP *) done.
  Qed.
End progress.
