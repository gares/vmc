(** * Loading: the initial memory state exists, and so does its run

    The theorems of this directory start from an L3 state that represents
    an L2 state ([repr_state], [repr_gd]) and from a run of the L3 machine.
    This file builds both, for a concrete program:

    - [load_state]: for global data and a closure environment that are
      plain values ([plain]: no cofixpoint cell, sensible infix indices),
      there are a heap, the roots [rocq_global_data] and [rocq_atom_tbl]
      and an L3 state that represents the initial L2 state, with no cell
      ([no_cells]). Each value is laid out in fresh blocks ([alloc_val]);
      nothing is shared, which the representation relation does not see;
    - [l3_run_of_l2]: if L2 halts from a represented state, the L3 machine
      with cofixpoints has a run to a [final] state that represents the
      halting one. L2 is deterministic, each of its steps is matched by an
      L3 handler step ([SafeCofix.progress_co]), and that step leads to a
      state that represents the next L2 state ([SimCofix.step_co_refine]).
      This needs neither the ghost stack capacity of [vm_safe_co] nor its
      bound [stack_max]: the L3 machine has an unbounded stack. The run
      built here has no collection;
    - [run_check]: runs L2 and decides, at every state of the run, the
      conditions that the two lemmas above ask for and that L2 does not
      check ([l2_instr], [accu_at]);
    - [load_run]: the whole, from two computations, [load_check] and
      [run_check]. Test/LoadTest.v applies it to compiled programs whose
      global data hold a fixpoint; Main/VmRan.v puts it in the shape of
      the hypotheses of the top theorem.

    The foreign words [fw k] are integers here: OCaml data that the VM
    never inspects, for which no block is needed. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine CodeBound.
From VMC.Repr Require Import Model ModelCofix.
From VMC.Repr Require Loop.
From VMC.Refine Require Import Repr Sim SimSwitch SimCofix Progress SafeCofix.
Local Open Scope Z_scope.

(** ** Values that can be laid out in a heap without cells *)

(** Every value but the cofixpoint cells [Vref] (their blocks are given by
    a store) and the pointers [Vinfix cps env i] past the last function of
    the block. *)
Fixpoint plain (v : value) : bool :=
  match v with
  | Vblock _ fs => forallb plain fs
  | Vclos _ _ env => forallb plain env
  | Vinfix cps env i => (i <? length cps)%nat && forallb plain env
  | Vref _ => false
  | Vint _ | Vcode _ | Vretaddr _ | Vforeign _ | Vcodes _ => true
  end.

Lemma plain_rel_atoms N : forallb plain (map rel_atom (seq 0 N)) = true.
Proof. by elim: (seq 0 N). Qed.

Section load.
  Context (acc_pc : Z) (fw : nat → word).
  Hypothesis fw_int : ∀ k, ∃ z, fw k = WInt z.

  Local Abbreviation repr_val := (repr_val acc_pc fw no_cells).

  (** [v] can be added to every heap. *)
  Definition allocs (v : value) : Prop :=
    ∀ h, ∃ h' w, h ⊆ h' ∧ repr_val h' v w.

  Lemma repr_cp_ex cp : ∃ c, repr_cp acc_pc cp c.
  Proof. case: cp => [p|]; by eexists. Qed.

  Lemma repr_cps_ex cps : ∃ cs, Forall2 (repr_cp acc_pc) cps cs.
  Proof.
    elim: cps => [|cp cps [cs IH]]; first by exists [].
    have [c Hc] := repr_cp_ex cp. exists (c :: cs). by constructor.
  Qed.

  Lemma alloc_vals vs : Forall allocs vs →
    ∀ h, ∃ h' ws, h ⊆ h' ∧ Forall2 (repr_val h') vs ws.
  Proof using Type.
    elim=> {vs} [|v vs Hv _ IH] h; first by exists h, [].
    have [h1 [w [H1 Hw]]] := Hv h. have [h2 [ws [H2 Hws]]] := IH h1.
    exists h2, (w :: ws). split; first by transitivity h1.
    constructor=> //. exact: repr_val_weaken H2 Hw.
  Qed.

  (** A fresh block on top of the fields. *)
  Lemma alloc_block vs : Forall allocs vs → ∀ h (f : list word → block),
    ∃ h' b ws, h ⊆ h' ∧ h' !! b = Some (f ws) ∧ Forall2 (repr_val h') vs ws.
  Proof using Type.
    move=> Hvs h f. have [h1 [ws [H1 Hws]]] := alloc_vals _ Hvs h.
    have [b Hb] := fresh_blk h1.
    have Hs : h1 ⊆ <[b := f ws]> h1 by exact: insert_subseteq.
    exists (<[b := f ws]> h1), b, ws. split; first by transitivity h1.
    split; [exact: lookup_insert_eq|exact: repr_vals_weaken Hs Hws].
  Qed.

  Lemma allocs_fields vs : list_all value (λ v, plain v = true → allocs v) vs →
    forallb plain vs = true → Forall allocs vs.
  Proof using Type.
    elim=> {vs} [|v Hv vs _ IH] /=; first by constructor.
    move/andb_prop=> [/Hv H /IH Hs]. by constructor.
  Qed.

  Lemma alloc_val v : plain v = true → allocs v.
  Proof using fw_int.
    elim/value_ind: v => [n|t fs Hl|cp info env Hl|cp|cp|k|cps env Hl i|cps|l] /= Hp h.
    - exists h, (WInt n). split=> //. exact: RInt.
    - have [h' [b [ws [Hs [Hb Hws]]]]] := alloc_block _ (allocs_fields _ Hl Hp) h (Block t).
      exists h', (WPtr b). split=> //. apply: RBlock Hb Hws _. exact: not_cell_empty.
    - have [c Hc] := repr_cp_ex cp.
      have [h' [b [ws [Hs [Hb Hws]]]]] :=
        alloc_block _ (allocs_fields _ Hl Hp) h (λ ws, Block Closure_tag (WCode c :: WInt info :: ws)).
      exists h', (WPtr b). split=> //. apply: RClos Hb Hc Hws _. exact: not_cell_empty.
    - have [c Hc] := repr_cp_ex cp.
      have [h' [b [ws [Hs [Hb _]]]]] :=
        alloc_block [] (List.Forall_nil _) h (λ _, Block abstract_tag [WCode c]).
      exists h', (WPtr b). split=> //. apply: RCode Hb Hc _. exact: not_cell_empty.
    - have [c Hc] := repr_cp_ex cp. exists h, (WRet c). split=> //. exact: RRetaddr.
    - exists h, (fw k). split=> //. apply: RForeign. by have [z ->] := fw_int k.
    - move: Hp => /andb_prop [/Nat.ltb_lt Hi Henv]. have [cs Hcs] := repr_cps_ex cps.
      have [h' [b [ws [Hs [Hb Hws]]]]] :=
        alloc_block _ (allocs_fields _ Hl Henv) h (λ ws, Block Closure_tag (rec_funs cs ++ ws)).
      exists h', (ptr_word b (3 * Z.of_nat i)). split=> //.
      apply: RInfix Hb Hcs Hws Hi _. exact: not_cell_empty.
    - have [cs Hcs] := repr_cps_ex cps.
      have [h' [b [ws [Hs [Hb _]]]]] :=
        alloc_block [] (List.Forall_nil _) h (λ _, Block abstract_tag (WCode <$> cs)).
      exists h', (WPtr b). split=> //. apply: RCodes Hb Hcs _. exact: not_cell_empty.
    - done.
  Qed.

  (** [rocq_atom_tbl] with [N] entries ([repr_atbl] says that there is
      some number of entries). MAKEACCU [n], which only the re-entries of
      the conversion test run, needs [n < N]. *)
  Definition atbl_size (gdp : iroots) (N : nat) (h : gmap blk block) : Prop :=
    repr_val h (Vblock default_tag (map rel_atom (seq 0 N))) (ir_atoms gdp).

  (** The global data and the atom table, on top of any heap. *)
  Lemma load_gd gd N h : forallb plain gd = true →
    ∃ h' gdp, h ⊆ h' ∧ repr_gd gd acc_pc fw gdp no_cells h' ∧ atbl_size gdp N h'.
  Proof using fw_int.
    move=> Hgd.
    have [h1 [wg [H1 Hg]]] := alloc_val (Vblock default_tag gd) Hgd h.
    have [h2 [wa [H2 Ha]]] :=
      alloc_val (Vblock default_tag (map rel_atom (seq 0 N))) (plain_rel_atoms N) h1.
    exists h2, (IRoots wg wa). split; first by transitivity h1.
    split; last exact: Ha. split; last by exists N. exact: repr_val_weaken H2 Hg.
  Qed.

  (** The initial state: position 0, the stack [vs], the accumulator [a],
      the closure environment [envv], [x] pending arguments. *)
  Theorem load_state_gen gd N vs a envv x :
    forallb plain gd = true → forallb plain vs = true → plain a = true → plain envv = true →
    ∃ gdp σ0,
      repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) (map SVal vs) a envv x []) ∧
      repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size gdp N (st_heap σ0).
  Proof using fw_int.
    move=> Hgd Hvs Ha He.
    have [h1 [we [H1 Hwe]]] := alloc_val _ He ∅.
    have [h2 [wa [H2 Hwa]]] := alloc_val _ Ha h1.
    have [h4 [wst [H4 Hwst]]] : ∃ h4 wst, h2 ⊆ h4 ∧ Forall2 (repr_val h4) vs wst.
    { apply: alloc_vals. clear -Hvs fw_int. elim: vs Hvs => [|v vs IH] /=; first by constructor.
      move/andb_prop=> [Hv /IH Hvs]. constructor=> //. exact: alloc_val. }
    have [h5 [gdp [H5 [Hg HN]]]] := load_gd gd N h4 Hgd.
    exists gdp, (St 0 wst wa we (Z.of_nat x) h5). split; last by split.
    split=> //=.
    - apply/repr_stack_vals. exact: repr_vals_weaken H5 Hwst.
    - apply: repr_val_weaken Hwa. by transitivity h4.
    - apply: repr_val_weaken Hwe. transitivity h2 => //. by transitivity h4.
  Qed.

  Corollary load_state gd N envv : forallb plain gd = true → plain envv = true →
    ∃ gdp σ0,
      repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) ∧
      repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size gdp N (st_heap σ0).
  Proof using fw_int. move=> Hgd He. exact: (load_state_gen gd N [] (Vint 0) envv 0). Qed.
End load.

(** ** The run *)

(** The conditions of [progress_co] and [step_co_refine] on an L2 state
    that L2 does not check. *)
Definition run_side (prog : list Z) (gd : list value) (s : M.state) : Prop :=
  (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
     l2_instr prog gd op p s) ∧
  accu_at prog s.

Section run.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** The L3 run of a halting L2 run. For compiled code the premise on the
      states of the run is [Safe.l2_ok] and [Sim.accu_ok], which the proof
      of [Main.side_pre_co] establishes; on a concrete program [run_check]
      below decides it. *)
  Theorem l3_run_of_l2 {m} σ0 s0 s' :
    repr_state acc_pc fw m σ0 s0 → repr_gd gd acc_pc fw gdp m (st_heap σ0) →
    M.star prog gd s0 s' → M.step_rel prog gd s' (M.Halt s') →
    (∀ s, M.star prog gd s0 s → run_side prog gd s) →
    ∃ σ1 r m', rtc (vm_step_co prog acc_pc gdp) σ0 σ1 ∧ final prog σ1 r ∧
      repr_val acc_pc fw m' (st_heap σ1) (M.st_accu s') r ∧
      repr_state acc_pc fw m' σ1 s' ∧ repr_gd gd acc_pc fw gdp m' (st_heap σ1).
  Proof.
    move=> Hr Hgd Hst Hhalt. elim: Hst m σ0 Hr Hgd Hhalt => {s0 s'} [s|s1 s2 s3 H12 _ IH] m σ Hr Hgd Hhalt Hok.
    - have [Hl _] := Hok s (M.star_refl _ _ _).
      exists σ, (st_accu σ), m. split; first exact: rtc_refl.
      split; last by split; [exact: rs_accu Hr|].
      exact: (progress_co prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd Hl
                (M.step_sound _ _ _ _ Hhalt)).
    - have [Hl Hat] := Hok s1 (M.star_refl _ _ _).
      have Hstep := M.step_sound _ _ _ _ H12.
      have [op [σ' [Hop Hh]]] :=
        progress_co prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd Hl Hstep.
      have Hs : step_co prog acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
      have [t [m2 [[?] [Hr2 Hgd2]]]] :=
        step_co_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd Hs Hstep Hat.
      subst t.
      have [σ1 [r [m' [Hrun H]]]] :=
        IH m2 σ' Hr2 Hgd2 Hhalt (λ t Ht, Hok t (M.star_step _ _ _ _ _ H12 Ht)).
      exists σ1, r, m'. split=> //. apply: rtc_l Hrun. by left.
  Qed.
End run.

(** ** Deciding the conditions on a run *)

(** The test on an operand, when it is there. *)
Definition opb (prog : list Z) (q : Z) (f : Z → bool) : bool :=
  match M.fetch prog q with Some w => f w | None => true end.

Definition in_code (prog : list Z) (q : Z) : bool :=
  (0 <=? q) && (q <=? Z.of_nat (length prog)).

Definition not_infix (v : value) : bool := match v with Vinfix _ _ _ => false | _ => true end.
Definition not_static (v : value) : bool := match v with Vblock _ [] => false | _ => true end.
Definition byte_tag (v : value) : bool :=
  match tag_of v with Some t => (0 <=? t) && (t <? 256) | None => true end.
Definition atom_okb (s : M.state) : bool :=
  match sfield (M.st_store s) (M.st_accu s) 2 with
  | Some atom => not_static atom && not_infix atom && byte_tag atom
  | None => true
  end.

(** The recursive argument of GRABREC. *)
Definition rec_argb (v : value) : bool :=
  match v with
  | Vint _ | Vclos _ _ _ => true
  | Vblock t (_ :: _) => (0 <=? t) && (t <? 256)
  | _ => false
  end.

(** Decides [l2_instr], in two parts: [l2_statb] depends on the code and
    the position [p] of the opcode [op] only, [l2_dynb] on the state, and
    on the code through the operand [arg] at [p + 1] only. *)
Definition l2_statb (prog : list Z) (gd : list value) (op : opcode) (p : Z) : bool :=
  let pc := p + 1 in
  match op with
  | SWITCH | CONSTINT | PUSHCONSTINT | ENSURESTACKCAPACITY => opb prog pc (λ n, 0 <=? n)
  | PUSHFIELDS | PUSHACC => opb prog pc (λ n, 1 <=? n)
  | GRAB => 2 <=? pc
  | CLOSURE => opb prog pc (λ nv, opb prog (pc + 1) (λ ofs,
      (2 + nv <? 2 ^ 31) && in_code prog (pc + 1 + ofs)))
  | PUSH_RETADDR => opb prog pc (λ ofs, in_code prog (pc + ofs))
  | ENVACC | PUSHENVACC => opb prog pc (λ n, 2 + n <? 2 ^ 31)
  | PUSHACCMANY => opb prog pc (λ fi, opb prog (pc + 1) (λ sz, fi + sz <=? 2 ^ 31))
  | PUSHENVACCMANY => opb prog pc (λ fi, opb prog (pc + 1) (λ sz, fi + sz + 2 <=? 2 ^ 31))
  | MAKESWITCHBLOCK =>
      opb prog pc (λ tofs, opb prog (pc + 1) (λ sofs, opb prog (pc + 3) (λ sz,
        in_code prog (pc + tofs) && in_code prog (pc + 1 + sofs) && (sz + 5 <=? 2 ^ 31)))) &&
      match M.fetch_count prog (pc + 2) with
      | Some an => match nth_error gd an with Some a => not_infix a | None => true end
      | None => true
      end
  | CLOSUREREC =>
      opb prog pc (λ nf, opb prog (pc + 1) (λ nv,
        (nf * 3 + nv <? 2 ^ 31) &&
        forallb (λ j, in_code prog (lbl_at prog (pc + 3) j) && in_code prog (lbl_at prog (pc + 3 + nf) j))
          (seq 0 (Z.to_nat nf))))
  | GRABREC =>
      (2 <=? pc) && (pc + 2 <=? Z.of_nat (length prog)) && opb prog pc (λ rp, rp + 3 <? 2 ^ 31)
  | OFFSETCLOSURE | PUSHOFFSETCLOSURE => opb prog pc (λ n, 3 * n <? 2 ^ 31)
  | MAKEACCU => false
  | _ => true
  end.

Definition l2_dynb (op : opcode) (arg : option Z) (s : M.state) : bool :=
  match op with
  | SWITCH => not_static (M.st_accu s)
  | PUSHFIELDS | GETFIELD0 | GETFIELD1 | GETFIELD => not_infix (M.st_accu s)
  | RESTART =>
      match M.st_env s with
      | Vclos _ _ fvs => Z.of_nat (length fvs) + 2 <=? 2 ^ 31
      | _ => true
      end
  | MAKESWITCHBLOCK => atom_okb s && not_infix (M.st_accu s)
  | GRABREC =>
      match field (M.st_env s) 1 with
      | Some (Vint ofs) => (- 2 ^ 31 + 2 <=? ofs) && (ofs <? 2 ^ 31)
      | _ => true
      end &&
      match arg with
      | Some rp =>
          if (0 <=? rp) && (rp <=? Z.of_nat (M.st_extra s)) then
            match M.nth_val (M.st_sp s) (Z.to_nat rp) with Some v => rec_argb v | None => true end
          else true
      | None => true
      end
  | PROJ =>
      (if M.is_accu (M.st_accu s) then atom_okb s else true) &&
      not_infix (M.st_accu s) && byte_tag (M.st_accu s)
  | _ => true
  end.

Lemma opb_ok prog q f n : opb prog q f = true → operand prog q = Some n → f n = true.
Proof. rw /opb fetch_operand. by move=> + E; rw E. Qed.

Lemma in_code_ok prog q : in_code prog q = true → 0 ≤ q ≤ Z.of_nat (length prog).
Proof. by rw /in_code => /andb_prop [/Z.leb_le ? /Z.leb_le ?]. Qed.

Lemma not_infix_ok v : not_infix v = true → ∀ cps env i, v ≠ Vinfix cps env i.
Proof. by case: v. Qed.

Lemma not_static_ok v : not_static v = true → ∀ t, v ≠ Vblock t [].
Proof. by case: v => // t [|]. Qed.

Lemma byte_tag_ok v : byte_tag v = true → ∀ t, tag_of v = Some t → 0 ≤ t < 256.
Proof. rw /byte_tag => + t E. by rw E => /andb_prop [/Z.leb_le ? /Z.ltb_lt ?]. Qed.

Lemma atom_okb_ok s : atom_okb s = true →
  ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
    (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
    ∀ t, tag_of atom = Some t → 0 ≤ t < 256.
Proof.
  rw /atom_okb => + atom E. rw E => /andb_prop [/andb_prop [H1 H2] H3].
  split; [exact: not_static_ok|split; [exact: not_infix_ok|exact: byte_tag_ok]].
Qed.

Lemma l2_instrb_ok prog gd op p s :
  l2_statb prog gd op p = true → l2_dynb op (M.fetch prog (p + 1)) s = true →
  l2_instr prog gd op p s.
Proof.
  (* an operand known by [E] in a test [H] *)
  have Hop q f n : operand prog q = Some n → opb prog q f = true → f n = true.
  { move=> E H. exact: opb_ok H E. }
  case: op => //=; rw /l2_statb /l2_dynb; cbv zeta.
  all: try by move=> H _ n /Hop /(_ H) /Z.leb_le.
  all: try by move=> H _ n /Hop /(_ H) /Z.ltb_lt.
  all: try by move=> H _ n /Hop /(_ H) /in_code_ok.
  all: try by move=> _; exact: not_infix_ok.
  all: try by move/Z.leb_le.
  all: try by move=> H _ a b /Hop Ea /Hop Eb; move: (Ea _ H) => /Eb /Z.leb_le.
  - (* RESTART *) by move=> _ + cp info fvs E; rw E => /Z.leb_le.
  - (* GRABREC *)
    move=> /andb_prop [/andb_prop [/Z.leb_le H1 /Z.leb_le H2] H3] /andb_prop [H4 H5].
    split; [done|split; [done|split; [by move=> rp /Hop /(_ H3) /Z.ltb_lt|split]]].
    + move=> ofs E. move: H4. by rw E => /andb_prop [/Z.leb_le ? /Z.ltb_lt ?].
    + move=> rp v E /Z.leb_le E1 /Z.leb_le E2 E3. move: H5. rw fetch_operand E E1 E2 E3 /=.
      case: v {E3} => [n|t [|f fs]|cp info env|?|?|?|? ? ?|?|?] //=.
      * move=> _. left. by exists n.
      * move=> /andb_prop [/Z.leb_le ? /Z.ltb_lt ?]. right. left. by exists t, f, fs.
      * move=> _. right. right. by exists cp, info, env.
  - (* CLOSURE *)
    move=> H _ nv ofs /Hop /(_ H) H' /Hop /(_ H').
    by move/andb_prop => [/Z.ltb_lt ? /in_code_ok].
  - (* CLOSUREREC *)
    move=> H _ nf nv st /Hop /(_ H) H' /Hop /(_ H') /andb_prop [/Z.ltb_lt ? Hj] _. split=> // j Hlt.
    move/forallb_forall: Hj => /(_ j) Hj.
    have /Hj /andb_prop [/in_code_ok ? /in_code_ok ?] : List.In j (seq 0 (Z.to_nat nf))
      by apply/in_seq; lia.
    by split.
  - (* SWITCH *)
    move=> H Ha. split; last exact: not_static_ok. by move=> n /Hop /(_ H) /Z.leb_le.
  - (* PUSHFIELDS *)
    move=> H Ha. split; last exact: not_infix_ok. by move=> n /Hop /(_ H) /Z.leb_le.
  - (* PROJ *)
    move=> _ /andb_prop [/andb_prop [H Hi] Ht].
    split; [|split; [exact: not_infix_ok|exact: byte_tag_ok]].
    move=> E. move: H. rw E. exact: atom_okb_ok.
  - (* MAKESWITCHBLOCK *)
    move=> /andb_prop [H Hn] /andb_prop [Ha Hi].
    split; [|split; [exact: atom_okb_ok|split; [exact: not_infix_ok|]]].
    + move=> tofs sofs sz /Hop /(_ H) H1 /Hop /(_ H1) H2 /Hop /(_ H2).
      by move/andb_prop => [/andb_prop [/in_code_ok ? /in_code_ok ?] /Z.leb_le ?].
    + move=> an E a Ea. move: Hn. rw E Ea. exact: not_infix_ok.
Qed.

(** Decides [accu_env_ok]. *)
Definition accu_envb (env : value) : bool :=
  match env with
  | Vclos _ _ [] => false
  | Vclos _ _ (a :: _) => negb (is_cofix_atom a)
  | _ => true
  end.

Lemma accu_envb_ok env : accu_envb env = true → accu_env_ok env.
Proof.
  move=> H cp info fs Ee. move: H. rw Ee.
  case: fs {Ee} => [|a args] // /Bool.negb_true_iff H. by exists a, args.
Qed.

(** ** Running L2 with its code decoded once

    [M.step] reads its code in a list and decodes an instruction each time
    it runs it, which takes most of the time of a run in a code of some
    thousand words. The run below finds the instructions in a table. *)

(** An instruction that passes [l2_statb]: its opcode, its first operand
    and what [M.decode] returns. *)
Record entry : Type := Entry {
  en_op : opcode;
  en_arg : option Z;
  en_instr : M.instr;
  en_next : Z }.

Definition entry_at (prog : list Z) (gd : list value) (p : Z) : option entry :=
  match M.fetch prog p with
  | Some w =>
      match M.opcode_of_word w, M.decode prog (Cpos p) with
      | Some op, Some (i, q) =>
          if l2_statb prog gd op p then Some (Entry op (M.fetch prog (p + 1)) i q) else None
      | _, _ => None
      end
  | None => None
  end.

(** The entries of all the positions of the code. Some are not
    instructions: they are harmless, the run does not go there. *)
Definition code_table (prog : list Z) (gd : list value) : gmap Z entry :=
  foldr (λ n T, let p := Z.of_nat n in
           match entry_at prog gd p with Some e => <[p := e]> T | None => T end)
    ∅ (seq 0 (length prog)).

Lemma code_table_ok prog gd p e : code_table prog gd !! p = Some e → entry_at prog gd p = Some e.
Proof.
  rw /code_table. elim: (seq _ _) => [|n l IH] /=; first by rw lookup_empty.
  case E: entry_at => [e'|] //.
  case: (decide (Z.of_nat n = p)) => [<-|N]; first by rw lookup_insert_eq -E => <-.
  by rw lookup_insert_ne.
Qed.

(** One step, checking [run_side]. *)
Definition step_check (T : gmap Z entry) (prog : list Z) (gd : list value) (s : M.state)
    : option M.outcome :=
  match M.st_pc s with
  | Cpos p =>
      match T !! p with
      | Some e =>
          if l2_dynb (en_op e) (en_arg e) s &&
             match en_instr e with M.Iaccumulate => accu_envb (M.st_env s) | _ => true end
          then M.exec prog gd (en_instr e) (en_next e) s else None
      | None => None
      end
  | Caccumulate =>
      if accu_envb (M.st_env s) then M.exec prog gd M.Iaccumulate 0 s else None
  end.

Lemma step_check_ok prog gd s o : step_check (code_table prog gd) prog gd s = Some o →
  run_side prog gd s ∧ M.step prog gd s = Some o.
Proof.
  rw /step_check /run_side /accu_at /M.step. case Epc: (M.st_pc s) => [p|]; last first.
  { case Ha: accu_envb => // Hx. split; last exact: Hx. split=> // p _. exact: accu_envb_ok. }
  case Ee: lookup => [e|] //. move: (code_table_ok _ _ _ _ Ee) => {Ee}.
  rw /entry_at. case Ef: M.fetch => [w|] //. case Eo: M.opcode_of_word => [op|] //.
  case Ed: M.decode => [[i q]|] //. case Es: l2_statb => // -[<-] /=.
  case Hd: l2_dynb => //=. case Ha: (match i with M.Iaccumulate => _ | _ => _ end) => // ->.
  split=> //. split.
  - move=> op' p' [<-] Hop. have ? : op' = op.
    { move: Ef Eo. rw fetch_operand Hop => -[<-]. by rw opcode_of_word_number => -[]. }
    subst op'. exact: l2_instrb_ok.
  - move=> q' [Ei _]. subst i. exact: accu_envb_ok.
Qed.

Fixpoint run_table (fuel : nat) (T : gmap Z entry) (prog : list Z) (gd : list value) (s : M.state)
    : option M.state :=
  match fuel with
  | O => None
  | S fuel =>
      match step_check T prog gd s with
      | Some (M.Continue s1) => run_table fuel T prog gd s1
      | Some (M.Halt s1) => Some s1
      | None => None
      end
  end.

(** Runs L2 from [s] to the instruction STOP, in at most [fuel] steps,
    checking [run_side] at every state: the halting state. *)
Definition run_check (fuel : nat) (prog : list Z) (gd : list value) (s : M.state) : option M.state :=
  run_table fuel (code_table prog gd) prog gd s.

Lemma run_check_ok fuel prog gd s s' : run_check fuel prog gd s = Some s' →
  M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
  ∀ t, M.star prog gd s t → run_side prog gd t.
Proof.
  rw /run_check. elim: fuel s => [|fuel IH] s //=.
  case Hc: step_check => [o|] //. have [Hside Hs] := step_check_ok _ _ _ _ Hc.
  case: o Hs {Hc} => s1 Hs H.
  - have [Hst [Hh Hall]] := IH _ H. have Hr := M.step_complete _ _ _ _ Hs.
    split; first exact: M.star_step Hr Hst. split=> // t Ht.
    case: Ht Hs Hside Hall => [?|? s2 ? H2 H3] Hs Hside Hall; first exact: Hside.
    move: Hs. rw (M.step_sound _ _ _ _ H2) => -[E]. subst s1. exact: Hall.
  - case: H => ?. subst s1.
    have H1 : M.run 1 prog gd s = Some (M.Halt s') by rw /= Hs.
    have [Hst Hh] := M.run_halt _ _ _ _ _ H1. split=> //. split=> // t Ht.
    case: Ht Hs Hside => [?|? s2 ? H2 H3] Hs Hside; first exact: Hside.
    by move: Hs; rw (M.step_sound _ _ _ _ H2).
Qed.

(** When its checks pass, [run_check] answers as [M.run]. *)
Lemma run_check_run fuel prog gd s s' :
  run_check fuel prog gd s = Some s' → M.run fuel prog gd s = Some (M.Halt s').
Proof.
  rw /run_check. elim: fuel s => [|fuel IH] s //=.
  case Hc: step_check => [o|] //. have [_ ->] := step_check_ok _ _ _ _ Hc.
  by case: o {Hc} => s1; [exact: IH|case=> ->].
Qed.

(** ** The whole *)

(** The program, its global data and its environment: the position of
    ACCUMULATE, int32 code words, no foreign field 1 in the global data
    (SimSwitch.v, [gd_tailcall]), plain values. *)
Definition load_check (prog : list Z) (gd : list value) (acc_pc : Z) (envv : value) : bool :=
  match M.fetch prog acc_pc with
  | Some w => w =? Z.of_nat (opcode_number ACCUMULATE)
  | None => false
  end &&
  forallb (λ w, (- 2 ^ 31 <=? w) && (w <? 2 ^ 31)) prog &&
  forallb (λ a, match field a 1 with Some (Vforeign _) => false | _ => true end) gd &&
  forallb plain gd && plain envv.

Lemma load_check_ok prog gd acc_pc envv : load_check prog gd acc_pc envv = true →
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) ∧
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog ∧
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) ∧
  forallb plain gd = true ∧ plain envv = true.
Proof.
  rw /load_check fetch_operand => /andb_prop [/andb_prop [/andb_prop [/andb_prop [Ha Hi] Ht] Hg] He].
  split; [|split; [|split; [|by split]]].
  - move: Ha. by case: operand => // w /Z.eqb_eq ->.
  - apply/Forall_forall => w /list_elem_of_In Hw.
    by move/forallb_forall: Hi => /(_ _ Hw) /andb_prop [/Z.leb_le ? /Z.ltb_lt ?].
  - move=> i a k /(@nth_error_In _ _ _ _) Hin E.
    move/forallb_forall: Ht => Ht. by have := Ht _ Hin; rw E.
Qed.

(** The memory side of [Top.vm_ran] with the empty snapshot
    ([World.snap0]): [vr_load] (its first two conjuncts, on [envv], are
    not about the memory), [vr_run] and [vr_final], from two computations.
    [N] is the length of the atom table. The result word represents the
    accumulator of the halting L2 state;
    the final state is represented too, for the re-entries. *)
Theorem load_run (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (N : nat)
    (envv : value) (fuel : nat) (s' : M.state) :
  (∀ k, ∃ z, fw k = WInt z) →
  load_check prog gd acc_pc envv = true →
  run_check fuel prog gd (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) = Some s' →
  ∃ gdp σ0 σ1 r m',
    (repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) ∧
     repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size acc_pc fw gdp N (st_heap σ0)) ∧
    rtc (vm_step_co prog acc_pc gdp) σ0 σ1 ∧ final prog σ1 r ∧
    repr_val acc_pc fw m' (st_heap σ1) (M.st_accu s') r ∧
    repr_state acc_pc fw m' σ1 s' ∧ repr_gd gd acc_pc fw gdp m' (st_heap σ1).
Proof.
  move=> Hfw /load_check_ok [Hacc [Hi [Ht [Hg He]]]] /run_check_ok [Hst [Hh Hside]].
  have [gdp [σ0 [Hr [Hgd HN]]]] := load_state acc_pc fw Hfw gd N envv Hg He.
  have [σ1 [r [m' H]]] :=
    l3_run_of_l2 prog gd acc_pc fw gdp Hacc Hi Ht _ _ _ Hr Hgd Hst Hh Hside.
  by exists gdp, σ0, σ1, r, m'.
Qed.
