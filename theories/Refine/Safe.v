(** * The precondition of the C dispatch loop, from L2 safety

    [Repr/Loop.v] states the hypothesis [vm_safe_full] of the verified loop
    [rocq_interprete_slice] on runs of the full machine with a ghost stack
    capacity ([cap_step]: the stack checks raise it): every reachable L3
    state leaves six free stack words and is [final] or makes a handler
    step ([handler_full]) of an opcode of [loop_ops] (every opcode of
    [handler], [handler_x] and [handler_y]), within [c_ok], after which six
    words are still free (before the stack check of APPLY(n)/APPTERM(n))
    and the [pc] is in the bytecode; only the runs whose ghost capacity
    stays below [Types.stack_max] count (the stack array fits in memory).

    [vm_safe_full_of_l2]: if an L3 state [σ0] represents a safe L2 state
    [s0] (and [rocq_global_data] is loaded, [repr_gd]), then
    [vm_safe_full] holds with initial capacity [cap], provided
    - the bytecode passes the static stack check
      ([StackCheck.stack_ok], Machine/StackCheck.v) and [s0] with [cap]
      satisfies its invariant ([StackCheck.inv]; e.g. [inv_init]: [s0] at
      position 0 with 256 free words, as after the [CHECK_STACK(0)] at the
      entry of [rocq_interprete]): the capacity conditions follow from
      [StackCheck.stack_cap_run], since L3 ghost runs are matched by L2
      ghost runs ([cap_run_refine]);
    - every L2 state reachable from [s0] at a code position has its
      pending arguments on the stack ([l2_pending]: Compile/SimProgram.v,
      [compile_program_pending], for compiled programs), so that
      [rocq_extra_args] is below the ghost capacity, hence at most
      [tagged_max] ([l2_extra]);
    - every L2 state reachable from [s0] satisfies [l2_ok]: the conditions
      that L2 safety does not give (Refine/Progress.v):
      - [pam_ok]: PUSHACCMANY copies values (Machine/StackCheck.v);
      - [l2_instr] at the instruction executed (static properties of the
        compiled code, e.g. PUSHACCMANY [first + size ≤ 2^31], and the
        SWITCH, RESTART and MAKESWITCHBLOCK conditions on the state, e.g.
        the RESTART environment has at most [2^31] fields; see
        Progress.v). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values Capacity StackCheck.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelExt.
From VMC.Repr Require Types Loop.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch Progress Boundary.
From VMC.Machine Require CodeBound Dyn.
Local Open Scope Z_scope.

(** The loop's hypothesis on the full machine ([Loop.vm_safe_full]): the
    opcodes of the loop ([Loop.loop_ops]) are those with an L3 handler. *)
Abbreviation vm_safe_full := Loop.vm_safe_full.

(** The L3 handlers of MAKESWITCHBLOCK and PROJ keep the stack (the L3
    model does not force cofixpoints). *)
Lemma handler_full_keep prog acc gdp op σ σ' :
  handler_full prog acc gdp op σ σ' → op = MAKESWITCHBLOCK ∨ op = PROJ →
  length (st_stack σ') = length (st_stack σ).
Proof.
  move=> H Hop. case: H => [[H|H]|H]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end;
    first [done | by case: Hop].
Qed.

(** The L2 states that the L3 model covers: no cofixpoint is built,
    matched or projected ([l2_nocofix]). *)
Definition l2_nocofix_ok (prog : M.code) (s : M.state) : Prop :=
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_nocofix op s.

(** The conditions on reachable L2 states that L2 safety does not give. *)
Definition l2_ok_n (prog : M.code) (gd : list value) (na : nat) (s : M.state) : Prop :=
  pam_ok prog s ∧
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr_n prog gd na op p s.

Abbreviation l2_ok prog gd := (l2_ok_n prog gd 0).

(** The pending arguments are on the stack (at the code positions; at
    [accumulate], ACCUMULATE needs no bound): with the capacity bound
    [stack_max] of the loop's runs, [rocq_extra_args] fits in a tagged
    integer ([l2_extra]). Compile/SimProgram.v proves it for the runs of
    compiled programs ([compile_program_pending]). It does not hold for
    arbitrary code: a function that pops its argument and a pending one
    ([POP 2]), pushes two words and tail-calls itself with them
    ([APPTERM 2 2]) keeps its stack and raises [rocq_extra_args] by one at
    each call. *)
Definition l2_pending (s : M.state) : Prop :=
  ∀ q, M.st_pc s = Cpos q → (M.st_extra s ≤ length (M.st_sp s))%nat.

Section safe.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** The L2 instruction of an L3 handler step: the same ghost capacity,
      and RESTART only for RESTART. *)
  Lemma decode_repr σ s op i p n n' c :
    repr_cp acc_pc (M.st_pc s) (st_pc σ) →
    operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    M.decode prog (M.st_pc s) = Some (i, p) →
    instr_bump i n n' c = check_bump op (default 0 (operand prog (st_pc σ + 1))) n n' c ∧
    (i = M.Irestart → op = RESTART) ∧
    (is_force i n n' = true → op = MAKESWITCHBLOCK ∨ op = PROJ).
  Proof.
    case: (M.st_pc s) => [q|] /= -> Hop Hd.
    - rw -fetch_operand in Hop. rw -fetch_operand.
      have [H1 H2] := decode_check_bump _ _ _ _ _ n n' c Hop Hd.
      split; first exact: H1. split; first exact: H2. exact: decode_force Hop Hd.
    - case: Hd => <- _. move: Hop. rw prog_acc => -[/Nat2Z.inj E].
      have <- : ACCUMULATE = op by apply: opcode_number_inj.
      by split.
  Qed.

  (** Runs of the L3 machine with the ghost capacity are matched by L2
      runs with the ghost capacity. *)
  Lemma cap_step_vm_step x y : Loop.cap_step prog acc_pc gdp x y → vm_step_full prog acc_pc gdp x.1 y.1.
  Proof using. case=> [σ σ' op c Hop Hh|σ σ' c Hgc]; [left; by exists op|by right]. Qed.

  Lemma cap_run_refine {m} x y s :
    rtc (Loop.cap_step prog acc_pc gdp) x y → adopt_free prog (vm_step_full prog acc_pc gdp) x.1 →
    repr_state acc_pc fw m x.1 s → repr_gd gd acc_pc fw gdp m (st_heap x.1) → safe prog gd s →
    accu_ok prog gd s →
    ∃ s' m', cstar prog gd s x.2 s' y.2 ∧ repr_state acc_pc fw m' y.1 s' ∧
             repr_gd gd acc_pc fw gdp m' (st_heap y.1).
  Proof.
    move=> Hrtc. elim: Hrtc m s => {x y} [[σ c]|x y z Hxy _ IH] m s Hna Hr Hgd Hsafe Hacc.
    - exists s, m. split; [exact: cstar_refl|done].
    - have Hna' := adopt_free_step _ _ _ _ (cap_step_vm_step _ _ Hxy) Hna.
      case: Hxy IH Hr Hgd Hna Hna' => [σ σ' op c Hop Hh|σ σ' c Hgc] IH /= Hr Hgd Hna Hna'.
      + have Hsf : step_full prog acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
        case: (step_full_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _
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
          exact: (proj1 (decode_repr _ _ _ _ _ _ _ _ (rs_pc _ _ _ _ Hr) Hop Hd)). }
        by rw E.
      + case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd Hgc) => m2 [_ [Hr2 Hgd2]].
        exact: IH Hna' Hr2 Hgd2 Hsafe Hacc.
  Qed.

  (** L2 → L3 progress, for whole runs: the precondition of the loop. *)
  Theorem vm_safe_full_of_l2 {m} cap σ0 s0 :
    repr_state acc_pc fw m σ0 s0 → repr_gd gd acc_pc fw gdp m (st_heap σ0) →
    adopt_free prog (vm_step_full prog acc_pc gdp) σ0 → safe prog gd s0 →
    stack_ok prog gd = true → inv (need_table prog) s0 cap →
    (∀ s, M.star prog gd s0 s → l2_ok prog gd s) →
    (∀ s, M.star prog gd s0 s → l2_pending s) →
    accu_ok prog gd s0 → (∀ s, M.star prog gd s0 s → l2_nocofix_ok prog s) →
    vm_safe_full prog acc_pc gdp cap σ0.
  Proof.
    rw Loop.vm_safe_full_unseal. move=> Hr Hgd Hna Hsafe Hstk Hinit Hok Hpend Hacc Hnocof σ c Hrun Hb.
    have Hnaσ : no_adopt prog σ.
    { apply: Hna. exact: (rtc_congruence fst _ _ _ cap_step_vm_step Hrun). }
    case: (cap_run_refine (σ0, cap) (σ, c) s0 Hrun Hna Hr Hgd Hsafe Hacc) => /= s [ms [Hcs [Hrs Hgds]]].
    have Hs := cstar_star _ _ _ _ _ _ Hcs.
    have Hnc := Hnocof _ Hs.
    have [Hcap Hpost] := stack_cap_run prog gd s0 cap s c Hstk Hinit (λ t Ht, proj1 (Hok t Ht)) Hcs.
    case: (Hok _ Hs) => _ Hl. have Hpd := Hpend _ Hs.
    have [o /M.step_sound Ho] := Hsafe _ Hs.
    have Hlen := Forall2_length _ _ _ (rs_stack _ _ _ _ Hrs).
    split; first by clear -Hcap Hlen; move: Hcap; rw /margin; lia.
    (* the capacity after the handler *)
    have Hnext : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
        ∀ σ'', handler_full prog acc_pc gdp op (Loop.fetched σ) σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat.
    { move=> op Hop Hne σ'' Hh.
      have Hsf : step_full prog acc_pc gdp σ σ'' := ex_intro _ op (conj Hop Hh).
      case: (step_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hrs Hgds Hsf Hnaσ Ho
               (Hacc _ Hs))
        => s'' [m'' [Eo [Hr'' _]]]. subst o.
      move: Ho. rw /M.step. case Hd: M.decode => [[i p]|] // Hex.
      have Hi : i ≠ M.Irestart.
      { move=> Ei. apply: Hne.
        exact: (proj1 (proj2 (decode_repr _ _ _ _ _ 0%nat 0%nat 0%nat (rs_pc _ _ _ _ Hrs) Hop Hd)) Ei). }
      have Hfc : is_force i (length (M.st_sp s)) (length (M.st_sp s'')) = false.
      { case Ef: is_force => //.
        have Hf := proj2 (proj2 (decode_repr _ _ _ _ _ _ _ 0 (rs_pc _ _ _ _ Hrs) Hop Hd)) Ef.
        have El := handler_full_keep _ _ _ _ _ _ Hh Hf.
        move: Ef. rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')) Hlen El /=.
        case: i {Hd Hex Hi} => //= *;
          match goal with H : (_ <? _)%nat = true |- _ => by rw Nat.ltb_irrefl in H end. }
      have := Hpost _ _ _ Hd Hex Hi Hfc. rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')) /margin. lia. }
    (* the pc after the handler: the next L2 state is safe *)
    have Hpcn : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_full prog acc_pc gdp op (Loop.fetched σ) σ'' →
        0 ≤ st_pc σ'' ∧ (Z.to_nat (st_pc σ'') < length prog)%nat.
    { move=> op Hop σ'' Hh.
      have Hsf : step_full prog acc_pc gdp σ σ'' := ex_intro _ op (conj Hop Hh).
      case: (step_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hrs Hgds Hsf Hnaσ Ho
               (Hacc _ Hs))
        => s'' [m'' [Eo [Hr'' _]]]. subst o.
      have Hs'' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                 (M.star_refl _ _ _)).
      case: (Hsafe _ Hs'') => o'' /M.step_sound. rw /M.step.
      have := rs_pc _ _ _ _ Hr''. case: (M.st_pc s'') => [q|] /= -> Hd.
      - move: Hd. rw /M.decode /M.fetch. case: Z.ltb_spec => Hq //=.
        case E: nth_error => [w|] //= _. split; first lia. apply/nth_error_Some. by rw E.
      - case: (operand_inv _ _ _ prog_acc) => ? Hla. split; [done|exact: lookup_lt_Some Hla]. }
    have := progress prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hrs Hgds Hl Hnc Ho.
    case: o Ho => s' Ho /=; last by left.
    move=> [op [σ' [Hop Hh]]]. right. exists op, σ'.
    split; first exact: Loop.handler_full_op Hh.
    split; first exact Hop. split; first exact Hh.
    split; last (split; [exact: Hnext Hop | exact: Hpcn Hop]).
    clear Hnext Hpcn Hnaσ.
    case: σ Hrs Hop Hh {Hrun Hgds Hpost Hlen} => pc stk a e x h Hrs Hop Hh.
    case: s Hs Hl Hnc Hpd Ho Hrs Hcs Hcap {Hok Hpend} => pc2 sp accu env extra sto Hs Hl Hnc Hpd Ho [/= Hpc Hst Ha He Ex Hsi] _ Hcap. subst x.
    case: pc2 Hpc Hs Hl Hnc Hpd Ho => [p|] /= Hpc Hs Hl Hnc Hpd Ho; subst pc.
    - have Hx : l2_extra (M.mkState (Cpos p) sp accu env extra sto).
      { have := Hpd _ eq_refl. have := Types.stack_max_tagged. rw /l2_extra /=. move: Hcap Hb. rw /margin /=. lia. }
      have Hnext : ∃ o', M.step prog gd s' = Some o'.
      { have Hs' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                  (M.star_refl _ _ _)).
        case: (Hsafe _ Hs') => o' /M.step_sound Ho'. by exists o'. }
      refine (progress_c_ok prog gd acc_pc fw prog_acc prog_int32
        _ _ _ _ _ _ _ _ _ _ _ _ Hop Hsi Hst Ha He (Hl _ _ eq_refl Hop) (Hnc _ _ eq_refl Hop) Hx Ho Hnext).
    - have Eop : op = ACCUMULATE.
      { move: Hop. rw prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
      subst op. by rw /c_ok.
  Qed.
End safe.

(** ** [l2_ok] at the instruction boundaries of the code

    If the reachable states run instructions at positions [B] that pass
    the local check of Machine/CodeBound.v ([lcheck]; for compiled
    programs, Compile/Static.v), the static conditions of [l2_instr]
    hold (Refine/Boundary.v) and [l2_ok] reduces to its dynamic part
    [l2_dyn_ok]: PUSHACCMANY copying values, and the conditions [l2_dyn]
    on the state. *)
Definition l2_dyn_ok (prog : M.code) (s : M.state) : Prop :=
  pam_ok prog s ∧
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_dyn prog op p s.

Lemma l2_ok_of_bound (B : Z → bool) {na} (prog : M.code) gd s0 :
  (∀ q, B q = true → CodeBound.lcheck B na gd prog q) →
  (∀ q, B q = true → 0 ≤ q ≤ Z.of_nat (length prog)) →
  prog_small prog → forallb (CodeBound.vb B) gd = true → CodeBound.binv B s0 →
  safe prog gd s0 →
  (∀ s, M.star prog gd s0 s → l2_dyn_ok prog s) →
  ∀ s, M.star prog gd s0 s → l2_ok_n prog gd na s.
Proof.
move=> Hc Hr Hs Hgd Hb0 Hsafe Hdyn s Hst.
case: (Hdyn s Hst) => Hpam Hd. split=> // op p Hpc Hop.
have Hb := CodeBound.binv_star B na prog gd Hc Hgd _ _ Hb0 Hst.
have Hp : B p = true by move: (CodeBound.bi_pc _ _ Hb); rw Hpc.
apply: (l2_instr_bound prog gd B Hc Hr Hs op p s Hpc Hp Hop _ (Hd _ _ Hpc Hop)).
case: (Hsafe s Hst) => o Ho. exists o. exact: M.step_sound.
Qed.

(** [l2_dyn_ok] from [Dyn.dyn] (which the simulation gives on the runs of
    compiled code). *)
Lemma l2_dyn_ok_of_dyn (prog : M.code) gd s0 :
  prog_small prog → safe prog gd s0 →
  (∀ s, M.star prog gd s0 s → Dyn.dyn prog s) →
  ∀ s, M.star prog gd s0 s → l2_dyn_ok prog s.
Proof.
move=> Hs Hsafe Hd s Hst. split; first exact: Dyn.dyn_pam (Hd _ Hst).
move=> op p Hpc Hop. apply: (l2_dyn_bound prog gd Hs op p s Hpc Hop _ (Hd _ Hst)).
case: (Hsafe s Hst) => o Ho. exists o. exact: M.step_sound.
Qed.
