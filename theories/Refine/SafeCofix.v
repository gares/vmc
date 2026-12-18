(** * Progress and stack capacity for the machine with cofixpoints

    Refine/Progress.v and Refine/Safe.v give L2 → L3 progress and the
    precondition [Loop.vm_safe_full] of the verified C loop for the full
    machine [vm_step_full], on the L2 runs that execute no cofixpoint
    instruction ([Progress.l2_nocofix]). This file states the same for
    the machine with cofixpoints ([vm_step_co], Repr/ModelCofix.v),
    without that restriction:

    - [progress_co], [progress_c_ok_co]: if L2 steps from [s], an L3 state
      representing [s] is [final] or makes a handler step of [handler_co],
      within [c_ok_co]. Besides [Progress.l2_instr], the only condition
      that L2 safety does not give is static: the [int] bound and the
      labels of CLOSURECOFIX ([l2_instr_co]). The other premises of the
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
From VMC.Refine Require Import Repr Sim SimExt SimSwitch SimCofix Progress Boundary Safe.
Local Open Scope Z_scope.

(** The static conditions of the cofixpoint handlers ([c_ok_z]) that L2
    does not check: the C computes [nfunc + nvars + 3] in an [int]; the
    labels of the type and body tables are in the code. [p] is the
    position of the opcode. *)
Definition l2_instr_co (prog : list Z) (op : opcode) (p : Z) : Prop :=
  let pc := p + 1 in
  let len := Z.of_nat (length prog) in
  match op with
  | CLOSURECOFIX => ∀ nf nv st, operand prog pc = Some nf → operand prog (pc + 1) = Some nv →
      operand prog (pc + 2) = Some st →
      nf + nv + 3 < 2 ^ 31 ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ len ∧ 0 ≤ lbl_at prog (pc + 3 + nf) j ≤ len
  | _ => True
  end.

Definition l2_co_ok (prog : list Z) (s : M.state) : Prop :=
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr_co prog op p.

Section safe_cofix.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  Hypothesis gd_noinfix : ∀ i a, nth_error gd i = Some a → ∀ cps env j, a ≠ Vinfix cps env j.

  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  (** ** Progress *)

  Theorem progress_co {m} σ s o :
    repr_state m σ s → repr_gd m (st_heap σ) →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_instr prog op p s) →
    M.step prog gd s = Some o →
    match o with
    | M.Halt _ => final prog σ (st_accu σ)
    | M.Continue _ =>
        ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
          handler_co prog acc_pc gdp op (Loop.fetched σ) σ'
    end.
  Proof.
  (* TODO cofix L3: [Progress.progress] when [l2_nocofix] holds at [s];
     otherwise one of the six cofixpoint rules of L2 applies, and the
     premises of the matching constructor of [handler_z] are read in the
     heap: [sfield_repr] and [accu_args_repr] for the accumulator and its
     atom (a block: it has fields), [code_val_repr] / [Progress.code_val_inv]
     for the closure of the body, [si_cell] for the block SETFIELD writes,
     fresh blocks and [Progress.collect_id] for CLOSURECOFIX. *)
  Admitted.

  Theorem progress_c_ok_co {m} σ s s' op :
    repr_state m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    (∀ p, M.st_pc s = Cpos p → l2_instr prog op p s ∧ l2_instr_co prog op p) →
    l2_extra s →
    M.step prog gd s = Some (M.Continue s') → (∃ o', M.step prog gd s' = Some o') →
    c_ok_co prog op (Loop.fetched σ).
  Proof.
  (* TODO cofix L3: [c_ok] by [Progress.progress_c_ok] (whose hypothesis
     [l2_nocofix] is only used to exclude the cofixpoint cases of PROJ,
     where [c_ok] asks nothing more); [c_ok_z] is [l2_instr_co] for
     CLOSURECOFIX and [l2_extra] for MAKESWITCHBLOCK and PROJ. *)
  Admitted.

  (** ** The ghost capacity *)

  Lemma cap_run_co_refine {m} x y s :
    rtc (cap_step_co prog acc_pc gdp) x y →
    repr_state m x.1 s → repr_gd m (st_heap x.1) → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', cstar prog gd s x.2 s' y.2 ∧ repr_state m' y.1 s' ∧ repr_gd m' (st_heap y.1).
  Proof.
    move=> Hrtc. elim: Hrtc m s => {x y} [[σ c]|x y z Hxy _ IH] m s Hr Hgd Hsafe Hacc.
    - exists s, m. split; [exact: cstar_refl|done].
    - case: Hxy IH Hr Hgd => [σ σ' op c Hop Hh|σ σ' c Hgc] IH /= Hr Hgd.
      + have Hsf : step_co prog acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
        case: (step_co_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _
                 Hr Hgd Hsf (Hsafe s (M.star_refl _ _ _)) (Hacc s (M.star_refl _ _ _)))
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

  (** ** The hypothesis of a loop with the cofixpoint handlers *)

  Theorem vm_safe_co_of_l2 {m} cap σ0 s0 :
    repr_state m σ0 s0 → repr_gd m (st_heap σ0) → safe prog gd s0 →
    stack_ok prog gd = true → inv (need_table prog) s0 cap →
    (∀ s, M.star prog gd s0 s → l2_ok prog s) →
    (∀ s, M.star prog gd s0 s → l2_pending s) →
    (∀ s, M.star prog gd s0 s → l2_co_ok prog s) →
    accu_ok prog gd s0 →
    LoopCofix.vm_safe_co prog acc_pc gdp cap σ0.
  Proof.
  (* TODO cofix L3: as [Safe.vm_safe_full_of_l2], with [cap_run_co_refine],
     [progress_co] and [progress_c_ok_co]; the six free words after a
     handler that does not force are [stack_cap_run] ([is_force] is
     [LoopCofix.forces] through [decode_repr]); the [nfuncs + 2] words
     before CLOSURECOFIX are [stack_cap_closurecofix]; the opcode is in
     [LoopCofix.loop_ops_co] by [Safe.handler_full_op] or by inversion of
     [handler_z] (MAKESWITCHBLOCK and PROJ are in [Loop.loop_ops]). *)
  Admitted.
End safe_cofix.
