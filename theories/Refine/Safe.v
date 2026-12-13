(** * The precondition of the C dispatch loop, from L2 safety

    [Repr/Loop.v] states the hypothesis [vm_safe] of the verified loop
    [rocq_interprete_slice] on runs of [vm_step]: every reachable L3 state
    leaves three free stack words and is [final] or makes a handler step of
    an opcode of [loop_ops], within [c_ok]. Compiled programs contain
    MAKESWITCHBLOCK, BRANCH, PUSHENVACCMANY, ENSURESTACKCAPACITY, GETGLOBAL
    and PUSHGETGLOBAL, which
    only the full machine [vm_step_full] executes, so for them the loop
    hypothesis must be stated on [vm_step_full]: [vm_safe_full] below is
    [vm_safe_def] with [vm_step_full], [handler_full] and [loop_ops_full]
    ([loop_ops] plus the opcodes of [handler_x] and [handler_y] the loop
    does not dispatch yet). Loop.v and the C loop are not changed here.

    [vm_safe_full_of_l2]: if an L3 state [σ0] represents a safe L2 state
    [s0] (and [rocq_global_data] is loaded, [repr_gd]), then
    [vm_safe_full] holds, provided every L2 state reachable from [s0]
    satisfies [l2_ok]: the conditions that L2 safety does not give
    (Refine/Progress.v):
    - stack capacity: [length sp + 3 ≤ cap]. L2 has an unbounded stack;
      the C code keeps the capacity with ENSURESTACKCAPACITY and the
      [check_stack] of APPLY/APPTERM/... ([realloc_rocq_stack]), which
      the fixed [cap] of the L3 layout does not model (M2, "Stack
      capacity");
    - [l2_extra]: [rocq_extra_args] is at most [tagged_max];
    - [l2_instr] at the instruction executed (static properties of the
      compiled code, e.g. PUSHACCMANY [first + size ≤ 2^31], and the GRAB,
      SWITCH and RESTART conditions on the state, e.g. the RESTART
      environment has at most [2^31] fields; see Progress.v). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelExt.
From VMC.Repr Require Loop.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch Progress.
Local Open Scope Z_scope.

(** The opcodes with an L3 handler: those of the loop, then the other
    opcodes of [handler_x] and [handler_y]. *)
Definition loop_ops_full : list opcode :=
  Loop.loop_ops ++ [PUSHACCMANY; APPTERM; RESTART; PUSHFIELDS;
                    MAKESWITCHBLOCK; BRANCH; PUSHENVACCMANY; ENSURESTACKCAPACITY;
                    GETGLOBAL; PUSHGETGLOBAL].

(** [Loop.vm_safe_def] for the full machine. *)
Definition vm_safe_full (prog : list Z) (acc : Z) (gdp : word) (cap : nat) (σ0 : state) : Prop :=
  ∀ σ, rtc (vm_step_full prog acc gdp) σ0 σ →
    (length σ.(st_stack) + 3 ≤ cap)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops_full ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_full prog acc gdp op (Loop.fetched σ) σ' ∧ c_ok prog op (Loop.fetched σ)).

Lemma handler_full_op prog acc gdp op σ σ' : handler_full prog acc gdp op σ σ' → op ∈ loop_ops_full.
Proof.
  rw /loop_ops_full /Loop.loop_ops. case=> [[H|H]|H]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end;
    repeat (first [apply list_elem_of_here | apply list_elem_of_further]).
Qed.

(** The conditions on reachable L2 states that L2 safety does not give. *)
Definition l2_ok (prog : list Z) (cap : nat) (s : M.state) : Prop :=
  (length (M.st_sp s) + 3 ≤ cap)%nat ∧ l2_extra s ∧
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr prog op p s.

Section safe.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : word).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** L2 → L3 progress, for whole runs: the precondition of the loop. *)
  Theorem vm_safe_full_of_l2 cap σ0 s0 :
    repr_state acc_pc fw σ0 s0 → repr_gd gd acc_pc fw gdp (st_heap σ0) → safe prog gd s0 →
    (∀ s, M.star prog gd s0 s → l2_ok prog cap s) →
    vm_safe_full prog acc_pc gdp cap σ0.
  Proof.
    move=> Hr Hgd Hsafe Hok σ Hrun.
    case: (vm_star_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _
             Hr Hgd Hrun Hsafe) => s [Hs [Hrs Hgds]].
    case: (Hok _ Hs) => Hcap [Hx Hl].
    have [o /M.step_sound Ho] := Hsafe _ Hs.
    split; first by have := Forall2_length _ _ _ (rs_stack _ _ _ _ Hrs); lia.
    have := progress prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hrs Hgds Hl Ho.
    case: o Ho => s' Ho /=; last by left.
    move=> [op [σ' [Hop Hh]]]. right. exists op, σ'.
    split; first exact: handler_full_op Hh.
    split; first exact Hop. split; first exact Hh.
    case: σ Hrs Hop Hh {Hrun Hgds} => pc stk a e x h Hrs Hop Hh.
    case: s Hs Hl Hx Ho Hrs {Hok Hcap} => pc2 sp accu env extra Hs Hl Hx Ho [/= Hpc Hst Ha He Ex]. subst x.
    case: pc2 Hpc Hs Hl Hx Ho => [p|] /= Hpc Hs Hl Hx Ho; subst pc.
    - have Hnext : ∃ o', M.step prog gd s' = Some o'.
      { have Hs' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                  (M.star_refl _ _ _)).
        case: (Hsafe _ Hs') => o' /M.step_sound Ho'. by exists o'. }
      exact: progress_c_ok prog gd acc_pc fw prog_acc prog_int32
        _ _ _ _ _ _ _ _ _ _ _ Hop Hst Ha He (Hl _ _ eq_refl Hop) Hx Ho Hnext.
    - have Eop : op = ACCUMULATE.
      { move: Hop. rw prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
      subst op. by rw /c_ok.
  Qed.
End safe.
