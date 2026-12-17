(** * Runs of the full L3 machine from a state loading the global data

    [SimSwitch.vm_run_full_refine] assumes [repr_gd] on the heap of the
    initial state: the word [ir_gdata gdp] of [rocq_global_data] points to
    a block representing the L2 global data [gd], and [ir_atoms gdp]
    ([rocq_atom_tbl]) to the atom table. This file shows that [repr_gd]
    is an invariant of [vm_step_full] on its own (handlers only add blocks,
    collections root [ir_list gdp]), so that a run of [vm_step_full] from a state
    satisfying it is a run of [vm_step_gd], the steps of [vm_step_full]
    from states satisfying [repr_gd]. [vm_step_gd] is the step relation the
    slice theorem (Main/Slice.v) is instantiated with: its refinement lemma
    [vm_run_gd_refine] needs no hypothesis on the initial heap. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch.
Local Open Scope Z_scope.

Section sim_full.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).

  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  (** [repr_gd] is kept by every step of [vm_step_full]. *)
  Lemma repr_gd_vm_step_full σ σ' :
    repr_gd (st_heap σ) → vm_step_full prog acc_pc gdp σ σ' → repr_gd (st_heap σ').
  Proof.
    move=> Hgd [[op [_ Hh]]|Hgc].
    - exact: (handler_full_gd prog gd acc_pc fw gdp _ _ _ Hh Hgd).
    - case: Hgc => [[R [Hroots [Hcl Eh]]] _]. rw Eh.
      apply: (repr_gd_mono gd acc_pc fw gdp) Hgd => v u Hu Hv.
      apply: GC.repr_val_restrict => // b Hb. apply: (Hroots u) => //.
      apply/elem_of_app; by right.
  Qed.

  (** A step of [vm_step_full] from a state whose heap loads [gd] at [gdp]. *)
  Definition vm_step_gd (σ σ' : state) : Prop :=
    repr_gd (st_heap σ) ∧ vm_step_full prog acc_pc gdp σ σ'.

  Lemma rtc_vm_step_gd σ0 σ1 :
    repr_gd (st_heap σ0) → rtc (vm_step_full prog acc_pc gdp) σ0 σ1 → rtc vm_step_gd σ0 σ1.
  Proof.
    move=> + H. elim: H => [σ|σa σb σc Hab _ IH] Hgd; first exact: rtc_refl.
    apply: rtc_l; first exact: (conj Hgd Hab).
    exact: IH (repr_gd_vm_step_full _ _ Hgd Hab).
  Qed.

  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** [vm_run_full_refine] for [vm_step_gd]: an empty run needs no
      [repr_gd], a non-empty one has it in its first step. *)
  Theorem vm_run_gd_refine σ σ' s r :
    repr_state acc_pc fw σ s → rtc vm_step_gd σ σ' → final prog σ' r → safe prog gd s →
    store_const prog gd s →
    ∃ s', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_val acc_pc fw (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hrun Hfin Hsafe Hsto.
    case: (rtc_inv _ _ Hrun) => [E|[σ1 [[Hgd Hst] Hrest]]].
    - subst σ'. case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr Hfin) => Hh Hv.
      exists s. split; [exact: M.star_refl|by split].
    - apply: (vm_run_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall
                _ _ _ _ Hr Hgd _ Hfin Hsafe Hsto).
      apply: rtc_l; first exact Hst.
      apply: (rtc_subrel vm_step_gd); last exact Hrest. by move=> ? ? [].
  Qed.
End sim_full.
