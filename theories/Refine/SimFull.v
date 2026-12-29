(** * Runs of the full L3 machine from a state loading the global data

    [SimSwitch.vm_run_full_refine] assumes [repr_gd] on the heap of the
    initial state: the word [ir_gdata gdp] of [rocq_global_data] points to
    a block representing the L2 global data [gd], and [ir_atoms gdp]
    ([rocq_atom_tbl]) to the atom table. This file shows that [repr_gd],
    for some location map, is an invariant of [vm_step_full] on its own
    (handlers only add blocks, collections root [ir_list gdp] and shrink
    the map), so that a run of [vm_step_full] from a state satisfying it
    is a run of [vm_step_gd], the steps of [vm_step_full] from states
    satisfying [repr_gd] for some map. [vm_step_gd] is the step relation
    the slice theorem (Main/Slice.v) is instantiated with.
    [vm_run_gd_refine] is its refinement lemma; it takes [repr_gd] on the
    initial heap for the location map of the initial state (the map of
    [vm_step_gd]'s own [repr_gd] is not related to the one of
    [repr_state]). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch.
Local Open Scope Z_scope.

Section sim_full.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).

  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).

  (** [repr_gd], for some location map, is kept by every step of
      [vm_step_full]. *)
  Lemma repr_gd_vm_step_full {m} σ σ' :
    repr_gd m (st_heap σ) → vm_step_full prog acc_pc gdp σ σ' → ∃ m', repr_gd m' (st_heap σ').
  Proof.
    move=> Hgd [[op [_ Hh]]|Hgc].
    - exists m. exact: (handler_full_gd prog gd acc_pc fw gdp _ _ _ Hh Hgd).
    - case: Hgc => [[R [Hroots [Hcl Eh]]] _]. rw Eh. exists (GC.restrict_locs R m).
      apply: (repr_gd_ext gd acc_pc fw gdp) Hgd => v u Hu Hv.
      apply: GC.repr_val_restrict => // b Hb. apply: (Hroots u) => //.
      apply/elem_of_app; by right.
  Qed.

  (** Without cells, the location map stays empty. *)
  Lemma repr_gd_vm_step_full0 σ σ' :
    repr_gd no_cells (st_heap σ) → vm_step_full prog acc_pc gdp σ σ' →
    repr_gd no_cells (st_heap σ').
  Proof.
    move=> Hgd [[op [_ Hh]]|Hgc].
    - exact: (handler_full_gd prog gd acc_pc fw gdp _ _ _ Hh Hgd).
    - case: Hgc => [[R [Hroots [Hcl Eh]]] _]. rw Eh.
      have E : GC.restrict_locs R no_cells = no_cells by exact: map_filter_empty.
      rw -E. apply: (repr_gd_ext gd acc_pc fw gdp) Hgd => v u Hu Hv.
      apply: GC.repr_val_restrict => // b Hb. apply: (Hroots u) => //.
      apply/elem_of_app; by right.
  Qed.

  (** A step of [vm_step_full] from a state whose heap loads [gd] at
      [gdp], for some location map. *)
  Definition vm_step_gd (σ σ' : state) : Prop :=
    (∃ m, repr_gd m (st_heap σ)) ∧ vm_step_full prog acc_pc gdp σ σ'.

  Lemma rtc_vm_step_gd {m} σ0 σ1 :
    repr_gd m (st_heap σ0) → rtc (vm_step_full prog acc_pc gdp) σ0 σ1 → rtc vm_step_gd σ0 σ1.
  Proof.
    move=> + H. elim: H m => [σ|σa σb σc Hab _ IH] m Hgd; first exact: rtc_refl.
    apply: rtc_l; first by split; [exists m|exact: Hab].
    case: (repr_gd_vm_step_full _ _ Hgd Hab) => m'. exact: IH.
  Qed.

  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** [vm_run_full_refine] for [vm_step_gd]. *)
  Theorem vm_run_gd_refine {m} σ σ' s r :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    rtc vm_step_gd σ σ' → adopt_free prog vm_step_gd σ → final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state acc_pc fw m' σ' s' ∧ repr_val acc_pc fw m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hgd Hrun Hna Hfin Hsafe Hacc.
    apply: (vm_run_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall
              _ _ _ _ Hr Hgd _ _ Hfin Hsafe Hacc).
    - apply: (rtc_subrel vm_step_gd); last exact Hrun. by move=> ? ? [].
    - move=> σ1 H1. apply: Hna. exact: rtc_vm_step_gd Hgd H1.
  Qed.
End sim_full.
