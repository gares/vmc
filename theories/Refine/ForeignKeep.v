(** * The foreign words of the live values stay inert along a run

    The keys of the foreign values of a reading are [inert] ([fgn_inert],
    Refine/ReprGood.v). Along a run of [vm_step_pi] that refines an L2 run,
    this holds of the live part of the L2 state: the accumulator, the
    environment, the stack and the cells reached from them ([lreach]). The
    machine creates no foreign value, a collection keeps the blocks that the
    readings of its roots traverse, and the other writes go to fresh blocks
    or to cells. The dead cells are not covered: a collection may drop the
    block of one of their foreign words, and an allocation reuse it. *)
From Stdlib Require Import ssreflect ssrfun Lia.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelCofix ModelInt63.
From VMC.Refine Require Import Repr Sim SimSwitch SimInt63 ReprGood.

Module M := VMC.Machine.Machine.

(** The locations of the cells a value refers to. *)
Fixpoint vrefs (x : value) : list nat :=
  match x with
  | Vref l => [l]
  | Vblock _ fs | Vclos _ _ fs | Vinfix _ fs _ => flat_map vrefs fs
  | _ => []
  end.

(** The values of the roots of an L2 state. *)
Definition root_vals (s : M.state) : list value :=
  M.st_accu s :: M.st_env s :: flat_map (λ i, match i with SVal v => [v] | _ => [] end) (M.st_sp s).

(** The live locations of [s]: reached from its roots through the cells. *)
Inductive lreach (s : M.state) : nat → Prop :=
| lr_root v l : In v (root_vals s) → In l (vrefs v) → lreach s l
| lr_cell l c y l' : lreach s l → nth_error (M.st_store s) l = Some c →
    In y (cell_atom c :: cell_args c) → In l' (vrefs y) → lreach s l'.

Section live.
  Context (fw : nat → word).

  (** The live part of [s] has inert foreign words in [h]. *)
  Definition fgn_live (h : gmap blk block) (s : M.state) : Prop :=
    (∀ v, In v (root_vals s) → fgn_inert fw h v) ∧
    ∀ l c, lreach s l → nth_error (M.st_store s) l = Some c → fgn_cell fw h c.
End live.

Section run.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).

  (** The live cells are mapped. *)
  Lemma lreach_mapped m σ s l :
    repr_state acc_pc fw m σ s → lreach s l → is_Some (m !! l).
  Proof. Admitted.

  Lemma fgn_live_of_store m σ s :
    repr_state acc_pc fw m σ s →
    (∀ v, In v (root_vals s) → fgn_inert fw (st_heap σ) v) →
    fgn_store fw m (st_heap σ) (M.st_store s) → fgn_live fw (st_heap σ) s.
  Proof.
    move=> Hr Hv Hs. split=> // l c Hl Hc. exact: Hs _ _ (lreach_mapped _ _ _ _ Hr Hl) Hc.
  Qed.

  Theorem fgn_star m σ0 σ1 s0 :
    repr_state acc_pc fw m σ0 s0 → repr_gd m (st_heap σ0) →
    safe prog gd s0 → accu_ok prog gd s0 →
    fgn_live fw (st_heap σ0) s0 → Forall (fgn_inert fw (st_heap σ0)) gd →
    rtc (vm_step_pi prog acc_pc gdp) σ0 σ1 →
    ∃ s1 m', M.star prog gd s0 s1 ∧ repr_state acc_pc fw m' σ1 s1 ∧ repr_gd m' (st_heap σ1) ∧
      (∀ l, is_Some (m' !! l) → lreach s1 l) ∧
      fgn_live fw (st_heap σ1) s1 ∧ Forall (fgn_inert fw (st_heap σ1)) gd.
  Proof. Admitted.
End run.
