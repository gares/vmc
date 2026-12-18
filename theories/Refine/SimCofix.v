(** * L2 → L3 refinement for the cofixpoint handlers

    Repr/ModelCofix.v gives the L3 handlers of the cofixpoint instructions
    ([handler_z]: CLOSURECOFIX, SETFIELD, MAKESWITCHBLOCK and PROJ on the
    accumulator of a cofixpoint) and the machine with cofixpoints
    ([vm_step_co]). This file states their refinement of the L2 rules
    [SR_closurecofix], [SR_setfield], [SR_makeswitchblock_cofix],
    [SR_makeswitchblock_cofixeval], [SR_proj_cofix] and
    [SR_proj_cofixeval] (Machine/Machine.v), as SimSwitch.v does for
    [handler_y]:

    - [handler_z_refine]: one handler step. It is where the location map
      of [repr_val] changes other than by a collection: CLOSURECOFIX maps
      the new cells [length σ + j] to the accumulators it allocates
      ([Repr.store_inv_alloc_cell], with the cycle through the closures
      of the bodies), SETFIELD writes the atom of a mapped block
      ([Repr.store_inv_set_atom]); the other blocks are untouched, so
      every represented value stays represented ([Repr.repr_val_heap]).
      ACCUMULATE on a cofixpoint accumulator is the handler of Model.v
      ([Sim.handler_refine], [Repr.alloc_accu_repr]): the L3 block is the
      same whether the L2 value is a cell or an immutable accumulator.
    - [step_co_refine], [vm_star_co_refine], [vm_run_co_refine]: steps and
      runs of the machine with cofixpoints, with the hypotheses of
      [SimSwitch.vm_run_full_refine]: L2 safety and [Sim.accu_ok]. No
      hypothesis excludes cofixpoints. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelCofix.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimExt SimSwitch.
Local Open Scope Z_scope.


Section sim_cofix.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  (** ** One handler of [handler_z] *)

  Theorem handler_z_refine {m} op σ0 σ' : handler_z prog acc_pc gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
  (* TODO cofix L3: one case per constructor of [handler_z].
     CLOSURECOFIX: [GC.repr_state_restrict] for its collection, then
     [m' := m ∪ {length sto + j ↦ bas_j}], [Repr.store_inv_alloc_cell]
     for each new cell (the closure [bfs_j] of the body is represented by
     [RClos] over [RRef]s of the new map: the cycle), [Repr.repr_val_locs]
     for the old values.
     SETFIELD: the accumulator is [Vref l] ([SR_setfield]), so its block
     is [m !! l]; [Repr.store_inv_set_atom] and [Repr.repr_val_heap] (the
     block written is a cell).
     MAKESWITCHBLOCK / PROJ: [Repr.sfield_repr] reads the atom,
     [Repr.accu_args_repr] the arguments; the heap and the map are
     unchanged. PROJ on an evaluated cofixpoint: L2 stays on the PROJ
     ([Cpos (p - 2)]), L3 is at [pc - 1]. *)
  Admitted.

  (** ** One step of the machine with cofixpoints *)

  Theorem step_co_refine {m} σ σ' s o :
    repr_state m σ s → repr_gd m (st_heap σ) → step_co prog acc_pc gdp σ σ' →
    M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd [op [Hop [Hh|Hh]]] Hstep Hat.
    - exact: (step_full_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd
                (ex_intro _ op (conj Hop Hh)) Hstep Hat).
    - case: s Hr Hstep {Hat} => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] Hstep.
      exact: (handler_z_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop)
                Hst Ha He Hx Hgd Hs Hstep).
  Qed.

  Corollary step_co_refine_rel {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → step_co prog acc_pc gdp σ σ' →
    (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hs [o /M.step_sound Ho] Hat.
    case: (step_co_refine _ _ _ _ Hr Hgd Hs Ho Hat) => s' [m' [? Hr']]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  (** ** Runs of the machine with cofixpoints (handlers and collections) *)

  Theorem vm_star_co_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_co prog acc_pc gdp) σ σ' →
    safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hrtc.
    elim: Hrtc m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - case: (step_co_refine_rel _ _ _ Hr Hgd H12 (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _)))
        => s2 [m2 [Hs2 [Hr2 Hgd2]]].
      case: (IH m2 s2 Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
      exact: IH Hr2 Hgd2 Hsafe Hacc.
  Qed.

  Theorem vm_run_co_refine {m} σ σ' s r :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_co prog acc_pc gdp) σ σ' →
    final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hgd Hrtc Hfin Hsafe Hacc.
    case: (vm_star_co_refine _ _ _ Hr Hgd Hrtc Hsafe Hacc) => s' [m' [Hs' [Hr' _]]].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim_cofix.
