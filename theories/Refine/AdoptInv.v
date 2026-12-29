(** * The invariant of the runs that adoption needs

    [ModelParrayStep.adopt_inv]: at MAKEBLOCK1 0 at a literal position, the
    block [k] in [accu] and the block of its elements are reached from
    nothing else. [adopt_inv_reentry] states it on every state of a run of
    [vm_step_pa] that refines a safe L2 run, from a state whose code
    pointers are good entries of the code ([ProgCheck.lit_goodB]) and
    whose heap has no dangling pointer ([GC.wf_ptrs], the hypothesis of
    the collector's glue lemma); [adopt_inv_run] from an initial state.

    The proof: [GC.wf_ptrs] is an invariant of the runs ([wf_ptrs_run]),
    so a fresh block is named by no word; along the L2 run, the code
    pointers of the values stay good and [pc] stays an instruction start,
    so control enters a literal sequence at its first instruction only,
    whose blocks are then fresh. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith.
From stdpp Require Import base gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine CodeBound.
From VMC.Repr Require Import Model ModelParrayStep.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim SimSwitch ProgCheck.
From VMC.Refine Require Load.
Local Open Scope Z_scope.

Module M := VMC.Machine.Machine.

(** ** No dangling pointer *)

(** The fields of the blocks of [h] point into [h]. [GC.wf_ptrs σ lw] is
    [GC.ptrs_in (st_heap σ) (GC.roots σ lw) ∧ heap_ptrs (st_heap σ)]. *)
Definition heap_ptrs (h : gmap blk block) : Prop :=
  ∀ b bl, h !! b = Some bl → GC.ptrs_in h (blk_fields bl).

Lemma ptrs_in_weaken h h' ws : h ⊆ h' → GC.ptrs_in h ws → GC.ptrs_in h' ws.
Proof.
  move=> Hs H w b Hw Hb. case: (H w b Hw Hb) => bl Hbl. exists bl. exact: lookup_weaken Hbl Hs.
Qed.

Lemma heap_ptrs_insert h b bl :
  heap_ptrs h → h !! b = None → GC.ptrs_in (<[b := bl]> h) (blk_fields bl) → heap_ptrs (<[b := bl]> h).
Proof.
  move=> H Hb Hbl b' bl'. case: (decide (b' = b)) => [->|Ne].
  - rw lookup_insert_eq => -[<-]. exact: Hbl.
  - rw lookup_insert_ne // => Hb'. apply: ptrs_in_weaken (H _ _ Hb'). exact: insert_subseteq.
Qed.

Lemma wf_ptrs_alloc pc stk a e x h lw b bl :
  GC.wf_ptrs (St pc stk a e x h) lw → h !! b = None → GC.ptrs_in (<[b := bl]> h) (blk_fields bl) →
  GC.wf_ptrs (St pc stk a e x (<[b := bl]> h)) lw.
Proof.
  move=> [Hr Hh] Hb Hbl. split.
  - apply: ptrs_in_weaken Hr. exact: insert_subseteq.
  - exact: heap_ptrs_insert.
Qed.

Lemma wf_ptrs_run prog lit acc gdp σ σ' :
  GC.wf_ptrs σ (ir_list gdp) → rtc (vm_step_pa prog lit acc gdp) σ σ' → GC.wf_ptrs σ' (ir_list gdp).
Proof using. Admitted. (* INTERFACE: to prove *)

Lemma load_mem_wf_ptrs acc_pc fw gd N envv gdp σ0 :
  forallb (Load.plain fw) gd = true → Load.plain fw envv = true →
  Load.load_mem acc_pc fw gd N envv = (gdp, σ0) → GC.wf_ptrs σ0 (ir_list gdp).
Proof using. Admitted. (* INTERFACE: to prove *)

(** ** Adoption *)

Lemma adopt_inv_reentry {na m} (B : Z → bool) (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true → (∀ q, B q = true → lit_goodB prog q = true) →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  CodeBound.binv B s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using. Admitted. (* INTERFACE: to prove *)

Lemma adopt_inv_run {na m} (prog : M.code) gd acc_pc fw gdp σ0 s0 :
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) →
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog →
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) →
  lit_check prog gd = true →
  repr_state acc_pc fw m σ0 s0 → SimSwitch.repr_gd_n gd acc_pc fw gdp na m (st_heap σ0) →
  M.st_pc s0 = Cpos 0 → CodeBound.nocode s0 → GC.wf_ptrs σ0 (ir_list gdp) →
  safe prog gd s0 → accu_ok prog gd s0 →
  ∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ.
Proof using. Admitted. (* INTERFACE: to prove *)
