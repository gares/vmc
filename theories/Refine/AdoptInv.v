(** * The invariant of the runs that adoption needs

    [ModelParrayStep.adopt_inv]: at MAKEBLOCK1 0 at a literal position, the
    block [k] in [accu] and the block of its elements are reached from
    nothing else. [adopt_inv_run] states it on every state of a run of
    [vm_step_pa] from an initial state of code that passes
    [ProgCheck.lit_check], whose heap has no dangling pointer. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith.
From stdpp Require Import base gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine CodeBound.
From VMC.Repr Require Import Model ModelParrayStep.
From VMC.Refine Require Import Repr SimSwitch ProgCheck.
Local Open Scope Z_scope.

(** The heap of [σ] has no dangling pointer: its blocks and its roots
    point into it. *)
Definition heap_tight (gdp : iroots) (σ : state) : Prop :=
  heap_closed (st_heap σ) (dom (st_heap σ)) ∧
  roots_in (dom (st_heap σ)) (st_accu σ :: st_env σ :: st_stack σ ++ ir_list gdp).

(* The expected proof: an invariant of the reachable states, preserved by
   the handlers and by [gc_step_full], made of
   - [heap_tight] (a fresh block of a handler is one that no word names);
   - every code word of the state (pc, return addresses and closures on the
     stack, in [env], in the heap) is a position that is not
     [ProgCheck.lit_inner], or the pc is inside a literal sequence: then the
     run went through its start, and the blocks that the sequence built
     (the elements by MAKEBLOCK n 0 at [lit_start], the pair by MAKEBLOCK2 0
     at [p - 2]) are fresh: [accu] is the only word that names the pair,
     its first field the only one that names the elements
     ([ModelParrayStep.adopt_ok]). [lit_entries_ok] gives the code words:
     labels of the code ([code_targets]), code pointers of the global data,
     the entry 0. *)
Lemma adopt_inv_run {m} (prog : Machine.code) gd acc_pc fw gdp σ0 s0 :
  lit_check prog gd = true →
  repr_state acc_pc fw m σ0 s0 → repr_gd gd acc_pc fw gdp m (st_heap σ0) →
  Machine.st_pc s0 = Cpos 0 → CodeBound.nocode s0 → heap_tight gdp σ0 →
  ∀ σ, rtc (vm_step_pa prog (Machine.clit prog) acc_pc gdp) σ0 σ →
    adopt_inv prog (Machine.clit prog) gdp σ.
Proof using. Admitted. (* INTERFACE: to prove *)
