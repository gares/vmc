(** * L3 to L2 for SUBSTINSTANCE

    The statements of Refine/SimInt63.v for the handler [handler_u] of
    Repr/ModelInst.v:

    - [inst_words_repr]: the words of an instance represent the levels of
      the L2 instance block ([M.inst_levels]); [wlevel_index_repr]: L3's
      reading of a level ([wlevel_index]) is L2's ([M.level_index]) when
      L2 can tell; [wsubst_levels_repr]: the substituted levels of L3
      represent those of L2 ([M.subst_inst_levels]). The layout is the
      OCaml one on both sides (Machine/Values.v), so no hypothesis on the
      foreign words is needed.
    - [handler_u_refine]: a step of [handler_u] matches the L2 step of
      [Isubstinstance]: [hu_same] returns the instance of the global data
      (no level changes), [hu_fresh] a fresh pair under the same location
      map.
    - [progress_u]: L2 progress at SUBSTINSTANCE gives a step of
      [handler_u] (fresh blocks are picked for [hu_fresh]).
    - [c_ok_pi_inst]: the conditions [c_ok_pi] are trivial there. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model ModelCofix ModelInst ModelInt63.
From VMC.Repr Require Loop.
From VMC.Refine Require Import Repr Sim SimSwitch.
Local Open Scope Z_scope.

Section sim_inst.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_gd := (repr_gd gd acc_pc fw gdp).

  (* INTERFACE: to prove *)
  Lemma inst_words_repr {m} h v w ls :
    repr_val m h v w → M.inst_levels v = Some ls →
    ∃ q ws, inst_words h w = Some (q, ws) ∧ Forall2 (repr_val m h) ls ws.
  Proof. Admitted.

  (* INTERFACE: to prove *)
  Lemma wlevel_index_repr {m} h v w r :
    repr_val m h v w → M.level_index v = Some r → wlevel_index h w = Some r.
  Proof. Admitted.

  (* INTERFACE: to prove *)
  Lemma wsubst_levels_repr {m} h li lu lr wi wu :
    Forall2 (repr_val m h) li wi → Forall2 (repr_val m h) lu wu →
    M.subst_inst_levels li lu = Some lr →
    ∃ wr, wsubst_levels h wi wu = Some wr ∧ Forall2 (repr_val m h) lr wr.
  Proof. Admitted.

  (* INTERFACE: to prove *)
  Theorem handler_u_refine {m} op σ0 σ' : handler_u prog gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32. Admitted.

  (* INTERFACE: to prove *)
  Lemma progress_u {m} σ s o p :
    repr_state m σ s → repr_gd m (st_heap σ) →
    M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number SUBSTINSTANCE)) →
    M.step prog gd s = Some o →
    ∃ s' σ', o = M.Continue s' ∧ handler_u prog gdp SUBSTINSTANCE (Loop.fetched σ) σ'.
  Proof using prog_acc prog_int32. Admitted.

  Lemma c_ok_pi_inst σ : c_ok_pi prog SUBSTINSTANCE σ.
  Proof. by split_and!; try done; move=> [? E]. Qed.
End sim_inst.
