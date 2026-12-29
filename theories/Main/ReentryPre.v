(** * The precondition of the C loop at a re-entry of the conversion test

    The conversion test re-enters the machine (vm.ml's [apply_*], the
    type and branch code of a stuck match, the types and bodies of
    fixpoints) at a code pointer read in a value, with a stack of values
    and return addresses. [vm_safe_pi_reentry]: the precondition
    [ModelInt63.vm_safe_pi] of such a run holds when its L2 start state
    halts by a run of the simulation ([Dyn.gstar]), when its code pointers
    are boundaries [B] of the code ([CodeBound.binv]) that pass the local
    check with an atom table of [na] entries, and when every boundary is
    an entry of the stack table ([StackCheck.entry_ok]), with
    [stack_threshold] free words above the stack ([CHECK_STACK(0)] at the
    entry of [rocq_interprete]).

    [binv_apply_state] ... [binv_cofix_body_state]: the start states of
    Main/Reentry*.v and Main/ConvM.v satisfy [binv] when their components
    do. *)
From Stdlib Require Import List ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Values Machine Capacity.
From VMC.Machine Require StackCheck CodeBound Dyn.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch Safe SimInt63 Boundary.
From VMC.Main Require Import Slice Reentry ReentryFix ConvM.
From VMC.Main Require SliceSafe.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Local Open Scope Z_scope.

Section pre.
Variables (acc_pc : Z) (fw : nat -> Model.word).

Theorem vm_safe_pi_reentry (B : Z -> bool) {na} (prog : code) gd gdp m cap σ0 s0 sf :
  prog_acc acc_pc prog -> Boundary.prog_small prog ->
  (forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k)) ->
  (forall q, B q = true -> CodeBound.lcheck B na gd prog q) ->
  (forall q, B q = true -> 0 <= q <= Z.of_nat (length prog)) ->
  (forall q, B q = true -> StackCheck.entry_ok (StackCheck.need_table prog) q = true) ->
  StackCheck.stack_ok prog gd = true -> forallb (CodeBound.vb B) gd = true ->
  CodeBound.binv B s0 ->
  Repr.repr_state acc_pc fw m σ0 s0 ->
  SimSwitch.repr_gd_n gd acc_pc fw gdp na m (Model.st_heap σ0) ->
  Dyn.gstar (off:=0) prog gd s0 sf -> step_rel prog gd sf (Halt sf) ->
  (length (st_sp s0) + stack_threshold <= cap)%nat ->
  ModelInt63.vm_safe_pi prog acc_pc gdp cap σ0.
Proof.
move=> Hacc_pc Hsmall Htail Hlc Hr HB Hstk Hgdb Hb0 Hload Hgd Hg Hh Hcap.
have Hsafe := halt_safe _ _ _ _ (Dyn.gstar_star _ _ _ _ Hg) Hh.
have Hdyn := Dyn.gstar_halt_dyn _ _ _ _ Hg Hh.
have Hacc := accu_ok_of_halt _ _ _ _ Hg Hh.
have Hl2 := Safe.l2_ok_of_bound B prog gd _ Hlc Hr Hsmall Hgdb Hb0 Hsafe
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe Hdyn).
have Hco := SliceSafe.l2_pi_ok_of_bound B prog gd _ Hlc Hr Hsmall Hgdb Hb0 Hsafe Hdyn.
have Hinv := CodeBound.inv_entries B (StackCheck.need_table prog) HB s0 cap Hb0 Hcap.
apply: (SimInt63.vm_safe_pi_of_l2 _ _ acc_pc fw gdp Hacc_pc (Boundary.prog_small_int32 _ Hsmall)
          Htail cap σ0 _ Hload Hgd (VMC.Refine.Sim.adopt_free_any _ _ _) Hsafe Hstk Hinv Hl2 _ Hco Hacc).
move=> s s' Hs Hss' q _.
have := Dyn.gstar_step_pending _ _ _ _ Hg Hh s s' Hs Hss'.
rw /Dyn.pending. lia.
Qed.
End pre.

Section binv.
Variable (B : Z -> bool).
Local Abbreviation vb := (CodeBound.vb B).
Local Abbreviation ib := (CodeBound.ib B).
Local Abbreviation cb := (CodeBound.cb B).
Local Abbreviation cp_ok := (CodeBound.cp_ok B).

Lemma binv_apply_state stop vf args rest σ :
  vb vf -> forallb vb args -> B stop -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (apply_state stop vf args rest σ).
Proof.
move=> Hf Ha Hs Hr Hσ. constructor=> //=.
- rw /fun_code_of. case E: code_val => [cp|] //. exact: CodeBound.code_val_vb Hf E.
- by rw CodeBound.ibs_vals Ha /= Hs Hr.
Qed.

Lemma binv_type_state sw rest σ :
  cp_ok (sw_type_code sw) -> forallb vb (sw_stk sw) -> vb (sw_env sw) ->
  forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (type_state sw rest σ).
Proof.
move=> Hc Hk He Hr Hσ. constructor=> //=. by rw CodeBound.ibs_vals Hk Hr.
Qed.

Lemma binv_branch_state stop popstop sw tc arg rest σ :
  cp_ok (sw_code sw) -> forallb vb (sw_stk sw) -> vb (sw_env sw) -> vb arg ->
  (if tc then B stop else B (popstop #|sw_stk sw|)) -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (branch_state stop popstop sw tc arg rest σ).
Proof.
move=> Hc Hk He Ha Hs Hr Hσ. rw /branch_state.
case: tc Hs => Hs; constructor=> //=.
- by rw CodeBound.ibs_vals Hk /= Hs Hr.
- by rw Hs CodeBound.ibs_vals Hk Hr.
Qed.

Lemma binv_fixtype_state tc et rest σ :
  cp_ok tc -> vb et -> forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (fixtype_state tc et rest σ).
Proof. move=> Hc He Hr Hσ. by constructor. Qed.

Lemma binv_cofix_body_state lpos stop lb rels fvs tcs rest σ :
  B (lpos lb) -> forallb vb rels -> forallb vb fvs -> forallb cp_ok tcs -> B stop ->
  forallb ib rest -> forallb cb σ ->
  CodeBound.binv B (cofix_body_state lpos stop lb rels fvs tcs rest σ).
Proof.
move=> Hl Hr Hf Ht Hs Hrest Hσ. apply: binv_apply_state => //=.
- by rw Hl !forallb_app Hr Hf /= Ht.
- by rw forallb_app Hσ.
Qed.
End binv.
