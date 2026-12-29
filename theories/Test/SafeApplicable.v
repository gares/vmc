(** * The precondition of the C loop holds of real programs

    TopApplicable.v applies the main theorem to three programs,
    TypesApplicable.v to two types with variables, and UnivApplicable.v to
    a program with universe-polymorphic constants: on each side, the C loop
    starts from the memory state [mem1.2] (or [mem2.2])
    that the loader builds, and returns ([ran1], [ran2]). This file proves
    that the precondition of the loop, [ModelParrayStep.vm_safe_pa], holds of
    these same states ([safe1], [safe2]), for any initial stack capacity of
    at least 256 words, the number that [rocq_interprete] makes free before
    it calls the loop. The checks of the code are computed
    ([ProgCheck.code_check]), and so are those of the linker and of the
    loader ([link1], [load1], shared with [ran1]).

    Two hypotheses are left, which these files have too: [wf Σ], from
    which the typing of the terms follows, and [rew_guard prim_rules].

    This is about the calls on the two terms. ReentrySafeApplicable.v is
    about the calls that the conversion test makes when it applies a
    closure or runs a branch. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Compile Require Import Emit FastEmit.
From VMC.Repr Require Import ModelInt63 ModelParrayStep.
From VMC.Refine Require Import ProgCheck.
From VMC.Main Require Import VmSafe.
From VMC.Compile Require Import Link.
From VMC.Compile Require StaticSyn.
From VMC.Refine Require Load.
From VMC.Main Require Import Top VmCheck.
From VMC.Machine Require Values Machine.
Coercion Machine.cwords : Machine.code >-> list.
From VMC.Test Require TopApplicable TypesApplicable UnivApplicable PolyIndApplicable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Spec Require Import PrimRed RewRules RewPrim RewMeta.
From VMC.Spec Require Import RewMetaSRAll.
Set Warnings "already-declared-rewrite-hint-db".

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.
Local Open Scope nat_scope.

(** The normaliser of the [ring] tactic, and [true]. *)
Module Ring.
Import TopApplicable.Ring.

Lemma code1 : code_check (pg_code P1) (pg_globals P1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma code2 : code_check (pg_code P2) (pg_globals P2) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Theorem safe1 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P1) (Machine.clit (pg_code P1)) (accumulate_pos P1) mem1.1 cap mem1.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r [m [Hran _]]]] := ran1.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] 0 ge1 P1 ring_term bool_term lam1 tab vals1 200 fuel 0 mem1.1 mem1.2
  σ1 r (ring_typed wfΣ) eq_refl _ link1 load1 _ _ code1 _ Hran).
- exact: compile_program_fast_ok.
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

Theorem safe2 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P2) (Machine.clit (pg_code P2)) (accumulate_pos P2) mem2.1 cap mem2.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r [m [Hran _]]]] := ran2.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] 0 ge2 P2 true_term bool_term lam2 tab vals2 200 fuel 0 mem2.1 mem2.2
  σ1 r (true_typed wfΣ) eq_refl _ link2 load2 _ _ code2 _ Hran).
- exact: compile_program_fast_ok.
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

End Ring.

(** The two fixpoints on [nat]. [mem1] and [mem2] are computed there. *)
Module Fix.
Import TopApplicable.Fix.

Lemma code1 : code_check (pg_code P1) (pg_globals P1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma code2 : code_check (pg_code P2) (pg_globals P2) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Theorem safe1 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P1) (Machine.clit (pg_code P1)) (accumulate_pos P1) mem1.1 cap mem1.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] M ge1 P1 f_term fun_type lam1 tab vals1 200 fuel M mem1.1 mem1.2
  fin1 _ (f_typed wfΣ) eq_refl _ link1 load1 _ _ code1 _ ran1).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

Theorem safe2 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P2) (Machine.clit (pg_code P2)) (accumulate_pos P2) mem2.1 cap mem2.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] M ge2 P2 g_term fun_type lam2 tab vals2 200 fuel M mem2.1 mem2.2
  fin2 _ (g_typed wfΣ) eq_refl _ link2 load2 _ _ code2 _ ran2).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

End Fix.

(** The configuration of the Four Color Theorem, and [true]. *)
Module FourColor.
Import TopApplicable.FourColor.

(** The two halves of [code_check] are computed apart: together they take
    more than 2 s. *)
Lemma small1 : prog_smallb (pg_code P1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma stack1 : stack_ok_fast (pg_code P1) (pg_globals P1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma code1 : code_check (pg_code P1) (pg_globals P1) = true.
Proof. by rw /code_check small1 stack1. Qed.

Lemma small2 : prog_smallb (pg_code P2) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma stack2 : stack_ok_fast (pg_code P2) (pg_globals P2) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma code2 : code_check (pg_code P2) (pg_globals P2) = true.
Proof. by rw /code_check small2 stack2. Qed.

Theorem safe1 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P1) (Machine.clit (pg_code P1)) (accumulate_pos P1) mem1.1 cap mem1.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r [m [Hran _]]]] := ran1.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] 0 ge1 P1 cf_term bool_term lam1 tab vals1 200 fuel 0 mem1.1 mem1.2
  σ1 r (cf_typed wfΣ) eq_refl _ link1 load1 _ _ code1 _ Hran).
- exact: compile_program_fast_ok.
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

Theorem safe2 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P2) (Machine.clit (pg_code P2)) (accumulate_pos P2) mem2.1 cap mem2.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r [m [Hran _]]]] := ran2.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] 0 ge2 P2 true_term bool_term lam2 tab vals2 200 fuel 0 mem2.1 mem2.2
  σ1 r (true_typed wfΣ) eq_refl _ link2 load2 _ _ code2 _ Hran).
- exact: compile_program_fast_ok.
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

End FourColor.

(** The two types with variables. The machine environments [env1] and [env2]
    hold the accumulators of the variables. *)
Module Types.
Import TypesApplicable.

Lemma code1 : code_check (pg_code P1) (pg_globals P1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma code2 : code_check (pg_code P2) (pg_globals P2) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Theorem safe1 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P1) (Machine.clit (pg_code P1)) (accumulate_pos P1) mem1.1 cap mem1.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check_open Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids ss [] M ge1 P1 Γ t1 (tSort s_types) lam1 tab vals1 200 fuel M env1
  mem1.1 mem1.2 fin1 _ (t1_typed wfΣ) eq_refl _ link1 fv1 _ load1 _ _ code1 _ ran1).
- exact: compile_program_fast_ok.
- by [].
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

Theorem safe2 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code P2) (Machine.clit (pg_code P2)) (accumulate_pos P2) mem2.1 cap mem2.2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check_open Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids ss [] M ge2 P2 Γ t2 (tSort s_types) lam2 tab vals2 200 fuel M env2
  mem2.1 mem2.2 fin2 _ (t2_typed wfΣ) eq_refl _ link2 fv2 _ load2 _ _ code2 _ ran2).
- exact: compile_program_fast_ok.
- by [].
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.

End Types.

(** The universe-polymorphic program: [val_test] and [4], [pA@{w}], and
    [pT@{w}] and [Type@{w}]. *)
Module Univ.
Import UnivApplicable.Univ.

Lemma safe_of t T lam vals mem fin : wf Σ -> rew_guard prim_rules -> Σ ;;; [] |- t : T ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    env0 = true ->
  mem_of lam vals = mem -> StaticSyn.wf_branches lam = true ->
  code_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  lit_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 fin (Model.st_accu fin) ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 cap mem.2.
Proof.
move=> wfΣ HRG Hty Hl Hld Hm Hb Hc Hlt Hran.
pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids ss us M (ge_of vals) (P_of lam vals) t T lam tab vals 200 fuel M mem.1 mem.2
  fin _ Hty eq_refl _ Hl Hld _ Hb Hc Hlt Hran).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac safe ty ran := move=> ? ?; apply: safe_of; (assumption || exact: ran || (apply: ty; assumption) || vm_eq).

Theorem safe_v : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_v vals_v)) (Machine.clit (pg_code (P_of lam_v vals_v))) (accumulate_pos (P_of lam_v vals_v)) mem_v.1 cap mem_v.2.
Proof. safe typed_v ran_v. Qed.

Theorem safe_4 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_4 vals_4)) (Machine.clit (pg_code (P_of lam_4 vals_4))) (accumulate_pos (P_of lam_4 vals_4)) mem_4.1 cap mem_4.2.
Proof. safe typed_4 ran_4. Qed.

Theorem safe_A : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_A vals_A)) (Machine.clit (pg_code (P_of lam_A vals_A))) (accumulate_pos (P_of lam_A vals_A)) mem_A.1 cap mem_A.2.
Proof. safe typed_A ran_A. Qed.

Theorem safe_T : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_T vals_T)) (Machine.clit (pg_code (P_of lam_T vals_T))) (accumulate_pos (P_of lam_T vals_T)) mem_T.1 cap mem_T.2.
Proof. safe typed_T ran_T. Qed.

Theorem safe_W : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_W vals_W)) (Machine.clit (pg_code (P_of lam_W vals_W))) (accumulate_pos (P_of lam_W vals_W)) mem_W.1 cap mem_W.2.
Proof. safe typed_W ran_W. Qed.

End Univ.

(** The program with universe-polymorphic inductive types: the eight
    programs of PolyIndApplicable.v, those of the negative tests
    included. *)
Module PolyInd.
Import PolyIndApplicable.PolyInd.

Lemma safe_of t T lam vals mem fin : wf Σ -> rew_guard prim_rules -> Σ ;;; [] |- t : T ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    env0 = true ->
  mem_of lam vals = mem -> StaticSyn.wf_branches lam = true ->
  code_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  lit_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 fin (Model.st_accu fin) ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 cap mem.2.
Proof.
move=> wfΣ HRG Hty Hl Hld Hm Hb Hc Hlt Hran.
pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids ss us M (ge_of vals) (P_of lam vals) t T lam tab vals 200 fuel M mem.1 mem.2
  fin _ Hty eq_refl _ Hl Hld _ Hb Hc Hlt Hran).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac safe ty ran := move=> ? ?; apply: safe_of; (assumption || exact: ran || (apply: ty; assumption) || vm_eq).

Theorem safe_v : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_v vals_v)) (Machine.clit (pg_code (P_of lam_v vals_v))) (accumulate_pos (P_of lam_v vals_v)) mem_v.1 cap mem_v.2.
Proof. safe typed_v ran_v. Qed.

Theorem safe_2 : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_2 vals_2)) (Machine.clit (pg_code (P_of lam_2 vals_2))) (accumulate_pos (P_of lam_2 vals_2)) mem_2.1 cap mem_2.2.
Proof. safe typed_2 ran_2. Qed.

Theorem safe_I : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_I vals_I)) (Machine.clit (pg_code (P_of lam_I vals_I))) (accumulate_pos (P_of lam_I vals_I)) mem_I.1 cap mem_I.2.
Proof. safe typed_I ran_I. Qed.

Theorem safe_I' : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_I' vals_I')) (Machine.clit (pg_code (P_of lam_I' vals_I'))) (accumulate_pos (P_of lam_I' vals_I')) mem_I'.1 cap mem_I'.2.
Proof. safe typed_I' ran_I'. Qed.

Theorem safe_S : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_S vals_S)) (Machine.clit (pg_code (P_of lam_S vals_S))) (accumulate_pos (P_of lam_S vals_S)) mem_S.1 cap mem_S.2.
Proof. safe typed_S ran_S. Qed.

Theorem safe_PL : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_PL vals_PL)) (Machine.clit (pg_code (P_of lam_PL vals_PL))) (accumulate_pos (P_of lam_PL vals_PL)) mem_PL.1 cap mem_PL.2.
Proof. safe typed_PL ran_PL. Qed.

Theorem safe_fI : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_fI vals_fI)) (Machine.clit (pg_code (P_of lam_fI vals_fI))) (accumulate_pos (P_of lam_fI vals_fI)) mem_fI.1 cap mem_fI.2.
Proof. safe typed_fI ran_fI. Qed.

Theorem safe_fPL : wf Σ -> rew_guard prim_rules ->
  forall cap, 256 <= cap -> vm_safe_pa (pg_code (P_of lam_fPL vals_fPL)) (Machine.clit (pg_code (P_of lam_fPL vals_fPL))) (accumulate_pos (P_of lam_fPL vals_fPL)) mem_fPL.1 cap mem_fPL.2.
Proof. safe typed_fPL ran_fPL. Qed.

End PolyInd.
