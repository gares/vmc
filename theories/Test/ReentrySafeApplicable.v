(** * The precondition of the C loop at the re-entries of real comparisons

    [VmSafeConv.vm_conv_safe_check] and [vm_conv_safe_check_open] applied
    to the comparisons of TopApplicable.v ([Fix]: two fixpoints compared
    under their binders, so that the test applies their closures to fresh
    variables, runs the branches of the stuck matches on these variables
    and the fragments [MAKEACCU]) and of TypesApplicable.v ([Types]: two
    products in a context, whose codomains are closures applied to fresh
    variables, with the stuck fixpoints of [n + 2]) and of
    PolyIndApplicable.v ([PolyInd]: the accumulator [plist@{w}] against
    the closure [PL@{Set w}], compared by η). Every re-entry of the
    test starts from a state satisfying the precondition of the C loop
    ([conv3_with run3_safe]). The checks [reentry_check] are those of
    ReentryCheck.v for [Fix], computed here for the others; the checks of
    the array literals ([lit_check], [reentry_lit_check]) are computed
    here; the atom tables are the
    [M = 40] entries that the loader lays out. Two hypotheses are left, as
    in SafeApplicable.v: [wf Σ] and [rew_guard prim_rules]. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Compile Require Import Emit FastEmit Bytegen Static.
From VMC.Refine Require Import ProgCheck ConvL3.
From VMC.Main Require Import ConvL3Read ConvL3Pre VmSafeConv.
From VMC.Main Require Import Top VmCheck.
From VMC.Machine Require Values.
From VMC.Test Require TopApplicable TypesApplicable PolyIndApplicable SafeApplicable ReentryCheck.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Spec Require Import PrimRed RewRules RewPrim RewMeta.
From VMC.Spec Require Import RewMetaSRAll.
Set Warnings "already-declared-rewrite-hint-db".

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.
Local Open Scope nat_scope.

Module Fix.
Import TopApplicable.Fix.

Theorem reentries_safe : wf Σ -> rew_guard prim_rules ->
  conv3_with run3_safe (compare_sort Σ) (dec cs ids [] []) (rs_side ge1 R1) (rs_side ge2 R2) Conv 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_conv_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] Conv
  M ge1 P1 f_term fun_type lam1 tab vals1 200 fuel M 40 mem1.1 mem1.2 fin1 (Model.st_accu fin1)
  M ge2 P2 g_term fun_type lam2 tab vals2 200 fuel M 40 mem2.1 mem2.2 fin2 (Model.st_accu fin2)
  (f_typed wfΣ) (g_typed wfΣ) eq_refl _ eq_refl _ link1 link2 load1 load2 _ _ _ _
  SafeApplicable.Fix.code1 SafeApplicable.Fix.code2 ReentryCheck.Fix.reentry1 ReentryCheck.Fix.reentry2 _ _ _ _
  (le_n _) (le_n _) ran1 ran2 converted).
- exact: compile_program_fast_ok.
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.
End Fix.

Module Types.
Import TypesApplicable.

Lemma na1 : ge_makeaccu ge1 = 40.
Proof. by []. Qed.

Lemma reentry1 : reentry_check (pg_code P1) (image_bounds ge1 lam1) (makeaccu_bounds P1) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma na2 : ge_makeaccu ge2 = 40.
Proof. by []. Qed.

Lemma reentry2 : reentry_check (pg_code P2) (image_bounds ge2 lam2) (makeaccu_bounds P2) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Theorem reentries_safe : wf Σ -> rew_guard prim_rules ->
  conv3_with run3_safe (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) Cumul #|Γ|
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_conv_safe_check_open Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB)
  (SR := prim_rew_sr MB) cs ids ss [] Cumul Γ
  M ge1 P1 t1 (tSort s_types) lam1 tab vals1 200 fuel M 40 env1 mem1.1 mem1.2 fin1 (Model.st_accu fin1)
  M ge2 P2 t2 (tSort s_types) lam2 tab vals2 200 fuel M 40 env2 mem2.1 mem2.2 fin2 (Model.st_accu fin2)
  (t1_typed wfΣ) (t2_typed wfΣ) eq_refl _ eq_refl _ link1 link2 fv1 fv2 _ _ load1 load2 _ _ _ _
  SafeApplicable.Types.code1 SafeApplicable.Types.code2 reentry1 reentry2 _ _ _ _
  (le_n _) (le_n _) ran1 ran2 converted).
- exact: compile_program_fast_ok.
- exact: compile_program_fast_ok.
- by [].
- by [].
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
Qed.
End Types.

(** [plist@{w}] against [PL@{Set w}], an accumulator against a closure:
    the test applies both to a fresh variable (η). *)
Module PolyInd.
Import PolyIndApplicable.PolyInd.

Lemma reentry_fI : reentry_check (pg_code (P_of lam_fI vals_fI)) (image_bounds (ge_of vals_fI) lam_fI)
  (makeaccu_bounds (P_of lam_fI vals_fI)) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma reentry_fPL :
  reentry_check (pg_code (P_of lam_fPL vals_fPL)) (image_bounds (ge_of vals_fPL) lam_fPL)
    (makeaccu_bounds (P_of lam_fPL vals_fPL)) 40 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Theorem partial_reentries_safe : wf Σ -> rew_guard prim_rules ->
  conv3_with run3_safe (compare_sort Σ) D (rs_side (ge_of vals_fI) (R_of lam_fI vals_fI mem_fI))
    (rs_side (ge_of vals_fPL) (R_of lam_fPL vals_fPL mem_fPL)) Conv 0
    (Model.st_heap fin_fI) (Model.st_accu fin_fI) (Model.st_heap fin_fPL) (Model.st_accu fin_fPL).
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_conv_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids ss us Conv
  M (ge_of vals_fI) (P_of lam_fI vals_fI) t_fI f_T lam_fI tab vals_fI 200 fuel M 40 mem_fI.1 mem_fI.2
  fin_fI (Model.st_accu fin_fI)
  M (ge_of vals_fPL) (P_of lam_fPL vals_fPL) t_fPL f_T lam_fPL tab vals_fPL 200 fuel M 40 mem_fPL.1 mem_fPL.2
  fin_fPL (Model.st_accu fin_fPL)
  (typed_fI wfΣ) (typed_fPL wfΣ) eq_refl _ eq_refl _ _ _ _ _ _ _ _ _ _ _ reentry_fI reentry_fPL _ _ _ _
  (le_n _) (le_n _) ran_fI ran_fPL (converted _ _ _ _ _ _ _ _ _ test_partial)).
all: first [exact: compile_program_fast_ok | vm_eq].
Qed.
End PolyInd.
