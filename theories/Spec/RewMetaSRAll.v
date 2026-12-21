(** * Subject reduction for the extended system

    [rew_sr_proof]: subject reduction of the extended reduction
    ([RewMeta.rew_sr R]) for any rule set [R] with [rew_meta R] (the
    rule conditions and the guard axioms of [RewMeta.rew_guard]) whose
    rules preserve types ([rew_rules_typed R]). It assembles the cases
    of [RewMetaSR.sr_residue], proved in RewMetaSRMisc.v (arrays,
    cofixpoint unfolding), RewMetaSRCase.v (branches, return clause),
    RewMetaSRCaseParams.v (parameters), RewMetaSRFix.v (fixpoints),
    RewMetaSRProj.v (projections) and RewMetaSRIota.v (iota), and
    concludes with [RewMetaSR.rew_sr_of_residue]. The guard axioms used
    are the fields [rg_guard_context_cumulativity] and [rg_guard_red1x]
    of [rew_guard] (and [rg_guard_inst], through RewMetaProved.v).

    [rew_sr_goal_proof]: the same, as the goal [RewMeta.rew_sr_goal].
    [prim_rew_sr]: the instance for the integer rules, whose type
    preservation is [RewMetaProved.prim_rules_typed]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
(* RewMetaSRIota.v loads [PCUICExpandLetsCorrectness], which redeclares
   hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved RewMetaSR
  RewMetaSRMisc RewMetaSRCase RewMetaSRCaseParams RewMetaSRFix RewMetaSRProj RewMetaSRIota.
Set Warnings "already-declared-rewrite-hint-db".

Set Default Goal Selector "!".

Section All.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R).

Let HG : guard_context_cumulativity_x := rg_guard_context_cumulativity (rm_guard MB).
Let HGR : guard_red1x := rg_guard_red1x (rm_guard MB).

(** All the cases of subject reduction. *)
Lemma sr_residue_proof (Σ : global_env_ext) (wfΣ : wf Σ) (HE : rew_env Σ) : sr_residue Σ.
Proof.
constructor.
- exact: sr_iota_x MB Σ wfΣ HE.
- exact: sr_fix_proof MB Σ wfΣ HE.
- by apply: (sr_cofix_case MB).
- by apply: (sr_cofix_proj MB).
- by apply: (sr_proj_x MB).
- exact: sr_case_params_x MB HG Σ wfΣ HE.
- by apply: (sr_case_return_x MB).
- by apply: (sr_case_brs_x MB).
- by apply: (sr_proj_red_x MB).
- by apply: (sr_fix_ty_proof MB).
- by apply: (sr_fix_body_proof MB).
- by apply: (sr_cofix_ty_proof MB).
- by apply: (sr_cofix_body_proof MB).
- by apply: (sr_array_val MB).
- by apply: (sr_array_def MB).
- by apply: (sr_array_type MB).
Qed.

(** Subject reduction. *)
Theorem rew_sr_proof : rew_sr R.
Proof. exact: rew_sr_of_residue MB HTy HG sr_residue_proof. Qed.

End All.

(** The goal [RewMeta.rew_sr_goal]. *)
Theorem rew_sr_goal_proof `{R : rew_rules} {cf : checker_flags} : @rew_sr_goal R cf.
Proof. by move=> HR HTy HG; exact: rew_sr_proof {| rm_ok := HR; rm_guard := HG |} HTy. Qed.

(** Subject reduction for the integer rules. *)
Theorem prim_rew_sr `{PT : prim_table} {cf : checker_flags} (MB : rew_meta prim_rules) :
  rew_sr prim_rules.
Proof. exact: rew_sr_proof MB (prim_rules_typed MB). Qed.
