(** * Eta: the proof of [RewMeta.eta_inv_x]

    [eta_inv_x_proof] combines the two fields proved in EtaInvProof.v;
    [eta_inv_x_prim] instantiates it with the integer rules.

    ** The argument

    For two typed types [T1 =ηx T2]:
    - (J1, [convηx_ejoin_proof], EtaJoin.v) their domain erasures have a common reduct, up
      to universes, in the erased system [xes] (extended reduction with
      the auxiliary rules, then erasure; and eta). By induction on [=ηx];
      transitivity by confluence of [xes] on erased terms ([xes_confluent_proof], EtaCR.v)
      and the simulation of [xes] by equality up to universes
      ([xes_eq_term_proof], EtaDomEq.v). Confluence is Hindley–Rosen: the extended steps
      with auxiliary rules are confluent (from
      [RewConfluence.redx_confluent]), eta is ([etas_confluent_proof], EtaConfl.v), and they
      commute ([xer1_peta_proof], EtaCommute.v), all on erased terms, where Nederpelt's pair
      closes exactly.
    - (J2, [ejoin_convηx_proof], EtaJoinBack.v) conversely, [ejoin] gives back [=ηx]: erased
      domains and annotations are recovered by eta-expansion, beta and
      [convη_rel].
    - (P, [postpone_prod_gen_proof], EtaPostponeGenFinal.v) a typed type whose erasure
      reduces in [xes] to a product reduces to a product by the extended
      reduction: eta is postponed after the other steps, on virtual
      reducts of the type (EtaPostponeGen.v: an auxiliary rule step opens
      a region [λy. r̃]), which needs typing (no lambda at a principal
      position: [EtaPostponeGenSafe.vr_safe_all_proof]).
    - [eix_heads_proof] (EtaInvProof.v): J1 on the two heads; the heads of an erased head keep
      their shape ([re_prim_type] for the primitive types, whose
      constants have no body by [prim_consts_wf]); J2 on the components.
      [eix_prod_proof]: J1, then P. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import ConvEta EtaInv PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved
     EtaDefs EtaBasic EtaRulesPrim EtaInvProof.
Import ListNotations.

Set Default Goal Selector "!".

Section Final.
Context `{R : rew_rules} {cf : checker_flags}.

(** [RewMeta.eta_inv_x], for every rule set with the conditions of the
    development ([rew_meta]: [rew_rules_ok] and the guard axioms; type
    preservation [rew_rules_typed]) and the condition on left-hand sides
    [rew_rules_eta], in an environment whose declared primitive types are
    axioms ([prim_consts_wf]). *)
Theorem eta_inv_x_proof (MB : rew_meta R) (HT : rew_rules_typed R) (HE : rew_rules_eta R)
    (Σ : global_env_ext) {wfΣ : wf Σ} :
  rew_env Σ -> prim_consts_wf Σ -> eta_inv_x Σ.
Proof.
  move=> hE hP; split.
  - exact: (eix_prod_proof MB HT HE Σ hE).
  - exact: (eix_heads_proof MB HT HE Σ hE hP).
Qed.

End Final.

(** The integer rules. *)
Corollary eta_inv_x_prim `{PT : prim_table} {cf : checker_flags} (MB : rew_meta prim_rules)
    (Σ : global_env_ext) {wfΣ : wf Σ} :
  prim_table_wf Σ -> prim_consts_wf Σ -> @eta_inv_x prim_rules cf Σ.
Proof.
  move=> hT hP.
  exact: (eta_inv_x_proof MB (prim_rules_typed MB) rew_rules_eta_prim Σ (prim_env hT) hP).
Qed.
