(** * Inversion of conversion with eta, for the integers

    The instance of [RewMeta.eta_inv_x] for the integer rules
    ([RewPrim.prim_rules]), stated with the relations of PrimRed.v
    ([=ηp], [⇝p*]) and the extended typing ([typing_x]), in the shape of
    [EtaInv.eta_inv] (the form the VM invariant uses, VmInv.v):

    - [ctx_etap]: contexts up to [=ηp] (as [EtaInv.ctx_eta] up to [=η]);
    - [eta_headsp]: type heads up to [=ηp] (as [EtaInv.eta_heads]);
    - [eta_inv_p]: the two inversions [eip_prod], [eip_heads] (as [EtaInv.eta_inv]: [typing_x], [=ηp], [⇝p*]);
    - [eta_inv_x_p]: [eta_inv_x] for [prim_rules] implies [eta_inv_p]
      (the relations of PrimRed.v are those of RewRules.v for
      [prim_rules], RewPrim.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICRedTypeIrrelevance.
From VMC.Spec Require Import ConvEta EtaInv PrimRed RewRules RewTyping RewPrim RewMeta.

Set Default Goal Selector "!".

Section Hyps.
Context `{PT : prim_table} {cf : checker_flags} (Σ : global_env_ext).

(** ** Contexts up to [=ηp] *)

Definition ctx_etap_decl (Δ Δ' : context) (d d' : context_decl) : Type :=
  (decl_body d = decl_body d') × (Σ ;;; Δ |- decl_type d =ηp decl_type d').

Definition ctx_etap (Γ Γ' : context) : Prop := ∥ All2_fold ctx_etap_decl Γ Γ' ∥.

Lemma ctx_etap_refl Γ : ctx_etap Γ Γ.
Proof.
  constructor; elim: Γ => [|d Γ IH]; constructor => //.
  by split => //; exact: convSpecηp_refl.
Qed.

Lemma ctx_etap_cons Γ Γ' d d' :
  ctx_etap Γ Γ' -> decl_body d = decl_body d' -> Σ ;;; Γ |- decl_type d =ηp decl_type d' ->
  ctx_etap (Γ ,, d) (Γ' ,, d').
Proof. by move=> [H] Eb Ht; constructor; constructor. Qed.

Lemma ctx_etap_pres Γ Γ' : ctx_etap Γ Γ' -> ∥ All2_fold (fun _ _ => pres_let_bodies) Γ Γ' ∥.
Proof.
  move=> [H]; constructor; elim: H => [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies Eb; case: (decl_body d').
Qed.

Lemma ctx_etap_length Γ Γ' : ctx_etap Γ Γ' -> #|Γ'| = #|Γ|.
Proof. by move=> [H]; rw (All2_fold_length H). Qed.

(** Contexts up to [=η] are contexts up to [=ηp]. *)
Lemma ctx_eta_ctx_etap Γ Γ' : ctx_eta Σ Γ Γ' -> ctx_etap Γ Γ'.
Proof.
  move=> [H]; constructor; apply: (All2_fold_impl H) => Δ Δ' d d' [Eb Ht].
  by split => //; exact: convSpecη_convSpecηp.
Qed.

Lemma ctx_etap_ctx_eta_x Γ Γ' : ctx_etap Γ Γ' -> @ctx_eta_x prim_rules _ Σ Γ Γ'.
Proof.
  move=> [H]; constructor; apply: (All2_fold_impl H) => Δ Δ' d d' [Eb Ht].
  by split => //; exact: convSpecηp_convSpecηx.
Qed.

(** ** Type heads up to [=ηp] *)

Inductive eta_headsp (Γ : context) : term -> term -> Prop :=
| ehp_prod na1 A1 B1 na2 A2 B2 :
    ∥ Σ ;;; Γ |- A1 =ηp A2 ∥ -> ∥ Σ ;;; Γ ,, vass na1 A1 |- B1 =ηp B2 ∥ ->
    eta_headsp Γ (tProd na1 A1 B1) (tProd na2 A2 B2)
| ehp_ind i u1 u2 args1 args2 :
    ind_inst_rel Σ i u1 u2 ->
    Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηp a2 ∥) args1 args2 ->
    eta_headsp Γ (mkApps (tInd i u1) args1) (mkApps (tInd i u2) args2)
| ehp_prim k u1 u2 args1 args2 :
    prim_type_const Σ k ->
    cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
    Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηp a2 ∥) args1 args2 ->
    eta_headsp Γ (mkApps (tConst k u1) args1) (mkApps (tConst k u2) args2).

Lemma eta_heads_x_p Γ h1 h2 : @eta_heads_x prim_rules _ Σ Γ h1 h2 -> eta_headsp Γ h1 h2.
Proof.
  have Hargs : forall l1 l2, Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηx a2 ∥) l1 l2 ->
      Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηp a2 ∥) l1 l2.
  { move=> l1 l2; elim=> [|a1 a2 l1' l2' [Ha] _ IH]; constructor => //.
    by constructor; exact: convSpecηx_convSpecηp. }
  case=> [na1 A1 B1 na2 A2 B2 [HA] [HB]|i u1 u2 args1 args2 Hu H|k u1 u2 args1 args2 Hk Hu H].
  - by apply: ehp_prod; constructor; exact: convSpecηx_convSpecηp.
  - by apply: ehp_ind => //; exact: Hargs.
  - by apply: ehp_prim => //; exact: Hargs.
Qed.

(** ** The hypotheses, for [=ηp] *)

Record eta_inv_p : Prop := {
  eip_prod Γ Γ2 T1 T2 s1 s2 :
    ctx_etap Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηp T2 ->
    (exists na1 A1 B1, ∥ Σ ;;; Γ |- T1 ⇝p* tProd na1 A1 B1 ∥) <->
    (exists na2 A2 B2, ∥ Σ ;;; Γ2 |- T2 ⇝p* tProd na2 A2 B2 ∥);
  eip_heads Γ Γ2 T1 T2 s1 s2 h1 h2 :
    ctx_etap Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηp T2 -> Σ ;;; Γ |- T1 ⇝p* h1 -> Σ ;;; Γ2 |- T2 ⇝p* h2 ->
    type_head Σ h1 -> type_head Σ h2 -> eta_headsp Γ h1 h2 }.

Lemma eta_inv_x_p : @eta_inv_x prim_rules _ Σ -> eta_inv_p.
Proof.
  move=> H; split.
  - move=> Γ Γ2 T1 T2 s1 s2 Hc H1 H2 HT.
    have := @eix_prod prim_rules cf Σ H _ _ _ _ _ _ (ctx_etap_ctx_eta_x _ _ Hc) H1 H2 (convSpecηp_convSpecηx _ _ _ _ HT).
    move=> [I1 I2]; split.
    + move=> [na [A [B [r]]]]; have [na' [A' [B' [r']]]] := I1 (ex_intro _ na (ex_intro _ A
        (ex_intro _ B (sq (redp_redx _ _ _ _ r))))).
      by exists na', A', B'; constructor; exact: redx_redp.
    + move=> [na [A [B [r]]]]; have [na' [A' [B' [r']]]] := I2 (ex_intro _ na (ex_intro _ A
        (ex_intro _ B (sq (redp_redx _ _ _ _ r))))).
      by exists na', A', B'; constructor; exact: redx_redp.
  - move=> Γ Γ2 T1 T2 s1 s2 h1 h2 Hc H1 H2 HT r1 r2 th1 th2.
    apply: eta_heads_x_p.
    exact: (@eix_heads prim_rules cf Σ H _ _ _ _ _ _ _ _ (ctx_etap_ctx_eta_x _ _ Hc) H1 H2 (convSpecηp_convSpecηx _ _ _ _ HT)
      (redp_redx _ _ _ _ r1) (redp_redx _ _ _ _ r2) th1 th2).
Qed.

End Hyps.
