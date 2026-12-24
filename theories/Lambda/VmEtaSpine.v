(** * Types of spine-convertible terms, [em_frame_app] from [eta_inv]

    [spine_types]: two terms with the same rigid head under pairwise
    convertible frames ([Conv.spine_conv]), typed in [Γ] and in [Γ2]
    ([ctx_eta Γ Γ2]), have types [U1 ≤ T1], [U2 ≤ T2] with [U1 =η U2].
    By induction on [spine_conv]: variables by [ctx_eta] and weakening
    ([convSpecη_lift0]); applications by [ei_heads] on the products the
    head types reduce to, the codomains instantiated by the beta trick
    ([conv_subst1]); matches by [ei_heads] on the applied inductive types
    of the scrutinees (eta-convertible indices) and the predicates
    [it_mkLambda_or_LetIn (inst_case_predicate_context p) (preturn p)]
    ([conv_ptm]): both are substitution instances [subst0 (rev pars) N] of
    one term, compared by the beta trick for several arguments
    ([conv_subst_args]), which also covers let-ins in the binder context;
    fixpoint and cofixpoint heads ([sc_fix], [sc_cofix]: blocks whose types the VM has compared) by
    [inversion_Fix], the type of the function being its declared type.

    [em_frame_app_of_inv] is the field [em_frame_app] of [VmInv.eta_meta].
    Both fields are stated on two frames of the same kind (the VM's
    [compare_stack] has checked it). For [em_frame_case],
    [em_frame_case_head] proves the inductive type, the parameters and the binder contexts. The rest of
    the field fails when the index context of the inductive type has a
    let-in whose body mentions a parameter: [R_vm] on the return types asks
    for a context with the let-bodies of [Γ ,,, inst_case_predicate_context p1]
    ([ctx_eta]), in which [preturn p2] may not be typable (its typing may
    need the let-bound index to unfold to the right-hand parameter, which
    is only eta-convertible to the left one).

    Typing is the extended one ([typing_x], PCUIC with the integer rules),
    conversion [=ηp]: MetaRocq's inversions, validity and type-head
    injectivity are the lemmas [rmb_*] of RewMetaProved.v (from
    [RewMeta.rew_meta]); a conversion [ws_cumul_pb_x] becomes [=ηp]
    through common reducts ([ws_conv_sq_lb]). The transitivity of
    [ws_cumul_pb_x] needs a middle term without existential variables
    ([rmb_ws_trans]): it is a type of a typed term, or a substitution
    instance of one ([RewEvar.noevar_subst]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICWellScopedCumulativity PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICContextConversion PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICAlpha PCUICSigmaCalculus PCUICPosition PCUICCasesContexts
  PCUICInductives PCUICClosed.
From VMC.Spec Require Import ConvEta ConvEtaWeak EtaInv RewRules RewEvar RewTyping RewTypingInv RewPrim RewMeta RewMetaProved
  EtaInvPrim.
From VMC.Lambda Require Import Translate Denote Conv VmInv VmEtaCtor.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".
From VMC.Spec Require Import PrimRed.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.
Section Spine.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (HPT : prim_table_wf Σ) {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

Local Abbreviation conv_sq := (conv_sq Σ).

(** ** Helpers on contexts and substitutions *)

(** One-position congruence under a context of binders. *)
Lemma convSpecη_it_mkLambda_body Γ Δ t u :
  Σ ;;; Γ ,,, Δ |- t =η u -> Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t =η it_mkLambda_or_LetIn Δ u.
Proof.
elim: Δ t u => [|d Δ IH] t u //= H.
apply: IH; case: d H => [na [b|] ty] H /=.
- exact: (convSpecη_fill _ _ (LetIn_in na b ty)).
- exact: convSpecη_Lambda_bd.
Qed.

Lemma convSpecηp_it_mkLambda_body Γ Δ t u :
  Σ ;;; Γ ,,, Δ |- t =ηp u -> Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t =ηp it_mkLambda_or_LetIn Δ u.
Proof.
elim: Δ t u => [|d Δ IH] t u //= H.
apply: IH; case: d H => [na [b|] ty] H /=.
- by apply: (convηp_ctx _ _ [LetIn_in na b ty]).
- by apply: (convηp_ctx _ _ [Lambda_bd na ty]).
Qed.

(** Substitution of eta-convertible terms, by the beta trick:
    [subst0 (rev s1) N] ←β* [mkApps (λ^n. N) s1] =η [mkApps (λ^n. N) s2] →β*
    [subst0 (rev s2) N]. *)
Lemma conv_subst_args Γ s1 s2 N :
  is_closed_context Γ -> Forall2 (conv_sq Γ) s1 s2 ->
  forallb (is_open_term Γ) s1 -> forallb (is_open_term Γ) s2 ->
  is_open_term (Γ ,,, sprop_ctx #|s1|) N ->
  conv_sq Γ (subst0 (List.rev s1) N) (subst0 (List.rev s2) N).
Proof.
move=> HΓ H12 Ho1 Ho2 HN.
have Hl : #|s2| = #|s1| by elim: H12 => //= ? ? ? ? _ _ ->.
set L := it_mkLambda_or_LetIn (sprop_ctx #|s1|) N.
have HL : is_open_term Γ L.
{ rw /L on_free_vars_it_mkLambda_or_LetIn.
  move: (sprop_ctx_closed Γ #|s1| HΓ); rw on_free_vars_ctx_app => /andP [_ ->] /=.
  by move: HN; rw length_app shiftnP_add. }
have Hred : forall s, #|s| = #|s1| -> forallb (is_open_term Γ) s ->
    is_open_term Γ (mkApps L s) /\ ∥ red Σ Γ (mkApps L s) (subst0 (List.rev s) N) ∥.
{ move=> s Hs Hos; split; first by rw on_free_vars_mkApps HL.
  constructor.
  rw -(expand_lets_assumption_context (sprop_ctx #|s1|) N); first exact: sprop_ctx_assumption_context.
  apply: red_betas0 => //.
  - by rw sprop_ctx_assumptions.
  - by rw is_open_term_closed.
  - by rw is_closed_ctx_closed; exact: sprop_ctx_closed. }
have [Hop1 Hr1] := Hred s1 erefl Ho1.
have [Hop2 Hr2] := Hred s2 Hl Ho2.
case: Hr1 => Hr1; case: Hr2 => Hr2.
apply: (conv_trans _ _ _ (mkApps L s1)) => //.
{ by apply: conv_sym; apply: red_conv => //; constructor; exact: red_redp. }
apply: (conv_trans _ _ _ (mkApps L s2)) => //.
- by apply: mkApps_conv => //; exact: conv_refl.
- by apply: red_conv => //; constructor; exact: red_redp.
Qed.

(** Comparable terms are eta-convertible. *)
Lemma compare_conv Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  compare_term Σ (global_ext_constraints Σ) Conv t u -> conv_sq Γ t u.
Proof.
move=> HΓ Ht Hu H; constructor; apply: convηp_eta; apply: convη_spec.
apply: cumulAlgo_cumulSpec; exact: ws_cumul_pb_compare.
Qed.

(** Binder contexts equal up to names. *)
Lemma conv_alpha_it_mkLambda Γ Δ Δ' t :
  is_closed_context Γ -> is_open_term Γ (it_mkLambda_or_LetIn Δ t) ->
  is_open_term Γ (it_mkLambda_or_LetIn Δ' t) ->
  eq_context_upto_names Δ Δ' ->
  conv_sq Γ (it_mkLambda_or_LetIn Δ t) (it_mkLambda_or_LetIn Δ' t).
Proof.
move=> HΓ H1 H2 He; apply: compare_conv => //.
apply: eq_term_upto_univ_it_mkLambda_or_LetIn => //.
- by apply: PCUICConfluence.eq_context_upto_names_eq_context_upto; tc.
- by apply: eq_term_upto_univ_refl; tc.
Qed.

(** The instantiated binder context of a match, with eta-convertible
    parameters and binder contexts equal up to names, abstracting the same
    body: eta-convertible (let-ins included). *)
Lemma conv_inst_case_ctx Γ pars1 pars2 u ctx1 ctx2 r :
  is_closed_context Γ -> Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  eq_context_upto_names ctx1 ctx2 ->
  on_free_vars_ctx (closedP #|pars1| xpredT) ctx1 ->
  on_free_vars_ctx (closedP #|pars2| xpredT) ctx2 ->
  on_free_vars (shiftnP #|ctx1| (shiftnP #|Γ| xpred0)) r ->
  conv_sq Γ (it_mkLambda_or_LetIn (inst_case_context pars1 u ctx1) r)
            (it_mkLambda_or_LetIn (inst_case_context pars2 u ctx2) r).
Proof.
move=> HΓ H12 Ho1 Ho2 He Hc1 Hc2 Hr.
have Hl : #|pars2| = #|pars1| by elim: H12 => //= ? ? ? ? _ _ ->.
have Hlc : #|ctx2| = #|ctx1| by rw (All2_length He).
have Hopen : forall pars ctx, forallb (is_open_term Γ) pars ->
    on_free_vars_ctx (closedP #|pars| xpredT) ctx -> #|ctx| = #|ctx1| ->
    is_open_term Γ (it_mkLambda_or_LetIn (inst_case_context pars u ctx) r).
{ move=> pars ctx Hp Hc Hlen.
  rw on_free_vars_it_mkLambda_or_LetIn inst_case_context_length Hlen Hr andbT.
  exact: PCUICInstConv.on_free_vars_ctx_inst_case_context_nil. }
(* both sides are substitution instances of the same term [N] *)
set N := it_mkLambda_or_LetIn (subst_instance u ctx1) (lift #|pars1| #|ctx1| r).
have EN : forall pars, #|pars| = #|pars1| ->
    it_mkLambda_or_LetIn (inst_case_context pars u ctx1) r = subst0 (List.rev pars) N.
{ move=> pars Hp; rw /N subst_it_mkLambda_or_LetIn /inst_case_context; len.
  by rw simpl_subst_k // List.length_rev Hp. }
have Hc12 : on_free_vars_ctx (closedP #|pars2| xpredT) ctx1 by rw Hl.
apply: (conv_trans Σ Γ _ (it_mkLambda_or_LetIn (inst_case_context pars2 u ctx1) r) _ HΓ).
- exact: Hopen.
- rw (EN pars1 erefl) (EN pars2 Hl).
  apply: conv_subst_args => //.
  rw /N on_free_vars_it_mkLambda_or_LetIn on_free_vars_ctx_subst_instance; len.
  apply/andP; split.
  + apply: on_free_vars_ctx_impl Hc1 => i; rw /closedP /shiftnP.
    by case: (Nat.ltb_spec i #|pars1|) => //=; case: (Nat.ltb_spec i _) => //=; lia.
  + apply: on_free_vars_impl (on_free_vars_lift_impl _ #|pars1| #|ctx1| r Hr) => i.
    by rw /shiftnP; repeat case: (Nat.ltb_spec _ _) => //=; lia.
- (* the names of the binder contexts *)
  apply: conv_alpha_it_mkLambda => //; [exact: Hopen | exact: Hopen | ].
  rw /inst_case_context; apply: eq_context_upto_names_subst_context.
  exact: PCUICCasesContexts.alpha_eq_subst_instance.
Qed.

(** Spine-convertible terms are eta-convertible. *)
Lemma spine_conv_conv Γ c1 c2 :
  is_closed_context Γ -> is_open_term Γ c1 -> is_open_term Γ c2 ->
  spine_conv Σ Γ c1 c2 -> conv_sq Γ c1 c2.
Proof.
move=> HΓ + + H; elim: H => {c1 c2}.
- by move=> h _ _ _; exact: conv_refl.
- move=> c1 c2 a1 a2 _ IH [Ha] /= /andP [Hc1 Ha1] /andP [Hc2 Ha2].
  have [Hc] := IH Hc1 Hc2; constructor; apply: convSpecηp_App => //=.
  + by rw Hc1 Ha1.
  + by rw Hc2 Ha2.
- move=> ci1 ci2 [pars1 u1 ctx1 ret1] [pars2 u2 ctx2 ret2] c1 c2 brs1 brs2 Ei En _ IH /= Eu
    Hpars [Hctx] [Hret] Hbrs.
  move=> Ho1 Ho2.
  (* the relevance of the match, as [=η] allows ([relevance_Case]) *)
  have Ho2' : is_open_term Γ
      (tCase ci1 {| pparams := pars2; puinst := u2; pcontext := ctx2; preturn := ret2 |} c2 brs2)
    by exact: Ho2.
  apply: (conv_trans Σ Γ _ _ _ HΓ Ho2'); last first.
  { by constructor; apply: convηp_eta; apply: convη_rel; constructor. }
  set ci := ci1.
  move: Ho1 Ho2' => /= /and5P [Hp1 Hr1 Hx1 Hc1 Hb1] /and5P [Hp2 Hr2 Hx2 Hc2 Hb2].
  set p1 := {| pparams := pars1; puinst := u1; pcontext := ctx1; preturn := ret1 |}
    in Hret Hbrs *.
  have Hlp : #|pars2| = #|pars1| by elim: Hpars => //= ? ? ? ? _ _ ->.
  have Hlc : #|ctx2| = #|ctx1| by rw (All2_length Hctx).
  set Q := fun br : branch term =>
    test_context_k (fun k : nat => on_free_vars (closedP k xpredT)) #|pars1| (bcontext br) &&
    on_free_vars (shiftnP #|bcontext br| (shiftnP #|Γ| xpred0)) (bbody br).
  (* the intermediate branches: the binder contexts of [brs1], the bodies of [brs2] *)
  have [brs2' [[Hb12] [[Hb22] Hbo]]] : exists brs2',
    ∥ All2 (fun br br' => (bcontext br' = bcontext br) ×
       Σ ;;; Γ ,,, inst_case_branch_context p1 br |- bbody br =ηp bbody br') brs1 brs2' ∥ /\
    ∥ All2 (fun br' br2 => eq_context_upto_names (bcontext br') (bcontext br2) ×
       (bbody br' = bbody br2)) brs2' brs2 ∥ /\
    forallb Q brs2'.
  { rw Hlp in Hb2; move: Hb1 Hb2; rw -/Q.
    elim: Hbrs => [|br1 br2 l1 l2 [[He] [Hb]] _ IHb] /=.
    - by exists []; split; [|split]; constructor; constructor.
    - move=> /andP [Hq1 Hq1'] /andP [Hq2 Hq2'].
      have [l' [[H1] [[H2] H3]]] := IHb Hq1' Hq2'.
      exists ({| bcontext := bcontext br1; bbody := bbody br2 |} :: l'); split; [|split].
      + by constructor; constructor.
      + by constructor; constructor.
      + rw /= H3 andbT /Q /=.
        move: Hq1 Hq2; rw /Q => /andP [-> _] /andP [_]; by rw (All2_length He). }
  have [Hc] := IH Hc1 Hc2.
  have [Hpa] := Forall2_conv_All2 _ _ _ _ Hpars.
  (* the intermediate predicate: the binder context of [p1], the rest of [p2] *)
  set p2' := {| pparams := pars2; puinst := u1; pcontext := ctx1; preturn := ret2 |}.
  have Hmid : is_open_term Γ (tCase ci p2' c2 brs2').
  { by rw /p2' /=; rw Hp2 Hc2 Hlp Hx1 /= -Hlc Hr2 /=; exact: Hbo. }
  apply: (conv_trans Σ Γ _ (tCase ci p2' c2 brs2') _ HΓ Hmid).
  { by constructor; apply: convSpecηp_Case => //=; rw ?Hp1 ?Hr1 ?Hx1 ?Hc1 ?Hb1. }
  (* the names of the binder contexts *)
  constructor; apply: convηp_eta; apply: convη_spec; apply: cumul_Case.
  + (split; [|split; [|split]]) => /=.
    * by apply: All2_refl => ?; apply: cumul_Refl.
    * exact: Eu.
    * exact: Hctx.
    * exact: cumul_Refl.
  + exact: cumul_Refl.
  + rw /cumul_branches; apply: (All2_impl Hb22) => br' br2 [He Eb]; split => //.
    rw Eb; exact: cumul_Refl.
- (* fixpoints: convertible by hypothesis *)
  by move=> m1 m2 i _ Hc _ _.
- (* cofixpoints: convertible by hypothesis *)
  by move=> m1 m2 i _ Hc _ _.
- (* projections *)
  move=> p c1 c2 _ IH /= Hc1 Hc2.
  have [Hc] := IH Hc1 Hc2; constructor; exact: convSpecηp_Proj.
- (* polymorphic constants *)
  move=> kn u1 u2 Hu _ _.
  by constructor; apply: convηp_eta; apply: convη_spec; apply: cumul_Const.
- (* polymorphic inductive types *)
  move=> ind u1 u2 Hu _ _.
  constructor; apply: convηp_eta; apply: convη_spec.
  apply: (cumul_Ind _ _ _ _ _ _ [] []); last by constructor.
  by rw /cumul_Ind_univ /cmp_global_instance_gen; apply: cmp_instance_opt_variance.
- (* constructors of polymorphic inductive types *)
  move=> ind c u1 u2 Hu _ _.
  constructor; apply: convηp_eta; apply: convη_spec.
  apply: (cumul_Construct _ _ _ _ _ _ _ [] []); last by constructor.
  by rw /cumul_Construct_univ /cmp_global_instance_gen; apply: cmp_instance_opt_variance.
Qed.

(** [inversion_Case], keeping the typing at the type the rule gives. *)
Lemma inversion_Case_typed Γ ci p c brs T :
  Σ ;;; Γ |-x tCase ci p c brs : T ->
  ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
    let ptm := it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) in
    case_inversion_data_x Σ Γ ci p c brs mdecl idecl indices ×
    (Σ ;;; Γ |-x tCase ci p c brs : mkApps ptm (indices ++ [c])) ×
    ws_cumul_pb_x Cumul Σ Γ (mkApps ptm (indices ++ [c])) T.
Proof.
move=> h; rw /typing_x in h; dependent induction h.
- match goal with Hd : declared_inductive _ _ _ _ |- _ => exists mdecl, idecl, Hd, indices end.
  have Ht : Σ ;;; Γ |-x tCase ci p c brs : mkApps ptm (indices ++ [c]) by econstructor; eauto.
  (split; [|split]) => //.
  + remember c0 as c0'; remember c1 as c1'; destruct c0, c1.
    econstructor; eauto.
  + have [HΓ _ HT] := rmb_typing_closed MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
    by apply: wsx_compare => //; reflexivity.
- have [mdecl [idecl [d [indices [Hd [Ht Hc]]]]]] := IHh1.
  exists mdecl, idecl, d, indices; (split; [|split]) => //.
  refine (rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT h1 Hc _).
  exact: (rmb_cumul_ws_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT h1 h2 c).
Qed.

(** Beta trick for one argument: [B1{0:=a1}] ←β [(fun x : A => B1) a1]
    =η [(fun x : A => B2) a2] →β [B2{0:=a2}]. *)
Lemma conv_subst1 Γ na A B1 B2 a1 a2 :
  is_closed_context Γ -> is_open_term Γ A ->
  is_open_term (Γ ,, vass na A) B1 -> is_open_term (Γ ,, vass na A) B2 ->
  is_open_term Γ a1 -> is_open_term Γ a2 ->
  Σ ;;; Γ ,, vass na A |- B1 =ηp B2 -> conv_sq Γ a1 a2 ->
  conv_sq Γ (B1 {0 := a1}) (B2 {0 := a2}).
Proof.
move=> HΓ HA HB1 HB2 Ha1 Ha2 HB [Ha].
have Ho : forall B a, is_open_term (Γ ,, vass na A) B -> is_open_term Γ a ->
    is_open_term Γ (tApp (tLambda na A B) a).
{ by move=> B a HB' Ha'; rw /= HA Ha' andbT /=; move: HB'; rw /= shiftnP_add. }
have Hbeta : forall B a, conv_sq Γ (tApp (tLambda na A B) a) (B {0 := a}).
{ by move=> B a; constructor; apply: red1p_convSpecηp; apply: red1p_red1; apply: red_beta. }
apply: (conv_trans Σ Γ _ (tApp (tLambda na A B1) a1) _ HΓ (Ho _ _ HB1 Ha1)).
{ exact: conv_sym. }
apply: (conv_trans Σ Γ _ (tApp (tLambda na A B2) a2) _ HΓ (Ho _ _ HB2 Ha2)) => //.
constructor; apply: convSpecηp_App => //; [exact: Ho | exact: Ho | exact: convSpecηp_Lambda_bd].
Qed.

(** Variables: eta-convertible types in the prefix, lifted. *)
Lemma ctx_eta_nth Γ Γ2 n d1 d2 :
  All2_fold (ctx_etap_decl Σ) Γ Γ2 -> nth_error Γ n = Some d1 -> nth_error Γ2 n = Some d2 ->
  Σ ;;; skipn (S n) Γ |- decl_type d1 =ηp decl_type d2.
Proof.
move=> H; elim: H n => [|d d' Γ0 Γ0' _ IH [_ Ht]] [|n] //=.
- by move=> [<-] [<-].
- exact: IH.
Qed.

Lemma closed_ctx_nth Γ n d :
  is_closed_context Γ -> nth_error Γ n = Some d -> is_open_term (skipn (S n) Γ) (decl_type d).
Proof.
elim: Γ n => [|d' Γ IH] [|n] //=.
- move=> H [<-]; move: H; rw -/(snoc Γ d') on_free_vars_ctx_snoc => /andP [_].
  by case: d' => [na [b|] ty] /= /andP [].
- move=> H Hn; move: H; rw -/(snoc Γ d') on_free_vars_ctx_snoc => /andP [H _].
  exact: IH H Hn.
Qed.

(** Inversion of [eta_heads]. *)
Lemma eta_heads_prod Γ na1 A1 B1 h2 :
  eta_headsp Σ Γ (tProd na1 A1 B1) h2 ->
  exists na2 A2 B2, h2 = tProd na2 A2 B2 /\ ∥ Σ ;;; Γ |- A1 =ηp A2 ∥ /\
    ∥ Σ ;;; Γ ,, vass na1 A1 |- B1 =ηp B2 ∥.
Proof.
move E: (tProd na1 A1 B1) => h1 H; case: H E => [? ? ? na2 A2 B2 HA HB [-> -> ->]|i u1 u2 l1 l2 _ _|k u1 u2 l1 l2 _ _].
- by exists na2, A2, B2.
- by move/(f_equal decompose_app); rw decompose_app_mkApps.
- by case: l1 => [|? ?] //= /(f_equal isApp); rw isApp_mkApps.
Qed.

Lemma eta_heads_ind Γ i u1 l1 h2 :
  eta_headsp Σ Γ (mkApps (tInd i u1) l1) h2 ->
  exists u2 l2, h2 = mkApps (tInd i u2) l2 /\ Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηp a2 ∥) l1 l2 /\
    ind_inst_rel Σ i u1 u2.
Proof.
move E: (mkApps (tInd i u1) l1) => h1 H; case: H E => [? ? ? ? ? ? _ _|i' u1' u2' l1' l2' Hu Hl|? ? ? ? ? _ _].
- by move/(f_equal decompose_app); rw decompose_app_mkApps.
- by move=> /mkApps_eq_inj [//|//|[-> ->] ->]; exists u2', l2'.
- by move/(f_equal decompose_app); rw !decompose_app_mkApps.
Qed.

Lemma eta_heads_const Γ k u1 l1 h2 :
  eta_headsp Σ Γ (mkApps (tConst k u1) l1) h2 -> exists u2 l2, h2 = mkApps (tConst k u2) l2.
Proof.
move E: (mkApps (tConst k u1) l1) => h1 H; case: H E => [? ? ? ? ? ? _ _|? ? ? ? ? _ _|k' u1' u2' l1' l2' _ _].
- by case: l1 => [|? ?] //= /(f_equal isApp); rw isApp_mkApps.
- by move/(f_equal decompose_app); rw !decompose_app_mkApps.
- by move=> /mkApps_eq_inj [//|//|[-> _] _]; exists u2', l2'.
Qed.

(** Scoping of the parts of a match. *)
Lemma open_case_parts (Γ : context) ci p c brs :
  is_open_term Γ (tCase ci p c brs) ->
  [/\ forallb (is_open_term Γ) (pparams p),
      on_free_vars_ctx (closedP #|pparams p| xpredT) (pcontext p),
      on_free_vars (shiftnP #|pcontext p| (shiftnP #|Γ| xpred0)) (preturn p) &
      is_open_term Γ c].
Proof.
case: p => pars u ctx ret /= /and5P [Hp Hr Hx Hc _]; split => //.
by rw -test_context_k_closed_on_free_vars_ctx.
Qed.

Lemma open_inst_ptm (Γ : context) p r :
  forallb (is_open_term Γ) (pparams p) ->
  on_free_vars_ctx (closedP #|pparams p| xpredT) (pcontext p) ->
  on_free_vars (shiftnP #|pcontext p| (shiftnP #|Γ| xpred0)) r ->
  is_open_term Γ (it_mkLambda_or_LetIn (inst_case_predicate_context p) r).
Proof.
move=> Hp Hx Hr.
rw on_free_vars_it_mkLambda_or_LetIn /inst_case_predicate_context inst_case_context_length Hr andbT.
exact: PCUICInstConv.on_free_vars_ctx_inst_case_context_nil.
Qed.

(** The predicates of two matches with eta-convertible parameters and
    return types, binder contexts equal up to names. *)
(** [conv_inst_case_ctx] at two instances equal in the constraints: then
    the contexts [subst_instance u1 ctx2] and [subst_instance u2 ctx2] are
    equal up to universes ([eq_term_upto_univ_subst_instance],
    [compare_conv]). *)
(* INTERFACE: to prove *)
Lemma conv_inst_case_ctx_univ Γ pars1 pars2 u1 u2 ctx1 ctx2 r :
  is_closed_context Γ -> Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  eq_context_upto_names ctx1 ctx2 ->
  on_free_vars_ctx (closedP #|pars1| xpredT) ctx1 ->
  on_free_vars_ctx (closedP #|pars2| xpredT) ctx2 ->
  on_free_vars (shiftnP #|ctx1| (shiftnP #|Γ| xpred0)) r ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  conv_sq Γ (it_mkLambda_or_LetIn (inst_case_context pars1 u1 ctx1) r)
            (it_mkLambda_or_LetIn (inst_case_context pars2 u2 ctx2) r).
Proof using wfΣ.
move=> HΓ H12 Ho1 Ho2 He Hc1 Hc2 Hr Hu.
have Hlc : #|ctx2| = #|ctx1| by rw (All2_length He).
have Hopen u : is_open_term Γ (it_mkLambda_or_LetIn (inst_case_context pars2 u ctx2) r).
{ rw on_free_vars_it_mkLambda_or_LetIn inst_case_context_length Hlc Hr andbT.
  exact: PCUICInstConv.on_free_vars_ctx_inst_case_context_nil. }
apply: (conv_trans Σ Γ _ _ _ HΓ (Hopen u1)); first exact: conv_inst_case_ctx.
apply: compare_conv => //; apply: eq_term_upto_univ_it_mkLambda_or_LetIn.
- rw /inst_case_context; apply: eq_context_upto_subst_context.
  + by apply: PCUICConfluence.eq_context_upto_univ_subst_instance => //; tc.
  + by apply: All2_refl => ?; apply: eq_term_upto_univ_refl; tc.
- by apply: eq_term_upto_univ_refl; tc.
Qed.

Lemma conv_ptm Γ p1 p2 :
  is_closed_context Γ ->
  forallb (is_open_term Γ) (pparams p1) -> forallb (is_open_term Γ) (pparams p2) ->
  on_free_vars_ctx (closedP #|pparams p1| xpredT) (pcontext p1) ->
  on_free_vars_ctx (closedP #|pparams p2| xpredT) (pcontext p2) ->
  on_free_vars (shiftnP #|pcontext p1| (shiftnP #|Γ| xpred0)) (preturn p1) ->
  on_free_vars (shiftnP #|pcontext p2| (shiftnP #|Γ| xpred0)) (preturn p2) ->
  cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2) ->
  Forall2 (conv_sq Γ) (pparams p1) (pparams p2) ->
  eq_context_upto_names (pcontext p1) (pcontext p2) ->
  conv_sq (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
  conv_sq Γ (it_mkLambda_or_LetIn (inst_case_predicate_context p1) (preturn p1))
            (it_mkLambda_or_LetIn (inst_case_predicate_context p2) (preturn p2)).
Proof.
move=> HΓ Hp1 Hp2 Hx1 Hx2 Hr1 Hr2 Eu Hpars Hctx [Hret].
have Hlc : #|pcontext p2| = #|pcontext p1| by rw (All2_length Hctx).
apply: (conv_trans Σ Γ _ (it_mkLambda_or_LetIn (inst_case_predicate_context p1) (preturn p2)) _ HΓ).
- by apply: open_inst_ptm => //; rw -Hlc.
- by constructor; apply: convSpecηp_it_mkLambda_body.
- rw /inst_case_predicate_context.
  apply: conv_inst_case_ctx_univ => //; by rw -Hlc.
Qed.

(** ** The extended conversion of MetaRocq's typing, as [conv_sq] *)

(** A conversion in [Γ'], which has the let-bodies of [Γ], is an
    eta-conversion in [Γ]: common reducts ([rmb_ws_red]), moved to [Γ]
    ([rmb_context_pres_let_bodies_redx]). *)
Lemma ws_conv_sq_lb Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ' Γ -> is_closed_context Γ ->
  ws_cumul_pb_x Conv Σ Γ' t u -> conv_sq Γ t u.
Proof.
move=> Hlb HΓ H.
have Hl := All2_fold_length Hlb.
have [_ Ht Hu] := ws_x_open _ _ _ _ H.
have {}Ht := is_open_term_length Hl Ht.
have {}Hu := is_open_term_length Hl Hu.
have [v [v' [r1 r2 Hc]]] := rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H.
have r1' := redx_redp _ _ _ _ (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ Hlb r1).
have r2' := redx_redp _ _ _ _ (rmb_context_pres_let_bodies_redx MB Σ _ _ _ _ Hlb r2).
have Hv := @redp_open _ _ Σ wfΣ _ _ _ HΓ Ht r1'.
have Hv' := @redp_open _ _ Σ wfΣ _ _ _ HΓ Hu r2'.
apply: (conv_trans Σ Γ _ v _ HΓ Hv); first by apply: red_conv => //; constructor.
apply: (conv_trans Σ Γ _ v' _ HΓ Hv'); first exact: compare_conv.
by apply: conv_sym; apply: red_conv => //; constructor.
Qed.

Lemma ws_conv_sq Γ t u : ws_cumul_pb_x Conv Σ Γ t u -> conv_sq Γ t u.
Proof.
move=> H; have [HΓ _ _] := ws_x_open _ _ _ _ H.
exact: ws_conv_sq_lb (PCUICRedTypeIrrelevance.pres_let_bodies_ctx_refl Γ) HΓ H.
Qed.

(** [A ≡ A1 =η A2 ≡ A'], the last conversion in [Γ2]. *)
Lemma conv_chain Γ Γ2 A A1 A2 A' :
  All2_fold (fun _ _ => pres_let_bodies) Γ2 Γ -> is_closed_context Γ ->
  ws_cumul_pb_x Conv Σ Γ A1 A -> conv_sq Γ A1 A2 -> ws_cumul_pb_x Conv Σ Γ2 A2 A' -> conv_sq Γ A A'.
Proof.
move=> Hlb HΓ H1 H12 H2.
have Hl := All2_fold_length Hlb.
have [_ Ho1 _] := ws_x_open _ _ _ _ H1.
have [_ Ho2 _] := ws_x_open _ _ _ _ H2.
apply: (conv_trans Σ Γ _ A1 _ HΓ Ho1); first by apply: conv_sym; exact: ws_conv_sq.
apply: (conv_trans Σ Γ _ A2 _ HΓ (is_open_term_length Hl Ho2)) => //.
exact: ws_conv_sq_lb Hlb HΓ H2.
Qed.

(** Pointwise: [a ≡ b =η c ≡ d], the last conversion in [Γ2]. *)
Lemma chain_ws Γ Γ2 a b c d :
  All2_fold (fun _ _ => pres_let_bodies) Γ2 Γ -> is_closed_context Γ ->
  All2 (ws_cumul_pb_x Conv Σ Γ) b a -> Forall2 (fun x y => ∥ Σ ;;; Γ |- x =ηp y ∥) b c ->
  All2 (ws_cumul_pb_x Conv Σ Γ2) c d -> Forall2 (conv_sq Γ) a d.
Proof.
move=> Hlb HΓ Hba Hbc; elim: Hbc a d Hba => [|x y b' c' Hxy _ IH] a d Hba Hcd.
- case: a Hba => [|? ?] Hba; last by inversion Hba.
  by case: d Hcd => [|? ?] Hcd; [constructor | inversion Hcd].
- case: a Hba => [|z a'] Hba; first by inversion Hba.
  case: d Hcd => [|w d'] Hcd; first by inversion Hcd.
  have [Hxz Hba'] : ws_cumul_pb_x Conv Σ Γ x z * All2 (ws_cumul_pb_x Conv Σ Γ) b' a'
    by inversion Hba.
  have [Hyw Hcd'] : ws_cumul_pb_x Conv Σ Γ2 y w * All2 (ws_cumul_pb_x Conv Σ Γ2) c' d'
    by inversion Hcd.
  constructor; last exact: IH.
  by apply: (conv_chain _ _ _ x y _ Hlb HΓ Hxz _ Hyw); case: Hxy => h; constructor.
Qed.

(** Substitution in the extended cumulativity
    ([RewMetaProved.rmb_substitution_ws_cumul_vass], as
    [PCUICConversion.substitution_ws_cumul_pb_vass]). *)
Lemma ws_cumul_pb_x_subst_vass pb Γ na A B B' a :
  Σ ;;; Γ |-x a : A -> ws_cumul_pb_x pb Σ (Γ ,, vass na A) B B' ->
  ws_cumul_pb_x pb Σ Γ (B {0 := a}) (B' {0 := a}).
Proof. exact: (rmb_substitution_ws_cumul_vass MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ HPT). Qed.

Context (Hinv : eta_inv_p Σ).
(** Non-cumulative inductive types: the instances of the inductive types of
    related terms are equal in the constraints ([ind_types_inst]). *)
Context (Hnc : noncumul_inds Σ).

(** Two eta-convertible types of terms typed in [Γ] and [Γ2] reducing to
    type heads: [ei_heads]. *)
Lemma heads_of Γ Γ2 c1 c2 U1 U2 h1 h2 :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x c1 : U1 -> Σ ;;; Γ2 |-x c2 : U2 -> conv_sq Γ U1 U2 ->
  Σ ;;; Γ |- U1 ⇝p* h1 -> Σ ;;; Γ2 |- U2 ⇝p* h2 -> type_head Σ h1 -> type_head Σ h2 ->
  eta_headsp Σ Γ h1 h2.
Proof.
move=> Hc H1 H2 [HU] Hr1 Hr2 Ht1 Ht2.
have [_ [s1 [Hs1 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT H1.
have [_ [s2 [Hs2 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT H2.
exact: (@eip_heads _ _ Σ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HU Hr1 Hr2 Ht1 Ht2).
Qed.

(** Two terms of eta-convertible types below two applied inductive types
    [I@{u1}] and [I@{u2}]: [u1] and [u2] are equal in the constraints.
    Each type reduces to an applied [I] ([rmb_Ind_r_inv]) whose instance
    is equal to [ui] in the constraints ([cumul_Ind_univ] with the
    variance [AllEqual] of a non-cumulative inductive type,
    [cmp_global_instance_ind_inv]), and the two reducts are related by
    [eip_heads] ([ind_inst_rel]). *)
Lemma cumul_Ind_univ_noncumul pb i n u u' :
  cumul_Ind_univ Σ pb i n u u' -> cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
rw /cumul_Ind_univ /cmp_global_instance_gen /global_variance_gen.
case E: lookup_inductive_gen => [[mdecl idecl]|] //.
have Hd : declared_inductive Σ.1 i mdecl idecl
  by exact: declared_inductive_from_gen (lookup_inductive_declared_gen E).
rw (Hnc _ _ _ Hd).
by case: destArity => [[? ?]|] //; case: (_ <=? _).
Qed.

(* INTERFACE: to prove *)
Lemma ind_types_inst Γ Γ2 c1 c2 U1 U2 i u1 u2 args1 args2 :
  ctx_etap Σ Γ Γ2 -> Σ ;;; Γ |-x c1 : U1 -> Σ ;;; Γ2 |-x c2 : U2 -> conv_sq Γ U1 U2 ->
  ∥ ws_cumul_pb_x Cumul Σ Γ U1 (mkApps (tInd i u1) args1) ∥ ->
  ∥ ws_cumul_pb_x Cumul Σ Γ2 U2 (mkApps (tInd i u2) args2) ∥ ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2.
Proof.
move=> Hc H1 H2 HU [HC1] [HC2].
have [ui1 [l1 [Hr1 Hu1 _]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
have [ui2 [l2 [Hr2 Hu2 _]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
have [ui2' [l2' [E [_ Hi]]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc H1 H2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
      (th_ind Σ _ _ _) (th_ind Σ _ _ _)).
move: E => /mkApps_eq_inj [//|//|[Eu] _]; subst ui2'.
(* [I] is declared: [I@{ui1} l1] is a reduct of a type *)
have [_ [s1 [Hs1 _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT H1.
have Ht := rsr_subject_reduction SR Σ wfΣ _ _ _ _ HPT Hs1 Hr1.
have [A [HA _]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [mdecl [idecl [_ Hd _ _]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HA.
have {}Hi := Hi _ _ Hd (Hnc _ _ _ Hd).
have {}Hu1 := cumul_Ind_univ_noncumul _ _ _ _ _ Hu1.
have {}Hu2 := cumul_Ind_univ_noncumul _ _ _ _ _ Hu2.
by etransitivity; [symmetry; exact: Hu1|etransitivity; [exact: Hi|exact: Hu2]].
Qed.

(** Substitution in a term instantiated with two instances equal in the
    constraints ([eq_term_upto_univ_subst_instance], [compare_conv]). *)
(* INTERFACE: to prove *)
Lemma conv_subst_instance Γ s N u1 u2 :
  is_closed_context Γ -> forallb (is_open_term Γ) s -> closedn #|s| N ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  conv_sq Γ (subst0 s N@[u1]) (subst0 s N@[u2]).
Proof using wfΣ.
move=> HΓ Hs HN Hu.
have Ho u : is_open_term Γ (subst0 s N@[u]).
{ apply: PCUICOnFreeVars.on_free_vars_subst => //.
  apply: closedn_on_free_vars; by rw closedn_subst_instance. }
apply: compare_conv => //; apply: eq_term_upto_univ_substs.
- by apply: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance => //; tc.
- by apply: All2_refl => ?; apply: eq_term_upto_univ_refl; tc.
Qed.

(** The types of a constructor at two instances equal in the constraints
    ([type_of_constructor]: the instance is also that of the inductive
    types [inds] substituted in the constructor's type). *)
(* INTERFACE: to prove *)
Lemma conv_type_of_constructor_inst Γ mdecl cdecl i k u1 u2 :
  is_closed_context Γ ->
  is_open_term Γ (type_of_constructor mdecl cdecl (i, k) u1) ->
  is_open_term Γ (type_of_constructor mdecl cdecl (i, k) u2) ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  conv_sq Γ (type_of_constructor mdecl cdecl (i, k) u1) (type_of_constructor mdecl cdecl (i, k) u2).
Proof using wfΣ.
move=> HΓ H1 H2 Hu; apply: compare_conv => //.
rw /type_of_constructor; apply: eq_term_upto_univ_substs.
- by apply: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance => //; tc.
- rw /inds; elim: #|ind_bodies mdecl| => [|n IH] /=; constructor => //.
  constructor; rw /cmp_global_instance_gen; exact: cmp_instance_opt_variance.
Qed.

(** ** Spine-convertible terms have eta-convertible types *)

Lemma spine_types Γ Γ2 c1 c2 T1 T2 :
  ctx_etap Σ Γ Γ2 -> spine_conv Σ Γ c1 c2 ->
  Σ ;;; Γ |-x c1 : T1 -> Σ ;;; Γ2 |-x c2 : T2 ->
  exists U1 U2, ∥ Σ ;;; Γ |-x c1 : U1 ∥ /\ ∥ Σ ;;; Γ2 |-x c2 : U2 ∥ /\
    ∥ ws_cumul_pb_x Cumul Σ Γ U1 T1 ∥ /\ ∥ ws_cumul_pb_x Cumul Σ Γ2 U2 T2 ∥ /\ conv_sq Γ U1 U2.
Proof.
move=> Hc Hsc; have [Hcf] := Hc; have Hl := ctx_etap_length Σ _ _ Hc.
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have tcl : forall Δ t T, Σ ;;; Δ |-x t : T ->
    [× is_closed_context Δ, is_open_term Δ t & is_open_term Δ T].
{ by move=> Δ t T; exact: (rmb_typing_closed MB Σ (wfΣ := wfΣ) _ _ _ HPT). }
elim: Hsc T1 T2 => {c1 c2}.
- (* rigid heads *)
  move=> h Hh T1 T2 H1 H2; have [HΓ _ _] := tcl _ _ _ H1.
  case: h Hh H1 H2 => // [n|s|kn u|i u|i k u] _ H1 H2.
  + have [d1 [wf1 Hn1 Hc1]] := rmb_inversion_Rel MB Σ (wfΣ := wfΣ) _ _ _ HPT H1.
    have [d2 [wf2 Hn2 Hc2]] := rmb_inversion_Rel MB Σ (wfΣ := wfΣ) _ _ _ HPT H2.
    exists (lift0 (S n) (decl_type d1)), (lift0 (S n) (decl_type d2)).
    split; first by constructor; exact: typeg_Rel.
    split; first by constructor; exact: typeg_Rel.
    split; first by constructor.
    split; first by constructor.
    have Hlt : S n <= #|Γ| by have := nth_error_Some_length Hn1; lia.
    have [HΓ2 _ _] := tcl _ _ _ H2.
    constructor.
    have := convSpecηp_lift0 Σ wfΣ (skipn (S n) Γ) (firstn (S n) Γ) _ _ _ _ _
      (ctx_eta_nth _ _ _ _ _ Hcf Hn1 Hn2).
    rw /app_context firstn_skipn firstn_length_le //; apply => //.
    * exact: closed_ctx_nth HΓ Hn1.
    * apply: is_open_term_length (closed_ctx_nth _ _ _ HΓ2 Hn2).
      by rw !length_skipn Hl.
  + have [wf1 ws1 Hc1] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT H1.
    have [wf2 ws2 Hc2] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT H2.
    exists (tSort (Sort.super s)), (tSort (Sort.super s)).
    split; first by constructor; exact: typeg_Sort.
    split; first by constructor; exact: typeg_Sort.
    by split; [|split; [|split]]; constructor => //; exact: convSpecηp_refl.
  + (* a constant: its declared type, the same on both sides *)
    have [decl1 [wf1 Hd1 Hu1 Hc1]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
    have [decl2 [wf2 Hd2 Hu2 Hc2]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
    have ? := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd1)
      (declared_constant_to_gen (wfΣ := wfΣ) Hd2).
    subst decl2.
    exists (subst_instance u (cst_type decl1)), (subst_instance u (cst_type decl1)).
    split; first by constructor; apply: typeg_Const; eauto.
    split; first by constructor; apply: typeg_Const; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecηp_refl.
  + have [mdecl1 [idecl1 [wf1 Hd1 Hu1 Hc1]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
    have [mdecl2 [idecl2 [wf2 Hd2 Hu2 Hc2]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
    have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hd1)
      (declared_inductive_to_gen (wfΣ := wfΣ) Hd2).
    subst mdecl2 idecl2.
    exists (subst_instance u (ind_type idecl1)), (subst_instance u (ind_type idecl1)).
    split; first by constructor; apply: typeg_Ind; eauto.
    split; first by constructor; apply: typeg_Ind; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecηp_refl.
  + have [mdecl1 [idecl1 [cdecl1 [wf1 Hd1 Hu1 Hc1]]]] :=
      rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H1.
    have [mdecl2 [idecl2 [cdecl2 [wf2 Hd2 Hu2 Hc2]]]] :=
      rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H2.
    have [? [? ?]] := declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) Hd1)
      (declared_constructor_to_gen (wfΣ := wfΣ) Hd2).
    subst mdecl2 idecl2 cdecl2.
    exists (type_of_constructor mdecl1 cdecl1 (i, k) u), (type_of_constructor mdecl1 cdecl1 (i, k) u).
    split; first by constructor; apply: typeg_Construct; eauto.
    split; first by constructor; apply: typeg_Construct; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecηp_refl.
- (* applications: the codomains, instantiated by the beta trick *)
  move=> c1 c2 a1 a2 _ IH Ha T1 T2 H1 H2.
  have app_side : forall Δ c a na A B U T, Σ ;;; Δ |-x c : U -> Σ ;;; Δ |-x a : A ->
      ws_cumul_pb_x Cumul Σ Δ U (tProd na A B) -> ws_cumul_pb_x Cumul Σ Δ (B {0 := a}) T ->
      noevar B ->
      ∑ na' A' B', (Σ ;;; Δ |- U ⇝x* tProd na' A' B') × (Σ ;;; Δ |-x tApp c a : B' {0 := a}) ×
        (ws_cumul_pb_x Cumul Σ Δ (B' {0 := a}) T) × is_open_term Δ A' ×
        is_open_term (Δ ,, vass na' A') B'.
  { move=> Δ c a na A B U T Hc' Ha' HU HT HBe.
    have [na' [A' [B' [Hr _ HA HB]]]] := rmb_Prod_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HU.
    have Hp := @type_reduction_x prim_rules cf MB SR Σ wfΣ _ _ _ _ HPT Hc' Hr.
    have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Hp.
    have [s1 [s2 [HA' _ _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hs.
    have [_ [sA [HsA _]]] := HA'.
    have Ha'' : Σ ;;; Δ |-x a : A'.
    { eapply typeg_Cumul; [exact Ha' | exact HsA |].
      apply: cumulx_Sym; exact: (rmb_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HA). }
    exists na', A', B'; split => //; split; first exact: (@type_App'_x prim_rules cf MB Σ wfΣ HPT _ _ _ _ _ _ Hp Ha'').
    split.
    { have hBa : noevar (B {0 := a}).
      { apply: (noevar_subst [a] 0 B _ HBe).
        by rw /= (typing_x_noevar_term Σ (wfΣ := wfΣ) _ _ _ Ha'). }
      apply: (rmb_ws_trans MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT
        (typing_x_noevar_ctx Σ (wfΣ := wfΣ) _ _ _ Ha') hBa _ HT).
      exact: ws_cumul_pb_x_subst_vass Ha' HB. }
    have [_ _ Ho] := tcl _ _ _ Hp.
    move: Ho => /= /andP [HA'o HB'].
    by split => //; move: HB'; rw shiftnP_add. }
  have [na [A [B [Hf1 Ha1 Hc1]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [na' [A' [B' [Hf2 Ha2 Hc2]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ Hf1 Hf2.
  have nB : forall Δ f na A B, Σ ;;; Δ |-x f : tProd na A B -> noevar B.
  { by move=> ? ? ? ? ? /(typing_x_noevar_type Σ (wfΣ := wfΣ)) /= /andP []. }
  have [na1 [A1 [B1 [Hr1 [Ht1 [Hle1 [HA1 HB1]]]]]]] :=
    app_side _ _ _ _ _ _ _ _ HU1 Ha1 HC1 Hc1 (nB _ _ _ _ _ Hf1).
  have [na2 [A2 [B2 [Hr2 [Ht2 [Hle2 [HA2 HB2]]]]]]] :=
    app_side _ _ _ _ _ _ _ _ HU2 Ha2 HC2 Hc2 (nB _ _ _ _ _ Hf2).
  exists (B1 {0 := a1}), (B2 {0 := a2}).
  do 4 (split; first by constructor).
  have [na2' [A2' [B2' [E [_ [HB]]]]]] := eta_heads_prod _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
      (th_prod Σ _ _ _) (th_prod Σ _ _ _)).
  case: E => ? ? ?; subst na2' A2' B2'.
  have [HΓ _ _] := tcl _ _ _ H1.
  have [_ Hao1 _] := tcl _ _ _ Ha1.
  have [_ Hao2 _] := tcl _ _ _ Ha2.
  apply: (conv_subst1 _ na1 A1) => //.
  + by apply: is_open_term_length HB2; rw /= Hl.
  + exact: is_open_term_length Hao2.
- (* matches: the predicates, then the indices and the scrutinees *)
  move=> ci1 ci2 p1 p2 c1 c2 brs1 brs2 Ei _ Hsc IH Eu Hpars [Hpctx] Hret Hbrs T1 T2 H1 H2.
  have [HΓ Hs1 _] := tcl _ _ _ H1.
  have [_ Hs2 _] := tcl _ _ _ H2.
  have [mdecl [idecl [isd1 [ind1 [D1 [Ht1 Hc1]]]]]] := inversion_Case_typed _ _ _ _ _ _ H1.
  have [mdecl2 [idecl2 [isd2 [ind2 [D2 [Ht2 Hc2]]]]]] := inversion_Case_typed _ _ _ _ _ _ H2.
  have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) isd1)
    (declared_inductive_to_gen (wfΣ := wfΣ) (eq_rect _ (fun i => declared_inductive Σ i _ _) isd2 _ Ei)).
  subst mdecl2 idecl2.
  do 2 eexists; split; first by constructor; exact: Ht1.
  split; first by constructor; exact: Ht2.
  do 2 (split; first by constructor).
  have [_ _ Ho1] := tcl _ _ _ Ht1.
  have [_ _ Ho2] := tcl _ _ _ Ht2.
  have {}Ho2 := is_open_term_length Hl Ho2.
  destruct D1 as [ps1 ? pctx1 ? ? ? cpc1 ? ? ? ? scrut1 ? ptm1 ? ?].
  destruct D2 as [ps2 ? pctx2 ? ? ? cpc2 ? ? ? ? scrut2 ? ptm2 ? ?].
  rw (PCUICCasesContexts.inst_case_predicate_context_eq cpc1) in Ho1 *.
  rw (PCUICCasesContexts.inst_case_predicate_context_eq cpc2) in Ho2 *.
  apply: mkApps_conv => //.
  { have [Hp1 Hx1 Hr1 _] := open_case_parts _ _ _ _ _ Hs1.
    have [Hp2 Hx2 Hr2 _] := open_case_parts _ _ _ _ _ (is_open_term_length Hl Hs2).
    exact: conv_ptm. }
  have [_ Hco1 _] := tcl _ _ _ scrut1.
  have [_ Hco2 _] := tcl _ _ _ scrut2.
  have {}Hco2 := is_open_term_length Hl Hco2.
  apply: Forall2_app; last first.
  { constructor; last constructor. exact: spine_conv_conv. }
  (* the indices: the scrutinee types reduce to eta-convertible applied
     inductive types *)
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ scrut1 scrut2.
  have [ui1 [l1 [Hr1 _ Hl1]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
  have [ui2 [l2 [Hr2 _ Hl2]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
  have [ui2' [l2' [E [Hl12 _]]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
      (th_ind Σ _ _ _) (th_ind Σ _ _ _)).
  move: E => /mkApps_eq_inj [//|//|_ El]; subst l2'.
  have Hn : #|pparams p2| = #|pparams p1| by elim: Hpars => //= ? ? ? ? _ _ ->.
  apply: (chain_ws Γ Γ2 _ (skipn #|pparams p1| l1) (skipn #|pparams p1| l2)) => //.
  + by have := All2_skipn _ _ _ _ _ #|pparams p1| Hl1; rw skipn_all_app.
  + exact: Forall2_skipn.
  + by have := All2_skipn _ _ _ _ _ #|pparams p1| Hl2; rw -Hn skipn_all_app.
- (* fixpoints: the types of the functions, which the VM has compared *)
  move=> m1 m2 i Htys _ T1 T2 H1 H2.
  have [d1 [Hg1 Hn1 Hty1 Hbd1 Hwf1 Hc1]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [d2 [Hg2 Hn2 Hty2 Hbd2 Hwf2 Hc2]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  exists (dtype d1), (dtype d2).
  split; first by constructor; apply: typeg_Fix => //;
    exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT H1).
  split; first by constructor; apply: typeg_Fix => //;
    exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT H2).
  split; first by constructor.
  split; first by constructor.
  exact: (Forall2_nth_error _ _ _ Htys Hn1 Hn2).
- (* cofixpoints: as fixpoints *)
  move=> m1 m2 i Htys _ T1 T2 H1 H2.
  have [d1 [Hg1 Hn1 Hty1 Hbd1 Hwf1 Hc1]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [d2 [Hg2 Hn2 Hty2 Hbd2 Hwf2 Hc2]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  exists (dtype d1), (dtype d2).
  split; first by constructor; apply: typeg_CoFix => //;
    exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT H1).
  split; first by constructor; apply: typeg_CoFix => //;
    exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT H2).
  split; first by constructor.
  split; first by constructor.
  exact: (Forall2_nth_error _ _ _ Htys Hn1 Hn2).
- (* projections: the types of the projections of eta-convertible
     arguments of eta-convertible applied record types *)
  move=> p c1 c2 Hsc IH T1 T2 H1 H2.
  have [HΓ _ _] := tcl _ _ _ H1.
  have [u1 [mdecl [idecl [cdecl [pdecl [args1 [Hd1 Hc1 Hn1 Hcum1]]]]]]] :=
    rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [u2 [mdecl2 [idecl2 [cdecl2 [pdecl2 [args2 [Hd2 Hc2 Hn2 Hcum2]]]]]]] :=
    rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  have [? [? [? ?]]] := declared_projection_inj (declared_projection_to_gen (wfΣ := wfΣ) Hd1)
    (declared_projection_to_gen (wfΣ := wfΣ) Hd2).
  subst mdecl2 idecl2 cdecl2 pdecl2.
  exists (subst0 (c1 :: List.rev args1) (proj_type pdecl)@[u1]),
         (subst0 (c2 :: List.rev args2) (proj_type pdecl)@[u2]).
  split; first by constructor; exact: typeg_Proj Hd1 Hc1 Hn1.
  split; first by constructor; exact: typeg_Proj Hd1 Hc2 Hn2.
  do 2 (split; first by constructor).
  (* the arguments of the record types *)
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ Hc1 Hc2.
  have Hu12 := ind_types_inst _ _ _ _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (sq HC1) (sq HC2).
  have [ui1 [l1 [Hr1 _ Hl1]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
  have [ui2 [l2 [Hr2 _ Hl2]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
  have [ui2' [l2' [E [Hl12 _]]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
      (th_ind Σ _ _ _) (th_ind Σ _ _ _)).
  move: E => /mkApps_eq_inj [//|//|_ El]; subst l2'.
  have Hargs : Forall2 (conv_sq Γ) args1 args2 by exact: (chain_ws Γ Γ2 _ l1 l2).
  have [_ Hco1 Hto1] := tcl _ _ _ Hc1.
  have [_ Hco2 Hto2] := tcl _ _ _ Hc2.
  have {}Hco2 := is_open_term_length Hl Hco2.
  have {}Hto2 := is_open_term_length Hl Hto2.
  move: Hto1 Hto2; rw !on_free_vars_mkApps /= => Hao1 Hao2.
  have Hcl := declared_projection_closed (wfΣ := wfΣ) Hd1.
  have Hs1 : forallb (is_open_term Γ) (c1 :: List.rev args1) by rw /= forallb_rev Hco1 Hao1.
  have Hcl1 : closedn #|c1 :: List.rev args1| (proj_type pdecl).
  { rw /= List.length_rev Hn1; exact: (@closed_upwards (S (ind_npars mdecl))). }
  have HN2 : is_open_term Γ (subst0 (c1 :: List.rev args1) (proj_type pdecl)@[u2]).
  { rw -is_open_term_closed; apply: closedn_subst0.
    - by apply: forallb_impl Hs1 => x _; rw is_open_term_closed.
    - rw closedn_subst_instance; apply: (@closed_upwards #|c1 :: List.rev args1|) => //; lia. }
  apply: (conv_trans Σ Γ _ (subst0 (c1 :: List.rev args1) (proj_type pdecl)@[u2]) _ HΓ HN2).
  { exact: conv_subst_instance. }
  have := conv_subst_args Γ (args1 ++ [c1]) (args2 ++ [c2]) (proj_type pdecl)@[u2] HΓ.
  rw !List.rev_app_distr /=; apply.
  + by apply: Forall2_app => //; constructor => //; exact: spine_conv_conv.
  + by rw forallb_app Hao1 /= Hco1.
  + by rw forallb_app Hao2 /= Hco2.
  + rw length_app /= Nat.add_1_r Hn1.
    rw -is_open_term_closed /app_context length_app sprop_ctx_length.
    apply: (@closed_upwards (S (ind_npars mdecl))); first by rw closedn_subst_instance.
    lia.
- (* polymorphic constants: the declared type in the two instances *)
  move=> kn u1 u2 Hu T1 T2 H1 H2.
  have [decl1 [wf1 Hd1 Hu1 Hc1]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [decl2 [wf2 Hd2 Hu2 Hc2]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  have ? := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd1)
    (declared_constant_to_gen (wfΣ := wfΣ) Hd2).
  subst decl2.
  have Ht1 : Σ ;;; Γ |-x tConst kn u1 : subst_instance u1 (cst_type decl1) by apply: typeg_Const; eauto.
  have Ht2 : Σ ;;; Γ2 |-x tConst kn u2 : subst_instance u2 (cst_type decl1) by apply: typeg_Const; eauto.
  exists (subst_instance u1 (cst_type decl1)), (subst_instance u2 (cst_type decl1)).
  do 4 (split; first by constructor).
  have [HΓ _ Ho1] := tcl _ _ _ Ht1; have [_ _ Ho2] := tcl _ _ _ Ht2.
  apply: compare_conv => //; first exact: is_open_term_length Hl Ho2.
  by apply: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance; tc.
- (* polymorphic inductive types: the declared type in the two instances *)
  move=> ind u1 u2 Hu T1 T2 H1 H2.
  have [mdecl1 [idecl1 [wf1 Hd1 Hu1 Hc1]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1.
  have [mdecl2 [idecl2 [wf2 Hd2 Hu2 Hc2]]] := rmb_inversion_Ind MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2.
  have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hd1)
    (declared_inductive_to_gen (wfΣ := wfΣ) Hd2).
  subst mdecl2 idecl2.
  have Ht1 : Σ ;;; Γ |-x tInd ind u1 : subst_instance u1 (ind_type idecl1) by apply: typeg_Ind; eauto.
  have Ht2 : Σ ;;; Γ2 |-x tInd ind u2 : subst_instance u2 (ind_type idecl1) by apply: typeg_Ind; eauto.
  exists (subst_instance u1 (ind_type idecl1)), (subst_instance u2 (ind_type idecl1)).
  do 4 (split; first by constructor).
  have [HΓ _ Ho1] := tcl _ _ _ Ht1; have [_ _ Ho2] := tcl _ _ _ Ht2.
  apply: compare_conv => //; first exact: is_open_term_length Hl Ho2.
  by apply: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance; tc.
- (* constructors of polymorphic inductive types *)
  move=> i k u1 u2 Hu T1 T2 H1 H2.
  have [mdecl1 [idecl1 [cdecl1 [wf1 Hd1 Hu1 Hc1]]]] :=
    rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H1.
  have [mdecl2 [idecl2 [cdecl2 [wf2 Hd2 Hu2 Hc2]]]] :=
    rmb_inversion_Construct MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT H2.
  have [? [? ?]] := declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) Hd1)
    (declared_constructor_to_gen (wfΣ := wfΣ) Hd2).
  subst mdecl2 idecl2 cdecl2.
  have Ht1 : Σ ;;; Γ |-x tConstruct i k u1 : type_of_constructor mdecl1 cdecl1 (i, k) u1
    by apply: typeg_Construct; eauto.
  have Ht2 : Σ ;;; Γ2 |-x tConstruct i k u2 : type_of_constructor mdecl1 cdecl1 (i, k) u2
    by apply: typeg_Construct; eauto.
  exists (type_of_constructor mdecl1 cdecl1 (i, k) u1), (type_of_constructor mdecl1 cdecl1 (i, k) u2).
  do 4 (split; first by constructor).
  have [HΓ _ Ho1] := tcl _ _ _ Ht1; have [_ _ Ho2] := tcl _ _ _ Ht2.
  exact: conv_type_of_constructor_inst (is_open_term_length Hl Ho2) Hu.
Qed.

(** ** [em_frame_app] *)

Lemma em_frame_app_of_inv Γ c1 c2 a1 a2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_app a1 :: o1)) (zip c2 (F_app a2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Γ c1 c2 -> R_vm Σ Γ a1 a2.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] _ Hsc _.
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have [T1' H1'] := typing_zip_inner Σ wfΣ HPT _ (tApp c1 a1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ HPT _ (tApp c2 a2) o2 _ H2.
have [HΓ _ _] := rmb_typing_closed MB Σ (wfΣ := wfΣ) _ _ _ HPT H1'.
have [na [A [B [Hf1 Ha1 _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1'.
(* the domains of the two types of the heads *)
have [na' [A' [B' [Hf2 Ha2 _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc Hf1 Hf2.
have [na1 [A1 [B1 [Hr1 _ HA1 _]]]] := rmb_Prod_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
have [na2 [A2 [B2 [Hr2 _ HA2 _]]]] := rmb_Prod_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
have [na2' [A2' [B2' [E [HA _]]]]] := eta_heads_prod _ _ _ _ _
  (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
    (th_prod Σ _ _ _) (th_prod Σ _ _ _)).
case: E => ? ? ?; subst na2' A2' B2'.
exists Γ2, A, A'; split => //; split; first by constructor.
split; first by constructor.
left; exact: (conv_chain _ _ _ A1 A2 _ Hlb HΓ HA1 HA HA2).
Qed.

(** ** [em_frame_case]: the part that holds

    The frame of the right-hand side is a match on the same inductive type,
    with eta-convertible parameters and the same binder context up to
    names. *)
Lemma em_frame_case_head Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) ->
  spine_conv Σ Γ c1 c2 ->
    ci_ind ci1 = ci_ind ci2 /\ ci_npar ci1 = ci_npar ci2 /\
    Forall2 (conv_sq Γ) (pparams p1) (pparams p2) /\
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] Hsc.
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have [T1' H1'] := typing_zip_inner Σ wfΣ HPT _ (tCase ci1 p1 c1 brs1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ HPT _ (tCase ci2 p2 c2 brs2) o2 _ H2.
have [HΓ _ _] := rmb_typing_closed MB Σ (wfΣ := wfΣ) _ _ _ HPT H1'.
have [mdecl [idecl [isd1 [ind1 [[ps1 Enp1 ? wfp1 ? ? cpc1 ? ? ? ? scrut1 ? ? ? ?] _]]]]] :=
  rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H1'.
(* the same inductive type, eta-convertible arguments *)
have [mdecl2 [idecl2 [isd2 [ind2 [[ps2 Enp2 ? wfp2 ? ? cpc2 ? ? ? ? scrut2 ? ? ? ?] _]]]]] :=
  rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc scrut1 scrut2.
have [ui1 [l1 [Hr1 _ Hl1]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
have [ui2 [l2 [Hr2 _ Hl2]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
have [u2' [l2' [E [Hl12 _]]]] := eta_heads_ind _ _ _ _ _
  (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
    (th_ind Σ _ _ _) (th_ind Σ _ _ _)).
move: E => /mkApps_eq_inj [//|//|[Ei _] El]; subst l2'.
rw Ei in isd2 cpc2.
have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) isd1)
  (declared_inductive_to_gen (wfΣ := wfΣ) isd2).
subst mdecl2 idecl2.
split => //; split; first by rw -Enp1 -Enp2.
split; last first.
{ constructor; etransitivity; [exact: cpc1|symmetry; exact: cpc2]. }
(* the parameters: [pars1 ≡ firstn l1 =η firstn l2 ≡ pars2] *)
have Hn1 := wf_predicate_length_pars wfp1.
have Hn2 := wf_predicate_length_pars wfp2.
apply: (chain_ws Γ Γ2 _ (firstn #|pparams p1| l1) (firstn #|pparams p1| l2)) => //.
+ by have := All2_firstn _ _ _ _ _ #|pparams p1| Hl1; rw firstn_app_left.
+ exact: Forall2_firstn.
+ have := All2_firstn _ _ _ _ _ #|pparams p2| Hl2; rw firstn_app_left // => H.
  by rw Hn1 -Hn2.
Qed.

(** The universe instances of the two matches: those of the types of the
    scrutinees ([ind_types_inst]). *)
Lemma em_frame_case_inst Γ c1 c2 ci1 p1 brs1 ci2 p2 brs2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_case ci1 p1 brs1 :: o1)) (zip c2 (F_case ci2 p2 brs2 :: o2)) ->
  spine_conv Σ Γ c1 c2 ->
  cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2).
Proof.
move=> HR Hsc.
have [Ei _] := em_frame_case_head _ _ _ _ _ _ _ _ _ _ _ HR Hsc.
move: HR => [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]].
have [T1' H1'] := typing_zip_inner Σ wfΣ HPT _ (tCase ci1 p1 c1 brs1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ HPT _ (tCase ci2 p2 c2 brs2) o2 _ H2.
have [mdecl [idecl [isd1 [ind1 [[ps1 ? ? ? ? ? ? ? ? ? ? scrut1 ? ? ? ?] _]]]]] :=
  rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H1'.
have [mdecl2 [idecl2 [isd2 [ind2 [[ps2 ? ? ? ? ? ? ? ? ? ? scrut2 ? ? ? ?] _]]]]] :=
  rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc scrut1 scrut2.
rw -Ei in HC2.
exact: ind_types_inst Hc HU1 HU2 HU (sq HC1) (sq HC2).
Qed.

(** ** [em_frame_proj]

    Below two projections, spine-convertible arguments have types that
    reduce to applications of the same record type ([spine_types],
    [ei_heads]); a projection of that record type is determined by its
    index, as its number of parameters is the record type's. *)
Lemma em_frame_proj_of_inv Γ c1 c2 p1 p2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_proj p1 :: o1)) (zip c2 (F_proj p2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Γ c1 c2 -> proj_arg p1 = proj_arg p2 -> p1 = p2.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] _ Hsc _ Ea.
have [T1' H1'] := typing_zip_inner Σ wfΣ HPT _ (tProj p1 c1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ HPT _ (tProj p2 c2) o2 _ H2.
have [u1 [mdecl1 [idecl1 [cdecl1 [pdecl1 [args1 [Hd1 Hc1 _ _]]]]]]] :=
  rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H1'.
have [u2 [mdecl2 [idecl2 [cdecl2 [pdecl2 [args2 [Hd2 Hc2 _ _]]]]]]] :=
  rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc Hc1 Hc2.
have [ui1 [l1 [Hr1 _ _]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC1.
have [ui2 [l2 [Hr2 _ _]]] := rmb_Ind_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HC2.
have [u2' [l2' [E _]]] := eta_heads_ind _ _ _ _ _
  (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU (redx_redp _ _ _ _ Hr1) (redx_redp _ _ _ _ Hr2)
    (th_ind Σ _ _ _) (th_ind Σ _ _ _)).
move: E => /mkApps_eq_inj [//|//|[Ei _] _].
have Hi2 : declared_inductive Σ (proj_ind p1) mdecl2 idecl2 by rw -Ei; exact: Hd2.1.1.
have [Em _] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hd1.1.1)
  (declared_inductive_to_gen (wfΣ := wfΣ) Hi2).
subst mdecl2.
have En1 := Hd1.2.2; have En2 := Hd2.2.2.
move: Ei Ea En1 En2; clear; case: p1 p2 => [i1 n1 a1] [i2 n2 a2] /= -> -> -> ->.
done.
Qed.

End Spine.

(** [em_frame_app_of_inv] fills the field [em_frame_app] of [eta_meta]. *)
Goal forall {cf : checker_flags} (Σ : global_env_ext) {MB : rew_meta prim_rules}
  {SR : rew_sr prim_rules}, wf Σ -> prim_table_wf Σ -> eta_inv_p Σ -> noncumul_inds Σ -> True.
Proof.
move=> cf Σ MB SR wfΣ HPT Hinv Hnc.
by have _ := fun f c fc pa => Build_eta_meta Σ f c (em_frame_app_of_inv Σ wfΣ HPT Hinv Hnc) fc
  (em_frame_proj_of_inv Σ wfΣ HPT Hinv Hnc) pa.
Qed.

End PrimTable.
