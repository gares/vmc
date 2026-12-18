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
    is only eta-convertible to the left one). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICWellScopedCumulativity PCUICRedTypeIrrelevance PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICSpine PCUICInductiveInversion
  PCUICContextConversion PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICAlpha PCUICSigmaCalculus PCUICPosition PCUICCasesContexts
  PCUICInductives PCUICClosed.
From VMC.Spec Require Import ConvEta ConvEtaWeak EtaInv.
From VMC.Lambda Require Import Translate Denote Conv VmInv VmEtaCtor.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Set Default Goal Selector "!".
Section Spine.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).

Local Abbreviation conv_sq := (conv_sq Σ).

(** ** Helpers on contexts and substitutions *)

Lemma subst_it_mkLambda_or_LetIn n k ctx t :
  subst n k (it_mkLambda_or_LetIn ctx t) =
  it_mkLambda_or_LetIn (subst_context n k ctx) (subst n (#|ctx| + k) t).
Proof.
elim: ctx n k t => [|d ctx IH] n k t //=.
rw subst_context_snoc /= IH /snoc /=.
by case: d => [na [b|] ty].
Qed.

(** One-position congruence under a context of binders. *)
Lemma convSpecη_it_mkLambda_body Γ Δ t u :
  Σ ;;; Γ ,,, Δ |- t =η u -> Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t =η it_mkLambda_or_LetIn Δ u.
Proof.
elim: Δ t u => [|d Δ IH] t u //= H.
apply: IH; case: d H => [na [b|] ty] H /=.
- exact: (convSpecη_fill _ _ (LetIn_in na b ty)).
- exact: convSpecη_Lambda_bd.
Qed.

(** [n] assumptions, of a closed type that does not matter. *)
Definition dummy_ctx (n : nat) : context := repeat (vass (mkBindAnn nAnon Relevant) (tSort sProp)) n.

Lemma dummy_ctx_length n : #|dummy_ctx n| = n.
Proof. exact: repeat_length. Qed.

Lemma dummy_ctx_assumptions n : context_assumptions (dummy_ctx n) = n.
Proof. by elim: n => //= n ->. Qed.

Lemma dummy_ctx_assumption_context n : assumption_context (dummy_ctx n).
Proof. by elim: n => [|n IH] /=; constructor. Qed.

Lemma dummy_ctx_closed Γ n : is_closed_context Γ -> is_closed_context (Γ ,,, dummy_ctx n).
Proof.
move=> HΓ; elim: n => [|n IH] //=.
by rw on_free_vars_ctx_snoc IH.
Qed.

(** Substitution of eta-convertible terms, by the beta trick:
    [subst0 (rev s1) N] ←β* [mkApps (λ^n. N) s1] =η [mkApps (λ^n. N) s2] →β*
    [subst0 (rev s2) N]. *)
Lemma conv_subst_args Γ s1 s2 N :
  is_closed_context Γ -> Forall2 (conv_sq Γ) s1 s2 ->
  forallb (is_open_term Γ) s1 -> forallb (is_open_term Γ) s2 ->
  is_open_term (Γ ,,, dummy_ctx #|s1|) N ->
  conv_sq Γ (subst0 (List.rev s1) N) (subst0 (List.rev s2) N).
Proof.
move=> HΓ H12 Ho1 Ho2 HN.
have Hl : #|s2| = #|s1| by elim: H12 => //= ? ? ? ? _ _ ->.
set L := it_mkLambda_or_LetIn (dummy_ctx #|s1|) N.
have HL : is_open_term Γ L.
{ rw /L on_free_vars_it_mkLambda_or_LetIn.
  move: (dummy_ctx_closed Γ #|s1| HΓ); rw on_free_vars_ctx_app => /andP [_ ->] /=.
  by move: HN; rw length_app shiftnP_add. }
have Hred : forall s, #|s| = #|s1| -> forallb (is_open_term Γ) s ->
    is_open_term Γ (mkApps L s) /\ ∥ red Σ Γ (mkApps L s) (subst0 (List.rev s) N) ∥.
{ move=> s Hs Hos; split; first by rw on_free_vars_mkApps HL.
  constructor.
  rw -(expand_lets_assumption_context (dummy_ctx #|s1|) N); first exact: dummy_ctx_assumption_context.
  apply: red_betas0 => //.
  - by rw dummy_ctx_assumptions.
  - by rw is_open_term_closed.
  - by rw is_closed_ctx_closed; exact: dummy_ctx_closed. }
have [Hop1 Hr1] := Hred s1 erefl Ho1.
have [Hop2 Hr2] := Hred s2 Hl Ho2.
apply: (conv_trans _ _ _ (mkApps L s1)) => //.
{ by apply: conv_sym; apply: red_conv. }
apply: (conv_trans _ _ _ (mkApps L s2)) => //.
- by apply: mkApps_conv => //; exact: conv_refl.
- exact: red_conv.
Qed.

(** Binder contexts equal up to names. *)
Lemma conv_alpha_it_mkLambda Γ Δ Δ' t :
  is_closed_context Γ -> is_open_term Γ (it_mkLambda_or_LetIn Δ t) ->
  is_open_term Γ (it_mkLambda_or_LetIn Δ' t) ->
  eq_context_upto_names Δ Δ' ->
  conv_sq Γ (it_mkLambda_or_LetIn Δ t) (it_mkLambda_or_LetIn Δ' t).
Proof.
move=> HΓ H1 H2 He; constructor; apply: ws_conv_η.
apply: ws_cumul_pb_compare => //.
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
  have [Hc] := IH Hc1 Hc2; constructor; apply: convSpecη_App => //=.
  + by rw Hc1 Ha1.
  + by rw Hc2 Ha2.
- move=> ci [pars1 u1 ctx1 ret1] [pars2 u2 ctx2 ret2] c1 c2 brs1 brs2 _ IH /= Eu Hpars
    [Hctx] [Hret] Hbrs.
  subst u2.
  move=> /= /and5P [Hp1 Hr1 Hx1 Hc1 Hb1] /and5P [Hp2 Hr2 Hx2 Hc2 Hb2].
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
       Σ ;;; Γ ,,, inst_case_branch_context p1 br |- bbody br =η bbody br') brs1 brs2' ∥ /\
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
  { by constructor; apply: convSpecη_Case => //=; rw ?Hp1 ?Hr1 ?Hx1 ?Hc1 ?Hb1. }
  (* the names of the binder contexts *)
  constructor; apply: convη_spec; apply: cumul_Case.
  + (split; [|split; [|split]]) => /=.
    * by apply: All2_refl => ?; apply: cumul_Refl.
    * by apply: cmp_universe_instance_refl; tc.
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
  have [Hc] := IH Hc1 Hc2; constructor; exact: convSpecη_Proj.
Qed.

(** [inversion_Case], keeping the typing at the type the rule gives. *)
Lemma inversion_Case_typed Γ ci p c brs T :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  ∑ mdecl idecl (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl) indices,
    let ptm := it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) in
    case_inversion_data Σ Γ ci p c brs mdecl idecl indices ×
    (Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c])) ×
    Σ ;;; Γ ⊢ mkApps ptm (indices ++ [c]) ≤ T.
Proof.
move=> h; dependent induction h.
- exists mdecl, idecl, d, indices.
  have Ht : Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]) by econstructor; eauto.
  (split; [|split]) => //.
  + remember c0 as c0'; remember c1 as c1'; destruct c0, c1.
    econstructor; eauto.
  + exact: (typing_ws_cumul_pb _ wfΣ _ _ _ _ Ht).
- have [mdecl [idecl [d [indices [Hd [Ht Hc]]]]]] := IHh1.
  exists mdecl, idecl, d, indices; (split; [|split]) => //.
  apply: ws_cumul_pb_trans Hc _ => //.
  apply: cumulSpec_cumulAlgo_curry => //.
  + exact: wf_local_closed_context (typing_wf_local h1).
  + exact: type_is_open_term h1.
  + exact: subject_is_open_term h2.
Qed.

(** Beta trick for one argument: [B1{0:=a1}] ←β [(fun x : A => B1) a1]
    =η [(fun x : A => B2) a2] →β [B2{0:=a2}]. *)
Lemma conv_subst1 Γ na A B1 B2 a1 a2 :
  is_closed_context Γ -> is_open_term Γ A ->
  is_open_term (Γ ,, vass na A) B1 -> is_open_term (Γ ,, vass na A) B2 ->
  is_open_term Γ a1 -> is_open_term Γ a2 ->
  Σ ;;; Γ ,, vass na A |- B1 =η B2 -> conv_sq Γ a1 a2 ->
  conv_sq Γ (B1 {0 := a1}) (B2 {0 := a2}).
Proof.
move=> HΓ HA HB1 HB2 Ha1 Ha2 HB [Ha].
have Ho : forall B a, is_open_term (Γ ,, vass na A) B -> is_open_term Γ a ->
    is_open_term Γ (tApp (tLambda na A B) a).
{ by move=> B a HB' Ha'; rw /= HA Ha' andbT /=; move: HB'; rw /= shiftnP_add. }
apply: (conv_trans Σ Γ _ (tApp (tLambda na A B1) a1) _ HΓ (Ho _ _ HB1 Ha1)).
{ by apply: conv_sym; constructor; apply: red1_convSpecη; apply: red_beta. }
apply: (conv_trans Σ Γ _ (tApp (tLambda na A B2) a2) _ HΓ (Ho _ _ HB2 Ha2)).
{ constructor; apply: convSpecη_App => //;
    [exact: Ho | exact: Ho | exact: convSpecη_Lambda_bd]. }
by constructor; apply: red1_convSpecη; apply: red_beta.
Qed.

(** Variables: eta-convertible types in the prefix, lifted. *)
Lemma ctx_eta_nth Γ Γ2 n d1 d2 :
  All2_fold (ctx_eta_decl Σ) Γ Γ2 -> nth_error Γ n = Some d1 -> nth_error Γ2 n = Some d2 ->
  Σ ;;; skipn (S n) Γ |- decl_type d1 =η decl_type d2.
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

Lemma open_len (Γ Γ' : context) t : #|Γ'| = #|Γ| -> is_open_term Γ' t -> is_open_term Γ t.
Proof. by move=> E; rw E. Qed.

(** Inversion of [eta_heads]. *)
Lemma eta_heads_prod Γ na1 A1 B1 h2 :
  eta_heads Σ Γ (tProd na1 A1 B1) h2 ->
  exists na2 A2 B2, h2 = tProd na2 A2 B2 /\ ∥ Σ ;;; Γ |- A1 =η A2 ∥ /\
    ∥ Σ ;;; Γ ,, vass na1 A1 |- B1 =η B2 ∥.
Proof.
move E: (tProd na1 A1 B1) => h1 H; case: H E => [? ? ? na2 A2 B2 HA HB [-> -> ->]|i u1 u2 l1 l2 _].
- by exists na2, A2, B2.
- by move/(f_equal decompose_app); rw decompose_app_mkApps.
Qed.

Lemma eta_heads_ind Γ i u1 l1 h2 :
  eta_heads Σ Γ (mkApps (tInd i u1) l1) h2 ->
  exists u2 l2, h2 = mkApps (tInd i u2) l2 /\ Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =η a2 ∥) l1 l2.
Proof.
move E: (mkApps (tInd i u1) l1) => h1 H; case: H E => [? ? ? ? ? ? _ _|i' u1' u2' l1' l2' Hl].
- by move/(f_equal decompose_app); rw decompose_app_mkApps.
- by move=> /mkApps_eq_inj [//|//|[-> _] ->]; exists u2', l2'.
Qed.

Lemma Forall2_skipn {A B} (R : A -> B -> Prop) n l l' :
  Forall2 R l l' -> Forall2 R (skipn n l) (skipn n l').
Proof.
move=> H; elim: H n => [|x y l0 l0' Hxy H IH] [|n] /=; try by constructor.
exact: IH.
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
Lemma conv_ptm Γ p1 p2 :
  is_closed_context Γ ->
  forallb (is_open_term Γ) (pparams p1) -> forallb (is_open_term Γ) (pparams p2) ->
  on_free_vars_ctx (closedP #|pparams p1| xpredT) (pcontext p1) ->
  on_free_vars_ctx (closedP #|pparams p2| xpredT) (pcontext p2) ->
  on_free_vars (shiftnP #|pcontext p1| (shiftnP #|Γ| xpred0)) (preturn p1) ->
  on_free_vars (shiftnP #|pcontext p2| (shiftnP #|Γ| xpred0)) (preturn p2) ->
  puinst p1 = puinst p2 ->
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
- by constructor; apply: convSpecη_it_mkLambda_body.
- rw /inst_case_predicate_context -Eu.
  apply: conv_inst_case_ctx => //; by rw -Hlc.
Qed.

Context (Hinv : eta_inv Σ).
(** Monomorphic inductive types: the instances of the record types of two
    projections ([sc_proj]) agree. *)
Context (Hmono : mono_inds Σ).

(** Two eta-convertible types of terms typed in [Γ] and [Γ2] reducing to
    type heads: [ei_heads]. *)
Lemma heads_of Γ Γ2 c1 c2 U1 U2 h1 h2 :
  ctx_eta Σ Γ Γ2 -> Σ ;;; Γ |- c1 : U1 -> Σ ;;; Γ2 |- c2 : U2 -> conv_sq Γ U1 U2 ->
  Σ ;;; Γ ⊢ U1 ⇝ h1 -> Σ ;;; Γ2 ⊢ U2 ⇝ h2 -> type_head h1 -> type_head h2 ->
  eta_heads Σ Γ h1 h2.
Proof.
move=> Hc H1 H2 [HU] Hr1 Hr2 Ht1 Ht2.
have [_ [s1 [Hs1 _]]] := validity (wfΣ := wfΣ) H1.
have [_ [s2 [Hs2 _]]] := validity (wfΣ := wfΣ) H2.
exact: ei_heads _ Hinv _ _ _ _ _ _ _ _ Hc Hs1 Hs2 HU (clrel_rel Hr1) (clrel_rel Hr2) Ht1 Ht2.
Qed.

(** ** Spine-convertible terms have eta-convertible types *)

Lemma spine_types Γ Γ2 c1 c2 T1 T2 :
  ctx_eta Σ Γ Γ2 -> spine_conv Σ Γ c1 c2 ->
  Σ ;;; Γ |- c1 : T1 -> Σ ;;; Γ2 |- c2 : T2 ->
  exists U1 U2, ∥ Σ ;;; Γ |- c1 : U1 ∥ /\ ∥ Σ ;;; Γ2 |- c2 : U2 ∥ /\
    ∥ Σ ;;; Γ ⊢ U1 ≤ T1 ∥ /\ ∥ Σ ;;; Γ2 ⊢ U2 ≤ T2 ∥ /\ conv_sq Γ U1 U2.
Proof.
move=> Hc Hsc; have [Hcf] := Hc; have Hl := ctx_eta_length Σ _ _ Hc.
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
elim: Hsc T1 T2 => {c1 c2}.
- (* rigid heads *)
  move=> h Hh T1 T2 H1 H2; have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1).
  case: h Hh H1 H2 => // [n|s|kn u|i u|i k u] _ H1 H2.
  + have [d1 [wf1 [Hn1 Hc1]]] := inversion_Rel Σ wfΣ H1.
    have [d2 [wf2 [Hn2 Hc2]]] := inversion_Rel Σ wfΣ H2.
    exists (lift0 (S n) (decl_type d1)), (lift0 (S n) (decl_type d2)).
    split; first by constructor; exact: type_Rel.
    split; first by constructor; exact: type_Rel.
    split; first by constructor.
    split; first by constructor.
    have Hlt : S n <= #|Γ| by have := nth_error_Some_length Hn1; lia.
    have HΓ2 := wf_local_closed_context (wfΣ := wfΣ) wf2.
    constructor.
    have := convSpecη_lift0 Σ (skipn (S n) Γ) (firstn (S n) Γ) _ _ _ _ _
      (ctx_eta_nth _ _ _ _ _ Hcf Hn1 Hn2).
    rw /app_context firstn_skipn firstn_length_le //; apply => //.
    * exact: closed_ctx_nth HΓ Hn1.
    * apply: open_len (closed_ctx_nth _ _ _ HΓ2 Hn2).
      by rw !length_skipn Hl.
  + have [wf1 [ws1 Hc1]] := inversion_Sort Σ wfΣ H1.
    have [wf2 [ws2 Hc2]] := inversion_Sort Σ wfΣ H2.
    exists (tSort (Sort.super s)), (tSort (Sort.super s)).
    split; first by constructor; exact: type_Sort.
    split; first by constructor; exact: type_Sort.
    by split; [|split; [|split]]; constructor => //; exact: convSpecη_refl.
  + (* a constant: its declared type, the same on both sides *)
    have [decl1 [wf1 [Hd1 [Hu1 Hc1]]]] := inversion_Const Σ wfΣ H1.
    have [decl2 [wf2 [Hd2 [Hu2 Hc2]]]] := inversion_Const Σ wfΣ H2.
    have ? := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd1)
      (declared_constant_to_gen (wfΣ := wfΣ) Hd2).
    subst decl2.
    exists (subst_instance u (cst_type decl1)), (subst_instance u (cst_type decl1)).
    split; first by constructor; apply: type_Const; eauto.
    split; first by constructor; apply: type_Const; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecη_refl.
  + have [mdecl1 [idecl1 [wf1 [Hd1 [Hu1 Hc1]]]]] := inversion_Ind Σ wfΣ H1.
    have [mdecl2 [idecl2 [wf2 [Hd2 [Hu2 Hc2]]]]] := inversion_Ind Σ wfΣ H2.
    have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hd1)
      (declared_inductive_to_gen (wfΣ := wfΣ) Hd2).
    subst mdecl2 idecl2.
    exists (subst_instance u (ind_type idecl1)), (subst_instance u (ind_type idecl1)).
    split; first by constructor; apply: type_Ind; eauto.
    split; first by constructor; apply: type_Ind; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecη_refl.
  + have [mdecl1 [idecl1 [cdecl1 [wf1 [Hd1 [Hu1 Hc1]]]]]] := inversion_Construct Σ wfΣ H1.
    have [mdecl2 [idecl2 [cdecl2 [wf2 [Hd2 [Hu2 Hc2]]]]]] := inversion_Construct Σ wfΣ H2.
    have [? [? ?]] := declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) Hd1)
      (declared_constructor_to_gen (wfΣ := wfΣ) Hd2).
    subst mdecl2 idecl2 cdecl2.
    exists (type_of_constructor mdecl1 cdecl1 (i, k) u), (type_of_constructor mdecl1 cdecl1 (i, k) u).
    split; first by constructor; apply: type_Construct; eauto.
    split; first by constructor; apply: type_Construct; eauto.
    by split; [|split; [|split]]; constructor => //; exact: convSpecη_refl.
- (* applications: the codomains, instantiated by the beta trick *)
  move=> c1 c2 a1 a2 _ IH Ha T1 T2 H1 H2.
  have app_side : forall Δ c a na A B U T, Σ ;;; Δ |- c : U -> Σ ;;; Δ |- a : A ->
      Σ ;;; Δ ⊢ U ≤ tProd na A B -> Σ ;;; Δ ⊢ B {0 := a} ≤ T ->
      ∑ na' A' B', (Σ ;;; Δ ⊢ U ⇝ tProd na' A' B') × (Σ ;;; Δ |- tApp c a : B' {0 := a}) ×
        (Σ ;;; Δ ⊢ B' {0 := a} ≤ T) × is_open_term Δ A' × is_open_term (Δ ,, vass na' A') B'.
  { move=> Δ c a na A B U T Hc' Ha' HU HT.
    have [na' [A' [B' [Hr _ HA HB]]]] := ws_cumul_pb_Prod_r_inv (wfΣ := wfΣ) HU.
    have Hp := type_reduction_closed (wfΣ := wfΣ) Hc' Hr.
    have [_ [s [Hs _]]] := validity (wfΣ := wfΣ) Hp.
    have [s1 [_ [HA' _]]] := typing_Prod_inv Σ wfΣ _ _ _ _ _ Hs.
    have Ha'' : Σ ;;; Δ |- a : A'.
    { eapply type_Cumul';
        [exact: Ha' | exact: has_sort_isType HA' | apply: cumulAlgo_cumulSpec].
      apply: ws_cumul_pb_eq_le; exact: ws_cumul_pb_sym HA. }
    exists na', A', B'; split => //; split; first exact: type_App' Hp Ha''.
    split; first exact: ws_cumul_pb_trans (substitution_ws_cumul_pb_vass Ha' HB) HT.
    have Ho : is_open_term Δ (tProd na' A' B') by exact: closed_red_open_right Hr.
    move: Ho => /= /andP [HA'o HB'].
    by split => //; move: HB'; rw shiftnP_add. }
  have [na [A [B [Hf1 [Ha1 Hc1]]]]] := inversion_App Σ wfΣ H1.
  have [na' [A' [B' [Hf2 [Ha2 Hc2]]]]] := inversion_App Σ wfΣ H2.
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ Hf1 Hf2.
  have [na1 [A1 [B1 [Hr1 [Ht1 [Hle1 [HA1 HB1]]]]]]] := app_side _ _ _ _ _ _ _ _ HU1 Ha1 HC1 Hc1.
  have [na2 [A2 [B2 [Hr2 [Ht2 [Hle2 [HA2 HB2]]]]]]] := app_side _ _ _ _ _ _ _ _ HU2 Ha2 HC2 Hc2.
  exists (B1 {0 := a1}), (B2 {0 := a2}).
  do 4 (split; first by constructor).
  have [na2' [A2' [B2' [E [_ [HB]]]]]] := eta_heads_prod _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_prod _ _ _) (th_prod _ _ _)).
  case: E => ? ? ?; subst na2' A2' B2'.
  have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1).
  apply: (conv_subst1 _ na1 A1) => //.
  + by apply: open_len HB2; rw /= Hl.
  + exact: subject_is_open_term Ha1.
  + by apply: open_len (subject_is_open_term Ha2).
- (* matches: the predicates, then the indices and the scrutinees *)
  move=> ci p1 p2 c1 c2 brs1 brs2 Hsc IH Eu Hpars [Hpctx] Hret Hbrs T1 T2 H1 H2.
  have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1).
  have [mdecl [idecl [isd1 [ind1 [D1 [Ht1 Hc1]]]]]] := inversion_Case_typed _ _ _ _ _ _ H1.
  have [mdecl2 [idecl2 [isd2 [ind2 [D2 [Ht2 Hc2]]]]]] := inversion_Case_typed _ _ _ _ _ _ H2.
  have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) isd1)
    (declared_inductive_to_gen (wfΣ := wfΣ) isd2).
  subst mdecl2 idecl2.
  do 2 eexists; split; first by constructor; exact: Ht1.
  split; first by constructor; exact: Ht2.
  do 2 (split; first by constructor).
  have Ho1 := type_is_open_term (wfΣ := wfΣ) Ht1.
  have Ho2 := open_len _ _ _ Hl (type_is_open_term (wfΣ := wfΣ) Ht2).
  destruct D1 as [ps1 ? pctx1 ? ? ? cpc1 ? ? ? ? scrut1 ? ptm1 ? ?].
  destruct D2 as [ps2 ? pctx2 ? ? ? cpc2 ? ? ? ? scrut2 ? ptm2 ? ?].
  rw (PCUICCasesContexts.inst_case_predicate_context_eq cpc1) in Ho1 *.
  rw (PCUICCasesContexts.inst_case_predicate_context_eq cpc2) in Ho2 *.
  apply: mkApps_conv => //.
  { have [Hp1 Hx1 Hr1 _] := open_case_parts _ _ _ _ _ (subject_is_open_term (wfΣ := wfΣ) H1).
    have [Hp2 Hx2 Hr2 _] :=
      open_case_parts _ _ _ _ _ (open_len _ _ _ Hl (subject_is_open_term (wfΣ := wfΣ) H2)).
    exact: conv_ptm. }
  have Hco1 := subject_is_open_term (wfΣ := wfΣ) scrut1.
  have Hco2 := open_len _ _ _ Hl (subject_is_open_term (wfΣ := wfΣ) scrut2).
  apply: Forall2_app; last first.
  { constructor; last constructor. exact: spine_conv_conv. }
  (* the indices: the scrutinee types reduce to eta-convertible applied
     inductive types *)
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ scrut1 scrut2.
  have [ui1 [l1 [Hr1 _ Hl1]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC1.
  have [ui2 [l2 [Hr2 _ Hl2]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC2.
  have [ui2' [l2' [E Hl12]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_ind _ _ _) (th_ind _ _ _)).
  move: E => /mkApps_eq_inj [//|//|_ El]; subst l2'.
  have Hn : #|pparams p2| = #|pparams p1| by elim: Hpars => //= ? ? ? ? _ _ ->.
  apply: (chain_params Σ wfΣ Γ _ (skipn #|pparams p1| l1) (skipn #|pparams p1| l2)).
  + have := All2_skipn _ _ _ _ _ #|pparams p1| Hl1; rw skipn_all_app => H.
    apply: All2_sym; apply: (All2_impl H) => x y; exact: ws_cumul_pb_sym.
  + exact: Forall2_skipn.
  + have := All2_skipn _ _ _ _ _ #|pparams p1| Hl2; rw -Hn skipn_all_app => H.
    apply: All2_sym; apply: (All2_impl H) => x y H'.
    apply: ws_cumul_pb_sym; exact: ws_cumul_pb_pres_let_bodies Hlb HΓ H'.
- (* fixpoints: the types of the functions, which the VM has compared *)
  move=> m1 m2 i Htys _ T1 T2 H1 H2.
  have [d1 [Hg1 [Hn1 [Hty1 [Hbd1 [Hwf1 Hc1]]]]]] := inversion_Fix Σ wfΣ H1.
  have [d2 [Hg2 [Hn2 [Hty2 [Hbd2 [Hwf2 Hc2]]]]]] := inversion_Fix Σ wfΣ H2.
  exists (dtype d1), (dtype d2).
  split; first by constructor; apply: type_Fix => //; exact: typing_wf_local H1.
  split; first by constructor; apply: type_Fix => //; exact: typing_wf_local H2.
  split; first by constructor.
  split; first by constructor.
  exact: (Forall2_at _ _ _ _ _ _ Htys Hn1 Hn2).
- (* cofixpoints: as fixpoints *)
  move=> m1 m2 i Htys _ T1 T2 H1 H2.
  have [d1 [Hg1 [Hn1 [Hty1 [Hbd1 [Hwf1 Hc1]]]]]] := inversion_CoFix Σ wfΣ H1.
  have [d2 [Hg2 [Hn2 [Hty2 [Hbd2 [Hwf2 Hc2]]]]]] := inversion_CoFix Σ wfΣ H2.
  exists (dtype d1), (dtype d2).
  split; first by constructor; apply: type_CoFix => //; exact: typing_wf_local H1.
  split; first by constructor; apply: type_CoFix => //; exact: typing_wf_local H2.
  split; first by constructor.
  split; first by constructor.
  exact: (Forall2_at _ _ _ _ _ _ Htys Hn1 Hn2).
- (* projections: the types of the projections of eta-convertible
     arguments of eta-convertible applied record types *)
  move=> p c1 c2 Hsc IH T1 T2 H1 H2.
  have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1).
  have [u1 [mdecl [idecl [cdecl [pdecl [args1 [Hd1 [Hc1 [Hn1 Hcum1]]]]]]]]] := inversion_Proj Σ wfΣ H1.
  have [u2 [mdecl2 [idecl2 [cdecl2 [pdecl2 [args2 [Hd2 [Hc2 [Hn2 Hcum2]]]]]]]]] := inversion_Proj Σ wfΣ H2.
  have [? [? [? ?]]] := declared_projection_inj (declared_projection_to_gen (wfΣ := wfΣ) Hd1)
    (declared_projection_to_gen (wfΣ := wfΣ) Hd2).
  subst mdecl2 idecl2 cdecl2 pdecl2.
  have Hu : forall Δ c u args, Σ ;;; Δ |- c : mkApps (tInd (proj_ind p) u) args -> u = [].
  { move=> Δ c u args Hc'.
    have HT := validity (wfΣ := wfΣ) Hc'.
    have [_ [_ [_ _ _ _ Hci]]] := isType_mkApps_Ind_inv wfΣ Hd1.1.1 (typing_wf_local Hc') HT.
    exact: mono_instance Σ Hmono _ _ _ _ Hd1.1.1 Hci. }
  have E1 := Hu _ _ _ _ Hc1; have E2 := Hu _ _ _ _ Hc2; subst u1 u2.
  exists (subst0 (c1 :: List.rev args1) (proj_type pdecl)@[[]]),
         (subst0 (c2 :: List.rev args2) (proj_type pdecl)@[[]]).
  split; first by constructor; exact: type_Proj Hd1 Hc1 Hn1.
  split; first by constructor; exact: type_Proj Hd1 Hc2 Hn2.
  do 2 (split; first by constructor).
  (* the arguments of the record types *)
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := IH _ _ Hc1 Hc2.
  have [ui1 [l1 [Hr1 _ Hl1]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC1.
  have [ui2 [l2 [Hr2 _ Hl2]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC2.
  have [ui2' [l2' [E Hl12]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_ind _ _ _) (th_ind _ _ _)).
  move: E => /mkApps_eq_inj [//|//|_ El]; subst l2'.
  have Hargs : Forall2 (conv_sq Γ) args1 args2.
  { apply: (chain_params Σ wfΣ Γ _ l1 l2).
    + apply: All2_sym; apply: (All2_impl Hl1) => x y; exact: ws_cumul_pb_sym.
    + exact: Hl12.
    + apply: All2_sym; apply: (All2_impl Hl2) => x y H'.
      apply: ws_cumul_pb_sym; exact: ws_cumul_pb_pres_let_bodies Hlb HΓ H'. }
  have Hco1 := subject_is_open_term (wfΣ := wfΣ) Hc1.
  have Hco2 := open_len _ _ _ Hl (subject_is_open_term (wfΣ := wfΣ) Hc2).
  have Hto1 := type_is_open_term (wfΣ := wfΣ) Hc1.
  have Hto2 := open_len _ _ _ Hl (type_is_open_term (wfΣ := wfΣ) Hc2).
  move: Hto1 Hto2; rw !on_free_vars_mkApps /= => Hao1 Hao2.
  have := conv_subst_args Γ (args1 ++ [c1]) (args2 ++ [c2]) (proj_type pdecl)@[[]] HΓ.
  rw !List.rev_app_distr /=; apply.
  + by apply: Forall2_app => //; constructor => //; exact: spine_conv_conv.
  + by rw forallb_app Hao1 /= Hco1.
  + by rw forallb_app Hao2 /= Hco2.
  + rw length_app /= Nat.add_1_r Hn1.
    have Hcl := declared_projection_closed (wfΣ := wfΣ) Hd1.
    rw -is_open_term_closed /app_context length_app dummy_ctx_length.
    apply: (@closed_upwards (S (ind_npars mdecl))); first by rw closedn_subst_instance.
    lia.
Qed.

(** [A ≡ A1 =η A2 ≡ A'], the last conversion in [Γ2]. *)
Lemma conv_chain Γ Γ2 A A1 A2 A' :
  All2_fold (fun _ _ => pres_let_bodies) Γ2 Γ -> is_closed_context Γ ->
  Σ ;;; Γ ⊢ A1 = A -> conv_sq Γ A1 A2 -> Σ ;;; Γ2 ⊢ A2 = A' -> conv_sq Γ A A'.
Proof.
move=> Hlb HΓ H1 H12 H2.
have {}H2 := ws_cumul_pb_pres_let_bodies _ _ _ _ _ _ Hlb HΓ H2.
move: (ws_cumul_pb_is_open_term (wfΣ := wfΣ) H1) => /and3P [_ Ho1 _].
move: (ws_cumul_pb_is_open_term (wfΣ := wfΣ) H2) => /and3P [_ Ho2 _].
apply: (conv_trans Σ Γ _ A1 _ HΓ Ho1).
{ by apply: conv_sym; constructor; exact: ws_conv_η. }
apply: (conv_trans Σ Γ _ A2 _ HΓ Ho2) => //.
by constructor; exact: ws_conv_η.
Qed.

(** ** [em_frame_app] *)

Lemma em_frame_app_of_inv Γ c1 c2 a1 a2 o1 o2 :
  R_vm Σ Γ (zip c1 (F_app a1 :: o1)) (zip c2 (F_app a2 :: o2)) -> #|o1| = #|o2| ->
  spine_conv Σ Γ c1 c2 -> conv_sq Γ c1 c2 -> R_vm Σ Γ a1 a2.
Proof.
move=> [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] _ Hsc _.
have [Hlb] := ctx_eta_lb Σ _ _ Hc.
have [T1' H1'] := typing_zip_inner Σ wfΣ _ (tApp c1 a1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ _ (tApp c2 a2) o2 _ H2.
have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1').
have [na [A [B [Hf1 [Ha1 _]]]]] := inversion_App Σ wfΣ H1'.
(* the domains of the two types of the heads *)
have [na' [A' [B' [Hf2 [Ha2 _]]]]] := inversion_App Σ wfΣ H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc Hf1 Hf2.
have [na1 [A1 [B1 [Hr1 _ HA1 _]]]] := ws_cumul_pb_Prod_r_inv (wfΣ := wfΣ) HC1.
have [na2 [A2 [B2 [Hr2 _ HA2 _]]]] := ws_cumul_pb_Prod_r_inv (wfΣ := wfΣ) HC2.
have [na2' [A2' [B2' [E [HA _]]]]] := eta_heads_prod _ _ _ _ _
  (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_prod _ _ _) (th_prod _ _ _)).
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
have [T1' H1'] := typing_zip_inner Σ wfΣ _ (tCase ci1 p1 c1 brs1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ _ (tCase ci2 p2 c2 brs2) o2 _ H2.
have HΓ := wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local H1').
have [mdecl [idecl [isd1 [ind1 [[ps1 Enp1 ? wfp1 ? ? cpc1 ? ? ? ? scrut1 ? ? ? ?] _]]]]] :=
  inversion_Case Σ wfΣ H1'.
(* the same inductive type, eta-convertible arguments *)
- 
  have [mdecl2 [idecl2 [isd2 [ind2 [[ps2 Enp2 ? wfp2 ? ? cpc2 ? ? ? ? scrut2 ? ? ? ?] _]]]]] :=
    inversion_Case Σ wfΣ H2'.
  have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc scrut1 scrut2.
  have [ui1 [l1 [Hr1 _ Hl1]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC1.
  have [ui2 [l2 [Hr2 _ Hl2]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC2.
  have [u2' [l2' [E Hl12]]] := eta_heads_ind _ _ _ _ _
    (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_ind _ _ _) (th_ind _ _ _)).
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
  apply: (chain_params Σ wfΣ Γ _ (firstn #|pparams p1| l1) (firstn #|pparams p1| l2)).
  + have := All2_firstn _ _ _ _ _ #|pparams p1| Hl1; rw firstn_app_left // => H.
    apply: All2_sym; apply: (All2_impl H) => x y; exact: ws_cumul_pb_sym.
  + exact: Forall2_firstn.
  + have := All2_firstn _ _ _ _ _ #|pparams p2| Hl2; rw firstn_app_left // => H.
    rw Hn1 -Hn2; apply: All2_sym; apply: (All2_impl H) => x y H'.
    apply: ws_cumul_pb_sym; exact: ws_cumul_pb_pres_let_bodies Hlb HΓ H'.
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
have [T1' H1'] := typing_zip_inner Σ wfΣ _ (tProj p1 c1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ _ (tProj p2 c2) o2 _ H2.
have [u1 [mdecl1 [idecl1 [cdecl1 [pdecl1 [args1 [Hd1 [Hc1 _]]]]]]]] := inversion_Proj Σ wfΣ H1'.
have [u2 [mdecl2 [idecl2 [cdecl2 [pdecl2 [args2 [Hd2 [Hc2 _]]]]]]]] := inversion_Proj Σ wfΣ H2'.
have [U1 [U2 [[HU1] [[HU2] [[HC1] [[HC2] HU]]]]]] := spine_types _ _ _ _ _ _ Hc Hsc Hc1 Hc2.
have [ui1 [l1 [Hr1 _ _]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC1.
have [ui2 [l2 [Hr2 _ _]]] := ws_cumul_pb_Ind_r_inv (wfΣ := wfΣ) HC2.
have [u2' [l2' [E _]]] := eta_heads_ind _ _ _ _ _
  (heads_of _ _ _ _ _ _ _ _ Hc HU1 HU2 HU Hr1 Hr2 (th_ind _ _ _) (th_ind _ _ _)).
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
Goal forall {cf : checker_flags} (Σ : global_env_ext), wf Σ -> eta_inv Σ -> mono_inds Σ -> True.
Proof.
move=> cf Σ wfΣ Hinv Hmono.
by have _ := fun r f c fc pa => Build_eta_meta Σ r f c (em_frame_app_of_inv Σ wfΣ Hinv Hmono) fc
  (em_frame_proj_of_inv Σ wfΣ Hinv Hmono) pa.
Qed.
