(** * Eta: equality up to universes at full application is in [=ηx]

    [compare_eta_convηx]: two well-scoped terms without existential
    variable related by [EtaDefs.compare_eta] are related by [=ηx]. By
    induction on the term, for the terms applied to the same arguments
    (the number of arguments at which [eq_term_upto_univ_napp] compares
    a head): the congruences of EtaJoinCongr.v, [convSpec] for the
    universes, sorts, names of a match context and of (co)fixpoint
    functions, [convη_rel] for the annotations. An inductive type or a
    constructor is compared in [eta_variance_env Σ] as if fully applied;
    it is eta-expanded until it is ([convηx_expand]), where MetaRocq's
    variance is the same ([cmp_global_instance_eta_inv]; for an
    inductive, its arity is one by [wf Σ]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICPosition PCUICCases PCUICWeakeningEnvTyp PCUICClosed.
From Equations Require Import Equations.
From VMC.Spec Require Import ConvEta ConvEtaWeak RewRules RewEvar EtaDefs EtaJoinCongr EtaJoinCmp.
From VMC.Util Require Import Lists.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The variances at full application *)

Lemma cmp_global_instance_eta_inv {cf : checker_flags} (Σ : global_env) {wfΣ : wf Σ}
    cmpu pb gr napp u u' :
  cmp_global_instance (eta_variance_env Σ) cmpu pb gr napp u u' ->
  { m : nat | cmp_global_instance Σ cmpu pb gr (napp + m) u u' }.
Proof.
  rw /cmp_global_instance_gen /global_variance_gen /lookup_constructor_gen /lookup_inductive_gen.
  rw /lookup_minductive_gen.
  case: gr => [kn|kn|ind|ind k]; try by move=> h; exists 0.
  all: rw (lookup_env_eta Σ).
  - case e: (lookup_env Σ _) => [[c|mdecl]|] /=; try by move=> h; exists 0.
    rw nth_error_map; case ei: nth_error => [idecl|] /=; last by move=> h; exists 0.
    have hd : declared_inductive Σ ind mdecl idecl.
    { split => //; exact: lookup_global_Some_if_In e. }
    have [_ hb] := on_declared_inductive hd.
    rw (ind_arity_eq hb) !destArity_it_mkProd_or_LetIn /=.
    move=> h; exists (context_assumptions ([] ,,, ind_params mdecl ,,, ind_indices idecl)).
    by rw (_ : (_ <=? _) = true) //; apply/Nat.leb_le; lia.
  - case e: (lookup_env Σ _) => [[c|mdecl]|] /=; try by move=> h; exists 0.
    rw nth_error_map; case ei: nth_error => [idecl|] /=; last by move=> h; exists 0.
    rw nth_error_map; case ec: nth_error => [cd|] /=; last by move=> h; exists 0.
    move=> h; exists (cstr_arity cd + ind_npars mdecl).
    by rw (_ : (_ <=? _) = true) //; apply/Nat.leb_le; lia.
Qed.

(** ** Eta-expansion of a closed head *)

Section Expand.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

Lemma is_open_term_lift1 (Γ : context) (d : context_decl) t : is_open_term Γ t -> is_open_term (Γ ,, d) (lift0 1 t).
Proof. rw !is_open_term_closedn_x /= => h; rw -Nat.add_1_r; exact: closedn_lift. Qed.

(** Two heads without free variables are related applied to some
    arguments if they are applied to [m] more. *)
Lemma convηx_expand hd hd' m :
  (forall n k, lift n k hd = hd) -> (forall n k, lift n k hd' = hd') ->
  (forall P, on_free_vars P hd) -> (forall P, on_free_vars P hd') ->
  forall Γ args,
  (forall Γ' args', #|args'| = #|args| + m -> Σ ;;; Γ' |- mkApps hd args' =ηx mkApps hd' args') ->
  is_closed_context Γ -> forallb (is_open_term Γ) args ->
  Σ ;;; Γ |- mkApps hd args =ηx mkApps hd' args.
Proof.
  move=> hl hl' ho ho'; elim: m => [|m ih] Γ args hfull hΓ hargs.
  { apply: hfull; lia. }
  pose Γ1 := Γ ,, vass eta_ann eta_dom.
  pose args1 := map (lift0 1) args ++ [tRel 0].
  have e x : (forall n k, lift n k x = x) ->
      tApp (lift0 1 (mkApps x args)) (tRel 0) = mkApps x args1.
  { by move=> hx; rw lift_mkApps hx /args1 mkApps_app. }
  have hΓ1 : is_closed_context Γ1 by rw /Γ1 on_free_vars_ctx_snoc hΓ.
  have hargs1 : forallb (is_open_term Γ1) args1.
  { rw /args1 forallb_app /= andb_true_r forallb_map.
    apply: (forallb_impl _ _ _ _ hargs) => x _.
    exact: (is_open_term_lift1 Γ (vass eta_ann eta_dom)). }
  have h1 : Σ ;;; Γ1 |- mkApps hd args1 =ηx mkApps hd' args1.
  { apply: (ih Γ1 args1 _ hΓ1 hargs1) => Γ' args' hlen; apply: hfull.
    rw hlen /args1 length_app length_map /=; lia. }
  have hop x : (forall P, on_free_vars P x) ->
      is_open_term Γ (tLambda eta_ann eta_dom (mkApps x args1)).
  { move=> hx; rw /= on_free_vars_mkApps hx /=.
    move: hargs1; apply: forallb_impl => y _.
    by rw /Γ1 /= -(on_free_vars_ext _ _ _ (shiftnP_S _ _)). }
  apply: (convSpecηx_trans _ _ _ (tLambda eta_ann eta_dom (mkApps hd args1)) _ hΓ (hop _ ho)).
  { rw -(e _ hl); apply: convηx_sym; apply: convηx_eta; exact: convη_eta. }
  apply: (convSpecηx_trans _ _ _ (tLambda eta_ann eta_dom (mkApps hd' args1)) _ hΓ (hop _ ho')).
  { exact: convSpecηx_Lambda_bd. }
  rw -(e _ hl'); apply: convηx_eta; exact: convη_eta.
Qed.

End Expand.

(** ** [compare_eta] is in [=ηx] *)

Section Main.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) {wfΣ : wf Σ}.

#[local] Abbreviation Eq napp := (eq_term_upto_univ_napp (eta_variance_env Σ.1)
  (compare_universe (global_ext_constraints Σ)) (compare_sort (global_ext_constraints Σ)) Conv napp).

Lemma open_snoc (Γ : context) d t :
  on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) t -> is_open_term (Γ ,, d) t.
Proof. by rw /= -(on_free_vars_ext _ _ _ (shiftnP_S _ _)). Qed.

Lemma closed_vass (Γ : context) na A :
  is_closed_context Γ -> is_open_term Γ A -> is_closed_context (Γ ,, vass na A).
Proof. by move=> h hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= hA. Qed.

Lemma closed_vdef (Γ : context) na d A :
  is_closed_context Γ -> is_open_term Γ d -> is_open_term Γ A ->
  is_closed_context (Γ ,, vdef na d A).
Proof.
  by move=> h hd hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= hd hA.
Qed.

Lemma eq_napp_construct_l pb napp i k u t :
  eq_term_upto_univ_napp (eta_variance_env Σ.1) (compare_universe (global_ext_constraints Σ))
    (compare_sort (global_ext_constraints Σ)) pb napp (tConstruct i k u) t ->
  ∑ u', (t = tConstruct i k u') × cmp_global_instance (eta_variance_env Σ.1)
    (compare_universe (global_ext_constraints Σ)) pb (ConstructRef i k) napp u u'.
Proof. move E: (tConstruct i k u) => t0 h; case: h E => // i0 k0 u0 u' hu [-> -> ->]; by exists u'. Qed.

Lemma convSpec_convSpecηx Γ t u : Σ ;;; Γ |- t =s u -> Σ ;;; Γ |- t =ηx u.
Proof. by move=> h; apply: convηx_eta; exact: convη_spec. Qed.

(** The induction hypothesis on a subterm, at zero arguments. *)
Definition IH0 (x : term) : Type := forall Γ y, Eq 0 x y -> is_closed_context Γ ->
  is_open_term Γ x -> is_open_term Γ y -> noevar x -> Σ ;;; Γ |- x =ηx y.

Lemma open_app_ctx (Γ Δ : context) x :
  on_free_vars (shiftnP #|Δ| (shiftnP #|Γ| xpred0)) x -> is_open_term (Γ ,,, Δ) x.
Proof. by move=> h; rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ _)). Qed.

(** (Co)fixpoints: first the types and bodies, keeping the names
    ([EtaJoinCongr.convSpecηx_Fix]), then the names ([convη_rel]). *)
Lemma eq_mfix_convηx Γ (mk : mfixpoint term -> term) mfix mfix' :
  (forall P m, on_free_vars P (mk m) =
     forallb (test_def (on_free_vars P) (on_free_vars (shiftnP #|m| P))) m) ->
  (forall m m', is_closed_context Γ -> is_open_term Γ (mk m) -> is_open_term Γ (mk m') ->
    All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηx d'.(dtype) &
     Σ ;;; Γ ,,, fix_context m |- d.(dbody) =ηx d'.(dbody)]) m m' ->
    Σ ;;; Γ |- mk m =ηx mk m') ->
  (forall m m', All2 relevance_def m m' -> Σ ;;; Γ |- mk m =ηx mk m') ->
  All (fun d => IH0 d.(dtype) × IH0 d.(dbody)) mfix ->
  eq_mfixpoint (Eq 0) mfix mfix' ->
  is_closed_context Γ -> is_open_term Γ (mk mfix) -> is_open_term Γ (mk mfix') ->
  forallb (test_def noevar noevar) mfix ->
  Σ ;;; Γ |- mk mfix =ηx mk mfix'.
Proof.
  move=> hfv hcong hrel hih heq hΓ hl hr hn.
  have hlen := All2_length heq.
  move: (hl) (hr); rw !hfv -hlen => /forallb_All hl' /forallb_All hr'.
  have hΓf : is_closed_context (Γ ,,, fix_context mfix).
  { rw on_free_vars_ctx_app hΓ /=; apply: on_free_vars_fix_context.
    by apply: (All_impl hl') => d /andP[h1 h2]; rw /test_def h1 /=. }
  have hop x : on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0)) x ->
      is_open_term (Γ ,,, fix_context mfix) x.
  { by move=> h; apply: open_app_ctx; rw fix_context_length. }
  have hall := All2_All_mix_left (All_mix hih (All_mix hl' (forallb_All _ _ hn)))
    (All2_All_mix_right hr' heq).
  (* The intermediate list: the names of [mfix], the rest of [mfix']. *)
  have [mid [h1 h2]] : {mid & All2 (fun d y => [× y.(dname) = d.(dname), y.(rarg) = d.(rarg),
       Σ ;;; Γ |- d.(dtype) =ηx y.(dtype) &
       Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηx y.(dbody)]) mfix mid ×
      All2 (fun y d' => relevance_def y d' × test_def (is_open_term Γ)
        (on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0))) y) mid mfix'}.
  { apply: (All2_split _ _ _ _ _ _ hall) => d d'
      [[[ih1 ih2] [/andP[ho1 ho2] /andP[hn1 hn2]]] [[e1 [e2 [er _]]] /andP[ho1' ho2']]].
    exists {| dname := d.(dname); dtype := d'.(dtype); dbody := d'.(dbody); rarg := d.(rarg) |}.
    split.
    - split => //=.
      + exact: (ih1 Γ _ e1 hΓ ho1 ho1' hn1).
      + exact: (ih2 _ _ e2 hΓf (hop _ ho2) (hop _ ho2') hn2).
    - by split; [split|rw /test_def /= ho1' ho2']. }
  have hmid : is_open_term Γ (mk mid).
  { rw hfv -(All2_length h1); apply: All_forallb.
    by apply: (All2_All_left h2) => y d' [_ h]. }
  apply: (convSpecηx_trans _ _ _ (mk mid) _ hΓ hmid).
  - exact: hcong.
  - by apply: hrel; apply: (All2_impl h2) => y d' [].
Qed.

(** Matches: first the components, keeping the universe instance and
    the names of the binder contexts ([EtaJoinCongr.convSpecηx_Case]),
    then those ([cumul_Case]). *)
Lemma eq_case_convηx Γ ci p p' c c' brs brs' :
  All IH0 p.(pparams) -> IH0 p.(preturn) -> IH0 c -> All (fun br => IH0 br.(bbody)) brs ->
  eq_predicate (Eq 0) (compare_universe (global_ext_constraints Σ) Conv) p p' ->
  Eq 0 c c' -> eq_branches (Eq 0) brs brs' ->
  is_closed_context Γ -> is_open_term Γ (tCase ci p c brs) ->
  is_open_term Γ (tCase ci p' c' brs') -> noevar (tCase ci p c brs) ->
  Σ ;;; Γ |- tCase ci p c brs =ηx tCase ci p' c' brs'.
Proof.
  case: p p' => [pars u ctx ret] [pars' u' ctx' ret'] /= ihp ihr ihc ihb
    [/= hpars [hu [hctx hret]]] hc hbrs hΓ.
  move=> /and5P[hpl hctxl hrl hcl hbl] /and5P[hpr hctxr hrr hcr hbr]
    /andP[/andP[/andP[/andP[npl nctx] nr] nc] nb].
  have hlp := All2_length hpars.
  have hlc : #|ctx| = #|ctx'| := All2_length hctx.
  have hctxΓ bctx : test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pars| bctx ->
      is_closed_context (Γ ,,, inst_case_context pars u bctx).
  { move=> h; rw on_free_vars_ctx_app hΓ /=; exact: on_free_vars_ctx_inst_case_context. }
  have hopc bctx x : on_free_vars (shiftnP #|bctx| (shiftnP #|Γ| xpred0)) x ->
      is_open_term (Γ ,,, inst_case_context pars u bctx) x.
  { by move=> h; apply: open_app_ctx; rw inst_case_context_length. }
  have hall := All2_All_mix_left (All_mix ihb (All_mix (forallb_All _ _ hbl) (forallb_All _ _ nb)))
    (All2_All_mix_right (forallb_All _ _ hbr) hbrs).
  pose P0 := fun k : nat => on_free_vars (closedP k xpredT).
  (* The intermediate branches: the contexts of [brs], the bodies of [brs']. *)
  have [brsm [h1 h2]] : {brsm & All2 (fun br y => (y.(bcontext) = br.(bcontext)) ×
        Σ ;;; Γ ,,, inst_case_branch_context
          {| pparams := pars; puinst := u; pcontext := ctx; preturn := ret |} br
        |- br.(bbody) =ηx y.(bbody)) brs brsm ×
      All2 (fun y br' => [× eq_context_upto_names y.(bcontext) br'.(bcontext),
        y.(bbody) = br'.(bbody) & test_context_k P0 #|pars| y.(bcontext) &&
        on_free_vars (shiftnP #|y.(bcontext)| (shiftnP #|Γ| xpred0)) y.(bbody)]) brsm brs'}.
  { apply: (All2_split _ _ _ _ _ _ hall) => br br'
      [[ih [/andP[hk hb] /andP[_ nbb]]] [[ec eb] /andP[_ hb']]].
    exists {| bcontext := br.(bcontext); bbody := br'.(bbody) |}; split.
    - split => //=; apply: (ih _ _ eb (hctxΓ _ hk) (hopc _ _ hb)) => //.
      by apply: hopc; rw (All2_length ec).
    - split => //=; rw hk /=; by rw (All2_length ec). }
  pose pm := {| pparams := pars'; puinst := u; pcontext := ctx; preturn := ret' |}.
  have hmid : is_open_term Γ (tCase ci pm c' brsm).
  { rw /= hpr -hlp hrl hcr /= hlc hctxr /=; apply: All_forallb.
    by apply: (All2_All_left h2) => y br' [_ _ h]. }
  apply: (convSpecηx_trans _ _ _ (tCase ci pm c' brsm) _ hΓ hmid).
  - apply: convSpecηx_Case => //=.
    + by rw hpl hctxl hrl hcl hbl.
    + have := All2_All_mix_left (All_mix ihp (All_mix (forallb_All _ _ hpl) (forallb_All _ _ npl)))
        (All2_All_mix_right (forallb_All _ _ hpr) hpars).
      move=> h; apply: (All2_impl h) => x y [[ih [hx nx]] [e hy]].
      exact: (ih Γ y e hΓ hx hy nx).
    + apply: (ihr _ _ hret (hctxΓ _ hrl) (hopc _ _ hctxl) _ nr); apply: hopc; by rw hlc.
    + exact: (ihc Γ c' hc hΓ hcl hcr nc).
  - apply: convSpec_convSpecηx; apply: cumul_Case.
    + split; [|split; [exact: hu|split; [exact: hctx|exact: cumul_Refl]]].
      by apply: All2_refl => x; exact: cumul_Refl.
    + exact: cumul_Refl.
    + apply: (All2_impl h2) => y br' [e1 e2 _]; split => //; rw e2; exact: cumul_Refl.
Qed.

Lemma eq_eta_convηx t napp u args Γ :
  Eq napp t u -> #|args| = napp -> is_closed_context Γ ->
  is_open_term Γ (mkApps t args) -> is_open_term Γ (mkApps u args) -> noevar t ->
  Σ ;;; Γ |- mkApps t args =ηx mkApps u args.
Proof.
  have hmk Γ0 t0 u0 args0 :
      Σ ;;; Γ0 |- t0 =ηx u0 -> Σ ;;; Γ0 |- mkApps t0 args0 =ηx mkApps u0 args0.
  { exact: convSpecηx_mkApps_l. }
  have hrefl Γ0 l : All2 (fun x y => Σ ;;; Γ0 |- x =s y) l l.
  { by apply: All2_refl => x; exact: cumul_Refl. }
  have hIH x : (forall napp u args Γ, Eq napp x u -> #|args| = napp -> is_closed_context Γ ->
      is_open_term Γ (mkApps x args) -> is_open_term Γ (mkApps u args) -> noevar x ->
      Σ ;;; Γ |- mkApps x args =ηx mkApps u args) -> IH0 x.
  { by move=> ih Γ0 y e; exact: (ih 0 y [] Γ0 e erefl). }
  elim/term_forall_list_ind: t napp u args Γ.
  1,2: by move=> ? napp u args Γ h; depelim h => *; exact: convSpecηx_refl.
  1: by [].
  - move=> s napp u args Γ h; depelim h => *; apply: hmk; apply: convSpec_convSpecηx.
    exact: cumul_Sort.
  - move=> na A ihA B ihB napp u args Γ /eq_napp_prod_l [na' [A' [B' [-> _ eA eB]]]] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    move: (hl) (hr) hn => /= /andP[hA hB] /andP[hA' hB'] /andP[nA nB].
    apply: convSpecηx_Prod => //.
    + exact: (ihA 0 A' [] Γ eA erefl hΓ hA hA' nA).
    + exact: (ihB 0 B' [] _ eB erefl (closed_vass _ _ _ hΓ hA) (open_snoc _ _ _ hB)
        (open_snoc _ _ _ hB') nB).
  - move=> na A ihA B ihB napp u args Γ /eq_napp_lambda_l [na' [A' [B' [-> _ eA eB]]]] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    move: (hl) (hr) hn => /= /andP[hA hB] /andP[hA' hB'] /andP[nA nB].
    apply: convSpecηx_Lambda => //.
    + exact: (ihA 0 A' [] Γ eA erefl hΓ hA hA' nA).
    + exact: (ihB 0 B' [] _ eB erefl (closed_vass _ _ _ hΓ hA) (open_snoc _ _ _ hB)
        (open_snoc _ _ _ hB') nB).
  - move=> na d ihd A ihA b ihb napp u args Γ
      /eq_napp_letin_l [na' [d' [A' [b' [-> _ ed eA eb]]]]] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    move: (hl) (hr) hn => /= /and3P[hd hA hb] /and3P[hd' hA' hb'] /andP[/andP[nd nA] nb].
    apply: convSpecηx_LetIn => //.
    + exact: (ihd 0 d' [] Γ ed erefl hΓ hd hd' nd).
    + exact: (ihA 0 A' [] Γ eA erefl hΓ hA hA' nA).
    + exact: (ihb 0 b' [] _ eb erefl (closed_vdef _ _ _ _ hΓ hd hA) (open_snoc _ _ _ hb)
        (open_snoc _ _ _ hb') nb).
  - move=> f a ihf iha napp u args Γ /eq_napp_app_l [f' [a' [-> ef ea]]] hlen hΓ hl hr
      /= /andP[nf na].
    have := hl; rw on_free_vars_mkApps => /andP[/= /andP[hf ha] hargs].
    have := hr; rw on_free_vars_mkApps => /andP[/= /andP[hf' ha'] _].
    have hmid : is_open_term Γ (mkApps f' (a :: args)).
    { by rw on_free_vars_mkApps hf' /= ha hargs. }
    apply: (convSpecηx_trans _ _ _ (mkApps f' (a :: args)) _ hΓ hmid).
    + apply: (ihf (S napp) f' (a :: args) Γ ef _ hΓ hl hmid nf); by rw /= hlen.
    + apply: (hmk _ (tApp f' a)); apply: convSpecηx_App_r.
      exact: (iha 0 a' [] Γ ea erefl hΓ ha ha' na).
  - move=> c u napp u0 args Γ /eq_napp_const_l [u' [-> hu]] *; apply: hmk.
    apply: convSpec_convSpecηx; exact: cumul_Const.
  - move=> i u napp u0 args Γ /eq_napp_ind_l [u' [-> hu]] hlen hΓ.
    rw !on_free_vars_mkApps => /andP[_ hargs] _ _.
    have [m hm] := cmp_global_instance_eta_inv _ _ _ _ _ _ _ hu.
    apply: (convηx_expand Σ _ _ m) => // Γ' args' hlen'.
    apply: convSpec_convSpecηx; apply: cumul_Ind; last exact: hrefl.
    by rw /cumul_Ind_univ hlen' hlen.
  - move=> i k u napp u0 args Γ /eq_napp_construct_l [u' [-> hu]] hlen hΓ.
    rw !on_free_vars_mkApps => /andP[_ hargs] _ _.
    have [m hm] := cmp_global_instance_eta_inv _ _ _ _ _ _ _ hu.
    apply: (convηx_expand Σ _ _ m) => // Γ' args' hlen'.
    apply: convSpec_convSpecηx; apply: cumul_Construct; last exact: hrefl.
    by rw /cumul_Construct_univ hlen' hlen.
  - move=> ci p hp c ihc brs hb napp u args Γ /eq_napp_case_l [p' [c' [brs' [-> ep ec eb]]]] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    case: hp => [hpp [_ hpr]].
    apply: (eq_case_convηx Γ ci p p' c c' brs brs') => //.
    + by apply: (All_impl hpp) => x; exact: hIH.
    + exact: hIH.
    + exact: hIH.
    + by apply: (All_impl hb) => br [_ ih]; exact: hIH.
  - move=> pr c ihc napp u args Γ /eq_napp_proj_l [c' [-> ec]] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    apply: convSpecηx_Proj; exact: (ihc 0 c' [] Γ ec erefl hΓ hl hr hn).
  - move=> m idx hm napp u args Γ /eq_napp_fix_l [m' [-> hm']] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    apply: (eq_mfix_convηx Γ (fun m => tFix m idx)) => //.
    + by move=> m1 m1' *; exact: convSpecηx_Fix.
    + by move=> m1 m1' h; apply: convηx_eta; apply: convη_rel; exact: relevance_Fix.
    + apply: (All_impl hm) => d [ih1 ih2]; split => Γ0 y e hΓ0 hx hy nx.
      * exact: (ih1 0 y [] Γ0 e erefl hΓ0 hx hy nx).
      * exact: (ih2 0 y [] Γ0 e erefl hΓ0 hx hy nx).
  - move=> m idx hm napp u args Γ /eq_napp_cofix_l [m' [-> hm']] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    apply: (eq_mfix_convηx Γ (fun m => tCoFix m idx)) => //.
    + by move=> m1 m1' *; exact: convSpecηx_CoFix.
    + by move=> m1 m1' h; apply: convηx_eta; apply: convη_rel; exact: relevance_CoFix.
    + apply: (All_impl hm) => d [ih1 ih2]; split => Γ0 y e hΓ0 hx hy nx.
      * exact: (ih1 0 y [] Γ0 e erefl hΓ0 hx hy nx).
      * exact: (ih2 0 y [] Γ0 e erefl hΓ0 hx hy nx).
  - move=> p hp napp u args Γ /eq_napp_prim_l [p' [-> hp']] _ hΓ.
    rw !on_free_vars_mkApps => /andP[hl _] /andP[hr _] hn; apply: hmk.
    case: hp' hp hl hr hn => [i|f|s|a a' hu hd hty hv].
    1-3: by move=> *; exact: convSpecηx_refl.
    cbn => [[ihty [ihd ihv]]] /andP[/andP[hvs hd0] hty0] /andP[/andP[hvs' hd0'] hty0']
      /andP[/andP[nty nd] nvs].
    pose am := {| array_universe := array_universe a; array_type := array_type a';
                  array_default := array_default a'; array_value := array_value a' |}.
    have hvs2 : All2 (convSpecηx Σ Γ) (array_value a) (array_value a').
    { have h3 := All_mix ihv (All_mix (forallb_All _ _ hvs) (forallb_All _ _ nvs)).
      have h4 := All2_All_mix_left h3 (All2_All_mix_right (forallb_All _ _ hvs') hv).
      apply: (All2_impl h4) => x y [[ih [hx nx]] [hxy hy]].
      exact: (ih 0 y [] Γ hxy erefl hΓ hx hy nx). }
    apply: (convSpecηx_trans _ _ _ (tPrim (primArray; primArrayModel am)) _ hΓ).
    { by cbn; rw hvs' hd0' hty0'. }
    { apply: convSpecηx_Array => //=.
      - by cbn; rw hvs hd0 hty0.
      - by cbn; rw hvs' hd0' hty0'.
      - exact: (ihd 0 _ [] Γ hd erefl hΓ hd0 hd0' nd).
      - exact: (ihty 0 _ [] Γ hty erefl hΓ hty0 hty0' nty). }
    apply: convSpec_convSpecηx; apply: cumul_Prim; constructor => //=.
    1,2: exact: cumul_Refl.
    exact: hrefl.
Qed.

Lemma compare_eta_convηx Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u -> noevar t ->
  compare_eta Σ.1 (global_ext_constraints Σ) t u -> Σ ;;; Γ |- t =ηx u.
Proof. by move=> hΓ ht hu hn h; exact: (eq_eta_convηx t 0 u [] Γ h). Qed.

End Main.
