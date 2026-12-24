(** * [case_bodies_meta] from [eta_inv]

    [case_bodies_meta_of_inv]: the hypothesis [VmEta.case_bodies_meta] (the
    return-type and branch part of [VmInv.em_frame_case]) holds under
    [wf Σ], [VmInv.noncumul_inds Σ] and [EtaInvPrim.eta_inv_p Σ] (the eta
    inversions with the primitive rules, for the extended typing, from
    [RewMeta.eta_inv_x] by [EtaInvPrim.eta_inv_x_p]), with the metatheory
    of the extended typing ([RewMeta.rew_meta], [RewMeta.rew_sr]); hence
    [eta_meta_of_inv'] derives [VmInv.eta_meta] from [eta_inv] and
    [VmEta.clos_prod] alone, and, [clos_prod] being proved
    ([VmEta.clos_prod_of_wf]), [eta_meta_of_inv''] from [eta_inv] alone;
    then [R_vm_vm_inv_of_inv]: [R_vm] is an invariant of the conversion
    test ([VmInv.vm_inv]) under [wf Σ], [noncumul_inds Σ] and [eta_inv_p Σ]
    ([R_vm_vm_inv_of_inv_x]: from [eta_inv_x]).

    Below two matches with spine-convertible scrutinees, [VmEtaSpine]
    gives the same inductive type, eta-convertible parameters and binder
    contexts equal up to names, and universe instances equal in the
    constraints ([VmEtaSpine.em_frame_case_inst], from [noncumul_inds]).
    Then:
    - {b Return types.} Both are typed by sorts, in
      [Γ ,,, inst_case_predicate_context p1] and in
      [Γ2 ,,, inst_case_predicate_context p2]; these contexts are related
      by [ctx_eta] ([ctx_eta_inst_case_univ]): the binder context has no let-in
      (the hypothesis [is_assumption_context] of [frame_rel]) and its types
      are instantiated with eta-convertible parameters below [k] binders
      ([conv_subst_k]).
    - {b Annotations.} [ci_ind] and [ci_npar] are equal; the relevances
      [ci_relevance] are not compared ([=η] ignores them, as Rocq's kernel
      does, Spec/ConvEta.v).
    - {b Branches.} Each body is typed by [case_branch_type] in the
      instantiated branch context ([ctx_eta_inst_case_univ] again); the two
      branch types are eta-convertible ([conv_branch_type_univ]): lifted
      predicates ([VmEtaSpine.conv_ptm], weakening), indices of the
      constructor instantiated with the two parameter lists
      ([conv_subst_k], their scoping from the declaration:
      [open_branch_indices]), and the constructor applied to the lifted
      parameters and the same arguments.

    [conv_subst_k] is the beta trick of [VmEtaSpine.conv_subst_args]
    ([subst0 (rev s) N] for eta-convertible [s]) after weakening the
    substituted terms by [k] and renaming the [k] inner variables of the
    term above the substituted ones ([subst_k_perm]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICWellScopedCumulativity PCUICSigmaCalculus PCUICClosed PCUICClosedTyp PCUICInversion
  PCUICConversion PCUICSR PCUICValidity PCUICCasesContexts PCUICOnFreeVarsConv PCUICGlobalEnv
  PCUICWeakeningEnvTyp.
From VMC.Spec Require Import ConvEta ConvEtaWeak EtaInv RewRules RewTyping RewPrim RewMeta RewMetaProved EtaInvPrim.
From VMC.Lambda Require Import Translate Conv VmInv VmEtaCtor VmEtaSpine VmEta.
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

(** ** Substitution below binders as a substitution at depth 0 *)

(** The renaming that moves [k] inner variables above [n] outer ones. *)
Definition perm_ren (k n : nat) (i : nat) : nat :=
  if i <? k then n + i else if i <? k + n then i - k else i.

Lemma subst_k_perm s k t :
  subst s k t = subst0 (map (lift0 k) s) (rename (perm_ren k #|s|) t).
Proof.
rw subst_inst_aux subst0_inst rename_inst rename_inst_assoc.
apply: inst_ext => i; rw /subst_compose /ren /perm_ren /up /subst_fn /=.
case: (Nat.ltb_spec i k) => Hik.
- have -> : (k <=? i) = false by apply/Nat.leb_spec0; lia.
  rw subst_consn_ge; first by rw length_map; lia.
  by rw length_map /ids; f_equal; lia.
- have -> : (k <=? i) = true by apply/Nat.leb_spec0; lia.
  case: (Nat.ltb_spec i (k + #|s|)) => Hin.
  + rw subst_consn_lt; first by rw length_map; lia.
    rw /subst_fn nth_error_map.
    have [x Hx] : exists x, nth_error s (i - k) = Some x.
    { by case E: nth_error => [x|]; [exists x|move/nth_error_None: E; lia]. }
    by rw Hx /= lift0_rename.
  + rw subst_consn_ge; first by rw length_map; lia.
    have -> : nth_error s (i - k) = None by apply/nth_error_None; lia.
    by rw length_map /ids /=; f_equal; lia.
Qed.

Section CaseBodies.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).

Local Abbreviation conv_sq := (conv_sq Σ).

Lemma open_ext n m P t :
  on_free_vars (shiftnP n (shiftnP m P)) t = on_free_vars (shiftnP (n + m) P) t.
Proof. exact: on_free_vars_ext (shiftnP_add _ _ _). Qed.

(** ** Substitution of eta-convertible terms below binders

    [subst s1 k X =η subst s2 k X] in [Γ ,,, Δ] ([#|Δ| = k]), by the beta
    trick of [VmEtaSpine.conv_subst_args] on [X] with its [k] inner variables
    renamed above the substituted ones ([subst_k_perm]). *)
Lemma conv_subst_k Γ Δ k s1 s2 X :
  #|Δ| = k -> is_closed_context (Γ ,,, Δ) -> Forall2 (conv_sq Γ) s1 s2 ->
  forallb (is_open_term Γ) s1 -> forallb (is_open_term Γ) s2 ->
  on_free_vars (shiftnP (k + #|s1| + #|Γ|) xpred0) X ->
  conv_sq (Γ ,,, Δ) (subst s1 k X) (subst s2 k X).
Proof.
move=> Ek HΔ H12 Ho1 Ho2 HX.
have Hl : #|s2| = #|s1| by elim: H12 => //= ? ? ? ? _ _ ->.
rw (subst_k_perm s1) (subst_k_perm s2) Hl.
rw -[map (lift0 k) s1]List.rev_involutive -[map (lift0 k) s2]List.rev_involutive.
have Hlift : forall t, is_open_term Γ t -> is_open_term (Γ ,,, Δ) (lift0 k t).
{ move=> t Ht; have := is_open_term_lift Γ [] Δ t; rw /= Ek; exact. }
apply: (conv_subst_args Σ wfΣ) => //.
- apply: Forall2_rev; elim: H12 Ho1 Ho2 => [|a1 a2 l1 l2 [Ha] _ IH] //= /andP [Ha1 Hl1] /andP [Ha2 Hl2].
  constructor; last exact: IH.
  by constructor; rw -Ek; apply: (convSpecηp_lift0 Σ wfΣ).
- rw forallb_rev forallb_map; apply: forallb_impl Ho1 => t _; exact: Hlift.
- rw forallb_rev forallb_map; apply: forallb_impl Ho2 => t _; exact: Hlift.
- rw on_free_vars_rename; apply: on_free_vars_impl HX => i.
  rw /= /shiftnP /perm_ren !length_app List.length_rev length_map sprop_ctx_length Ek.
  repeat case: (Nat.ltb_spec _ _) => //=; lia.
Qed.

(** ** Terms equal up to universes *)

Lemma open_eq_univ (Γ : context) t u :
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv t u ->
  is_open_term Γ t -> is_open_term Γ u.
Proof. exact: PCUICConfluence.eq_term_upto_univ_napp_on_free_vars. Qed.

Lemma conv_eq_univ Γ t u :
  is_closed_context Γ -> is_open_term Γ t ->
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv t u -> conv_sq Γ t u.
Proof.
move=> HΓ Ht Heq; constructor; apply: convηp_eta; apply: convη_spec.
apply: cumulAlgo_cumulSpec; apply: ws_cumul_pb_compare => //.
exact: open_eq_univ Heq Ht.
Qed.

Lemma eq_subst_instance_k s k T u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv (subst s k T@[u1]) (subst s k T@[u2]).
Proof.
move=> Hu; apply: eq_term_upto_univ_substs => //.
- exact: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance.
- by apply: All2_refl => ?; reflexivity.
Qed.

Lemma eq_inds_univ ind u1 u2 l :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  All2 (eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv) (inds ind u1 l) (inds ind u2 l).
Proof.
move=> Hu; rw /inds; elim: #|l| => [|n IH] //=; constructor => //.
by constructor; apply: cmp_instance_opt_variance.
Qed.

Lemma eq_expand_lets_k_univ Δ k t1 t2 u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv t1 t2 ->
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv
    (expand_lets_k Δ@[u1] k t1) (expand_lets_k Δ@[u2] k t2).
Proof.
move=> Hu Ht; rw /expand_lets_k -!PCUICUnivSubst.subst_instance_extended_subst
  !context_assumptions_subst_instance !subst_instance_length.
apply: eq_term_upto_univ_substs => //.
- exact: eq_term_upto_univ_lift.
- apply: All2_map; apply: All2_refl => x.
  exact: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance.
Qed.

(** The type of a branch at two instances equal in the constraints. *)
Lemma eq_branch_type_univ ind mdecl idecl pars u1 u2 bctx ptm i cdecl :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv
    (case_branch_type_gen ind mdecl idecl pars u1 bctx ptm i cdecl).2
    (case_branch_type_gen ind mdecl idecl pars u2 bctx ptm i cdecl).2.
Proof.
move=> Hu; rw /case_branch_type_gen /=.
apply: eq_term_upto_univ_mkApps; first reflexivity.
apply: All2_app.
- rw !map_map; apply: All2_map; apply: All2_refl => x /=.
  apply: eq_term_upto_univ_substs => //; last by apply: All2_refl => ?; reflexivity.
  apply: eq_expand_lets_k_univ => //.
  apply: eq_term_upto_univ_substs => //; last exact: eq_inds_univ.
  exact: PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance.
- constructor => //; apply: eq_term_upto_univ_mkApps.
  + by constructor; apply: cmp_instance_opt_variance.
  + by apply: All2_refl => ?; reflexivity.
Qed.

Lemma ofv_subst_k p k s t :
  forallb (on_free_vars p) s -> on_free_vars (shiftnP (k + #|s|) p) t ->
  on_free_vars (shiftnP k p) (subst s k t).
Proof.
move=> Hs Ht; apply: on_free_vars_impl (on_free_vars_subst_gen _ p _ k _ Hs Ht) => i.
rw /substP /shiftnP /strengthenP /=.
case: (Nat.ltb_spec i k) => //= Hk.
have -> : i + #|s| - (k + #|s|) = i - k by lia.
by case: (Nat.ltb_spec _ _) => /= [|_]; [lia | case: (p (i - k))].
Qed.

(** ** Instantiated binder contexts up to eta *)

Lemma inst_case_context_cons pars u d ctx :
  inst_case_context pars u (d :: ctx) =
  inst_case_context pars u ctx ,, subst_decl (List.rev pars) #|ctx| (subst_instance u d).
Proof. by rw /inst_case_context subst_context_snoc; len; rw Nat.add_0_r. Qed.

(** Binder contexts without let-ins, equal up to names, instantiated with
    eta-convertible parameters (and the same universe instance). *)
Lemma ctx_eta_inst_case Γ Γ2 pars1 pars2 u ctx1 ctx2 :
  is_closed_context (Γ ,,, inst_case_context pars1 u ctx1) ->
  ctx_etap Σ Γ Γ2 -> Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  eq_context_upto_names ctx1 ctx2 -> Translate.is_assumption_context ctx1 ->
  on_free_vars_ctx (closedP #|pars1| xpredT) ctx1 ->
  ctx_etap Σ (Γ ,,, inst_case_context pars1 u ctx1) (Γ2 ,,, inst_case_context pars2 u ctx2).
Proof.
move=> + Hc Hp Ho1 Ho2 He; elim: He => [|d1 d2 c1 c2 Hd He IH] // HΓ.
rw !inst_case_context_cons -(All2_length He).
move: HΓ; rw inst_case_context_cons on_free_vars_ctx_snoc => /andP [HΓ _].
case: Hd => [na na' T Ena|na na' b T Ena] //= Ha.
rw on_free_vars_ctx_snoc => /andP [Hc1 HT].
have HT' : on_free_vars (shiftnP (#|c1| + #|List.rev pars1| + #|Γ|) xpred0) (subst_instance u T).
{ move: HT; rw /on_free_vars_decl /test_decl /= on_free_vars_subst_instance List.length_rev => HT.
  apply: on_free_vars_impl HT => i; rw /shiftnP /closedP.
  by repeat case: (Nat.ltb_spec _ _) => //=; lia. }
have [H] := conv_subst_k Γ (inst_case_context pars1 u c1) #|c1| (List.rev pars1) (List.rev pars2)
  (subst_instance u T) (inst_case_context_length _ _ _) HΓ (Forall2_rev _ _ _ _ _ Hp)
  ltac:(by rw forallb_rev) ltac:(by rw forallb_rev) HT'.
by apply: (ctx_etap_cons Σ); [exact: IH | done | exact: H].
Qed.

(** [ctx_eta_inst_case] at two instances equal in the constraints: each
    type is first instantiated with the other parameters, then with the
    other instance ([eq_subst_instance_k]). *)
Lemma ctx_eta_inst_case_univ Γ Γ2 pars1 pars2 u1 u2 ctx1 ctx2 :
  is_closed_context (Γ ,,, inst_case_context pars1 u1 ctx1) ->
  ctx_etap Σ Γ Γ2 -> Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  eq_context_upto_names ctx1 ctx2 -> Translate.is_assumption_context ctx1 ->
  on_free_vars_ctx (closedP #|pars1| xpredT) ctx1 ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  ctx_etap Σ (Γ ,,, inst_case_context pars1 u1 ctx1) (Γ2 ,,, inst_case_context pars2 u2 ctx2).
Proof.
move=> + Hc Hp Ho1 Ho2 He + + Hu; elim: He => [|d1 d2 c1 c2 Hd He IH] // HΓ.
rw !inst_case_context_cons -(All2_length He).
move: HΓ; rw inst_case_context_cons on_free_vars_ctx_snoc => /andP [HΓ _].
case: Hd => [na na' T Ena|na na' b T Ena] //= Ha.
rw on_free_vars_ctx_snoc => /andP [Hc1 HT].
have Hl : #|pars2| = #|pars1| by elim: Hp => //= ? ? ? ? _ _ ->.
have HT' u : on_free_vars (shiftnP (#|c1| + #|List.rev pars1| + #|Γ|) xpred0) (subst_instance u T).
{ move: HT; rw /on_free_vars_decl /test_decl /= on_free_vars_subst_instance List.length_rev => HT.
  apply: on_free_vars_impl HT => i; rw /shiftnP /closedP.
  by repeat case: (Nat.ltb_spec _ _) => //=; lia. }
have HB : is_open_term (Γ ,,, inst_case_context pars1 u1 c1) (subst (List.rev pars2) #|c1| T@[u1]).
{ rw /= length_app inst_case_context_length -open_ext.
  apply: ofv_subst_k; first by rw forallb_rev.
  rw open_ext !List.length_rev Hl; move: (HT' u1); rw List.length_rev; exact. }
have H := conv_subst_k Γ (inst_case_context pars1 u1 c1) #|c1| (List.rev pars1) (List.rev pars2)
  (subst_instance u1 T) (inst_case_context_length _ _ _) HΓ (Forall2_rev _ _ _ _ _ Hp)
  ltac:(by rw forallb_rev) ltac:(by rw forallb_rev) (HT' u1).
have [H'] := conv_trans Σ _ _ _ _ HΓ HB H (conv_eq_univ _ _ _ HΓ HB (eq_subst_instance_k _ _ _ _ _ Hu)).
by apply: (ctx_etap_cons Σ); [exact: IH | done | exact: H'].
Qed.

(** ** Scoping of the indices of a branch type *)

(** The indices of the type of the branch for [cdecl], before the parameters
    are substituted: their free variables are the [#|cstr_args cdecl|]
    arguments and the parameters. *)
Lemma open_branch_indices P ind i mdecl idecl cdecl u :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  forallb (on_free_vars (shiftnP (#|cstr_args cdecl| + context_assumptions (ind_params mdecl)) P))
    (map (expand_lets_k (subst_instance u (ind_params mdecl)) #|cstr_args cdecl|)
      (map (subst (inds (inductive_mind ind) u (ind_bodies mdecl)) (#|ind_params mdecl| + #|cstr_args cdecl|))
        (map (subst_instance u) (cstr_indices cdecl)))).
Proof.
move=> decli.
have := declared_constructor_closed_indices (wfΣ := wfΣ) decli.
rw !forallb_map => H; apply: forallb_impl H => x _ Hx.
rw /expand_lets_k -open_ext -(context_assumptions_subst_instance u).
apply: ofv_subst_k.
- apply: foron_free_vars_extended_subst.
  rw on_free_vars_ctx_subst_instance.
  apply: closed_ctx_on_free_vars; apply: declared_inductive_closed_params.
  exact: decli.1.
- rw extended_subst_length open_ext subst_instance_length (Nat.add_comm _ (context_assumptions _)).
  apply: on_free_vars_lift_impl.
  rw Nat.add_comm; apply: ofv_subst_k.
  + apply: forallb_impl closed_inds => t _ Ht; exact: closed_on_free_vars.
  + rw on_free_vars_subst_instance; apply: closedn_on_free_vars.
    by apply: (closed_upwards _ Hx); len; lia.
Qed.

(** ** Branch types *)

Lemma conv_lift0 Γ Δ t u :
  is_closed_context (Γ ,,, Δ) -> is_open_term Γ t -> is_open_term Γ u ->
  conv_sq Γ t u -> conv_sq (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u).
Proof. by move=> HΔ Ht Hu [H]; constructor; apply: (convSpecηp_lift0 Σ wfΣ). Qed.

Lemma Forall2_conv_lift0 Γ Δ l1 l2 :
  is_closed_context (Γ ,,, Δ) -> forallb (is_open_term Γ) l1 -> forallb (is_open_term Γ) l2 ->
  Forall2 (conv_sq Γ) l1 l2 -> Forall2 (conv_sq (Γ ,,, Δ)) (map (lift0 #|Δ|) l1) (map (lift0 #|Δ|) l2).
Proof.
move=> HΔ + + H; elim: H => [|a1 a2 l1' l2' Ha _ IH] //= /andP [Ha1 Hl1] /andP [Ha2 Hl2].
by constructor; [exact: conv_lift0 | exact: IH].
Qed.

Lemma Forall2_conv_refl Γ l : Forall2 (conv_sq Γ) l l.
Proof. by elim: l => [|a l IH]; constructor => //; exact: conv_refl. Qed.

(** The types of the branches for the same constructor of two matches with
    eta-convertible parameters and predicates. *)
Lemma conv_branch_type Γ Δ ind mdecl idecl pars1 pars2 u bctx1 bctx2 ptm1 ptm2 i cdecl :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  #|pars1| = context_assumptions (ind_params mdecl) ->
  #|Δ| = #|cstr_args cdecl| -> is_closed_context (Γ ,,, Δ) ->
  Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  is_open_term Γ ptm1 -> is_open_term Γ ptm2 -> conv_sq Γ ptm1 ptm2 ->
  is_open_term (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars1 u bctx1 ptm1 i cdecl).2 ->
  is_open_term (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars2 u bctx2 ptm2 i cdecl).2 ->
  conv_sq (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars1 u bctx1 ptm1 i cdecl).2
                    (case_branch_type_gen ind mdecl idecl pars2 u bctx2 ptm2 i cdecl).2.
Proof.
move=> decli Hn Hm HΔ Hp Ho1 Ho2 Ht1 Ht2 Ht Hb1 Hb2.
have Hl : #|pars2| = #|pars1| by elim: Hp => //= ? ? ? ? _ _ ->.
move: Hb1 Hb2; rw /case_branch_type_gen /= -Hm.
set Xs := map (expand_lets_k _ _) _.
move=> Hb1 Hb2; apply: mkApps_conv => //.
{ exact: conv_lift0. }
move: Hb1 Hb2; rw !on_free_vars_mkApps !forallb_app /= !andbT => /andP [_ /andP [_ Hc1]] /andP [_ /andP [_ Hc2]].
apply: Forall2_app; last first.
{ constructor => //; apply: mkApps_conv => //; first exact: conv_refl.
  apply: Forall2_app; last exact: Forall2_conv_refl.
  exact: Forall2_conv_lift0. }
(* the indices *)
have HXs : forallb (on_free_vars (shiftnP (#|Δ| + #|List.rev pars1| + #|Γ|) xpred0)) Xs.
{ have := open_branch_indices (shiftnP #|Γ| xpred0) ind i mdecl idecl cdecl u decli.
  rw List.length_rev Hn -Hm => H; apply: forallb_impl H => x _; by rw open_ext. }
elim: Xs HXs => [|X Xs' IH] //= /andP [HX HXs'].
constructor; last exact: IH.
apply: conv_subst_k => //; rw ?forallb_rev //.
exact: Forall2_rev.
Qed.

(** [conv_branch_type] at two instances equal in the constraints: the
    branch types at the two instances are equal up to universes
    ([eq_branch_type_univ]). *)
Lemma conv_branch_type_univ Γ Δ ind mdecl idecl pars1 pars2 u1 u2 bctx1 bctx2 ptm1 ptm2 i cdecl :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  #|pars1| = context_assumptions (ind_params mdecl) ->
  #|Δ| = #|cstr_args cdecl| -> is_closed_context (Γ ,,, Δ) ->
  Forall2 (conv_sq Γ) pars1 pars2 ->
  forallb (is_open_term Γ) pars1 -> forallb (is_open_term Γ) pars2 ->
  is_open_term Γ ptm1 -> is_open_term Γ ptm2 -> conv_sq Γ ptm1 ptm2 ->
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  is_open_term (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars1 u1 bctx1 ptm1 i cdecl).2 ->
  is_open_term (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars2 u2 bctx2 ptm2 i cdecl).2 ->
  conv_sq (Γ ,,, Δ) (case_branch_type_gen ind mdecl idecl pars1 u1 bctx1 ptm1 i cdecl).2
                    (case_branch_type_gen ind mdecl idecl pars2 u2 bctx2 ptm2 i cdecl).2.
Proof.
move=> decli Hn Hm HΔ Hp Ho1 Ho2 Ht1 Ht2 Ht Hu Hb1 Hb2.
have Hu' : cmp_universe_instance (compare_universe Σ Conv) u2 u1 by symmetry.
have HM := open_eq_univ _ _ _
  (eq_branch_type_univ ind mdecl idecl pars2 _ _ bctx2 ptm2 i cdecl Hu') Hb2.
apply: (conv_trans Σ _ _ _ _ HΔ HM).
- exact: conv_branch_type.
- by apply: conv_eq_univ => //; exact: eq_branch_type_univ.
Qed.

(** ** [case_bodies_meta] *)

Context (Hnc : noncumul_inds Σ) (Hinv : eta_inv_p Σ).
(** The table of primitive operations is well formed (Spec/PrimRed.v), and
    the metatheory of PCUIC extended with its rules (RewMeta.v). *)
Context (HPT : prim_table_wf Σ) {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

Theorem case_bodies_meta_of_inv : case_bodies_meta Σ.
Proof.
move=> Γ c1 c2 [ind np1 r1] p1 brs1 [ind' np2 r2] p2 brs2 o1 o2 HR _ Hs _ Ha Hb.
have [Eind [Enp [Hpars [Hpctx]]]] :=
  em_frame_case_head Σ wfΣ HPT Hinv Hnc _ _ _ _ _ _ _ _ _ _ _ HR Hs.
have Eu := em_frame_case_inst Σ wfΣ HPT (MB := MB) (SR := SR) Hinv Hnc _ _ _ _ _ _ _ _ _ _ _ HR Hs.
move: Eind Enp => /= Eind Enp; subst ind' np2.
have [Γ2 [T1 [T2 [Hc [[H1] [[H2] _]]]]]] := HR.
have Hl := ctx_etap_length Σ _ _ Hc.
have [T1' H1'] := typing_zip_inner Σ wfΣ HPT _ (tCase {| ci_ind := ind; ci_npar := np1; ci_relevance := r1 |} p1 c1 brs1) o1 _ H1.
have [T2' H2'] := typing_zip_inner Σ wfΣ HPT _ (tCase {| ci_ind := ind; ci_npar := np1; ci_relevance := r2 |} p2 c2 brs2) o2 _ H2.
have HΓ := typing_x_closed_context (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ H1'.
have Ho1 := typing_x_open_term (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ H1'.
have Ho2 := is_open_term_length Hl (typing_x_open_term (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ H2').
have [Hp1 Hx1 Hr1 _] := open_case_parts _ _ _ _ _ Ho1.
have [Hp2 Hx2 Hr2 _] := open_case_parts _ _ _ _ _ Ho2.
move: Ho1 => /= /and5P [_ _ _ _ Hbo1].
have [mdecl [idecl [isd1 [ind1 [D1 _]]]]] := rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H1'.
have [mdecl2 [idecl2 [isd2 [ind2 [D2 _]]]]] := rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT H2'.
have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) isd1)
  (declared_inductive_to_gen (wfΣ := wfΣ) isd2).
subst mdecl2 idecl2.
destruct D1 as [ps1 _ pctx1 wfp1 _ wfpctx1 cpc1 pret1 _ rel1 _ _ _ ptm1 _ brsty1].
destruct D2 as [ps2 _ pctx2 wfp2 _ wfpctx2 cpc2 pret2 _ rel2 _ _ _ ptm2 _ brsty2].
have Ec1 := inst_case_predicate_context_eq cpc1.
have Ec2 := inst_case_predicate_context_eq cpc2.
move: wfpctx1 pret1 brsty1; rw /ptm1 /pctx1 Ec1 => wfpctx1 pret1 brsty1.
move: wfpctx2 pret2 brsty2; rw /ptm2 /pctx2 Ec2 => wfpctx2 pret2 brsty2.
have Hn1 : #|pparams p1| = context_assumptions (ind_params mdecl).
{ rw (wf_predicate_length_pars wfp1).
  case: isd1 => Hm _; exact: declared_minductive_ind_npars Hm. }
(* the return types *)
have Hpe : ctx_etap Σ (Γ ,,, inst_case_predicate_context p1) (Γ2 ,,, inst_case_predicate_context p2).
{ rw /inst_case_predicate_context; apply: ctx_eta_inst_case_univ => //.
  exact: (typing_x_closed_context (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ pret1). }
split.
{ exists (Γ2 ,,, inst_case_predicate_context p2), (tSort ps1), (tSort ps2).
  by split => //; split; [constructor | split; [constructor | right; exists ps1, ps2]]. }
move=> [Hret].
(* the inductive type and the number of parameters (the relevances
   [r1], [r2] are not compared) *)
split => //; split => //.
(* the branches *)
have Hptm := conv_ptm Σ wfΣ Γ p1 p2 HΓ Hp1 Hp2 Hx1 Hx2 Hr1 Hr2 Eu Hpars Hpctx (sq Hret).
have Hpo1 := open_inst_ptm Γ p1 _ Hp1 Hx1 Hr1.
have Hpo2 := open_inst_ptm Γ p2 _ Hp2 Hx2 Hr2.
have HQ : All (fun br => Translate.is_assumption_context (bcontext br) ×
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams p1| (bcontext br)) brs1.
{ apply: All_mix; first exact: forallb_All Hb.
  apply: forallb_All; apply: forallb_impl Hbo1 => br _ /andP [] //. }
apply: (All2i_zip _ _ _ _ _ _ _ _ (All2i_nth_hyp _ _ _ brsty1) brsty2 HQ).
move=> i cdecl br1 br2 [Hnth [He1 [wfl1 [Hty1 Hs1]]]] [He2 [wfl2 [Hty2 Hs2]]] [Ha1 Hc1].
have decli : declared_constructor Σ (ind, i) mdecl idecl cdecl by split.
have He : eq_context_upto_names (bcontext br1) (bcontext br2).
{ by etransitivity; [exact: He1 | symmetry; exact: He2]. }
split; first by constructor.
move: wfl1 Hty1 Hs1; rw case_branch_type_fst (inst_case_branch_context_eq He1) => wfl1 Hty1 Hs1.
move: wfl2 Hty2 Hs2; rw case_branch_type_fst (inst_case_branch_context_eq He2) => wfl2 Hty2 Hs2.
have Hm : #|inst_case_branch_context p1 br1| = #|cstr_args cdecl|.
{ by rw inst_case_branch_context_length (All2_length He1) cstr_branch_context_length. }
have HΔ := typing_x_closed_context (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ Hs1.
exists (Γ2 ,,, inst_case_branch_context p2 br2); do 2 eexists.
split.
{ rw /inst_case_branch_context; apply: ctx_eta_inst_case_univ => //.
  by rw -test_context_k_closed_on_free_vars_ctx. }
split; first by constructor; exact: Hty1.
split; first by constructor; exact: Hty2.
left; rw /case_branch_type.
apply: (conv_branch_type_univ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ decli Hn1 Hm HΔ Hpars Hp1 Hp2 Hpo1 Hpo2 Hptm Eu).
- exact: (typing_x_open_term (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ Hs1).
- move: (typing_x_open_term (MB := MB) Σ (wfΣ := wfΣ) (prim_env HPT) _ _ _ Hs2); rw /case_branch_type.
  apply: is_open_term_length.
  by rw !length_app !inst_case_branch_context_length Hl (All2_length He).
Qed.

(** [eta_meta] from [eta_inv] and [clos_prod] alone. *)
Corollary eta_meta_of_inv' : clos_prod Σ -> eta_meta Σ.
Proof. by move=> Hclos; exact: (eta_meta_of_inv Σ wfΣ HPT Hinv Hnc Hclos case_bodies_meta_of_inv). Qed.

(** [eta_meta] from [eta_inv] alone: [clos_prod] holds
    ([VmEta.clos_prod_of_wf]). *)
Corollary eta_meta_of_inv'' : eta_meta Σ.
Proof. exact: (eta_meta_of_inv' (clos_prod_of_wf Σ wfΣ HPT)). Qed.

(** Hence [R_vm] is an invariant of the conversion test ([vm_inv]) under the
    standard eta metatheory ([eta_inv]) and non-cumulative inductive types:
    the hypotheses of the typed main theorem are no longer contradictory
    (before closures were restricted to functions, [vm_inv Σ R_vm] was
    false for every [Σ]). *)
Corollary R_vm_vm_inv_of_inv : vm_inv Σ (R_vm Σ).
Proof. exact: (R_vm_vm_inv Σ wfΣ eta_meta_of_inv'' HPT). Qed.

End CaseBodies.

(** The same from the hypothesis of the main theorems, [RewMeta.eta_inv_x]
    for the integer rules. *)
Corollary R_vm_vm_inv_of_inv_x {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    (Hnc : noncumul_inds Σ) (Hinv : @eta_inv_x prim_rules _ Σ) (HPT : prim_table_wf Σ)
    {MB : rew_meta prim_rules} {SR : rew_sr prim_rules} :
  vm_inv Σ (R_vm Σ).
Proof. exact: (R_vm_vm_inv_of_inv Σ wfΣ Hnc (eta_inv_x_p Σ Hinv) HPT). Qed.

End PrimTable.
