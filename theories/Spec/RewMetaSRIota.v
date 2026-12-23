(** * Subject reduction at a match on a constructor (iota)

    The field [srr_iota] of [RewMetaSR.sr_residue] ([sr_iota_x]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICPrimitive PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICEquality PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp PCUICClosed PCUICClosedTyp PCUICOnOne
  PCUICInductives PCUICContextSubst PCUICContexts PCUICSubstitution PCUICUnivSubst
  PCUICWellScopedCumulativity PCUICConversion PCUICArities PCUICSpine PCUICInductiveInversion
  PCUICSR PCUICValidity PCUICCasesContexts PCUICConvCumInversion.
From VMC.Util Require Import Pcuic.
(* Only [PCUICExpandLetsCorrectness.expand_lets_comm] is used; the module
   redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.PCUIC Require PCUICExpandLetsCorrectness.
Set Warnings "already-declared-rewrite-hint-db".
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewTypingInv RewTypingClosed
  RewMeta RewMetaRed RewMetaCumul RewMetaSubst RewMetaSubstTyp RewMetaWeak RewMetaSpine
  RewMetaCtxInst RewMetaInd RewMetaWfUniv RewMetaValidityCase RewMetaValidity RewMetaProved
  RewMetaCtxConv RewMetaSR RewMetaSRProj RewMetaInj.
Import ListNotations.

Set Default Goal Selector "!".

Section SRIota.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.
Let RG := rm_guard MB.

(** ** Substitutions of assumption contexts related by cumulativity *)

(** [cumul_sub Γ s D1 D2]: [D1] and [D2] have the same length as [s] and
    the type of each declaration of [D1], instantiated by the matching
    suffix of [s], is below that of [D2]. *)
Inductive cumul_sub Γ : list term -> context -> context -> Type :=
| cumul_sub_nil : cumul_sub Γ [] [] []
| cumul_sub_cons a s d1 d2 D1 D2 :
    cumul_sub Γ s D1 D2 ->
    Σ ;;; Γ ⊢ subst0 s (decl_type d1) ≤x[Cumul] subst0 s (decl_type d2) ->
    cumul_sub Γ (a :: s) (d1 :: D1) (d2 :: D2).
Derive Signature for cumul_sub.

Lemma cumul_sub_length Γ s D1 D2 : cumul_sub Γ s D1 D2 -> #|D1| = #|s| /\ #|D2| = #|s|.
Proof. by elim=> //= ? ? ? ? ? ? _ [-> ->]. Qed.

(** A well-typed substitution of a context gives one of its smashed
    context, by the arguments alone. *)
Lemma subslet_smash_x Γ Δ args s :
  subslet_x Σ Γ s Δ -> context_subst Δ args s ->
  subslet_x Σ Γ (List.rev args) (smash_context [] Δ).
Proof.
  move=> hs cs; elim: cs hs => {Δ args s} [|Δ args s na A a cs IH|Δ args s na b A cs IH] hs /=.
  - by constructor.
  - depelim hs.
    rw List.rev_app_distr /= (smash_context_acc Δ [_]) /=.
    constructor; first exact: IH.
    rw -(context_subst_subst_expand_lets _ _ _ _ _ cs).
    exact: t0.
  - depelim hs.
    exact: IH hs.
Qed.

(** Conversely, a well-typed substitution of a smashed context below the
    smashed [Δ], with [Δ] well formed, gives a well-typed substitution of
    [Δ] (MetaRocq's [spine_subst_smash] and [spine_subst_cumul]). *)
Lemma subslet_of_smash_cumul Γ Δ args s D1 :
  wf_local_x Σ (Γ ,,, Δ) -> context_subst Δ args s ->
  subslet_x Σ Γ (List.rev args) D1 -> cumul_sub Γ (List.rev args) D1 (smash_context [] Δ) ->
  subslet_x Σ Γ s Δ.
Proof.
  move=> wf cs; elim: cs D1 wf => {Δ args s} [|Δ args s na A a cs IH|Δ args s na b A cs IH]
    D1 wf hs hc /=.
  - by constructor.
  - move: hs hc; rw List.rev_app_distr /= (smash_context_acc Δ [_]) /= => hs hc.
    depelim hc.
    have [hs0 ha] : subslet_x Σ Γ (List.rev args) D0 ×
      Σ ;;; Γ |-x a : subst0 (List.rev args) (decl_type d1) by depelim hs; split.
    have wf0 : wf_local_x Σ (Γ ,,, Δ) by depelim wf.
    have IH0 := IH _ wf0 hs0 hc.
    have [sA hA] : ∑ sA, Σ ;;; Γ ,,, Δ |-x A : tSort sA.
    { depelim wf; case: l => _ [sA [hA _]]; by exists sA. }
    have hA' := substitution_x HR RG Σ (wfΣ := wfΣ) HE (Δ := []) IH0 hA.
    apply: cons_let_ass_x => //.
    apply: (@typeg_Cumul _ cumulx Σ Γ a _ _ sA ha hA').
    move: c; rw /= -/(expand_lets_k Δ 0 A) -/(expand_lets Δ A)
      -(context_subst_subst_expand_lets _ _ _ _ _ cs).
    done.
  - have wf0 : wf_local_x Σ (Γ ,,, Δ) by depelim wf.
    have IH0 := IH _ wf0 hs hc.
    apply: cons_let_def_x => //.
    depelim wf; case: l => [/= hb _].
    exact: (substitution_x HR RG Σ (wfΣ := wfΣ) HE (Δ := []) IH0 hb).
Qed.

(** Transitivity, with the middle context well scoped. *)
Lemma cumul_sub_trans Γ s D1 D2 D3 :
  is_closed_context Γ -> forallb (is_open_term Γ) s -> closedn_ctx #|Γ| D2 ->
  cumul_sub Γ s D1 D2 -> cumul_sub Γ s D2 D3 -> cumul_sub Γ s D1 D3.
Proof.
  move=> hΓ + + h12; elim: h12 D3 => {s D1 D2} [|a s d1 d2 D1 D2 h12 IH c12] D3 hs hcl h23;
    depelim h23; first by constructor.
  move: hs hcl => /= /andP[_ hs] /andP[hcl hd2].
  constructor; first exact: IH.
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ _ c12 c).
  rw -is_open_term_closed -(Nat.add_0_r #|Γ|).
  apply: closedn_subst.
  - by apply: forallb_impl hs => x _; rw is_open_term_closed.
  - have [_ e] := cumul_sub_length _ _ _ _ h12.
    move: hd2; rw e Nat.add_0_r Nat.add_comm => /andP[_ //].
Qed.

(** Only the types of the declarations matter. *)
Lemma cumul_sub_eq_names Γ s D1 D2 D2' :
  eq_context_upto_names D2 D2' -> cumul_sub Γ s D1 D2 -> cumul_sub Γ s D1 D2'.
Proof.
  move=> he h; elim: h D2' he => {s D1 D2} [|a s d1 d2 D1 D2 h IH c] D2' he; depelim he;
    first by constructor.
  constructor; first exact: IH.
  by case: e c => /= *; subst.
Qed.

(** Two instances of a context by convertible substitutions. *)
Lemma cumul_sub_subst_conv Γ s σ σ' D :
  is_closed_context Γ -> forallb (is_open_term Γ) s ->
  forallb (is_open_term Γ) σ -> forallb (is_open_term Γ) σ' ->
  All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) σ σ' ->
  closedn_ctx (#|Γ| + #|σ|) D -> #|D| = #|s| ->
  cumul_sub Γ s (subst_context σ 0 D) (subst_context σ' 0 D).
Proof.
  move=> hΓ + hσ hσ' hall; elim: D s => [|d D IH] [|a s] //= hs hcl hl; first by constructor.
  case: hl => hl.
  rw !subst_context_snoc /=.
  move: hs hcl => /andP[_ hs] /andP[hcl hd].
  constructor; first exact: IH.
  rw /= Nat.add_0_r hl -!(subst_app_simpl s _ 0 (decl_type d)) /=.
  apply: convx_subst_list => //.
  - by apply: All2_app => //; exact: All2_convx_refl.
  - by rw forallb_app hs.
  - by rw forallb_app hs.
  - move: hd => /andP[_]; rw length_app hl.
    by have -> : #|Γ| + (#|s| + #|σ|) = #|s| + (#|Γ| + #|σ|) by lia.
Qed.

(** A closed relation of MetaRocq's between assumption contexts,
    instantiated. *)
Lemma cumul_sub_of_rel Γ Ξ D D' σ s :
  ws_cumul_ctx_pb_rel Cumul Σ Ξ D D' ->
  assumption_context Ξ -> assumption_context D ->
  is_closed_context Γ -> forallb (is_open_term Γ) s -> forallb (is_open_term Γ) σ ->
  #|σ| = #|Ξ| -> #|s| = #|D| ->
  cumul_sub Γ s (subst_context σ 0 D) (subst_context σ 0 D').
Proof.
  move=> [hΞ rel] aΞ aD hΓ hs hσ lσ ls.
  elim: rel s aD hs ls => {D D'} [|D D' d d' rel IH hd] [|a s] //= aD hs ls;
    first by constructor.
  case: ls => ls.
  rw !subst_context_snoc /=.
  move: hs => /andP[_ hs].
  have aD0 : assumption_context d by depelim aD.
  constructor; first exact: IH.
  have ld : #|d'| = #|d| by rw (All2_fold_length rel).
  rw ld Nat.add_0_r -ls.
  have h : ws_cumul_pb Cumul Σ (Ξ ,,, d) (decl_type D) (decl_type D') by depelim hd.
  rw /= -!(subst_app_simpl s _ 0).
  have hx := cumulSpec0_cumulSpecx _ _ _ _ _ (cumulAlgo_cumulSpec Σ (pb := Cumul) _ _ _ h).
  have /(_ wfΣ) hc := ws_cumul_pb_is_closed_context h.
  have /(_ wfΣ) hP0 := ws_cumul_pb_is_open_term_left h.
  have /(_ wfΣ) hP1 := ws_cumul_pb_is_open_term_right h.
  have hw : Σ ;;; Γ ,,, (Ξ ,,, d) ⊢ decl_type D ≤x[Cumul] decl_type D'.
  { have := @weakening_cumulSpecx R cf HR Σ wfΣ Cumul [] (Ξ ,,, d) Γ _ _.
    rw !app_context_nil_l => /(_ _ _ hc hΓ hP0 hP1 (hx R)).
    have cl : closed_ctx (Ξ ,,, d) by rw is_closed_ctx_closed.
    rw closed_ctx_lift // !lift_closed //; by rw is_open_term_closed. }
  have hcl : is_closed_context (Γ ,,, (Ξ ,,, d) ,,, []).
  { by apply: (is_closed_context_weaken Γ _ hΓ hc). }
  have hop t : is_open_term (Ξ ,,, d) t -> is_open_term (Γ ,,, (Ξ ,,, d) ,,, []) t.
  { rw -!is_open_term_closed /= !app_context_length => ht.
    apply: (closed_upwards _ ht); lia. }
  have hus : untyped_subslet Γ (s ++ σ) (Ξ ,,, d).
  { apply: PCUICConvCumInversion.untyped_subslet_ass.
    - exact: assumption_context_app_inv.
    - by rw length_app context_assumptions_app ls lσ !assumption_context_length //; lia. }
  have := substitution_cumulSpecx HR Σ Cumul Γ (Ξ ,,, d) [] (s ++ σ) _ _ hus _ hcl
    (hop _ hP0) (hop _ hP1).
  apply => //.
  by rw forallb_app hs hσ.
Qed.

(** As [PCUICContextSubst.context_subst_subst_expand_lets], for contexts. *)
Lemma subst_context_context_subst Γ inst s Δ k :
  context_subst Γ inst s ->
  subst_context s k Δ = subst_context (List.rev inst) k (expand_lets_k_ctx Γ k Δ).
Proof.
  move=> cs; elim: Δ => [|d Δ IH]; first by [].
  rw -/(Δ ,, d) expand_lets_k_ctx_snoc !subst_context_snoc IH; len.
  congr (_ ,, _).
  rw /subst_decl compose_map_decl; apply: map_decl_ext => t.
  exact: (context_subst_subst_expand_lets _ _ _ _ _ cs).
Qed.

(** ** The constructor's arguments at two universe instances *)

(** The arguments of a constructor, after the parameters, with the
    let-ins of the parameters expanded ([cstr_branch_context] at [w]),
    and the indices of its conclusion (the end of [cstr_concl_args]). *)
Definition cstr_args_ctx (mdecl : mutual_inductive_body) (cdecl : constructor_body) ind w :
    context :=
  expand_lets_ctx (ind_params mdecl)@[w]
    (subst_context (inds (inductive_mind ind) w (ind_bodies mdecl)) #|ind_params mdecl|
      (cstr_args cdecl)@[w]).

Definition cstr_idx (mdecl : mutual_inductive_body) (cdecl : constructor_body) ind w :=
  map (subst (inds (inductive_mind ind) w (ind_bodies mdecl)) #|ind_params mdecl ,,, cstr_args cdecl|
    ∘ subst_instance w) (cstr_indices cdecl).

(** MetaRocq's [PCUICInductiveInversion.constructor_cumulative_indices]
    before the substitution of the parameters: the arguments and the
    indices of a constructor at two universe instances related as the
    instances of its inductive type, in MetaRocq's own system. *)
Definition cstr_cumul_univ_hyp : Type :=
  forall ind k mdecl idecl cdecl u u',
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_ind_universes Σ ind (context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|) u u' ->
  ws_cumul_ctx_pb_rel Cumul Σ (smash_context [] (ind_params mdecl)@[u])
    (smash_context [] (cstr_args_ctx mdecl cdecl ind u))
    (smash_context [] (cstr_args_ctx mdecl cdecl ind u')) ×
  ws_cumul_pb_terms Σ (smash_context [] (cstr_ctx mdecl cdecl ind u))
    (map (expand_lets (cstr_ctx mdecl cdecl ind u)) (cstr_idx mdecl cdecl ind u))
    (map (expand_lets (cstr_ctx mdecl cdecl ind u')) (cstr_idx mdecl cdecl ind u')).

Lemma cstr_ctx_app ind mdecl idecl cdecl w :
  declared_inductive Σ ind mdecl idecl ->
  cstr_ctx mdecl cdecl ind w =
  (ind_params mdecl)@[w] ,,,
    subst_context (inds (inductive_mind ind) w (ind_bodies mdecl)) #|ind_params mdecl|
      (cstr_args cdecl)@[w].
Proof.
  move=> isdecl.
  rw /cstr_ctx PCUICUnivSubstitutionConv.subst_instance_app_ctx subst_context_app
    closed_ctx_subst; first exact: (declared_inductive_closed_params_inst isdecl).
  by rw Nat.add_0_r subst_instance_length.
Qed.

Lemma cstr_branch_context_inst ind mdecl idecl cdecl w :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) w ->
  (cstr_branch_context ind mdecl cdecl)@[w] = cstr_args_ctx mdecl cdecl ind w.
Proof.
  move=> isdecl cu.
  rw /cstr_branch_context /cstr_args_ctx subst_instance_expand_lets_ctx
    PCUICUnivSubstitutionConv.subst_instance_subst_context.
  by rw (instantiate_inds (wfΣ := wfΣ) isdecl.p1 cu).
Qed.

(** Congruence of applications. *)
Lemma cumulx_mkApps Γ pb f f' l l' :
  Σ ;;; Γ ⊢ f ≤x[pb] f' -> All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) l l' ->
  Σ ;;; Γ ⊢ mkApps f l ≤x[pb] mkApps f' l'.
Proof.
  move=> hf h; elim: h f f' hf => [|a b l1 l2 hab _ IH] f f' hf //=.
  by apply: IH; apply: cumulx_App.
Qed.

(** A conversion of MetaRocq in an assumption context, instantiated by an
    untyped substitution. *)
Lemma ws_cumul_subst_x Γ Δ s pb a b :
  ws_cumul_pb pb Σ Δ a b -> assumption_context Δ ->
  is_closed_context Γ -> forallb (is_open_term Γ) s -> #|s| = context_assumptions Δ ->
  Σ ;;; Γ ⊢ subst0 s a ≤x[pb] subst0 s b.
Proof.
  move=> h aΔ hΓ hs ls.
  have hx := cumulSpec0_cumulSpecx _ _ _ _ _ (cumulAlgo_cumulSpec Σ (pb := pb) _ _ _ h).
  have /(_ wfΣ) hc := ws_cumul_pb_is_closed_context h.
  have /(_ wfΣ) hP0 := ws_cumul_pb_is_open_term_left h.
  have /(_ wfΣ) hP1 := ws_cumul_pb_is_open_term_right h.
  have hw : Σ ;;; Γ ,,, Δ ⊢ a ≤x[pb] b.
  { have := @weakening_cumulSpecx R cf HR Σ wfΣ pb [] Δ Γ _ _.
    rw !app_context_nil_l => /(_ _ _ hc hΓ hP0 hP1 (hx R)).
    have cl : closed_ctx Δ by rw is_closed_ctx_closed.
    rw closed_ctx_lift // !lift_closed //; by rw is_open_term_closed. }
  have hcl : is_closed_context (Γ ,,, Δ ,,, []) by apply: (is_closed_context_weaken Γ _ hΓ hc).
  have hop t : is_open_term Δ t -> is_open_term (Γ ,,, Δ ,,, []) t.
  { rw -!is_open_term_closed /= !app_context_length => ht.
    apply: (closed_upwards _ ht); lia. }
  have hus : untyped_subslet Γ s Δ by apply: PCUICConvCumInversion.untyped_subslet_ass.
  exact: (substitution_cumulSpecx HR Σ pb Γ Δ [] s _ _ hus hs hcl (hop _ hP0) (hop _ hP1) hw).
Qed.

(** The indices of a constructor, with the let-ins of its context
    expanded, do not mention the inductive types. *)
Lemma cstr_idx_expand ind mdecl cdecl w x :
  closedn (context_assumptions (cstr_args cdecl) + context_assumptions (ind_params mdecl))
    (expand_lets (ind_params mdecl ,,, cstr_args cdecl) x) ->
  expand_lets (cstr_ctx mdecl cdecl ind w)
    (subst (inds (inductive_mind ind) w (ind_bodies mdecl)) #|ind_params mdecl ,,, cstr_args cdecl|
      x@[w]) =
  (expand_lets (ind_params mdecl ,,, cstr_args cdecl) x)@[w].
Proof.
  move=> cl.
  have e : #|ind_params mdecl ,,, cstr_args cdecl| = #|(ind_params mdecl ,,, cstr_args cdecl)@[w]|.
  { by rw subst_instance_length. }
  rw /cstr_ctx e (expand_lets_subst_comm _ _ x@[w]) subst_instance_expand_lets subst_closedn //.
  rw context_assumptions_subst_instance -subst_instance_expand_lets closedn_subst_instance
    context_assumptions_app.
  exact: cl.
Qed.

(** An index of the constructor, at the instance and parameters of the
    constructor's type and at those of the match. *)
Lemma iota_index_conv Γ Δ yu ypu args npar σp :
  ws_cumul_pb Conv Σ Δ yu ypu -> assumption_context Δ -> #|args| = context_assumptions Δ ->
  closedn #|args| ypu ->
  is_closed_context Γ -> forallb (is_open_term Γ) args -> forallb (is_open_term Γ) σp ->
  All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) (List.rev (firstn npar args)) σp ->
  Σ ;;; Γ ⊢ subst0 (List.rev args) yu ≤x[Conv] subst0 (List.rev (skipn npar args) ++ σp) ypu.
Proof.
  move=> h aΔ ls cl hΓ hargs hσp hσ.
  have hrev : forallb (is_open_term Γ) (List.rev args) by rw forallb_rev.
  have clΓ : forallb (closedn #|Γ|) (List.rev args).
  { by apply: forallb_impl hrev => x _; rw is_open_term_closed. }
  have cl' : closedn (#|Γ| + #|List.rev args|) ypu.
  { apply: (closed_upwards _ cl); rw List.length_rev; lia. }
  have hmid : is_open_term Γ (subst0 (List.rev args) ypu).
  { rw -is_open_term_closed; exact: closedn_subst0. }
  apply: (cumulx_Trans _ _ _ _ (subst0 (List.rev args) ypu) _ hΓ hmid).
  - apply: (ws_cumul_subst_x _ _ _ _ _ _ h aΔ hΓ hrev).
    by rw List.length_rev.
  - have e : List.rev args = List.rev (skipn npar args) ++ List.rev (firstn npar args).
    { by rw -List.rev_app_distr firstn_skipn. }
    move: hrev cl'; rw e => hrev cl'.
    apply: convx_subst_list => //.
    + apply: All2_app => //; exact: All2_convx_refl.
    + move: hrev; rw !forallb_app => /andP[-> _] /=; exact: hσp.
Qed.

(** The indices in the type of a branch, instantiated by the arguments
    of the constructor. *)
Lemma iota_index_eq ind k mdecl idecl cdecl pu pars brctx args' sbr x :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  closedn (#|ind_bodies mdecl| + #|ind_params mdecl| + #|cstr_args cdecl|) x ->
  closedn (context_assumptions (cstr_args cdecl) + context_assumptions (ind_params mdecl))
    (expand_lets (ind_params mdecl ,,, cstr_args cdecl) x) ->
  eq_context_upto_names brctx (subst_context (List.rev pars) 0 (cstr_args_ctx mdecl cdecl ind pu)) ->
  context_subst brctx args' sbr ->
  subst0 sbr (subst (List.rev pars) #|cstr_args cdecl|
    (expand_lets_k (ind_params mdecl)@[pu] #|cstr_args cdecl|
      (subst (inds (inductive_mind ind) pu (ind_bodies mdecl))
        (#|ind_params mdecl| + #|cstr_args cdecl|) x@[pu]))) =
  subst0 (List.rev args' ++ List.rev pars) (expand_lets (ind_params mdecl ,,, cstr_args cdecl) x)@[pu].
Proof.
  move=> decl clx clF eqb cs.
  set A := subst_context (inds (inductive_mind ind) pu (ind_bodies mdecl)) #|ind_params mdecl|
    (cstr_args cdecl)@[pu].
  set C := cstr_args_ctx mdecl cdecl ind pu in eqb.
  set t := subst (inds (inductive_mind ind) pu (ind_bodies mdecl))
    (#|ind_params mdecl| + #|cstr_args cdecl|) x@[pu].
  have eA : #|A| = #|cstr_args cdecl| by rw /A; len.
  have eC : #|C| = #|cstr_args cdecl| by rw /C /cstr_args_ctx; len.
  have la : #|List.rev args'| = context_assumptions C.
  { rw List.length_rev -(context_subst_assumptions_length cs)
      (alpha_eq_context_assumptions _ _ eqb); len. }
  have clP : closed_ctx (ind_params mdecl)@[pu] :=
    declared_inductive_closed_params_inst (wfΣ := wfΣ) decl.p1.
  have clt : closedn (#|(ind_params mdecl)@[pu]| + #|A|) t.
  { rw subst_instance_length eA /t -(Nat.add_0_l (_ + _)).
    apply: closedn_subst; first exact: closed_inds.
    rw closedn_subst_instance inds_length; apply: (closed_upwards _ clx); lia. }
  have eL y : expand_lets_k brctx 0 y = expand_lets (subst_context (List.rev pars) 0 C) y.
  { by rw /expand_lets /expand_lets_k (alpha_eq_extended_subst _ _ 0 eqb)
      (alpha_eq_context_assumptions _ _ eqb) (All2_length eqb). }
  rw (context_subst_subst_expand_lets _ _ _ _ 0 cs) eL.
  have e1 := expand_lets_subst_comm C (List.rev pars)
    (expand_lets_k (ind_params mdecl)@[pu] #|cstr_args cdecl| t).
  rw eC in e1; rw e1.
  have e2 := PCUICExpandLetsCorrectness.expand_lets_comm _ _ t clP (closedn_on_free_vars clt).
  rw eA in e2.
  rw /C /cstr_args_ctx -/A e2 -expand_lets_app.
  rw subst_app_simpl /= la /C /cstr_args_ctx -/A.
  congr (subst0 _ (subst _ _ _)).
  have eP : A ++ (ind_params mdecl)@[pu] = cstr_ctx mdecl cdecl ind pu.
  { by rw (cstr_ctx_app _ _ _ _ _ decl.p1). }
  rw eP /t -(cstr_idx_expand ind _ _ pu _ clF).
  by rw app_context_length Nat.add_comm.
Qed.

Lemma smash_cstr_args_ctx ind mdecl idecl cdecl w :
  declared_inductive Σ ind mdecl idecl ->
  smash_context [] (cstr_args_ctx mdecl cdecl ind w) =
  subst_context (inds (inductive_mind ind) w (ind_bodies mdecl))
    (context_assumptions (ind_params mdecl))
    (smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl))@[w]).
Proof.
  move=> isdecl.
  have := subst_context_expand_lets_k (inds (inductive_mind ind) w (ind_bodies mdecl)) _
    (cstr_args cdecl)@[w] (declared_inductive_closed_params_inst (wfΣ := wfΣ) (u := w) isdecl).
  rw subst_instance_length context_assumptions_subst_instance => e.
  rw /cstr_args_ctx -e PCUICUnivSubstitutionConv.subst_instance_expand_lets_ctx.
  exact: (smash_context_subst [] _ _ _).
Qed.

Lemma cstr_args_closed_ctx ind k mdecl idecl cdecl :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  is_closed_context (ind_arities mdecl ,,, smash_context [] (ind_params mdecl) ,,,
    smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl))).
Proof.
  move=> decl.
  have wf := PCUICInductiveInversion.on_constructor_wf_args (wfΣ := wfΣ) decl.
  have := wf_local_closed_context wf.
  move/(_ wfΣ).
  rw -app_context_assoc => /is_closed_context_smash_end.
  by rw (smash_context_app_expand []) (expand_lets_smash_context _ []) /= app_context_assoc.
Qed.

(** The arguments of a constructor at two related universe instances, in
    the context of the inductive types and the parameters: the premise of
    MetaRocq's [positive_cstr_closed_args]. *)
Lemma cstr_args_arities_cumul ind k mdecl idecl cdecl u u' :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_ind_universes Σ ind (context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|) u u' ->
  cmp_opt_variance (compare_universe Σ) Cumul
    (match ind_variance mdecl with Some var => Variance var | None => AllEqual end) u u' ×
  ws_cumul_ctx_pb_rel Cumul Σ
    ((ind_arities mdecl)@[u] ,,, (smash_context [] (ind_params mdecl))@[u])
    (smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl))@[u])
    (smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl))@[u']).
Proof.
  move=> decl cu cu' Ru.
  have [[onmind oib] [cs [hnth onc]]] := on_declared_constructor decl.
  have onu : PCUICWeakeningEnv.on_udecl_prop Σ (ind_universes mdecl).
  { have decli' := declared_inductive_to_gen (wfΣ := wfΣ) decl.p1.
    exact: (PCUICWeakeningEnv.weaken_lookup_on_global_env' _ _ _ wfΣ (proj1 decli')). }
  have cl := cstr_args_closed_ctx _ _ _ _ _ decl.
  have ecl w w' : is_closed_context ((ind_arities mdecl)@[w] ,,,
      (smash_context [] (ind_params mdecl))@[w] ,,,
      (smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl)))@[w']).
  { rw is_closed_context_subst_instance -PCUICUnivSubstitutionConv.subst_instance_app_ctx.
    move: cl; rw !on_free_vars_ctx_app => /andP[h1 h2]; apply/andP; split;
      last by rw subst_instance_length.
    by rw is_closed_subst_inst on_free_vars_ctx_app. }
  have esm w : smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl))@[w] =
    (smash_context [] (expand_lets_ctx (ind_params mdecl) (cstr_args cdecl)))@[w].
  { by rw PCUICUnivSubstitutionConv.subst_instance_smash. }
  rw !esm.
  have [[_ [l [indv Rv]]]|Req] := cmp_global_instance_ind_inv _ _ _ _ _ _ _ _ _ decl.p1 Ru.
  - split; first by rw indv; right.
    have respv := on_ctype_variance onc l indv.
    rw /cstr_respects_variance in respv.
    move: respv; case vu: (variance_universes (ind_universes mdecl) l) => [[[v i] i']|] //
      [args _].
    have onv : on_variance Σ (ind_universes mdecl) (Some l)
      by rw -indv; exact: (onVariance onmind).
    move: args; rw (expand_lets_smash_context _ []) /= => args.
    have e0 : expand_lets_k_ctx (ind_params mdecl) #|cstr_args cdecl| [] = [] by [].
    rw e0 PCUICUnivSubstitutionConv.subst_instance_app_ctx in args.
    have := cumul_ctx_relSpec_Algo (Σ := (Σ.1, v)) (wfΣ := wfΣ) args (ecl i i) (ecl i i').
    rw -!PCUICUnivSubstitutionConv.subst_instance_app_ctx => h.
    exact: (All2_fold_inst (wfΣ := wfΣ) mdecl l v i i' u u' _ _ onu onv cu cu' vu Rv h).
  - split; first by case: (ind_variance mdecl) => [l|] /=; [left|].
    apply: subst_instance_ws_cumul_ctx_pb_rel => //.
    rw -(is_closed_context_subst_instance _ _ u); exact: (ecl u u).
Qed.

(** The indices of a constructor at two related universe instances. *)
Lemma cstr_idx_cumul ind k mdecl idecl cdecl u u' :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_ind_universes Σ ind (context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|) u u' ->
  ws_cumul_pb_terms Σ (smash_context [] (cstr_ctx mdecl cdecl ind u))
    (map (expand_lets (cstr_ctx mdecl cdecl ind u)) (cstr_idx mdecl cdecl ind u))
    (map (expand_lets (cstr_ctx mdecl cdecl ind u')) (cstr_idx mdecl cdecl ind u')).
Proof.
  move=> decl cu cu' Ru.
  have [[onmind oib] [cs [hnth onc]]] := on_declared_constructor decl.
  have onu : PCUICWeakeningEnv.on_udecl_prop Σ (ind_universes mdecl).
  { have decli' := declared_inductive_to_gen (wfΣ := wfΣ) decl.p1.
    exact: (PCUICWeakeningEnv.weaken_lookup_on_global_env' _ _ _ wfΣ (proj1 decli')). }
  have clI := All_map_inv _ _ _ (positive_cstr_closed_indices' (wfΣ := wfΣ) decl).
  set F := expand_lets (ind_params mdecl ,,, cstr_args cdecl).
  have e w : map (expand_lets (cstr_ctx mdecl cdecl ind w)) (cstr_idx mdecl cdecl ind w) =
    map (fun x => (F x)@[w]) (cstr_indices cdecl).
  { rw /cstr_idx map_map; apply: All_map_eq; apply: (All_impl clI) => x clx /=.
    exact: cstr_idx_expand. }
  rw !e.
  have clC : is_closed_context (smash_context [] (cstr_ctx mdecl cdecl ind u)).
  { have := PCUICInductiveInversion.on_constructor_inst_wf_args (wfΣ := wfΣ) decl u cu.
    rw -(cstr_ctx_app _ _ _ _ _ decl.p1) => /wf_local_closed_context h.
    by have := @is_closed_context_smash_end [] _ ltac:(rw app_context_nil_l; exact: h);
      rw app_context_nil_l. }
  have lC : #|smash_context [] (cstr_ctx mdecl cdecl ind u)| =
    context_assumptions (cstr_args cdecl) + context_assumptions (ind_params mdecl).
  { rw smash_context_length /cstr_ctx; len; lia. }
  have op w x : closedn (context_assumptions (cstr_args cdecl) +
      context_assumptions (ind_params mdecl)) (F x) ->
    is_open_term (smash_context [] (cstr_ctx mdecl cdecl ind u)) (F x)@[w].
  { by move=> clx; rw -is_open_term_closed lC closedn_subst_instance. }
  have [[_ [l [indv Rv]]]|Req] :=
    cmp_global_instance_ind_inv _ _ _ _ _ _ _ _ _ decl.p1 Ru; last first.
  { (* equal instances *)
    apply: All2_map; apply: (All_All2 clI) => x clx.
    apply: into_ws_cumul_pb; [|exact: clC|exact: op|exact: op].
    constructor.
    eapply PCUICUnivSubstitutionConv.eq_term_upto_univ_subst_instance; try typeclasses eauto.
    exact: Req. }
  (* the variance of the inductive type *)
  have respv := on_ctype_variance onc l indv.
  rw /cstr_respects_variance in respv.
  move: respv; case vu: (variance_universes (ind_universes mdecl) l) => [[[v i] i']|] //
    [_ idx].
  have onv : on_variance Σ (ind_universes mdecl) (Some l)
    by rw -indv; exact: (onVariance onmind).
  set Γa := (ind_arities mdecl ,,, smash_context [] (ind_params mdecl ,,, cstr_args cdecl))
    in idx.
  have clΓa : is_closed_context Γa.
  { have wf := PCUICInductiveInversion.on_constructor_wf_args (wfΣ := wfΣ) decl.
    have := wf_local_closed_context wf.
    move/(_ wfΣ).
    by rw -app_context_assoc => /is_closed_context_smash_end. }
  have lΓa : #|Γa| = #|ind_arities mdecl| +
      (context_assumptions (cstr_args cdecl) + context_assumptions (ind_params mdecl)).
  { rw /Γa app_context_length smash_context_length context_assumptions_app /=; lia. }
  have opw w : forallb (is_open_term Γa@[i]) (map (fun x => (F x)@[w]) (cstr_indices cdecl)).
  { rw forallb_map; apply: All_forallb; apply: (All_impl clI) => x clx /=.
    rw -is_open_term_closed subst_instance_length closedn_subst_instance lΓa.
    apply: (closed_upwards _ clx); lia. }
  have clΓai : is_closed_context Γa@[i] by rw is_closed_subst_inst.
  have hidx := into_ws_cumul_pb_terms (Σ := (Σ.1, v)) (wfΣ := wfΣ) idx clΓai (opw i) (opw i').
  have hd : All (fun x => (Σ.1, v) ;;; Γa@[i] ⊢ (F x)@[i] ≤[Conv] (F x)@[i'])
      (cstr_indices cdecl).
  { move: hidx => /All2_map_inv.
    elim: (cstr_indices cdecl) => [|y l' IH] hy; first by constructor.
    by depelim hy; constructor; [assumption|exact: IH]. }
  apply: All2_map; apply: (All_All2 (All_mix clI hd)) => x [clx hx].
  have hy := ws_cumul_pb_inst_variance (wfΣ := wfΣ) onu onv vu cu cu' Rv _ _ hx.
  rw /Γa PCUICUnivSubstitutionConv.subst_instance_app_ctx
    -(app_context_nil_l (ind_arities mdecl)@[u]) in hy.
  have hs w (cw : consistent_instance_ext Σ (ind_universes mdecl) w) :=
    subslet_inds (wfΣ := wfΣ) decl.p1 cw.
  have clw w : closedn #|(smash_context [] (ind_params mdecl ,,, cstr_args cdecl))@[u]| (F x)@[w].
  { by rw subst_instance_length smash_context_length context_assumptions_app
      closedn_subst_instance. }
  have := subst_conv_closed (wfΣ := wfΣ) (hs u cu) (hs u' cu') ltac:(by rw !inds_length)
    (clw u) (clw u') hy.
  rw app_context_nil_l !subst_closedn;
    try by rw -(Nat.add_0_r #|_|); apply: (closed_upwards _ (clw _)); lia.
  by rw /cstr_ctx (smash_context_subst [] _ 0) PCUICUnivSubstitutionConv.subst_instance_smash.
Qed.

(** MetaRocq's [constructor_cumulative_indices], before the substitution
    of the parameters. *)
Lemma cstr_cumul_univ : cstr_cumul_univ_hyp.
Proof.
  move=> ind k mdecl idecl cdecl u u' decl cu cu' Ru.
  split; last exact: (cstr_idx_cumul _ _ _ _ _ _ _ decl cu cu' Ru).
  have [Rvar hpre] := cstr_args_arities_cumul _ _ _ _ _ _ _ decl cu cu' Ru.
  have := positive_cstr_closed_args (wfΣ := wfΣ) decl cu Rvar hpre.
  by rw !(smash_cstr_args_ctx _ _ _ _ _ decl.p1) PCUICUnivSubstitutionConv.subst_instance_smash.
Qed.


Lemma cstr_args_ctx_closed ind k mdecl idecl cdecl w :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) w ->
  closedn_ctx (context_assumptions (ind_params mdecl)) (cstr_args_ctx mdecl cdecl ind w).
Proof.
  move=> decl cu.
  rw -(cstr_branch_context_inst _ _ _ _ _ decl.p1 cu) closedn_subst_instance_context.
  exact: (closed_cstr_branch_context (wfΣ := wfΣ) decl).
Qed.

(** The arguments of the constructor, at the instance [u] and the
    parameters [σu] of the constructor's type, against the arguments at
    the instance [pu] and the parameters [σp] of the match. *)
Lemma iota_args_cumul Γ ind k mdecl idecl cdecl u pu args' σu σp :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) pu ->
  cmp_ind_universes Σ ind (context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|) u pu ->
  is_closed_context Γ -> forallb (is_open_term Γ) args' ->
  forallb (is_open_term Γ) σu -> forallb (is_open_term Γ) σp ->
  All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) σu σp ->
  #|σu| = context_assumptions (ind_params mdecl) ->
  #|args'| = context_assumptions (cstr_args cdecl) ->
  cumul_sub Γ (List.rev args') (subst_context σu 0 (smash_context [] (cstr_args_ctx mdecl cdecl ind u)))
    (smash_context [] (subst_context σp 0 (cstr_args_ctx mdecl cdecl ind pu))).
Proof.
  move=> decl cu cpu Ru hΓ hargs hσu hσp hall lσu largs.
  have [Hargs _] := cstr_cumul_univ _ _ _ _ _ _ _ decl cu cpu Ru.
  have clp := cstr_args_ctx_closed _ _ _ _ _ _ decl cpu.
  have eY : smash_context [] (subst_context σp 0 (cstr_args_ctx mdecl cdecl ind pu)) =
    subst_context σp 0 (smash_context [] (cstr_args_ctx mdecl cdecl ind pu)) :=
    smash_context_subst [] σp 0 _.
  rw eY.
  have hY : closedn_ctx (#|Γ| + #|σu|) (smash_context [] (cstr_args_ctx mdecl cdecl ind pu)).
  { apply: closedn_smash_context; apply: (closedn_ctx_upwards _ _ _ clp); lia. }
  have lY w : #|smash_context [] (cstr_args_ctx mdecl cdecl ind w)| =
    context_assumptions (cstr_args cdecl).
  { rw smash_context_length /cstr_args_ctx; len. }
  have hrev : forallb (is_open_term Γ) (List.rev args') by rw forallb_rev.
  apply: (cumul_sub_trans _ _ _
    (subst_context σu 0 (smash_context [] (cstr_args_ctx mdecl cdecl ind pu)))) => //.
  - rw -(Nat.add_0_r #|Γ|); apply: closedn_ctx_subst; first by rw Nat.add_0_r.
    by apply: forallb_impl hσu => x _; rw is_open_term_closed.
  - apply: (cumul_sub_of_rel _ _ _ _ _ _ Hargs) => //.
    + by apply: smash_context_assumption_context; constructor.
    + by apply: smash_context_assumption_context; constructor.
    + by rw smash_context_length; len.
    + by rw List.length_rev lY.
  - apply: cumul_sub_subst_conv => //.
    by rw List.length_rev lY.
Qed.

(** ** The iota rule *)

Lemma sr_iota_x : sr_iota_hyp Σ.
Proof.
  move=> Γ ci c u args p brs br hnth hlen T h.
  have [mdecl [idecl [isdecl [indices [data hc]]]]] :=
    inversion_Case cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ HE) h.
  destruct data.
  have hM : is_open_term Γ (mkApps ptm (indices ++ [mkApps (tConstruct ci c u) args])).
  { have hsc : case_side_conditions (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Σ Γ ci p ps mdecl
        idecl indices (case_predicate_context ci.(ci_ind) mdecl idecl p) by constructor.
    have hbrs : case_branch_typing (fun Γ => wf_local_x Σ Γ) (typing_x Σ) Γ ci p ps mdecl idecl
        (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) brs
      by constructor.
    have hto := @typeg_Case _ cumulx Σ Γ ci p _ brs indices ps mdecl idecl isdecl pret_ty
      scrut_ty hsc hbrs.
    by have [_ _ ->] := tyx_closed Σ HE hto. }
  have [mdecl' [idecl' [cdecl [s [decl cu0 cs ss ws]]]]] :=
    Construct_app_inv_x MB Σ HE _ _ _ _ _ _ _ _ scrut_ty.
  have [? ?] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) isdecl)
    (declared_inductive_to_gen (wfΣ := wfΣ) decl.p1); subst mdecl' idecl'.
  have hnthc : nth_error (ind_ctors idecl) c = Some cdecl by case: decl.
  have := All2i_nth_error brs_ty hnthc hnth; move=> /= -[eqbr [wfbr [hb _]]].
  have [_ hu hpars] := ws_Ind_Ind_inst_x MB Σ HE _ _ _ _ _ _ _ _ ws.
  have hpars0 := rmb_Construct_Ind_params MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ _ _ _ HE scrut_ty decl.
  clear brs_ty ws ind_inst.
  (* Lengths *)
  have hnpars : ind_npars mdecl = context_assumptions (ind_params mdecl).
  { exact: (declared_minductive_ind_npars (wfΣ := wfΣ) isdecl.p1). }
  have lpars : #|pparams p| = ind_npars mdecl := wf_predicate_length_pars wf_pred.
  have ebr : case_branch_context_gen ci mdecl (pparams p) (puinst p) (forget_types (bcontext br))
      cdecl = inst_case_branch_context p br.
  { exact: (inst_case_branch_context_eq (p := p) eqbr). }
  rw ebr in wfbr hb.
  set brctx := inst_case_branch_context p br in wfbr hb *.
  have ebrpre : eq_context_upto_names brctx
      (subst_context (List.rev (pparams p)) 0 (cstr_args_ctx mdecl cdecl ci (puinst p))).
  { exact: (PCUICSR.inst_case_branch_context_eq (wfΣ := wfΣ) isdecl.p1 cons eqbr). }
  have lC : context_assumptions (cstr_args cdecl) = context_assumptions (bcontext br).
  { by rw (alpha_eq_context_assumptions _ _ eqbr) cstr_branch_context_assumptions. }
  set args' := skipn (ci_npar ci) args.
  have largs' : #|args'| = context_assumptions brctx.
  { by rw /args' length_skipn hlen /brctx /inst_case_branch_context inst_case_context_assumptions; lia. }
  have csbr := mk_ctx_subst_spec (esym largs').
  set sbr := mk_ctx_subst brctx args' in csbr.
  (* The constructor's arguments *)
  have cs0 := cs.
  rw (cstr_ctx_app _ _ _ _ _ isdecl) in cs ss.
  have [csA csP] := context_subst_app cs.
  have [_ ssA] := subslet_x_app_inv Σ ss.
  have ssm := subslet_smash_x _ _ _ _ ssA csA.
  rw (subst_context_context_subst _ _ _ _ 0 csP) context_assumptions_subst_instance -hnpars
    eq_npars -/args' in ssm.
  set σu := List.rev (firstn (ci_npar ci) args) in ssm.
  set σp := List.rev (pparams p).
  have ssm' : subslet_x Σ Γ (List.rev args')
      (subst_context σu 0 (smash_context [] (cstr_args_ctx mdecl cdecl ci u))).
  { rw -(smash_context_subst [] _ 0 _); exact: ssm. }
  (* Scoping *)
  have [hΓ hscr hscrT] := tyx_closed Σ HE scrut_ty.
  have hargs := open_mkApps_inv _ _ _ hscr.
  have hargs' : forallb (is_open_term Γ) args' by apply: forallb_skipn.
  have hσu : forallb (is_open_term Γ) σu.
  { move: hargs; rw -(firstn_skipn (ci_npar ci) args) forallb_app => /andP[h1 _].
    by rw /σu forallb_rev. }
  have hpi := open_mkApps_inv _ _ _ hscrT.
  have hσp : forallb (is_open_term Γ) σp.
  { move: hpi; rw forallb_app => /andP[h1 _]. by rw /σp forallb_rev. }
  (* The parameters *)
  have hσ : All2 (fun a b => Σ ;;; Γ ⊢ a ≤x[Conv] b) σu σp.
  { apply: All2_rev.
    move: hpars0; rw firstn_app_left ?lpars // eq_npars => h0.
    exact: (All2_impl h0 (fun x y => ws_x_cumulSpecx Σ Γ Conv x y)). }
  have Ru : cmp_ind_universes Σ ci
      (context_assumptions (ind_params mdecl) + #|cstr_indices cdecl|) u (puinst p).
  { by move: hu; rw length_map cstr_concl_args_length. }
  have lσu : #|σu| = context_assumptions (ind_params mdecl).
  { rw /σu List.length_rev firstn_length_le -?hnpars ?eq_npars //; lia. }
  have lA : #|args'| = context_assumptions (cstr_args cdecl).
  { by rw largs' /brctx /inst_case_branch_context inst_case_context_assumptions lC. }
  have hcum := iota_args_cumul Γ ci c mdecl idecl cdecl u (puinst p) args' σu σp decl cu0 cons Ru
    hΓ hargs' hσu hσp hσ lσu lA.
  have hcum' : cumul_sub Γ (List.rev args') (subst_context σu 0 (smash_context [] (cstr_args_ctx mdecl cdecl ci u)))
      (smash_context [] brctx).
  { apply: (cumul_sub_eq_names _ _ _ _ _ _ hcum).
    apply: alpha_eq_smash_context; symmetry; exact: ebrpre. }
  have ssbr := subslet_of_smash_cumul Γ brctx args' sbr _ wfbr csbr ssm' hcum'.
  have hsub := substitution_x HR RG Σ (wfΣ := wfΣ) HE (Δ := []) ssbr hb.
  have -> : iota_red (ci_npar ci) p args br = subst0 sbr (bbody br).
  { by rw (context_subst_subst_expand_lets _ _ _ _ 0 csbr). }
  apply: (retype MB Σ HE h hsub).
  apply: (cumulx_Trans _ _ _ _ _ _ hΓ hM _ hc).
  (* The type of the branch against the type of the match *)
  have lsbr : #|cstr_args cdecl| = #|sbr|.
  { rw -(context_subst_length csbr) (All2_length ebrpre) /cstr_args_ctx; len. }
  clear hcum hcum' ssm ssm' csA csP ssA ss cs ssbr wfbr ebr hb.
  rw /= subst_mkApps (simpl_subst_k _ _ _ _ lsbr) map_app.
  apply: cumulx_mkApps; first exact: cumulx_Refl.
  apply: All2_app.
  - (* the indices *)
    have [_ HU2] := cstr_cumul_univ _ _ _ _ _ _ _ decl cu0 cons Ru.
    move: hpars; rw /cstr_concl_args map_app map_app => hpars.
    have lp : #|map (subst0 s) (map (subst (inds (inductive_mind ci) u (ind_bodies mdecl))
        #|ind_params mdecl ,,, cstr_args cdecl| ∘ subst_instance u)
        (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|))| = #|pparams p|.
    { by rw !length_map to_extended_list_k_length lpars hnpars. }
    have [_ hidx] := All2_app_inv _ _ _ _ _ _ _ lp hpars.
    clear hpars lp.
    have HU3 : All (fun x => ws_cumul_pb Conv Σ (smash_context [] (cstr_ctx mdecl cdecl ci u))
        (expand_lets (cstr_ctx mdecl cdecl ci u)
          (subst (inds (inductive_mind ci) u (ind_bodies mdecl))
            #|ind_params mdecl ,,, cstr_args cdecl| x@[u]))
        (expand_lets (cstr_ctx mdecl cdecl ci (puinst p))
          (subst (inds (inductive_mind ci) (puinst p) (ind_bodies mdecl))
            #|ind_params mdecl ,,, cstr_args cdecl| x@[puinst p])))
        (cstr_indices cdecl).
    { move: HU2; rw /cstr_idx !map_map => /All2_map_inv.
      elim: (cstr_indices cdecl) => [|y l IH] hy; first by constructor.
      by depelim hy; constructor; [assumption|exact: IH]. }
    clear HU2.
    have clI := All_map_inv _ _ _ (positive_cstr_closed_indices' (wfΣ := wfΣ) decl).
    have clX := forallb_All _ _ (declared_constructor_closed_indices (wfΣ := wfΣ) decl).
    move: hidx; rw !map_map => /(snd All2_map_left_equiv) hidx.
    apply: (fst All2_map_left_equiv).
    have hall := All2_All_mix_left (All_mix clI (All_mix clX HU3)) hidx.
    clear hidx HU3 clI clX.
    apply: (All2_impl hall) => x i [[clF [clx hux]] hi].
    rw (iota_index_eq _ _ _ _ _ _ _ _ _ _ x decl clx clF ebrpre csbr).
    rw (cstr_idx_expand _ _ _ _ _ clF) (cstr_idx_expand _ _ _ _ _ clF) in hux.
    have e0 : subst0 s (subst (inds (inductive_mind ci) u (ind_bodies mdecl))
        #|ind_params mdecl ,,, cstr_args cdecl| x@[u]) =
      subst0 (List.rev args) (expand_lets (ind_params mdecl ,,, cstr_args cdecl) x)@[u].
    { by rw (context_subst_subst_expand_lets _ _ _ _ 0 cs0) -/(expand_lets _ _)
        (cstr_idx_expand _ _ _ _ _ clF). }
    have [_ hmid _] := ws_x_open _ _ _ _ hi.
    apply: cumulx_Sym.
    apply: (cumulx_Trans _ _ _ _ _ _ hΓ hmid);
      first exact: (cumulx_Sym _ _ _ _ _ (ws_x_cumulSpecx _ _ _ _ _ hi)).
    rw e0.
    apply: (iota_index_conv _ _ _ _ _ (ci_npar ci) _ hux _ _ _ hΓ hargs hσp hσ).
    + by apply: smash_context_assumption_context; constructor.
    + by rw context_assumptions_smash_context /= (context_subst_assumptions_length cs0).
    + rw closedn_subst_instance; apply: (closed_upwards _ clF).
      rw hlen -eq_npars hnpars -lC; lia.
  - (* the constructor *)
    have eT : to_extended_list (cstr_args cdecl) = to_extended_list brctx.
    { rw (eq_context_alpha_to_extended_list _ _ ebrpre) /to_extended_list to_extended_list_k_subst
        /cstr_args_ctx /expand_lets_ctx /expand_lets_k_ctx.
      by rw to_extended_list_k_subst to_extended_list_k_lift_context to_extended_list_k_subst
        PCUICLiftSubst.map_subst_instance_to_extended_list_k. }
    rw /= subst_mkApps map_app map_map eT (context_subst_subst_to_extended_list_k csbr).
    have -> : map (fun x => subst0 sbr (lift0 #|cstr_args cdecl| x)) (pparams p) = pparams p.
    { rw -{2}(map_id (pparams p)); apply: map_ext => y; exact: simpl_subst_k. }
    constructor; last constructor.
    rw /= -(firstn_skipn (ci_npar ci) args) -/args'.
    apply: cumulx_Construct.
    + rw /cumul_Construct_univ length_app lpars lA eq_npars.
      apply: cmp_global_instance_sym; first tc.
      rw -eq_npars; exact: (cmp_global_instance_cstr_irrelevant (wfΣ := wfΣ) decl Ru).
    + apply: All2_app; last exact: All2_convx_refl.
      have := All2_rev _ _ _ _ _ hσ; rw /σu /σp !List.rev_involutive => h1.
      apply: All2_sym; apply: (All2_impl h1) => a b hab; exact: cumulx_Sym.
Qed.


End SRIota.
