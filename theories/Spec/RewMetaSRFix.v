(** * Subject reduction for the extended system: the fixpoint cases

    The fields of [RewMetaSR.sr_residue] about fixpoints: a step in a
    type or a body of a [tFix] ([sr_fix_ty_proof], [sr_fix_body_proof])
    or of a [tCoFix] ([sr_cofix_ty_proof], [sr_cofix_body_proof]), and
    the unfolding of an applied fixpoint ([sr_fix_proof]). These are
    the cases "Fix congruence", "CoFix congruence" and "Fixpoint
    unfolding" of MetaRocq's [PCUICSR.sr_red1], replayed on [typing_x].

    ** What is assumed

    - the hypotheses of the section of RewMetaSR.v ([MB : rew_meta R],
      [guard_context_cumulativity_x]);
    - for the congruences, [guard_red1x]: MetaRocq's axiom
      [PCUICGuardCondition.guard_red1] (the guard condition is stable
      under a reduction step of the fixpoint) restated for [red1x]
      (defined in RewMeta.v, the field [rg_guard_red1x] of
      [RewMeta.rew_guard]). It is not provable while the guard is
      abstract. The unfolding needs
      no further guard axiom: it types the fixpoint substitution with
      the typing rule of [tFix] and substitutes it with
      [RewMetaSubstTyp.substitution_x] (whose guard axiom is
      [rg_guard_inst] of [rew_guard]).

    ** Structure

    - [wf_fixpoint] and [wf_cofixpoint] are stable under a [red1x] step
      in a type ([wf_fixpoint_red1x_type], [wf_cofixpoint_red1x_type]):
      a step is a MetaRocq step (MetaRocq's lemmas) or a rule step,
      which is a parallel rule step [prew]; a rule step does not change
      the head of a type that is an applied inductive (a left-hand side
      is an applied symbol, [rr_head] through [prew_mkApps_inv]), and
      a rule step in a let-in body is substituted in the following
      types ([prew_subst], whence the [noevar] premise, true of typed
      types);
    - in a body ([wf_fixpoint_red1x_body]): bodies stay lambdas;
    - the fixpoint context of the new types is smaller than the old one
      ([fix_context_cumul]), the bodies are moved by context
      cumulativity ([RewMetaCtxConv.context_cumulativity_x]);
    - unfolding: the fixpoint substitution is well typed
      ([subslet_fix_subst_x], MetaRocq's [type_tFix_inv]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICTyping PCUICReduction PCUICCumulativitySpec
  PCUICSigmaCalculus PCUICOnFreeVars PCUICPosition PCUICGuardCondition
  PCUICClosed PCUICContexts PCUICSubstitution PCUICWellScopedCumulativity PCUICInductives PCUICSR.
From VMC.Spec Require Import RewRules RewTyping RewTypingInv RewTypingClosed RewEvar
  RewPar RewParConfl RewConfluence RewMeta RewMetaCumul RewMetaSubst RewMetaSubstTyp
  RewMetaProved RewMetaCtxConv RewMetaCtxInst RewMetaWfUniv RewMetaSR.

Set Default Goal Selector "!".

(** ** Untyped lemmas *)

Section Untyped.
Context `{R : rew_rules} (HR : rew_rules_ok R).

(** A parallel rule step keeps an inductive head. *)
Lemma prew_destInd (Σ : global_env) x y ind u :
  prew Σ x y -> destInd (head x) = Some (ind, u) -> destInd (head y) = Some (ind, u).
Proof.
  rw /head; case E: (decompose_app x) => [f l] /= h e.
  have ef := destInd_Some_eq _ _ _ e; subst f.
  rw (decompose_app_inv E) in h.
  have [f' [l' [-> hf _]]] := prew_mkApps_inv Σ (tInd ind u) _ _ isT (fun _ _ => ltac:(discriminate)) h.
  by rw (prew_atom_inv _ (tInd ind u) _ I hf) decompose_app_mkApps.
Qed.

Lemma nth_error_rev_subst_context s Γ n c :
  nth_error (List.rev (subst_context s 0 Γ)) n = Some c ->
  ∑ c0, (nth_error (List.rev Γ) n = Some c0) × (c = subst_decl s n c0).
Proof.
  move=> h; have hl := nth_error_Some_length h.
  rw List.length_rev subst_context_length in hl.
  rw nth_error_rev_inv in h; first by rw subst_context_length.
  rw nth_error_subst_context subst_context_length in h.
  rw nth_error_rev_inv //.
  case: nth_error h => [c0|] //= [<-].
  by exists c0; split => //; f_equal; lia.
Qed.

Lemma nth_error_rev_subst_context_fwd s Γ n c0 :
  nth_error (List.rev Γ) n = Some c0 ->
  nth_error (List.rev (subst_context s 0 Γ)) n = Some (subst_decl s n c0).
Proof.
  move=> h; have hl := nth_error_Some_length h.
  rw List.length_rev in hl.
  rw nth_error_rev_inv; first by rw subst_context_length.
  rw nth_error_subst_context subst_context_length -nth_error_rev_inv // h /=.
  by f_equal; f_equal; lia.
Qed.

(** MetaRocq's [red_it_mkProd_or_LetIn_smash], for [prew]: the
    recursive argument of a fixpoint type is still there, and its type
    is a parallel reduct of the old one. *)
Lemma prew_smash (Σ : global_env) ctx t u n c :
  noevar (it_mkProd_or_LetIn ctx t) -> prew Σ (it_mkProd_or_LetIn ctx t) u ->
  nth_error (List.rev (smash_context [] ctx)) n = Some c ->
  noevar (decl_type c) ×
  ∑ ctx' t' d, [× decompose_prod_assum [] u = (ctx', t'),
    nth_error (List.rev (smash_context [] ctx')) n = Some d &
    prew Σ (decl_type c) (decl_type d)].
Proof.
  elim/(@rev_ind context_decl): ctx u n c => [|[na [b|] ty] ctx ih] u n c; first by rw /= nth_error_nil.
  - rw it_mkProd_or_LetIn_app smash_context_app_def smash_context_subst_empty /=
      => /andP[/andP[nb nty] nt] /prew_tLetIn_inv [b' [ty' [u0 [-> hb _ hu]]]]
      /nth_error_rev_subst_context [c0 [hc0 ->]].
    have [nc0 [ctx' [t' [d [e hd hp]]]]] := ih _ _ _ nt hu hc0.
    split; first by rw /= noevar_subst //= nb.
    exists (ctx' ++ [vdef na b' ty']), t', (subst_decl [b'] n d); split.
    + by rw /= decompose_prod_assum_ctx e.
    + rw smash_context_app_def smash_context_subst_empty.
      exact: nth_error_rev_subst_context_fwd.
    + by apply: prew_subst HR _ _ _ _ _ _ _ nc0 hp; constructor.
  - rw it_mkProd_or_LetIn_app smash_context_app_ass List.rev_app_distr /=
      => /andP[nty nt] /prew_tProd_inv [ty' [u0 [-> hty hu]]].
    case: n => [|n] /=.
    + move=> [<-]; split => //.
      case E: (decompose_prod_assum [] u0) => [ctx' t'].
      exists (ctx' ++ [vass na ty']), t', (vass na ty'); split => //.
      * by rw decompose_prod_assum_ctx E.
      * by rw smash_context_app_ass List.rev_app_distr.
    + move=> hc; have [nc [ctx' [t' [d [e hd hp]]]]] := ih _ _ _ nt hu hc.
      split => //; exists (ctx' ++ [vass na ty']), t', d; split => //.
      * by rw decompose_prod_assum_ctx e.
      * by rw smash_context_app_ass List.rev_app_distr.
Qed.

(** MetaRocq's [red_it_mkProd_or_LetIn_mkApps_Ind], for [prew]. *)
Lemma prew_it_mkProd_mkApps_Ind (Σ : global_env) ctx ind u args v :
  prew Σ (it_mkProd_or_LetIn ctx (mkApps (tInd ind u) args)) v ->
  ∑ ctx' args', v = it_mkProd_or_LetIn ctx' (mkApps (tInd ind u) args').
Proof.
  elim/(@rev_ind context_decl): ctx v => [|[na [b|] ty] ctx ih] v.
  - move=> /= h.
    have [f' [l' [-> hf _]]] := prew_mkApps_inv Σ (tInd ind u) _ _ isT (fun _ _ => ltac:(discriminate)) h.
    by rw (prew_atom_inv _ (tInd ind u) _ I hf); exists [], l'.
  - rw it_mkProd_or_LetIn_app /= => /prew_tLetIn_inv [b' [ty' [v' [-> _ _ hv]]]].
    have [ctx' [args' ->]] := ih _ hv.
    by exists (ctx' ++ [vdef na b' ty']), args'; rw it_mkProd_or_LetIn_app.
  - rw it_mkProd_or_LetIn_app /= => /prew_tProd_inv [ty' [v' [-> _ hv]]].
    have [ctx' [args' ->]] := ih _ hv.
    by exists (ctx' ++ [vass na ty']), args'; rw it_mkProd_or_LetIn_app.
Qed.

End Untyped.

(** ** [wf_fixpoint] and [wf_cofixpoint] under a step *)

Section WfFix.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

(** One type, as in MetaRocq's [wf_fixpoint_red1_type]. *)
Lemma check_one_fix_red1x Γ d ty' ind :
  is_closed_context Γ -> is_open_term Γ (dtype d) -> noevar (dtype d) ->
  Σ ;;; Γ |- dtype d ⇝x ty' -> check_one_fix d = Some ind ->
  check_one_fix {| dname := dname d; dtype := ty'; dbody := dbody d; rarg := rarg d |} = Some ind.
Proof.
  case: d => na ty bo ra /= hΓ hty nty r; rw /check_one_fix.
  case E: (decompose_prod_assum [] ty) => [ctx t].
  case hn: (nth_error _ ra) => [c|] //.
  case Ec: (decompose_app (decl_type c)) => [hd args].
  case Ei: (destInd hd) => [[[mind i] u]|] // [<-].
  have hc : destInd (head (decl_type c)) = Some ({| inductive_mind := mind; inductive_ind := i |}, u)
    by rw /head Ec.
  have ety : ty = it_mkProd_or_LetIn ctx t := decompose_prod_assum_it_mkProd_or_LetIn _ _ _ _ E.
  suff [ctx' [t' [d [e [hd' hdi]]]]] : ∑ ctx' t' d, (decompose_prod_assum [] ty' = (ctx', t')) ×
      (nth_error (List.rev (smash_context [] ctx')) ra = Some d) ×
      (destInd (head (decl_type d)) = Some ({| inductive_mind := mind; inductive_ind := i |}, u)).
  { rw e hd'; move: hdi; rw /head; by case: decompose_app => hd0 ? /= ->. }
  subst ty; case/red1x_red1_rew1: r => r.
  - have r' : closed_red1 Σ Γ (it_mkProd_or_LetIn ctx t) ty' by split.
    have [ctx' [t' [e [d [hd' hdi]]]]] := red1_it_mkProd_or_LetIn_smash r' hn.
    by exists ctx', t', d; split => //; split => //; rw hc in hdi.
  - have [_ [ctx' [t' [d [e hd' hp]]]]] :=
      prew_smash HR Σ _ _ _ _ _ nty (rew1_prew HR Σ Γ _ _ HE r) hn.
    by exists ctx', t', d; split => //; split => //; exact: prew_destInd hp hc.
Qed.

(** One type, as in MetaRocq's [wf_cofixpoint_red1_type]. *)
Lemma check_one_cofix_red1x Γ d ty' ind :
  is_closed_context Γ -> is_open_term Γ (dtype d) ->
  Σ ;;; Γ |- dtype d ⇝x ty' -> check_one_cofix d = Some ind ->
  check_one_cofix {| dname := dname d; dtype := ty'; dbody := dbody d; rarg := rarg d |} = Some ind.
Proof.
  case: d => na ty bo ra /= hΓ hty r; rw /check_one_cofix.
  case E: (decompose_prod_assum [] ty) => [ctx t].
  case Ec: (decompose_app t) => [hd args].
  case Ei: (destInd hd) => [[[mind i] u]|] // [<-].
  have ehd := destInd_Some_eq _ _ _ Ei; subst hd.
  have et := decompose_app_inv Ec; subst t.
  have ety := decompose_prod_assum_it_mkProd_or_LetIn _ _ _ _ E; rw /= in ety; subst ty.
  suff [ctx' [args' ->]] : ∑ ctx' args', ty' = it_mkProd_or_LetIn ctx'
      (mkApps (tInd {| inductive_mind := mind; inductive_ind := i |} u) args').
  { by rw decompose_prod_assum_it_mkProd ?is_ind_app_head_mkApps //= decompose_app_mkApps. }
  case/red1x_red1_rew1: r => r.
  - apply: (red_it_mkProd_or_LetIn_mkApps_Ind (Γ := Γ)).
    exact: PCUICConversion.into_closed_red (red1_red _ _ _ _ r) hΓ hty.
  - exact: prew_it_mkProd_mkApps_Ind (rew1_prew HR Σ Γ _ _ HE r).
Qed.

Lemma red1x_isLambda Γ t u : Σ ;;; Γ |- t ⇝x u -> isLambda t -> isLambda u.
Proof.
  case: t => // na A b /red1x_red1_rew1 [h|h] _.
  - inversion h; subst => //.
    by case: args H {h H1} => //= a l; have [g [c ->]] := mkApps_tApp_shape (tFix mfix idx) a l.
  - by have [A' [b' [-> _ _]]] := prew_tLambda_inv _ _ _ _ _ (rew1_prew HR Σ Γ _ _ HE h).
Qed.

End WfFix.

(** ** Lists changed at one position *)

Lemma OnOne2_map_option_out {A B} (f : A -> option B) (P : A -> A -> Type) l l' inds :
  OnOne2 P l l' -> (forall x y, P x y -> forall i, f x = Some i -> f y = Some i) ->
  map_option_out (map f l) = Some inds -> map_option_out (map f l') = Some inds.
Proof.
  move=> o hP; elim: o inds => [x y tl p|x tl tl' _ ih] inds /=.
  - by case ex: (f x) => [i|] //=; rw (hP _ _ p _ ex).
  - case: (f x) => [i|] //; case E: (map_option_out (map f tl)) => [l0|] // [<-].
    by rw (ih _ E).
Qed.

Lemma OnOne2_map_eq {A B} (g : A -> B) (P : A -> A -> Type) l l' :
  OnOne2 P l l' -> (forall x y, P x y -> g x = g y) -> map g l = map g l'.
Proof. by move=> o hP; elim: o => [x y tl p|x tl tl' _ ih] /=; [rw (hP _ _ p)|rw ih]. Qed.

Lemma OnOne2_forallb {A} (p : A -> bool) (P : A -> A -> Type) l l' :
  OnOne2 P l l' -> (forall x y, P x y -> p x -> p y) -> forallb p l -> forallb p l'.
Proof.
  move=> o hP; elim: o => [x y tl q|x tl tl' _ ih] /= /andP[h1 h2]; apply/andP; split => //.
  - exact: hP q h1.
  - exact: ih.
Qed.

Section WfFixList.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Lemma wf_fixpoint_red1x_type Γ mfix mfix1 :
  is_closed_context Γ -> All (fun d => is_open_term Γ (dtype d) × noevar (dtype d)) mfix ->
  wf_fixpoint Σ mfix ->
  OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix mfix1 ->
  wf_fixpoint Σ mfix1.
Proof.
  move=> hΓ ha; rw /wf_fixpoint /wf_fixpoint_gen => /andP[hl hw] o.
  apply/andP; split.
  - apply: (OnOne2_forallb _ _ _ _ o _ hl) => x y [_ e].
    by case: e => _ ->.
  - move: hw; case E: (map_option_out (map check_one_fix mfix)) => [[|ind inds]|] //.
    rw (OnOne2_map_option_out _ _ _ _ _ (OnOne2_All_mix_left ha o) _ E) //.
    move=> x y [[r [e1 e2 e3]] [ho hn]] i hx.
    have := check_one_fix_red1x HR Σ HE Γ x (dtype y) i hΓ ho hn r hx.
    rw e1 e2 e3 => /(_ cf wfΣ); by case: y {e1 e2 e3 r}.
Qed.

Lemma wf_fixpoint_red1x_body Γ mfix mfix1 :
  wf_fixpoint Σ mfix ->
  OnOne2 (on_Trel_eq (red1x Σ Γ) dbody (fun x => (dname x, dtype x, rarg x))) mfix mfix1 ->
  wf_fixpoint Σ mfix1.
Proof.
  rw /wf_fixpoint /wf_fixpoint_gen => /andP[hl hw] o.
  apply/andP; split.
  - apply: (OnOne2_forallb _ _ _ _ o _ hl) => x y [r _].
    exact: red1x_isLambda HR Σ HE _ _ _ r.
  - rw -(OnOne2_map_eq check_one_fix _ _ _ o) // => x y [_ e].
    by case: x y e => ????[????] /= [_ -> ->].
Qed.

Lemma wf_cofixpoint_red1x_type Γ mfix mfix1 :
  is_closed_context Γ -> All (fun d => is_open_term Γ (dtype d)) mfix ->
  wf_cofixpoint Σ mfix ->
  OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix mfix1 ->
  wf_cofixpoint Σ mfix1.
Proof.
  move=> hΓ ha; rw /wf_cofixpoint /wf_cofixpoint_gen => hw o.
  move: hw; case E: (map_option_out (map check_one_cofix mfix)) => [[|ind inds]|] //.
  rw (OnOne2_map_option_out _ _ _ _ _ (OnOne2_All_mix_left ha o) _ E) //.
  move=> x y [[r [e1 e2 e3]] ho] i hx.
  have := check_one_cofix_red1x HR Σ HE Γ x (dtype y) i hΓ ho r hx.
  rw e1 e2 e3 => /(_ cf wfΣ); by case: y {e1 e2 e3 r}.
Qed.

Lemma wf_cofixpoint_red1x_body Γ mfix mfix1 :
  wf_cofixpoint Σ mfix ->
  OnOne2 (on_Trel_eq (red1x Σ Γ) dbody (fun x => (dname x, dtype x, rarg x))) mfix mfix1 ->
  wf_cofixpoint Σ mfix1.
Proof.
  rw /wf_cofixpoint /wf_cofixpoint_gen => hw o.
  rw -(OnOne2_map_eq check_one_cofix _ _ _ o) // => x y [_ e].
  by case: x y e => ????[????] /= [_ -> _].
Qed.

End WfFixList.

(** ** The typed cases *)

Section SRFix.
Context `{R : rew_rules} {cf : checker_flags} (MB : rew_meta R) (HTy : rew_rules_typed R)
  (HG : guard_context_cumulativity_x) (HGR : guard_red1x).
Context (Σ : global_env_ext) {wfΣ : wf Σ} (HE : rew_env Σ).

Let HR := rm_ok MB.

(** A step in one type or one body of a fixpoint is a step of the
    fixpoint. *)
Lemma red1x_mfix_ty b Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  Σ ;;; Γ |- tFixCoFix b mfix0 idx ⇝x tFixCoFix b mfix1 idx.
Proof.
  move=> /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[/= r [<- <- <-]] [-> ->]]]]]].
  case: b => /=.
  - apply: (@red1x_ctx R Σ Γ [PCUICPosition.Fix (l1, def_hole_type na bo ra, l2) idx] ty ty').
    exact: r.
  - apply: (@red1x_ctx R Σ Γ [PCUICPosition.CoFix (l1, def_hole_type na bo ra, l2) idx] ty ty').
    exact: r.
Qed.

Lemma red1x_mfix_body b Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (red1x Σ (Γ ,,, fix_context mfix0)) dbody
    (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1 ->
  Σ ;;; Γ |- tFixCoFix b mfix0 idx ⇝x tFixCoFix b mfix1 idx.
Proof.
  move=> /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[/= r [<- <- <-]] [E0 E1]]]]]].
  subst mfix0 mfix1; move: r; rw fix_context_fix_context_alt map_app /= => r.
  case: b => /=.
  - apply: (@red1x_ctx R Σ Γ [PCUICPosition.Fix (l1, def_hole_body na ty ra, l2) idx] bo bo').
    rw /stack_context /= List.app_nil_r; exact: r.
  - apply: (@red1x_ctx R Σ Γ [PCUICPosition.CoFix (l1, def_hole_body na ty ra, l2) idx] bo bo').
    rw /stack_context /= List.app_nil_r; exact: r.
Qed.

(** MetaRocq's [lift_typing_weakening] and [All_mfix_wf]. *)
Lemma lift_typing_weakening_x Γ Γ' j :
  wf_local_x Σ (Γ ,,, Γ') -> lift_typing typing_x Σ Γ j ->
  lift_typing typing_x Σ (Γ ,,, Γ') (judgment_map (lift0 #|Γ'|) j).
Proof.
  move=> wfΓ hj; apply: (lift_typing_f_impl _ hj) => // t T h.
  exact: (rmb_weakening MB Σ (wfΣ := wfΣ) _ _ _ _ HE wfΓ h).
Qed.

Lemma All_mfix_wf_x Γ mfix : wf_local_x Σ Γ ->
  All (on_def_type (lift_typing typing_x Σ) Γ) mfix ->
  wf_local_x Σ (Γ ,,, fix_context mfix).
Proof.
  move=> wfΓ a.
  have : forall Δ, wf_local_x Σ (Γ ,,, Δ) ->
      wf_local_x Σ (Γ ,,, Δ ,,, fix_context_gen #|Δ| mfix).
  { elim: a => [|d l hd _ ih] Δ wfΔ; first by [].
    have -> : fix_context_gen #|Δ| (d :: l) =
      fix_context_gen #|Δ ,, vass (dname d) (lift0 #|Δ| (dtype d))| l ++
        [vass (dname d) (lift0 #|Δ| (dtype d))] by [].
    have := ih (Δ ,, vass (dname d) (lift0 #|Δ| (dtype d))).
    rw /app_context /snoc -!app_assoc /= => h; apply: h.
    apply: localenv_cons_abs => //.
    exact: (lift_typing_weakening_x _ _ _ wfΔ hd). }
  by move=> /(_ [] wfΓ).
Qed.

Lemma fix_context_app_cons l1 d l2 :
  fix_context (l1 ++ d :: l2) =
  fix_context_gen (S #|l1|) l2 ++ [vass (dname d) (lift0 #|l1| (dtype d))] ++ fix_context l1.
Proof.
  rw /fix_context /fix_context_gen /mapi mapi_rec_app /= List.rev_app_distr /=.
  by rw Nat.add_0_r -app_assoc.
Qed.

(** The fixpoint context of the new types is smaller than the old one. *)
Lemma fix_context_cumul Γ mfix0 mfix1 :
  is_closed_context (Γ ,,, fix_context mfix1) ->
  All (fun d => is_open_term Γ (dtype d)) mfix0 -> All (fun d => is_open_term Γ (dtype d)) mfix1 ->
  OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  cumul_ctx_x Cumul Σ (Γ ,,, fix_context mfix1) (Γ ,,, fix_context mfix0).
Proof.
  move=> hcl a0 a1 /OnOne2_split [d0 [d1 [l1 [l2 [[r [e1 e2 e3]] [E0 E1]]]]]].
  subst mfix0 mfix1; move: hcl; rw !fix_context_app_cons -e1 => hcl.
  rw !app_context_assoc; apply: cumul_ctx_x_app_same.
  change (cumul_ctx_x Cumul Σ
    ((Γ ,,, fix_context l1) ,, vass (dname d0) (lift0 #|l1| (dtype d1)))
    ((Γ ,,, fix_context l1) ,, vass (dname d0) (lift0 #|l1| (dtype d0)))).
  apply: ctx_vass_cumul.
  have ho0 : is_open_term Γ (dtype d0) by have [_ a] := All_app a0; inversion a.
  have ho1 : is_open_term Γ (dtype d1) by have [_ a] := All_app a1; inversion a.
  have cl_left Γ0 Δ0 : is_closed_context (Γ0 ,,, Δ0) -> is_closed_context Γ0.
  { by rw on_free_vars_ctx_app => /andP[]. }
  have hcF : is_closed_context (Γ ,,, fix_context l1).
  { apply: (cl_left _ (fix_context_gen (S #|l1|) l2 ++
      [vass (dname d0) (lift0 #|l1| (dtype d1))])).
    by move: hcl; rw /app_context -!app_assoc. }
  have := weakening_cumulSpecx HR Σ Cumul Γ [] (fix_context l1) (dtype d1) (dtype d0).
  move=> /(_ cf wfΣ); rw /= fix_context_length => h; apply: h => //.
  - exact: cl_left hcF.
  - exact: red1x_conv_sym r.
Qed.

(** The types of a typed fixpoint are scoped and have no existential
    variable. *)
Lemma def_types_open Γ m :
  All (on_def_type (lift_typing1 (typing_gen cumulx Σ)) Γ) m ->
  All (fun d => is_open_term Γ (dtype d) × noevar (dtype d)) m.
Proof.
  move=> a; apply: (All_impl a) => d [_ [s [hs _]]]; split.
  - by have [] := tyx_closed Σ (wfΣ := wfΣ) HE hs.
  - exact: (typing_x_noevar_term Σ _ _ _ hs).
Qed.

(** *** A step in a type *)

Lemma sr_fix_ty_proof : sr_fix_ty_hyp Σ.
Proof.
  move=> Γ mfix0 mfix1 idx o T h.
  have [decl [hg [hnth [htys [hbods [hwf hc]]]]]] :=
    inversion_Fix cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ (wfΣ := wfΣ) HE) h.
  have wfΓ := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE h.
  have hcΓ : is_closed_context Γ by have [] := tyx_closed Σ (wfΣ := wfΣ) HE h.
  have or : OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1.
  { by apply: (OnOne2_impl o) => x y [[r _] e]. }
  have htys1 : All (on_def_type (lift_typing1 (typing_gen cumulx Σ)) Γ) mfix1.
  { apply: (OnOne2_All_All o htys) => // d d' [[r ih] [e1 e2 e3]] hd.
    rw /on_def_type -e1.
    apply: (lift_sorting_it_impl_gen hd) => //; exact: ih. }
  have hwf1 := wf_fixpoint_red1x_type HR Σ HE Γ mfix0 mfix1 hcΓ (def_types_open _ _ htys) hwf or.
  have wf1 := All_mfix_wf_x Γ mfix1 wfΓ htys1.
  have hcl1 : is_closed_context (Γ ,,, fix_context mfix1).
  { by have [] := tyx_closed Σ (wfΣ := wfΣ) HE (@typeg_Sort _ cumulx Σ _ sProp wf1 I). }
  have hcc := fix_context_cumul Γ mfix0 mfix1 hcl1
    (All_impl (def_types_open _ _ htys) (fun _ x => x.1))
    (All_impl (def_types_open _ _ htys1) (fun _ x => x.1)) or.
  have ectx : #|fix_context mfix1| = #|fix_context mfix0|.
  { by rw !fix_context_length (OnOne2_length o). }
  have ctxc t U : Σ ;;; Γ ,,, fix_context mfix0 |-x t : U -> Σ ;;; Γ ,,, fix_context mfix1 |-x t : U.
  { move=> ht; exact: (context_cumulativity_x HR HG Σ (wfΣ := wfΣ) _ _ _ _ ht wf1 hcc). }
  have hbods1 : All (on_def_body (lift_typing1 (typing_gen cumulx Σ)) (fix_context mfix1) Γ) mfix1.
  { apply: (OnOne2_All_All (OnOne2_All_mix_left htys o) hbods).
    - move=> d hd; rw /on_def_body ectx; apply: (lift_typing_impl hd) => ?? /ctxc //.
    - move=> d d' [[[r ih] [e1 e2 e3]] hd] hb.
      rw /on_def_body ectx -e1 -e2.
      move: hb hd => [hb _] [_ [s0 [hs0 [_ hr0]]]] /=.
      have hs1 := ih _ hs0.
      have hw1 : Σ ;;; Γ ,,, fix_context mfix1 |-x lift0 #|fix_context mfix1| (dtype d') : tSort s0
        := rmb_weakening MB Σ (wfΣ := wfΣ) _ _ _ _ HE wf1 hs1.
      have hcum : Σ ;;; Γ ,,, fix_context mfix1 ⊢ lift0 #|fix_context mfix0| (dtype d) ≤x[Cumul]
          lift0 #|fix_context mfix1| (dtype d').
      { have := weakening_cumulSpecx HR Σ Cumul Γ [] (fix_context mfix1) (dtype d) (dtype d').
        move=> /(_ cf wfΣ) /=; rw ectx => h0; apply: h0 => //.
        - by have [] := tyx_closed Σ (wfΣ := wfΣ) HE hs0.
        - by have [] := tyx_closed Σ (wfΣ := wfΣ) HE hs1.
        - exact: red1x_cumul r. }
      rw -ectx; split => /=.
      + exact: (@typeg_Cumul _ cumulx Σ _ _ _ _ s0 (ctxc _ _ hb) hw1 hcum).
      + by exists s0; refine (hw1, conj I hr0). }
  have hg1 : fix_guard Σ Γ mfix1.
  { exact: (HGR PCUICTyping.Fix Σ Γ mfix0 mfix1 idx
      (red1x_mfix_ty PCUICTyping.Fix Γ mfix0 mfix1 idx or) hg). }
  have [decl' [hnth1 hdd]] := OnOne2_nth_error _ _ _ _ _ or hnth.
  have ht1 := @typeg_Fix _ cumulx Σ Γ mfix1 idx decl' wfΓ hg1 hnth1 htys1 hbods1 (hwf1 cf wfΣ).
  apply: (retype MB Σ (wfΣ := wfΣ) HE h ht1).
  case: hdd => [<-|[r _]]; first exact: hc.
  have [hdo _] := nth_error_all hnth (def_types_open _ _ htys).
  apply: (cumulx_Trans _ _ _ _ (dtype decl) _ hcΓ hdo _ hc).
  exact: red1x_conv_sym r.
Qed.

Lemma sr_cofix_ty_proof : sr_cofix_ty_hyp Σ.
Proof.
  move=> Γ mfix0 mfix1 idx o T h.
  have [decl [hg [hnth [htys [hbods [hwf hc]]]]]] :=
    inversion_CoFix cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ (wfΣ := wfΣ) HE) h.
  have wfΓ := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE h.
  have hcΓ : is_closed_context Γ by have [] := tyx_closed Σ (wfΣ := wfΣ) HE h.
  have or : OnOne2 (on_Trel_eq (red1x Σ Γ) dtype (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1.
  { by apply: (OnOne2_impl o) => x y [[r _] e]. }
  have htys1 : All (on_def_type (lift_typing1 (typing_gen cumulx Σ)) Γ) mfix1.
  { apply: (OnOne2_All_All o htys) => // d d' [[r ih] [e1 e2 e3]] hd.
    rw /on_def_type -e1.
    apply: (lift_sorting_it_impl_gen hd) => //; exact: ih. }
  have hwf1 := wf_cofixpoint_red1x_type HR Σ HE Γ mfix0 mfix1 hcΓ
    (All_impl (def_types_open _ _ htys) (fun _ x => x.1)) hwf or.
  have wf1 := All_mfix_wf_x Γ mfix1 wfΓ htys1.
  have hcl1 : is_closed_context (Γ ,,, fix_context mfix1).
  { by have [] := tyx_closed Σ (wfΣ := wfΣ) HE (@typeg_Sort _ cumulx Σ _ sProp wf1 I). }
  have hcc := fix_context_cumul Γ mfix0 mfix1 hcl1
    (All_impl (def_types_open _ _ htys) (fun _ x => x.1))
    (All_impl (def_types_open _ _ htys1) (fun _ x => x.1)) or.
  have ectx : #|fix_context mfix1| = #|fix_context mfix0|.
  { by rw !fix_context_length (OnOne2_length o). }
  have ctxc t U : Σ ;;; Γ ,,, fix_context mfix0 |-x t : U -> Σ ;;; Γ ,,, fix_context mfix1 |-x t : U.
  { move=> ht; exact: (context_cumulativity_x HR HG Σ (wfΣ := wfΣ) _ _ _ _ ht wf1 hcc). }
  have hbods1 : All (on_def_body (lift_typing1 (typing_gen cumulx Σ)) (fix_context mfix1) Γ) mfix1.
  { apply: (OnOne2_All_All (OnOne2_All_mix_left htys o) hbods).
    - move=> d hd; rw /on_def_body ectx; apply: (lift_typing_impl hd) => ?? /ctxc //.
    - move=> d d' [[[r ih] [e1 e2 e3]] hd] hb.
      rw /on_def_body ectx -e1 -e2.
      move: hb hd => [hb _] [_ [s0 [hs0 [_ hr0]]]] /=.
      have hs1 := ih _ hs0.
      have hw1 : Σ ;;; Γ ,,, fix_context mfix1 |-x lift0 #|fix_context mfix1| (dtype d') : tSort s0
        := rmb_weakening MB Σ (wfΣ := wfΣ) _ _ _ _ HE wf1 hs1.
      have hcum : Σ ;;; Γ ,,, fix_context mfix1 ⊢ lift0 #|fix_context mfix0| (dtype d) ≤x[Cumul]
          lift0 #|fix_context mfix1| (dtype d').
      { have := weakening_cumulSpecx HR Σ Cumul Γ [] (fix_context mfix1) (dtype d) (dtype d').
        move=> /(_ cf wfΣ) /=; rw ectx => h0; apply: h0 => //.
        - by have [] := tyx_closed Σ (wfΣ := wfΣ) HE hs0.
        - by have [] := tyx_closed Σ (wfΣ := wfΣ) HE hs1.
        - exact: red1x_cumul r. }
      rw -ectx; split => /=.
      + exact: (@typeg_Cumul _ cumulx Σ _ _ _ _ s0 (ctxc _ _ hb) hw1 hcum).
      + by exists s0; refine (hw1, conj I hr0). }
  have hg1 : cofix_guard Σ Γ mfix1.
  { exact: (HGR PCUICTyping.CoFix Σ Γ mfix0 mfix1 idx
      (red1x_mfix_ty PCUICTyping.CoFix Γ mfix0 mfix1 idx or) hg). }
  have [decl' [hnth1 hdd]] := OnOne2_nth_error _ _ _ _ _ or hnth.
  have ht1 := @typeg_CoFix _ cumulx Σ Γ mfix1 idx decl' wfΓ hg1 hnth1 htys1 hbods1 (hwf1 cf wfΣ).
  apply: (retype MB Σ (wfΣ := wfΣ) HE h ht1).
  case: hdd => [<-|[r _]]; first exact: hc.
  have [hdo _] := nth_error_all hnth (def_types_open _ _ htys).
  apply: (cumulx_Trans _ _ _ _ (dtype decl) _ hcΓ hdo _ hc).
  exact: red1x_conv_sym r.
Qed.

(** *** A step in a body *)

Lemma fix_context_body_eq mfix0 mfix1 (P : def term -> def term -> Type) :
  OnOne2 (fun x y => P x y × ((dname x, dtype x, rarg x) = (dname y, dtype y, rarg y))) mfix0 mfix1 ->
  fix_context mfix0 = fix_context mfix1.
Proof.
  move=> o; rw !fix_context_fix_context_alt (OnOne2_map_eq def_sig _ _ _ o) //.
  by move=> x y [_ [e1 e2 _]]; rw /def_sig e1 e2.
Qed.

Lemma sr_fix_body_proof : sr_fix_body_hyp Σ.
Proof.
  move=> Γ mfix0 mfix1 idx o T h.
  have [decl [hg [hnth [htys [hbods [hwf hc]]]]]] :=
    inversion_Fix cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ (wfΣ := wfΣ) HE) h.
  have wfΓ := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE h.
  have ectx := fix_context_body_eq _ _ _ o.
  have or : OnOne2 (on_Trel_eq (red1x Σ (Γ ,,, fix_context mfix0)) dbody
      (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1.
  { by apply: (OnOne2_impl o) => x y [[r _] e]. }
  have htys1 : All (on_def_type (lift_typing1 (typing_gen cumulx Σ)) Γ) mfix1.
  { apply: (OnOne2_All_All o htys) => // d d' [_ [e1 e2 _]] hd.
    by rw /on_def_type -e1 -e2. }
  have hbods1 : All (on_def_body (lift_typing1 (typing_gen cumulx Σ)) (fix_context mfix1) Γ) mfix1.
  { rw -ectx; apply: (OnOne2_All_All o hbods) => // d d' [[r ih] [e1 e2 _]] hb.
    rw /on_def_body -e1 -e2.
    apply: (lift_sorting_it_impl_gen hb) => //=; exact: ih. }
  have hg1 : fix_guard Σ Γ mfix1.
  { exact: (HGR PCUICTyping.Fix Σ Γ mfix0 mfix1 idx
      (red1x_mfix_body PCUICTyping.Fix Γ mfix0 mfix1 idx or) hg). }
  have hwf1 := wf_fixpoint_red1x_body HR Σ HE _ mfix0 mfix1 hwf or.
  have [decl' [hnth1 hdd]] := OnOne2_nth_error _ _ _ _ _ o hnth.
  have ht1 := @typeg_Fix _ cumulx Σ Γ mfix1 idx decl' wfΓ hg1 hnth1 htys1 hbods1 hwf1.
  apply: (retype MB Σ (wfΣ := wfΣ) HE h ht1).
  by case: hdd => [<-|[_ [_ <- _]]].
Qed.

Lemma sr_cofix_body_proof : sr_cofix_body_hyp Σ.
Proof.
  move=> Γ mfix0 mfix1 idx o T h.
  have [decl [hg [hnth [htys [hbods [hwf hc]]]]]] :=
    inversion_CoFix cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ (wfΣ := wfΣ) HE) h.
  have wfΓ := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE h.
  have ectx := fix_context_body_eq _ _ _ o.
  have or : OnOne2 (on_Trel_eq (red1x Σ (Γ ,,, fix_context mfix0)) dbody
      (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1.
  { by apply: (OnOne2_impl o) => x y [[r _] e]. }
  have htys1 : All (on_def_type (lift_typing1 (typing_gen cumulx Σ)) Γ) mfix1.
  { apply: (OnOne2_All_All o htys) => // d d' [_ [e1 e2 _]] hd.
    by rw /on_def_type -e1 -e2. }
  have hbods1 : All (on_def_body (lift_typing1 (typing_gen cumulx Σ)) (fix_context mfix1) Γ) mfix1.
  { rw -ectx; apply: (OnOne2_All_All o hbods) => // d d' [[r ih] [e1 e2 _]] hb.
    rw /on_def_body -e1 -e2.
    apply: (lift_sorting_it_impl_gen hb) => //=; exact: ih. }
  have hg1 : cofix_guard Σ Γ mfix1.
  { exact: (HGR PCUICTyping.CoFix Σ Γ mfix0 mfix1 idx
      (red1x_mfix_body PCUICTyping.CoFix Γ mfix0 mfix1 idx or) hg). }
  have hwf1 := wf_cofixpoint_red1x_body Σ _ mfix0 mfix1 hwf or.
  have [decl' [hnth1 hdd]] := OnOne2_nth_error _ _ _ _ _ o hnth.
  have ht1 := @typeg_CoFix _ cumulx Σ Γ mfix1 idx decl' wfΓ hg1 hnth1 htys1 hbods1 hwf1.
  apply: (retype MB Σ (wfΣ := wfΣ) HE h ht1).
  by case: hdd => [<-|[_ [_ <- _]]].
Qed.


(** *** Unfolding (MetaRocq's [type_tFix_inv]) *)

Fixpoint fsub (F : nat -> term) (n : nat) : list term :=
  match n with
  | 0 => []
  | S n => F n :: fsub F n
  end.

Lemma fsub_length F n : #|fsub F n| = n.
Proof. by elim: n => //= n ->. Qed.

Lemma fix_subst_fsub mfix : fix_subst mfix = fsub (tFix mfix) #|mfix|.
Proof. by rw /fix_subst; elim: #|mfix| => //= n ->. Qed.

(** The substitution of a fixpoint's bodies, from the typing of its
    projections. *)
Lemma subslet_fsub Γ mfix (F : nat -> term) :
  (forall i d, nth_error mfix i = Some d -> Σ ;;; Γ |-x F i : dtype d) ->
  subslet_x Σ Γ (fsub F #|mfix|) (fix_context mfix).
Proof.
  move=> hF.
  suff gen : forall l l', mfix = l ++ l' -> @subslet_x R cf Σ Γ (fsub F #|l|) (fix_context l).
  { apply: (gen mfix []); by rw app_nil_r. }
  elim/(@rev_ind (def term)) => [|d l ih] l' e; first by constructor.
  rw fix_context_app_cons length_app /= Nat.add_1_r /=.
  apply: cons_let_ass_x.
  - apply: (ih (d :: l')); by rw e -app_assoc.
  - rw simpl_subst_k ?fsub_length //.
    apply: hF; rw e -app_assoc nth_error_app2 // Nat.sub_diag //.
Qed.

Lemma sr_fix_proof : sr_fix_hyp Σ.
Proof.
  move=> Γ mfix idx args narg fn hu _ T h.
  have [A [hf hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HE h.
  have [decl [hg [hnth [htys [hbods [hwf hc]]]]]] :=
    inversion_Fix cumulx Σ (Rcx Σ) (Rcx_refl Σ) (Rcx_step Σ (wfΣ := wfΣ) HE) hf.
  move: hu; rw /unfold_fix hnth => -[_ <-].
  have wfΓ := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HE hf.
  have hsub : subslet_x Σ Γ (fix_subst mfix) (fix_context mfix).
  { rw fix_subst_fsub; apply: subslet_fsub => i d hd.
    exact: (@typeg_Fix _ cumulx Σ Γ mfix i d wfΓ hg hd htys hbods hwf). }
  have [hb _] := nth_error_all hnth hbods.
  have := substitution_x HR (rm_guard MB) Σ (wfΣ := wfΣ) HE (Δ := []) hsub hb.
  rw /= simpl_subst_k; first by rw fix_context_length fix_subst_length.
  move=> hfn.
  have [_ [s [hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HE hf.
  have hfA := @typeg_Cumul _ cumulx Σ Γ _ _ _ s hfn hs hc.
  exact: (type_mkApps_x Σ Γ _ _ _ _ hfA hsp).
Qed.

End SRFix.
