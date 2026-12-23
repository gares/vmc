(** * Eta: the domain erasure and the reductions

    The erasure [EtaDefs.erase_dom] against the relations of the proof of
    [RewMeta.eta_inv_x]: parallel eta steps erase to parallel eta steps
    ([peta_erase_proof]) and keep erased terms erased ([eta1_erased_proof]);
    equality up to universes is kept ([eq_term_erase_dom_proof]); an
    extended step (with the auxiliary rules) erases to zero steps (inside a
    lambda domain) or one step followed by the erasure
    ([red1xp_erase_proof]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICCases PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewEvar RewMetaCumulWsErase RewMetaRed RewConfluence
     EtaDefs EtaBasic EtaConfl EtaPattern.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Induction on [peta] with hypotheses on the nested lists *)

Section Ind.
Context (P : term -> term -> Type).
Let P' t u := (peta t u × P t u)%type.
Hypothesis Heta : forall na A t t', P' t t' -> P (tLambda na A (tApp (lift0 1 t) (tRel 0))) t'.
Hypothesis Hrel : forall n, P (tRel n) (tRel n).
Hypothesis Hvar : forall i, P (tVar i) (tVar i).
Hypothesis Hevar : forall ev l, P (tEvar ev l) (tEvar ev l).
Hypothesis Hsort : forall s, P (tSort s) (tSort s).
Hypothesis Hprod : forall na A A' B B',
  P' A A' -> P' B B' -> P (tProd na A B) (tProd na A' B').
Hypothesis Hlambda : forall na A A' b b',
  P' A A' -> P' b b' -> P (tLambda na A b) (tLambda na A' b').
Hypothesis Hletin : forall na d d' A A' b b',
  P' d d' -> P' A A' -> P' b b' -> P (tLetIn na d A b) (tLetIn na d' A' b').
Hypothesis Happ : forall f f' a a', P' f f' -> P' a a' -> P (tApp f a) (tApp f' a').
Hypothesis Hconst : forall kn ui, P (tConst kn ui) (tConst kn ui).
Hypothesis Hind : forall i ui, P (tInd i ui) (tInd i ui).
Hypothesis Hconstruct : forall i k ui, P (tConstruct i k ui) (tConstruct i k ui).
Hypothesis Hcase : forall ci p p' c c' brs brs',
  All2 P' p.(pparams) p'.(pparams) ->
  p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
  P' p.(preturn) p'.(preturn) -> P' c c' ->
  All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × P' br.(bbody) br'.(bbody)) brs brs' ->
  P (tCase ci p c brs) (tCase ci p' c' brs').
Hypothesis Hproj : forall p c c', P' c c' -> P (tProj p c) (tProj p c').
Hypothesis Hfix : forall mfix mfix' idx,
  All2 (fun d d' => P' d.(dtype) d'.(dtype) × P' d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  P (tFix mfix idx) (tFix mfix' idx).
Hypothesis Hcofix : forall mfix mfix' idx,
  All2 (fun d d' => P' d.(dtype) d'.(dtype) × P' d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  P (tCoFix mfix idx) (tCoFix mfix' idx).
Hypothesis Hprim : forall p p', onPrims P' eq p p' -> P (tPrim p) (tPrim p').

Lemma peta_rect_dom t u : peta t u -> P t u.
Proof.
  move: t u; fix aux 3 => t u [].
  - by move=> na A t0 t0' h; apply: Heta; split => //; exact: aux.
  - exact: Hrel.
  - exact: Hvar.
  - exact: Hevar.
  - exact: Hsort.
  - by move=> na A A' B B' h1 h2; apply: Hprod; split => //; exact: aux.
  - by move=> na A A' b b' h1 h2; apply: Hlambda; split => //; exact: aux.
  - by move=> na d d' A A' b b' h1 h2 h3; apply: Hletin; split => //; exact: aux.
  - by move=> f f' a a' h1 h2; apply: Happ; split => //; exact: aux.
  - exact: Hconst.
  - exact: Hind.
  - exact: Hconstruct.
  - move=> ci p p' c c' brs brs' hpar hu hctx hret hc hbrs.
    apply: Hcase => //; try (split => //; exact: aux).
    + elim: hpar => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
    + elim: hbrs => [|x y l l' [e r] rs ih]; constructor => //.
      by split => //; split => //; exact: aux.
  - by move=> p c c' h; apply: Hproj; split => //; exact: aux.
  - move=> mfix mfix' idx a; apply: Hfix.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> mfix mfix' idx a; apply: Hcofix.
    elim: a => [|x y l l' [r1 [r2 e]] rs ih]; constructor => //.
    by split; [|split]; [split => //; exact: aux|split => //; exact: aux|].
  - move=> p p' h; apply: Hprim.
    case: h => [i|f|s|a a' hu hd ht hv]; constructor => //; try (split => //; exact: aux).
    elim: hv => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
Qed.

End Ind.

(** ** Parallel eta and the erasure *)

Lemma All2_peta_map_erase l l' :
  All2 (fun t u => peta t u × peta (erase_dom t) (erase_dom u)) l l' ->
  All2 peta (map erase_dom l) (map erase_dom l').
Proof. by elim=> //= x y l1 l2 [_ h] _ ih; constructor. Qed.

Lemma peta_erase_proof t u : peta t u -> peta (erase_dom t) (erase_dom u).
Proof.
  elim/peta_rect_dom => {t u} /=; try by move=> *; exact: peta_refl.
  - move=> na A t t' [_ ih]; rw erase_dom_lift; exact: peta_eta.
  - by move=> na A A' B B' [_ h1] [_ h2]; constructor.
  - by move=> na A A' b b' _ [_ h]; constructor => //; exact: peta_refl.
  - by move=> na d d' A A' b b' [_ h1] [_ h2] [_ h3]; constructor.
  - by move=> f f' a a' [_ h1] [_ h2]; constructor.
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ hret] [_ hc] hbrs.
    apply: peta_case => //=.
    + exact: All2_peta_map_erase.
    + elim: hbrs => //= x y l l' [e [_ h]] _ ih; constructor => //=.
  - by move=> pr c c' [_ h]; constructor.
  - move=> mfix mfix' idx h; constructor.
    elim: h => //= x y l l' [[_ h1] [[_ h2] [e1 e2]]] _ ih; constructor => //=.
  - move=> mfix mfix' idx h; constructor.
    elim: h => //= x y l l' [[_ h1] [[_ h2] [e1 e2]]] _ ih; constructor => //=.
  - move=> p p' h; constructor.
    case: h => [i|f|s|a a' hu [_ hd] [_ ht] hv] /=; constructor => //=.
    exact: All2_peta_map_erase.
Qed.

(** ** Parallel eta keeps erased terms erased *)

Lemma lift01_inj t u : lift0 1 t = lift0 1 u -> t = u.
Proof.
  move=> e; have := f_equal (subst [tRel 0] 0) e.
  by rw !(simpl_subst [tRel 0] _ 0 0) // !lift0_p.
Qed.

Lemma map_fix_All2 {A} (f : A -> A) l l' :
  All2 (fun x y => f x = x -> f y = y) l l' -> map f l = l -> map f l' = l'.
Proof. by elim=> //= x y l1 l2 h _ ih [/h -> /ih ->]. Qed.

Lemma peta_tVar_inv i u : peta (tVar i) u -> u = tVar i.
Proof. by move=> h; depelim h. Qed.

Lemma peta_erased t u : peta t u -> erased t -> erased u.
Proof.
  rw /erased; elim/peta_rect_dom => {t u} /=; try done.
  - move=> na A t t' [_ ih] [_ _]; rw erase_dom_lift => /lift01_inj; exact: ih.
  - by move=> na A A' B B' [_ ih1] [_ ih2] [-> /ih1 -> /ih2 ->].
  - move=> na A A' b b' [hA _] [_ ih] [-> eA /ih ->].
    by move: hA; rw -eA => /peta_tVar_inv ->.
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] [-> /ih1 -> /ih2 -> /ih3 ->].
  - by move=> f f' a a' [_ ih1] [_ ih2] [/ih1 -> /ih2 ->].
  - move=> ci [pars u ctx ret] [pars' u' ctx' ret'] c c' brs brs' /= hpar <- <- [_ ihr] [_ ihc] hbrs.
    rw /map_predicate /= => -[eci epars /ihr eret /ihc ec ebrs].
    rw -{2}eci eret ec (map_fix_All2 _ _ _ _ epars).
    { exact: (All2_impl hpar (fun x y h => h.2)). }
    congr (tCase _ _ _ _); move: ebrs; rw /map_branches; apply: map_fix_All2.
    apply: (All2_impl hbrs) => -[bc bb] [bc' bb'] /= [<- [_ h]].
    by rw /map_branch /= => -[/h ->].
  - by move=> pr c c' [_ ih] [/ih ->].
  - move=> mfix mfix' idx h [e]; congr (tFix _ _); move: e; apply: map_fix_All2.
    apply: (All2_impl h) => -[na ty bo ra] [na' ty' bo' ra'] /= [[_ h1] [[_ h2] [<- <-]]].
    by rw /erase_def /= => -[-> /h1 -> /h2 ->].
  - move=> mfix mfix' idx h [e]; congr (tCoFix _ _); move: e; apply: map_fix_All2.
    apply: (All2_impl h) => -[na ty bo ra] [na' ty' bo' ra'] /= [[_ h1] [[_ h2] [<- <-]]].
    by rw /erase_def /= => -[-> /h1 -> /h2 ->].
  - move=> p p' h; case: h => [i|f|s|a a' hu [_ hd] [_ ht] hv] //=.
    case: a a' hu hd ht hv => [u d ty v] [u' d' ty' v'] /= <- hd ht hv.
    rw /map_array_model /= => -[/ht -> /hd -> ev].
    rw (map_fix_All2 _ _ _ _ ev) //; exact: (All2_impl hv (fun x y h => h.2)).
Qed.

Section Eta1.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma eta1_erased_proof t u : erased t -> eta1 t u -> erased u.
Proof. move=> ht /eta1_peta_proof h; exact: (peta_erased t u h ht). Qed.

End Eta1.


(** ** Equality up to universes and the erasure *)

Lemma All_All2_map {A B} (f : A -> B) (P : A -> Type) (Q : B -> B -> Type) (Rl : A -> A -> Type)
    l l' :
  All P l -> All2 Rl l l' -> (forall x y, P x -> Rl x y -> Q (f x) (f y)) ->
  All2 Q (map f l) (map f l').
Proof.
  move=> hP h hf; elim: h hP => //= x y l1 l2 r _ ih hP; depelim hP.
  constructor; [exact: hf|exact: ih].
Qed.

Lemma eq_term_upto_univ_erase_dom (Σ : global_env) cu cs pb napp t u :
  eq_term_upto_univ_napp Σ cu cs pb napp t u ->
  eq_term_upto_univ_napp Σ cu cs pb napp (erase_dom t) (erase_dom u).
Proof.
  elim/term_forall_list_ind: t pb napp u => /=.
  all: try by move=> *; match goal with h : eq_term_upto_univ_napp _ _ _ _ _ _ _ |- _ =>
    depelim h end; constructor.
  - move=> ev l hl pb napp u h; depelim h; constructor.
    by apply: (All_All2_map _ _ _ _ _ _ hl a) => x y hx; apply: hx.
  - move=> na A ihA B ihB pb napp u h; depelim h; constructor; [done|exact: ihA|exact: ihB].
  - move=> na A ihA B ihB pb napp u h; depelim h; constructor; [done|constructor|exact: ihB].
  - move=> na d ihd A ihA b ihb pb napp u h; depelim h; constructor;
      [done|exact: ihd|exact: ihA|exact: ihb].
  - move=> f a ihf iha pb napp u h; depelim h; constructor; [exact: ihf|exact: iha].
  - move=> ci [pars u ctx ret] [hpar [_ hret]] c ihc brs hbrs pb napp t h; depelim h.
    case: e => /= [hp [hu [hc hr]]].
    constructor => //=.
    + rw /eq_predicate /=; split; [|split; [done|split]].
      * by apply: (All_All2_map _ _ _ _ _ _ hpar hp) => x y hx; apply: hx.
      * exact: hc.
      * exact: hret.
    + exact: ihc.
    + apply: (All_All2_map _ _ _ _ _ _ hbrs e0) => x y [_ hx] [h1 h2].
      split; [exact: h1|exact: hx].
  - by move=> pr c ihc pb napp u h; depelim h; constructor; exact: ihc.
  - move=> m n hm pb napp u h; depelim h; constructor.
    apply: (All_All2_map _ _ _ _ _ _ hm e) => x y [h1 h2] [e1 [e2 [e3 e4]]].
    by split; [exact: h1|split; [exact: h2|split]].
  - move=> m n hm pb napp u h; depelim h; constructor.
    apply: (All_All2_map _ _ _ _ _ _ hm e) => x y [h1 h2] [e1 [e2 [e3 e4]]].
    by split; [exact: h1|split; [exact: h2|split]].
  - move=> [? []] /=.
    1-3: by move=> x _ pb napp u h; depelim h; depelim o; constructor; constructor.
    move=> a [h1 [h2 h3]] pb napp u h; depelim h; depelim o; constructor; constructor => //=.
    + exact: (h2 _ _ _ e).
    + exact: (h1 _ _ _ e0).
    + by apply: (All_All2_map _ _ _ _ _ _ h3 a1) => x y hx; apply: hx.
Qed.

Lemma eq_term_erase_dom_proof {cf : checker_flags} (Σ : global_env) φ pb t u :
  compare_term Σ φ pb t u -> compare_term Σ φ pb (erase_dom t) (erase_dom u).
Proof. exact: eq_term_upto_univ_erase_dom. Qed.

(** ** Stacks and the erasure

    A stack entry erases to a stack entry ([erase_se]), except when its
    hole is a lambda domain ([Lambda_ty]), which the erasure forgets. *)

Definition erase_dh (dh : def_hole) : def_hole :=
  match dh with
  | def_hole_type _ bo ra => def_hole_type eta_ann (erase_dom bo) ra
  | def_hole_body _ ty ra => def_hole_body eta_ann (erase_dom ty) ra
  end.

Definition erase_ph (ph : predicate_hole) : predicate_hole :=
  match ph with
  | pred_hole_params p1 p2 u ctx ret =>
      pred_hole_params (map erase_dom p1) (map erase_dom p2) u ctx (erase_dom ret)
  | pred_hole_return pars u ctx =>
      pred_hole_return (map erase_dom pars) u ctx
  end.

Definition erase_se (s : stack_entry) : stack_entry :=
  match s with
  | App_l v => App_l (erase_dom v)
  | App_r u => App_r (erase_dom u)
  | Fix_app mfix idx args => Fix_app (erase_dom_mfix mfix) idx (map erase_dom args)
  | Fix (m1, dh, m2) idx => Fix (erase_dom_mfix m1, erase_dh dh, erase_dom_mfix m2) idx
  | CoFix_app mfix idx args => CoFix_app (erase_dom_mfix mfix) idx (map erase_dom args)
  | CoFix (m1, dh, m2) idx => CoFix (erase_dom_mfix m1, erase_dh dh, erase_dom_mfix m2) idx
  | Case_pred ci ph c brs =>
      Case_pred (erase_ci ci) (erase_ph ph) (erase_dom c) (map erase_dom_br brs)
  | Case_discr ci p brs => Case_discr (erase_ci ci) (erase_dom_pred p) (map erase_dom_br brs)
  | Case_branch ci p c (b1, branch_hole_body ctx, b2) =>
      Case_branch (erase_ci ci) (erase_dom_pred p) (erase_dom c)
        (map erase_dom_br b1, branch_hole_body ctx, map erase_dom_br b2)
  | Proj p => Proj p
  | Prod_l _ B => Prod_l eta_ann (erase_dom B)
  | Prod_r _ A => Prod_r eta_ann (erase_dom A)
  | Lambda_ty _ b => Lambda_ty eta_ann (erase_dom b)
  | Lambda_bd _ _ => Lambda_bd eta_ann eta_dom
  | LetIn_bd _ B t => LetIn_bd eta_ann (erase_dom B) (erase_dom t)
  | LetIn_ty _ b t => LetIn_ty eta_ann (erase_dom b) (erase_dom t)
  | LetIn_in _ b B => LetIn_in eta_ann (erase_dom b) (erase_dom B)
  | PrimArray_ty l v d => PrimArray_ty l (map erase_dom v) (erase_dom d)
  | PrimArray_def l v ty => PrimArray_def l (map erase_dom v) (erase_dom ty)
  | PrimArray_val l bef aft d ty =>
      PrimArray_val l (map erase_dom bef) (map erase_dom aft) (erase_dom d) (erase_dom ty)
  end.

Definition is_lambda_ty (s : stack_entry) : bool :=
  match s with Lambda_ty _ _ => true | _ => false end.

Lemma erase_fill t s :
  ~~ is_lambda_ty s -> erase_dom (fill_hole t s) = fill_hole (erase_dom t) (erase_se s).
Proof.
  case: s => //=.
  all: try by move=> *; rw ?erase_dom_mkApps.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx _ /=; rw /erase_dom_mfix map_app.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx _ /=; rw /erase_dom_mfix map_app.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs _ /=; rw /map_predicate /= ?map_app //.
  - by move=> ci p c [[b1 [ctx]] b2] _ /=; rw /map_branches map_app.
  - by move=> l bef aft d ty _ /=; rw /map_array_model /= map_app.
Qed.

Lemma map_erase_idem l : map erase_dom (map erase_dom l) = map erase_dom l.
Proof. by rw map_map; apply: map_ext => x; exact: erase_dom_idem. Qed.

Lemma erase_mfix_idem m : erase_dom_mfix (erase_dom_mfix m) = erase_dom_mfix m.
Proof.
  rw /erase_dom_mfix map_map; apply: map_ext => d.
  by rw /erase_def /= !erase_dom_idem.
Qed.

Lemma erase_ctx_idem (Γ : context) :
  map_context erase_dom (map_context erase_dom Γ) = map_context erase_dom Γ.
Proof.
  rw /map_context map_map; apply: map_ext => -[na [b|] ty];
    by rw /map_decl /= ?erase_dom_idem.
Qed.

Lemma erase_pred_idem p : erase_dom_pred (erase_dom_pred p) = erase_dom_pred p.
Proof.
  case: p => pars u ctx ret.
  by rw /erase_dom_pred /map_predicate /= map_erase_idem erase_dom_idem.
Qed.

Lemma erase_brs_idem brs : map erase_dom_br (map erase_dom_br brs) = map erase_dom_br brs.
Proof.
  rw map_map; apply: map_ext => -[ctx bod].
  by rw /erase_dom_br /map_branch /= erase_dom_idem.
Qed.

Lemma erase_se_idem s : erase_se (erase_se s) = erase_se s.
Proof.
  case: s => /=.
  all: try by move=> *; rw ?erase_dom_idem ?map_erase_idem ?erase_mfix_idem ?erase_brs_idem
    ?erase_pred_idem ?erase_ctx_idem.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; rw !erase_mfix_idem erase_dom_idem.
  - by move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; rw !erase_mfix_idem erase_dom_idem.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs /=;
      by rw ?map_erase_idem ?erase_ctx_idem !erase_dom_idem erase_brs_idem.
  - move=> ci p c [[b1 [ctx]] b2] /=.
    by rw erase_pred_idem erase_dom_idem !erase_brs_idem.
Qed.

Lemma is_lambda_ty_erase_se s : is_lambda_ty (erase_se s) = is_lambda_ty s.
Proof.
  case: s => //=.
  - by move=> [[m1 dh] m2].
  - by move=> [[m1 dh] m2].
  - by move=> ci p c [[b1 [ctx]] b2].
Qed.

(** ** Contexts related by the erasure of their let-bodies

    Extended steps read the let-bodies of the context only. The context of
    an erased step has erased let-bodies (and other names and assumption
    types: erasure renames fixpoint binders, [Lambda_bd] gets [eta_dom]). *)

Definition body_er (d : context_decl) : option term := option_map erase_dom (decl_body d).

Definition ctx_er (Γ Γ' : context) : Prop := map body_er Γ = map body_er Γ'.

Lemma ctx_er_refl Γ : ctx_er Γ Γ.
Proof. by []. Qed.

Lemma ctx_er_app Γ Γ' Δ Δ' : ctx_er Γ Γ' -> ctx_er Δ Δ' -> ctx_er (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. by rw /ctx_er /app_context !map_app => -> ->. Qed.

Lemma ctx_er_erase Γ : ctx_er Γ (erase_dom_ctx Γ).
Proof.
  rw /ctx_er /erase_dom_ctx /map_context map_map; apply: map_ext => -[na [b|] ty] //=.
  by rw /body_er /= erase_dom_idem.
Qed.

Lemma map_cst_length {A B} (c : B) (l : list A) (l' : list A) :
  #|l| = #|l'| -> map (fun _ => c) l = map (fun _ => c) l'.
Proof. by elim: l l' => [|x l ih] [|x' l'] //= [/ih ->]. Qed.

Lemma ctx_er_fix_context_alt l l' : #|l| = #|l'| -> ctx_er (fix_context_alt l) (fix_context_alt l').
Proof.
  move=> e; rw /ctx_er /fix_context_alt !map_rev !map_mapi /=.
  by rw /body_er /= !mapi_cst_map (map_cst_length _ _ _ e).
Qed.

Lemma ctx_er_inst_case_context pars u ctx :
  ctx_er (inst_case_context pars u ctx) (inst_case_context (map erase_dom pars) u ctx).
Proof.
  rw /ctx_er (ctx_er_erase (inst_case_context pars u ctx)).
  rw (ctx_er_erase (inst_case_context (map erase_dom pars) u ctx)).
  by rw !erase_dom_inst_case_context map_erase_idem.
Qed.

Lemma ctx_er_se s : ctx_er (stack_entry_context s) (stack_entry_context (erase_se s)).
Proof.
  case: s => //=.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx //=.
    by apply: ctx_er_fix_context_alt; rw !length_app /= /erase_dom_mfix !length_map.
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx //=.
    by apply: ctx_er_fix_context_alt; rw !length_app /= /erase_dom_mfix !length_map.
  - move=> ci [p1 p2 u ctx ret|pars u ctx] c brs //=; exact: ctx_er_inst_case_context.
  - move=> ci [pars u ctx ret] c [[b1 [bctx]] b2] /=; exact: ctx_er_inst_case_context.
  - by move=> na b B; rw /ctx_er /= /body_er /= erase_dom_idem.
Qed.

Section Frame.
Context (rel : context -> term -> term -> Type).

(** The conclusion: equal erasures, or a step of [rel] from the erasure
    followed by the erasure. *)
Definition eres (Γ' : context) (t u : term) : Type :=
  (erase_dom t = erase_dom u) + ∑ u0, rel Γ' (erase_dom t) u0 × (erase_dom u = erase_dom u0).

Definition eprop (Γ : context) (t u : term) : Type :=
  forall Γ', ctx_er Γ Γ' -> eres Γ' t u.

Lemma eres_of Γ' t u : rel Γ' (erase_dom t) (erase_dom u) -> eres Γ' t u.
Proof. by move=> h; right; exists (erase_dom u); split => //; rw erase_dom_idem. Qed.

Hypothesis hrel : forall Γ s t u,
  rel (Γ ,,, stack_entry_context s) t u -> rel Γ (fill_hole t s) (fill_hole u s).

Lemma eprop_fill Γ s t u :
  eprop (Γ ,,, stack_entry_context s) t u -> eprop Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> ih Γ' hΓ.
  case hs: (is_lambda_ty s).
  { by left; clear ih; case: s hs. }
  have hs' : ~~ is_lambda_ty s by rw hs.
  have hes : ~~ is_lambda_ty (erase_se s) by rw is_lambda_ty_erase_se hs.
  rw /eres !(erase_fill _ _ hs').
  case: (ih _ (ctx_er_app _ _ _ _ hΓ (ctx_er_se s))) => [e|[u0 [hr e]]].
  - by left; rw e.
  - right; exists (fill_hole u0 (erase_se s)); split; first exact: hrel.
    by rw (erase_fill _ _ hes) erase_se_idem e.
Qed.

End Frame.

Lemma red1_fill (Σ : global_env) Γ s t u :
  red1 Σ (Γ ,,, stack_entry_context s) t u -> red1 Σ Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> h; apply: (red1_context (Σ, Monomorphic_ctx) Γ t u [s]).
  by rw /stack_context /= app_nil_r.
Qed.

Section Red1.
Context (Σ : global_env).

Lemma eprop_fix_body Γ l1 l2 na ty bo bo' ra idx :
  eprop (red1 Σ) (Γ ,,, fix_context (l1 ++ mkdef _ na ty bo ra :: l2)) bo bo' ->
  eprop (red1 Σ) Γ (tFix (l1 ++ mkdef _ na ty bo ra :: l2) idx)
    (tFix (l1 ++ mkdef _ na ty bo' ra :: l2) idx).
Proof.
  rw fix_context_fix_context_alt map_app /= => ih.
  exact: (eprop_fill _ (red1_fill Σ) Γ (Fix (l1, def_hole_body na ty ra, l2) idx) bo bo' ih).
Qed.

Lemma eprop_cofix_body Γ l1 l2 na ty bo bo' ra idx :
  eprop (red1 Σ) (Γ ,,, fix_context (l1 ++ mkdef _ na ty bo ra :: l2)) bo bo' ->
  eprop (red1 Σ) Γ (tCoFix (l1 ++ mkdef _ na ty bo ra :: l2) idx)
    (tCoFix (l1 ++ mkdef _ na ty bo' ra :: l2) idx).
Proof.
  rw fix_context_fix_context_alt map_app /= => ih.
  exact: (eprop_fill _ (red1_fill Σ) Γ (CoFix (l1, def_hole_body na ty ra, l2) idx) bo bo' ih).
Qed.

Lemma eprop_evar Γ ev l1 l2 x y :
  eprop (red1 Σ) Γ x y -> eprop (red1 Σ) Γ (tEvar ev (l1 ++ x :: l2)) (tEvar ev (l1 ++ y :: l2)).
Proof.
  move=> ih Γ' hΓ; case: (ih _ hΓ) => [e|[u0 [hr e]]].
  - by left; rw /= !map_app /= e.
  - right; exists (tEvar ev (map erase_dom l1 ++ u0 :: map erase_dom l2)); split.
    + rw /= map_app /=; apply: evar_red; apply: OnOne2_app; exact: OnOne2_hd.
    + by rw /= !map_app /= !map_erase_idem e.
Qed.

Lemma red1_eprop Γ t u : red1 Σ Γ t u -> eprop (red1 Σ) Γ t u.
Proof.
  have hf := red1_fill Σ.
  apply: (red1_ind_all Σ (eprop (red1 Σ))) => {Γ t u}.
  - move=> Γ na A b a Γ' _; apply: eres_of; rw /= erase_dom_subst1; exact: red_beta.
  - move=> Γ na b A b' Γ' _; apply: eres_of; rw /= erase_dom_subst1; exact: red_zeta.
  - move=> Γ i body hi Γ' hΓ.
    have : nth_error (map body_er Γ') i = Some (Some (erase_dom body)).
    { rw -hΓ nth_error_map; move: hi; case: nth_error => //= d [hb]; by rw /body_er hb. }
    rw nth_error_map; case E: (nth_error Γ' i) => [d'|] //= [].
    rw /body_er; case hb: (decl_body d') => [b'|] //= [eb].
    right; exists (lift0 (S i) b'); split.
    + by apply: red_rel; rw E /= hb.
    + by rw /= !erase_dom_lift eb.
  - move=> Γ ci c u args p brs br hbr hlen Γ' _; right.
    exists (iota_red (erase_ci ci).(ci_npar) (erase_dom_pred p) (map erase_dom args)
      (erase_dom_br br)); split; last exact: erase_dom_iota_red.
    rw /= erase_dom_mkApps /=; apply: (red_iota _ _ (erase_ci ci)).
    + by rw /map_branches nth_error_map hbr.
    + by rw length_map hlen.
  - move=> Γ mfix idx args narg fn hu hc Γ' _; apply: eres_of.
    rw !erase_dom_mkApps /=; apply: red_fix.
    + exact: erase_dom_unfold_fix hu.
    + by rw erase_dom_is_constructor.
  - move=> Γ ci p mfix idx args narg fn brs hu Γ' _; apply: eres_of.
    rw /= !erase_dom_mkApps /=; apply: red_cofix_case; exact: erase_dom_unfold_cofix hu.
  - move=> Γ p mfix idx args narg fn hu Γ' _; apply: eres_of.
    rw /= !erase_dom_mkApps /=; apply: red_cofix_proj; exact: erase_dom_unfold_cofix hu.
  - move=> Γ c decl body hd u hb Γ' _; right; exists (subst_instance u body); split => //.
    exact: (red_delta Σ Γ' c decl body hd u hb).
  - move=> Γ p args u arg hn Γ' _; apply: eres_of.
    rw /= erase_dom_mkApps /=; apply: red_proj; by rw nth_error_map hn.
  - move=> Γ na M M' N _ ih; exact: (eprop_fill _ hf Γ (Lambda_ty na N) M M' ih).
  - move=> Γ na M M' N _ ih; exact: (eprop_fill _ hf Γ (Lambda_bd na N) M M' ih).
  - move=> Γ na b t b' r _ ih; exact: (eprop_fill _ hf Γ (LetIn_bd na t b') b r ih).
  - move=> Γ na b t b' r _ ih; exact: (eprop_fill _ hf Γ (LetIn_ty na b b') t r ih).
  - move=> Γ na b t b' r _ ih; exact: (eprop_fill _ hf Γ (LetIn_in na b t) b' r ih).
  - move=> Γ ci [pars u ctx ret] params' c brs /= /OnOne2_split [x [y [l1 [l2 [[_ ih] [-> ->]]]]]].
    exact: (eprop_fill _ hf Γ (Case_pred ci (pred_hole_params l1 l2 u ctx ret) c brs) x y ih).
  - move=> Γ ci [pars u ctx ret] ret' c brs /= _ ih.
    exact: (eprop_fill _ hf Γ (Case_pred ci (pred_hole_return pars u ctx) c brs) ret ret' ih).
  - move=> Γ ci p c c' brs _ ih; exact: (eprop_fill _ hf Γ (Case_discr ci p brs) c c' ih).
  - move=> Γ ci p c brs brs' /OnOne2_split [[bc b] [[bc' b'] [l1 [l2 [[[_ ih] /= ec] [-> ->]]]]]].
    subst bc'.
    exact: (eprop_fill _ hf Γ (Case_branch ci p c (l1, branch_hole_body bc, l2)) b b' ih).
  - move=> Γ p c c' _ ih; exact: (eprop_fill _ hf Γ (Proj p) c c' ih).
  - move=> Γ M1 N1 M2 _ ih; exact: (eprop_fill _ hf Γ (App_l M2) M1 N1 ih).
  - move=> Γ M2 N2 M1 _ ih; exact: (eprop_fill _ hf Γ (App_r M1) M2 N2 ih).
  - move=> Γ na M1 M2 N1 _ ih; exact: (eprop_fill _ hf Γ (Prod_l na M2) M1 N1 ih).
  - move=> Γ na M2 N2 M1 _ ih; exact: (eprop_fill _ hf Γ (Prod_r na M1) M2 N2 ih).
  - move=> Γ ev l l' /OnOne2_split [x [y [l1 [l2 [[_ ih] [-> ->]]]]]]; exact: eprop_evar.
  - move=> Γ mfix0 mfix1 idx /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[[_ ih] /= [-> -> ->]] [-> ->]]]]]].
    exact: (eprop_fill _ hf Γ (Fix (l1, def_hole_type na' bo' ra', l2) idx) ty ty' ih).
  - move=> Γ mfix0 mfix1 idx /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[[_ ih] /= [e1 e2 e3]] [e4 e5]]]]]].
    subst; exact: (eprop_fix_body _ _ _ _ _ _ _ _ _ ih).
  - move=> Γ mfix0 mfix1 idx /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[[_ ih] /= [-> -> ->]] [-> ->]]]]]].
    exact: (eprop_fill _ hf Γ (CoFix (l1, def_hole_type na' bo' ra', l2) idx) ty ty' ih).
  - move=> Γ mfix0 mfix1 idx /OnOne2_split [[na ty bo ra] [[na' ty' bo' ra'] [l1 [l2 [[[_ ih] /= [e1 e2 e3]] [e4 e5]]]]]].
    subst; exact: (eprop_cofix_body _ _ _ _ _ _ _ _ _ ih).
  - move=> Γ [u ty d v] value /= /OnOne2_split [x [y [l1 [l2 [[_ ih] [-> ->]]]]]].
    exact: (eprop_fill _ hf Γ (PrimArray_val u l1 l2 d ty) x y ih).
  - move=> Γ [u ty d v] d' /= _ ih; exact: (eprop_fill _ hf Γ (PrimArray_def u v ty) d d' ih).
  - move=> Γ [u ty d v] ty' /= _ ih; exact: (eprop_fill _ hf Γ (PrimArray_ty u v d) ty ty' ih).
Qed.

End Red1.

Lemma eprop_impl (rel rel' : context -> term -> term -> Type) Γ t u :
  (forall Γ t u, rel Γ t u -> rel' Γ t u) -> eprop rel Γ t u -> eprop rel' Γ t u.
Proof.
  move=> hr h Γ' hΓ; case: (h _ hΓ) => [e|[u0 [r e]]]; first by left.
  by right; exists u0; split => //; exact: hr.
Qed.

(** ** Extended steps (with the auxiliary rules) and the erasure *)

Section Ext.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma eta_rule_erase (HE : rew_rules_eta R) (Σ : global_env) t v :
  rew_env Σ -> eta_rule Σ t v -> ∑ v', eta_rule Σ (erase_dom t) v' × (erase_dom v' = erase_dom v).
Proof.
  move=> henv; elim=> {t v}.
  - move=> na D t r h; have [r' [h' e]] := re_erase HE Σ _ _ henv h.
    move: h'; rw /= erase_dom_lift => h'.
    by exists (tLambda na D r'); split; [exact: er_rule|rw /= e].
  - move=> na D t r _ [r' [h' e]]; move: h'; rw /= erase_dom_lift => h'.
    by exists (tLambda na D r'); split; [exact: er_eta|rw /= e].
Qed.

Lemma red1xp_fill (Σ : global_env) Γ s t u :
  red1xp Σ (Γ ,,, stack_entry_context s) t u -> red1xp Σ Γ (fill_hole t s) (fill_hole u s).
Proof.
  move=> h; apply: (red1x_ctx _ _ [s]); rw /stack_context /= app_nil_r; exact: h.
Qed.

Lemma eprop_zipc (Σ : global_env) π Γ t u :
  eprop (red1xp Σ) (Γ ,,, stack_context π) t u ->
  eprop (red1xp Σ) Γ (zipc t π) (zipc u π).
Proof.
  elim: π t u => [|s π ih] t u //= h; apply: ih.
  apply: (eprop_fill _ (red1xp_fill Σ)).
  by move: h; rw /stack_context /= -/(stack_context π) app_context_assoc.
Qed.

Lemma red1xp_eprop (HE : rew_rules_eta R) (Σ : global_env) Γ t u :
  rew_env Σ -> red1xp Σ Γ t u -> eprop (red1xp Σ) Γ t u.
Proof.
  move=> henv h; elim: h => {Γ t u}.
  - move=> Γ t u h; apply: (eprop_impl (red1 Σ)); last exact: red1_eprop.
    by move=> *; apply: red1x_red1.
  - move=> Γ t u [h|h] Γ' _.
    + have [u' [h' e]] := re_erase HE Σ _ _ henv h.
      by right; exists u'; split; [apply: red1x_rew; left|].
    + have [u' [h' e]] := eta_rule_erase HE Σ _ _ henv h.
      by right; exists u'; split; [apply: red1x_rew; right|].
  - move=> Γ π t u _ ih; exact: eprop_zipc.
Qed.

Lemma red1xp_erase_proof (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env) Γ t u :
  rew_env Σ -> red1xp Σ Γ t u ->
  (erase_dom t = erase_dom u) + xer1 Σ Γ (erase_dom t) (erase_dom u).
Proof. move=> henv h; exact: (red1xp_eprop HE Σ Γ t u henv h Γ (ctx_er_refl Γ)). Qed.

End Ext.
