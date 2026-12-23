(** * Parallel rule reduction: induction, inversion, substitution

    Basic theory of [RewRules.prew], the parallel rule reduction (rule
    steps at disjoint positions in one go), used by the confluence proof
    (RewParConfl.v, RewCommute.v, RewConfluence.v):
    - [prew_rect_all]: induction with hypotheses on the nested lists;
    - inversion on each term former ([prew_tLambda_inv], …,
      [prew_tApp_inv], [prew_tConst_inv]), on applications of a head that
      is not a symbol ([prew_mkApps_inv]), and on symbol applications
      shorter than the arity of the symbol ([prew_mkApps_tConst_inv],
      from [rr_arity]);
    - stability under renaming, lifting and substitution
      ([prew_rename], [prew_lift], [prew_inst], [prew_subst]) and what
      MetaRocq's head reductions build from them ([prew_iota_red],
      [prew_unfold_fix], [prew_unfold_cofix]);
    - [prew_ctx]: contexts whose let-bodies are related by [prew] (the
      only part of a context that [red1] reads). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInduction PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewEvar.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Section Par.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** Induction with hypotheses on the nested lists *)

Section Ind.
Context (Σ : global_env) (P : term -> term -> Type).
Let P' t u := (prew Σ t u × P t u)%type.
Hypothesis Hrule : forall kn ui args args' u,
  All2 P' args args' -> rew_step Σ (mkApps (tConst kn ui) args') u ->
  P (mkApps (tConst kn ui) args) u.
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

Lemma prew_rect_all t u : prew Σ t u -> P t u.
Proof.
  move: t u; fix aux 3 => t u [].
  - move=> kn ui args args' u0 a hr; apply: Hrule hr.
    elim: a => [|x y l l' r rs ih]; constructor => //; split => //; exact: aux.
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

Lemma prew_mkApps (Σ : global_env) f f' l l' :
  prew Σ f f' -> All2 (prew Σ) l l' -> prew Σ (mkApps f l) (mkApps f' l').
Proof.
  move=> hf hl; elim: hl f f' hf => //= x y l0 l0' h _ ih f f' hf.
  by apply: ih; apply: prew_app.
Qed.

(** ** Contexts *)

(** Two declarations whose bodies are related by [prew] (types are
    irrelevant: [red1] reads only the bodies of a context). *)
Definition prew_decl (Σ : global_env) (d d' : context_decl) : Type :=
  match d.(decl_body), d'.(decl_body) with
  | None, None => unit
  | Some b, Some b' => prew Σ b b'
  | _, _ => False
  end.

Definition prew_ctx (Σ : global_env) : context -> context -> Type := All2 (prew_decl Σ).

Lemma prew_ctx_refl (Σ : global_env) Γ : prew_ctx Σ Γ Γ.
Proof.
  elim: Γ => [|d Γ ih]; constructor => //.
  rw /prew_decl; case: (decl_body d) => // b; exact: prew_refl.
Qed.

(** ** Inversion *)

(** A symbol application that is not an application is the symbol. *)
Lemma mkApps_notApp f args t : mkApps f args = t -> ~~ isApp t -> (args = []) * (f = t).
Proof.
  case: args => [|a l] /=; first by [].
  have [g [b ->]] := mkApps_tApp_shape f a l; by move=> <-.
Qed.

Lemma prew_tApp_inv (Σ : global_env) f a t : prew Σ (tApp f a) t ->
  (∑ f' a', [× t = tApp f' a', prew Σ f f' & prew Σ a a']) +
  (∑ kn ui args args', [× tApp f a = mkApps (tConst kn ui) args,
     All2 (prew Σ) args args' & rew_step Σ (mkApps (tConst kn ui) args') t]).
Proof.
  move E: (tApp f a) => t0 h; case: h E => //.
  - by move=> kn ui args args' u ha hr E; right; exists kn, ui, args, args'.
  - by move=> f0 f' a0 a' h1 h2 [-> ->]; left; exists f', a'.
Qed.

Lemma prew_tConst_inv (Σ : global_env) kn ui t : prew Σ (tConst kn ui) t ->
  (t = tConst kn ui) + rew_step Σ (tConst kn ui) t.
Proof.
  move E: (tConst kn ui) => t0 h; case: h E => //.
  - move=> kn0 ui0 args args' u ha hr E; right.
    have [ea e] := mkApps_notApp _ _ _ (esym E) isT; subst args.
    by have := All2_length ha; case: args' hr {ha} => //; case: e => -> ->.
  - by move=> ?? <-; left.
Qed.

Lemma prew_tLambda_inv (Σ : global_env) na A b t : prew Σ (tLambda na A b) t ->
  ∑ A' b', [× t = tLambda na A' b', prew Σ A A' & prew Σ b b'].
Proof.
  move E: (tLambda na A b) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? ? A' ? b' h1 h2 [-> -> ->]; exists A', b'.
Qed.

Lemma prew_tProd_inv (Σ : global_env) na A b t : prew Σ (tProd na A b) t ->
  ∑ A' b', [× t = tProd na A' b', prew Σ A A' & prew Σ b b'].
Proof.
  move E: (tProd na A b) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? ? A' ? b' h1 h2 [-> -> ->]; exists A', b'.
Qed.

Lemma prew_tLetIn_inv (Σ : global_env) na d A b t : prew Σ (tLetIn na d A b) t ->
  ∑ d' A' b', [× t = tLetIn na d' A' b', prew Σ d d', prew Σ A A' & prew Σ b b'].
Proof.
  move E: (tLetIn na d A b) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? ? d' ? A' ? b' h1 h2 h3 [-> -> -> ->]; exists d', A', b'.
Qed.

Lemma prew_tCase_inv (Σ : global_env) ci p c brs t : prew Σ (tCase ci p c brs) t ->
  ∑ p' c' brs', [× t = tCase ci p' c' brs',
    All2 (prew Σ) p.(pparams) p'.(pparams),
    p.(puinst) = p'.(puinst) /\ p.(pcontext) = p'.(pcontext),
    prew Σ p.(preturn) p'.(preturn) × prew Σ c c' &
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
      brs brs'].
Proof.
  move E: (tCase ci p c brs) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - move=> ? ? p' ? c' ? brs' h1 h2 h3 h4 h5 h6 [-> -> -> ->].
    by exists p', c', brs'.
Qed.

Lemma prew_tProj_inv (Σ : global_env) p c t : prew Σ (tProj p c) t ->
  ∑ c', (t = tProj p c') × prew Σ c c'.
Proof.
  move E: (tProj p c) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? ? c' h [-> ->]; exists c'.
Qed.

Lemma prew_tFix_inv (Σ : global_env) mfix idx t : prew Σ (tFix mfix idx) t ->
  ∑ mfix', (t = tFix mfix' idx) ×
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix'.
Proof.
  move E: (tFix mfix idx) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? mfix' ? h [-> ->]; exists mfix'.
Qed.

Lemma prew_tCoFix_inv (Σ : global_env) mfix idx t : prew Σ (tCoFix mfix idx) t ->
  ∑ mfix', (t = tCoFix mfix' idx) ×
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix'.
Proof.
  move E: (tCoFix mfix idx) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? mfix' ? h [-> ->]; exists mfix'.
Qed.

Lemma prew_tPrim_inv (Σ : global_env) p t : prew Σ (tPrim p) t ->
  ∑ p', (t = tPrim p') × onPrims (prew Σ) eq p p'.
Proof.
  move E: (tPrim p) => t0 h; case: h E => //.
  - by move=> ????? _ _ /esym /mkApps_notApp /(_ isT) [_].
  - by move=> ? p' h [->]; exists p'.
Qed.

(** The atoms other than symbols are only related to themselves. *)
Lemma prew_atom_inv (Σ : global_env) t u :
  match t with
  | tRel _ | tVar _ | tEvar _ _ | tSort _ | tInd _ _ | tConstruct _ _ _ => True
  | _ => False
  end -> prew Σ t u -> u = t.
Proof.
  move=> + h; case: h => //.
  move=> kn ui args args' u0 _ _; case: args => [|a l] //=.
  by have [g [b ->]] := mkApps_tApp_shape (tConst kn ui) a l.
Qed.

(** An application whose head is neither an application nor a symbol
    (e.g. a constructor, a [fix], a [cofix], a [λ]) is reduced by
    congruence only. *)
Lemma prew_mkApps_inv (Σ : global_env) f args t :
  ~~ isApp f -> (forall kn ui, f <> tConst kn ui) ->
  prew Σ (mkApps f args) t ->
  ∑ f' args', [× t = mkApps f' args', prew Σ f f' & All2 (prew Σ) args args'].
Proof.
  move=> hf hc; elim/(@rev_ind term): args t => [|a args ih] t /=.
  - by move=> h; exists t, [].
  - rw mkApps_app /= => /prew_tApp_inv [[f'' [a' [-> h1 h2]]]|].
    + have [f' [args' [-> hf' ha]]] := ih _ h1.
      exists f', (args' ++ [a']); rw mkApps_app; split => //.
      by apply: All2_app => //; constructor.
    + move=> [kn [ui [args0 [args0' [E _ _]]]]].
      by have [/hc] := mkApps_snoc_decompose _ _ _ _ _ _ hf E.
Qed.

(** A symbol applied to fewer arguments than its rules take is reduced
    by congruence only ([rr_arity]). *)
Lemma prew_mkApps_tConst_inv (HR : rew_rules_ok R) (Σ : global_env) kn ui ui0 args args0 u0 t :
  rew_step Σ (mkApps (tConst kn ui0) args0) u0 -> #|args| < #|args0| ->
  prew Σ (mkApps (tConst kn ui) args) t ->
  ∑ args', (t = mkApps (tConst kn ui) args') × All2 (prew Σ) args args'.
Proof.
  move=> hr0; elim/(@rev_ind term): args t => [|a args ih] t /=.
  - move=> hlt /prew_tConst_inv [->|hr]; first by exists [].
    by have := rr_arity HR Σ kn ui ui0 [] args0 t u0 hr hr0 => /= e; lia.
  - rw length_app /= => hlt; rw mkApps_app /= => /prew_tApp_inv [[f'' [a' [-> h1 h2]]]|].
    + have [|args' [-> ha]] := ih f'' _ h1; first by lia.
      exists (args' ++ [a']); rw mkApps_app; split => //.
      by apply: All2_app => //; constructor.
    + move=> [kn' [ui' [args1 [args1' [E ha hr]]]]].
      have [[ekn eui] eargs] := mkApps_snoc_decompose (tConst kn ui) _ _ _ _ _ isT E; subst kn' ui'.
      have := rr_arity HR Σ kn _ ui0 args1' args0 t u0 hr hr0.
      by rw -(All2_length ha) -eargs length_app /=; lia.
Qed.

(** [prew] keeps constructor applications ([is_constructor]). *)
Lemma prew_is_constructor (Σ : global_env) n args args' :
  All2 (prew Σ) args args' -> is_constructor n args -> is_constructor n args'.
Proof.
  rw /is_constructor => ha; case E: (nth_error args n) => [x|] //.
  have [x' [-> hx]] := All2_nth_error_Some _ _ ha E; clear E ha.
  rw /isConstruct_app; case Ed: (decompose_app x) => [hd l] /=.
  have ex := mkApps_decompose_app x; rw Ed /= in ex; subst x.
  case: hd Ed hx => // i k ui _ hx _.
  have [f' [l' [-> hf _]]] := prew_mkApps_inv Σ (tConstruct i k ui) _ _ isT (fun _ _ => ltac:(discriminate)) hx.
  by rw (prew_atom_inv _ (tConstruct i k ui) _ I hf) decompose_app_mkApps.
Qed.

(** ** Renaming and substitution *)

Lemma onPrims_map_prew (Σ : global_env) (P : term -> term -> Type) g h p p' :
  onPrims P eq p p' -> (forall x y, P x y -> prew Σ (g x) (h y)) ->
  onPrims (prew Σ) eq (map_prim g p) (map_prim h p').
Proof.
  case=> [i|f|s|a a' hu hd ht hv] hgh /=; constructor => //=; try exact: hgh.
  all: try by rw hu.
  all: exact: All2_map_both hv hgh.
Qed.

(** Renaming and substitution from the stability of the rules under
    substitution ([rr_inst]) alone. *)

Section PrewGen.
Hypothesis hinst : forall Σ σ t u, rew_step Σ t u -> rew_step Σ (inst σ t) (inst σ u).

Lemma prew_rename_gen (Σ : global_env) f t u :
  prew Σ t u -> prew Σ (rename f t) (rename f u).
Proof.
  move=> h; move: f; apply: (prew_rect_all Σ (fun t u => forall f,
    prew Σ (rename f t) (rename f u))) h => /=; try by move=> *; constructor.
  - move=> kn ui args args' u0 a hr f; rw PCUICRenameConv.rename_mkApps /=.
    apply: (prew_rule _ _ _ _ (map (rename f) args')).
    + by apply: All2_map_both a _ => x y [_ ih]; exact: ih.
    + have h1 := hinst Σ (ren f) _ _ hr.
      by rw -(rename_inst f u0) -(rename_inst f (mkApps _ _)) PCUICRenameConv.rename_mkApps /= in h1.
  - by move=> na A A' B B' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na A A' b b' [_ ih1] [_ ih2] f; constructor; [exact: ih1|exact: ih2].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] f; constructor;
      [exact: ih1|exact: ih2|exact: ih3].
  - by move=> f f' a a' [_ ih1] [_ ih2] g; constructor; [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs f.
    apply: prew_case => /=.
    + by apply: All2_map_both hpar _ => x y [_ ih]; exact: ih.
    + by rw hu.
    + by [].
    + by rw hctx; exact: ihr.
    + exact: ihc.
    + apply: All2_map_both hbrs _ => x y [e [_ ih]] /=; rw e.
      by split; [|exact: ih].
  - by move=> p c c' [_ ih] f; constructor; exact: ih.
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_both a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> mfix mfix' idx a f; constructor; rw (All2_length a).
    apply: All2_map_both a _ => x y [[_ ih1] [[_ ih2] [e1 e2]]] /=.
    by split; [exact: ih1|split; [exact: ih2|]].
  - move=> p p' hp f; constructor.
    by apply: onPrims_map_prew hp _ => x y [_ ih]; exact: ih.
Qed.

Lemma prew_lift_gen (Σ : global_env) n k t u :
  prew Σ t u -> prew Σ (lift n k t) (lift n k u).
Proof. by move=> h; rw !lift_rename; exact: prew_rename_gen. Qed.

Lemma prew_up_gen (Σ : global_env) k σ τ :
  (forall i, prew Σ (σ i) (τ i)) -> forall i, prew Σ (up k σ i) (up k τ i).
Proof.
  move=> h i; rw /up; case: (k <=? i); last exact: prew_refl.
  exact: prew_rename_gen.
Qed.

Lemma prew_inst_gen (Σ : global_env) σ τ t u :
  (forall i, prew Σ (σ i) (τ i)) -> noevar t -> prew Σ t u -> prew Σ (inst σ t) (inst τ u).
Proof.
  move=> + + h; move: σ τ; apply: (prew_rect_all Σ (fun t u => forall σ τ,
    (forall i, prew Σ (σ i) (τ i)) -> noevar t -> prew Σ (inst σ t) (inst τ u))) h => /=;
    try by move=> *; constructor.
  - move=> kn ui args args' u0 a hr σ τ hστ; rw noevar_mkApps inst_mkApps /= => hn.
    apply: (prew_rule _ _ _ _ (map (inst τ) args')).
    + apply: All2_map_both (All2_forallb_l _ _ _ _ a hn) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
    + by have := hinst Σ τ _ _ hr; rw inst_mkApps /=.
  - by move=> n σ τ hστ.
  - by [].
  - by move=> na A A' B B' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: prew_up_gen].
  - by move=> na A A' b b' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|apply: ih2 => //; exact: prew_up_gen].
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] σ τ hστ /andP[/andP[h1 h2] h3];
      constructor; [exact: ih1|exact: ih2|apply: ih3 => //; exact: prew_up_gen].
  - by move=> f f' a a' [_ ih1] [_ ih2] σ τ hστ /andP[h1 h2]; constructor;
      [exact: ih1|exact: ih2].
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs σ τ hστ
      /andP[/andP[/andP[/andP[hp _] hr] hc] hb].
    apply: prew_case => /=.
    + apply: All2_map_both (All2_forallb_l _ _ _ _ hpar hp) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
    + by rw hu.
    + by [].
    + by rw hctx; apply: ihr => //; exact: prew_up_gen.
    + exact: ihc.
    + apply: All2_map_both (All2_forallb_l _ _ _ _ hbrs hb) _ => x y [[e [_ ih]] /andP[_ hx]] /=.
      by rw e; split; [|apply: ih => //; exact: prew_up_gen].
  - by move=> p c c' [_ ih] σ τ hστ h; constructor; exact: ih.
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_both (All2_forallb_l _ _ _ _ a hm) _
      => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: prew_up_gen|]].
  - move=> mfix mfix' idx a σ τ hστ hm; constructor; rw (All2_length a).
    apply: All2_map_both (All2_forallb_l _ _ _ _ a hm) _
      => x y [[[_ ih1] [[_ ih2] [e1 e2]]] /andP[hx1 hx2]] /=.
    by split; [exact: ih1|split; [apply: ih2 => //; exact: prew_up_gen|]].
  - move=> p p' hp σ τ hστ; case: hp => [i|f|s|a a' hu [_ ihd] [_ iht] hv] /= hn.
    1-3: by do 2 constructor.
    move: hn => /andP[/andP[h1 h2] h3]; do 2 constructor => //=.
    + exact: ihd.
    + exact: iht.
    + apply: All2_map_both (All2_forallb_l _ _ _ _ hv h3) _ => x y [[_ ih] hx].
      exact: ih _ _ hστ hx.
Qed.

Lemma prew_subst_gen (Σ : global_env) s s' k t u :
  All2 (prew Σ) s s' -> noevar t -> prew Σ t u -> prew Σ (subst s k t) (subst s' k u).
Proof.
  move=> hs hn h; rw !subst_inst_aux; apply: prew_inst_gen hn h; apply: prew_up_gen => i.
  rw /subst_fn (All2_length hs); case E: (nth_error s i) => [x|].
  - by have [x' [-> hx]] := All2_nth_error_Some _ _ hs E.
  - by rw (All2_nth_error_None _ hs E); exact: prew_refl.
Qed.

End PrewGen.

Lemma prew_rename (HR : rew_rules_ok R) (Σ : global_env) f t u :
  prew Σ t u -> prew Σ (rename f t) (rename f u).
Proof. exact: prew_rename_gen (rr_inst HR) Σ f t u. Qed.

Lemma prew_lift (HR : rew_rules_ok R) (Σ : global_env) n k t u :
  prew Σ t u -> prew Σ (lift n k t) (lift n k u).
Proof. exact: prew_lift_gen (rr_inst HR) Σ n k t u. Qed.

Lemma prew_up (HR : rew_rules_ok R) (Σ : global_env) k σ τ :
  (forall i, prew Σ (σ i) (τ i)) -> forall i, prew Σ (up k σ i) (up k τ i).
Proof. exact: prew_up_gen (rr_inst HR) Σ k σ τ. Qed.

(** Substitution, on terms without existential variables: [prew] does
    not reduce under [tEvar] (no stack reaches there), so [inst σ] and
    [inst τ] of an existential variable would not be related. *)
Lemma prew_inst (HR : rew_rules_ok R) (Σ : global_env) σ τ t u :
  (forall i, prew Σ (σ i) (τ i)) -> noevar t -> prew Σ t u -> prew Σ (inst σ t) (inst τ u).
Proof. exact: prew_inst_gen (rr_inst HR) Σ σ τ t u. Qed.

Lemma prew_subst (HR : rew_rules_ok R) (Σ : global_env) s s' k t u :
  All2 (prew Σ) s s' -> noevar t -> prew Σ t u -> prew Σ (subst s k t) (subst s' k u).
Proof. exact: prew_subst_gen (rr_inst HR) Σ s s' k t u. Qed.

Lemma prew_subst10 (HR : rew_rules_ok R) (Σ : global_env) a a' t u :
  prew Σ a a' -> noevar t -> prew Σ t u -> prew Σ (t {0 := a}) (u {0 := a'}).
Proof. by move=> ha; apply: (prew_subst HR); constructor. Qed.

(** The contexts of [tCase] instantiated by related parameters. *)
Lemma prew_ctx_inst_case_context (HR : rew_rules_ok R) (Σ : global_env) pars pars' ui ctx :
  All2 (prew Σ) pars pars' -> noevar_ctx ctx ->
  prew_ctx Σ (inst_case_context pars ui ctx) (inst_case_context pars' ui ctx).
Proof.
  move=> /All2_rev hp; rw /inst_case_context /subst_context -(noevar_ctx_subst_instance ui).
  elim: (subst_instance ui ctx) => [|d Γ ih]; first by constructor.
  move=> /andP[hΓ hd]; rw !fold_context_k_snoc0; constructor; last exact: (ih hΓ).
  move: hd; rw /prew_decl /test_decl /=; case: (decl_body d) => [b|] /=; last by [].
  move=> /andP[hb _]; apply: (prew_subst HR) => //; exact: prew_refl.
Qed.

Lemma prew_extended_subst (HR : rew_rules_ok R) (Σ : global_env) Γ Γ' n :
  prew_ctx Σ Γ Γ' -> noevar_ctx Γ ->
  [× All2 (prew Σ) (extended_subst Γ n) (extended_subst Γ' n),
     context_assumptions Γ = context_assumptions Γ' & #|Γ| = #|Γ'|].
Proof.
  move=> h; elim: h n => [|d d' Γ0 Γ0' hd _ ih] n /=; first by split => //; constructor.
  move=> /andP[hΓ hn]; move: hd hn; rw /prew_decl /test_decl.
  case: (decl_body d) => [b|]; case: (decl_body d') => [b'|] //= hb.
  - move=> /andP[hnb _].
    have [hs hca hl] := ih n hΓ; split; [|by []|by rw hl].
    constructor => //; rw hca (All2_length hs).
    by apply: (prew_subst HR) => //; [rw noevar_lift|exact: prew_lift].
  - move=> _; have [hs hca hl] := ih (S n) hΓ; split; [|by rw hca|by rw hl].
    by constructor => //; exact: prew_refl.
Qed.

Lemma prew_iota_red (HR : rew_rules_ok R) (Σ : global_env) npar p p' args args' br br' :
  All2 (prew Σ) p.(pparams) p'.(pparams) -> p.(puinst) = p'.(puinst) ->
  All2 (prew Σ) args args' ->
  br.(bcontext) = br'.(bcontext) -> prew Σ br.(bbody) br'.(bbody) ->
  forallb noevar p.(pparams) -> noevar_ctx br.(bcontext) -> noevar br.(bbody) ->
  prew Σ (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  move=> hp hu ha hctx hb hnp hnc hnb.
  have hnc' := noevar_inst_case_context _ (puinst p) _ hnp hnc.
  have hne := noevar_expand_lets _ _ hnc' hnb.
  move: hne; rw /iota_red /inst_case_branch_context -hu -hctx => hne.
  apply: (prew_subst HR) => //; first by apply: All2_rev; exact: All2_skipn.
  have [hs hca hl] := prew_extended_subst HR Σ _ _ 0
    (prew_ctx_inst_case_context HR Σ _ _ (puinst p) (bcontext br) hp hnc) hnc'.
  rw /expand_lets /expand_lets_k hca hl.
  by apply: (prew_subst HR) => //; [rw noevar_lift|exact: prew_lift].
Qed.

Lemma prew_fix_subst_aux (Σ : global_env) (F G : nat -> term) n :
  (forall i, prew Σ (F i) (G i)) -> All2 (prew Σ) (fix_subst_aux F n) (fix_subst_aux G n).
Proof. by move=> h; elim: n => [|n ih] /=; constructor. Qed.

Lemma prew_unfold_fix (HR : rew_rules_ok R) (Σ : global_env) mfix mfix' idx narg fn :
  All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  forallb (test_def noevar noevar) mfix -> unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × prew Σ fn fn'.
Proof.
  move=> a hm; rw /unfold_fix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [_ [hb [_ er]]]]] := All2_nth_error_Some _ _ a E.
  eexists; split; first by rw er.
  have hd : noevar (dbody d) by move: (nth_error_forallb E hm) => /andP[].
  apply: (prew_subst HR) => //.
  rw /fix_subst (All2_length a).
  by apply: prew_fix_subst_aux => i; constructor.
Qed.

Lemma prew_unfold_cofix (HR : rew_rules_ok R) (Σ : global_env) mfix mfix' idx narg fn :
  All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  forallb (test_def noevar noevar) mfix -> unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × prew Σ fn fn'.
Proof.
  move=> a hm; rw /unfold_cofix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [_ [hb [_ er]]]]] := All2_nth_error_Some _ _ a E.
  eexists; split; first by rw er.
  have hd : noevar (dbody d) by move: (nth_error_forallb E hm) => /andP[].
  apply: (prew_subst HR) => //.
  rw /cofix_subst (All2_length a).
  elim: #|mfix'| => [|n ih] /=; constructor => //; exact: prew_cofix.
Qed.

Lemma prew_noevar (HR : rew_rules_ok R) (Σ : global_env) t u :
  noevar t -> prew Σ t u -> noevar u.
Proof.
  move=> + h; elim/prew_rect_all: h => //=.
  - move=> kn ui args args' u0 ha hr; rw noevar_mkApps /= => hargs.
    apply: (rr_noevar HR _ _ _ hr); rw noevar_mkApps /=.
    by elim: ha hargs => //= x y l l' [_ ih] _ ihl /andP[h1 h2]; rw ih // ihl.
  - by move=> na A A' B B' [_ ih1] [_ ih2] /andP[h1 h2]; rw ih1 // ih2.
  - by move=> na A A' B B' [_ ih1] [_ ih2] /andP[h1 h2]; rw ih1 // ih2.
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] /andP[/andP[h1 h2] h3];
      rw ih1 // ih2 // ih3.
  - by move=> f f' a a' [_ ih1] [_ ih2] /andP[h1 h2]; rw ih1 // ih2.
  - move=> ci p p' c c' brs brs' hp _ <- [_ ihr] [_ ihc] hb
      /andP[/andP[/andP[/andP[h1 h2] h3] h4] h5].
    rw h2 ihr // ihc // /=; apply/andP; split.
    + by elim: hp h1 => //= x y l l' [_ ih] _ ihl /andP[e1 e2]; rw ih // ihl.
    + by elim: hb h5 => //= x y l l' [e [_ ih]] _ ihl /andP[/andP[e1 e2] e3]; rw -e e1 ih // ihl.
  - by move=> p c c' [_ ih] h; rw ih.
  - move=> mfix mfix' idx hm; elim: hm => //= x y l l' [[_ ih1] [[_ ih2] _]] _ ihl
      /andP[/andP[e1 e2] e3]; by rw /test_def ih1 // ih2 // ihl.
  - move=> mfix mfix' idx hm; elim: hm => //= x y l l' [[_ ih1] [[_ ih2] _]] _ ihl
      /andP[/andP[e1 e2] e3]; by rw /test_def ih1 // ih2 // ihl.
  - move=> p p' h; case: h => //= a a' _ [_ ih1] [_ ih2] hv /andP[/andP[e1 e2] e3].
    rw ih1 // ih2 //=.
    by elim: hv e3 => //= x y l l' [_ ih] _ ihl /andP[f1 f2]; rw ih // ihl.
Qed.

(** ** Rule steps and free variables *)

Lemma All2_prew_forallb (Σ : global_env) (p : term -> bool) l l' :
  All2 (fun t u => prew Σ t u × (forall P, on_free_vars P t -> on_free_vars P u)) l l' ->
  forall P, forallb (on_free_vars P) l -> forallb (on_free_vars P) l'.
Proof.
  move=> a P; elim: a => //= x y l0 l0' [_ ih] _ ihl /andP[hx hl].
  by rw (ih _ hx) (ihl hl).
Qed.

(** Parallel rule steps keep the free variables ([rr_on_free_vars] at a
    redex). *)
Lemma prew_on_free_vars (HR : rew_rules_ok R) (Σ : global_env) P t u :
  prew Σ t u -> on_free_vars P t -> on_free_vars P u.
Proof.
  move=> h; move: P; apply: (prew_rect_all Σ (fun t u => forall P,
    on_free_vars P t -> on_free_vars P u)) h => /=; try by [].
  - move=> kn ui args args' u0 a hr P; rw on_free_vars_mkApps /= => hargs.
    apply: (rr_on_free_vars HR _ _ _ _ hr); rw on_free_vars_mkApps /=.
    exact: All2_prew_forallb xpredT _ _ a P hargs.
  - by move=> na A A' B B' [_ ih1] [_ ih2] P /andP[h1 h2]; rw (ih1 _ h1) (ih2 _ h2).
  - by move=> na A A' b b' [_ ih1] [_ ih2] P /andP[h1 h2]; rw (ih1 _ h1) (ih2 _ h2).
  - by move=> na d d' A A' b b' [_ ih1] [_ ih2] [_ ih3] P /and3P[h1 h2 h3];
      rw (ih1 _ h1) (ih2 _ h2) (ih3 _ h3).
  - by move=> f f' a a' [_ ih1] [_ ih2] P /andP[h1 h2]; rw (ih1 _ h1) (ih2 _ h2).
  - move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs P /and5P[h1 h2 h3 h4 h5].
    rw -(All2_length hpar) -hctx (All2_prew_forallb _ xpredT _ _ hpar P h1) (ihr _ h2) h3
      (ihc _ h4) /=.
    elim: hbrs h5 => //= br br' l l' [e [_ ih]] _ ihl /andP[/andP[hb1 hb2] hl].
    by rw -e hb1 (ih _ hb2) (ihl hl).
  - by move=> p c c' [_ ih] P h; exact: ih.
  - move=> mfix mfix' idx a P; rw -(All2_length a); move: (shiftnP _ P) => Q.
    elim: a => //= d d' l l' [[_ ih1] [[_ ih2] _]] _ ihl /andP[/andP[hd1 hd2] hl].
    by rw /test_def (ih1 _ hd1) (ih2 _ hd2) (ihl hl).
  - move=> mfix mfix' idx a P; rw -(All2_length a); move: (shiftnP _ P) => Q.
    elim: a => //= d d' l l' [[_ ih1] [[_ ih2] _]] _ ihl /andP[/andP[hd1 hd2] hl].
    by rw /test_def (ih1 _ hd1) (ih2 _ hd2) (ihl hl).
  - move=> p p' hp P; case: hp => // a a' _ [_ ihd] [_ iht] hv.
    rw /test_prim /= => /andP[/andP[h1 h2] h3].
    by rw (All2_prew_forallb _ xpredT _ _ hv P h1) (ihd _ h2) (iht _ h3).
Qed.

End Par.
