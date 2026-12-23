(** * Parallel eta: the facts used by its commutation with the extended reduction

    Contexts related by [peta] on their let-bodies ([peta_ctx], as
    [RewPar.prew_ctx]); [peta] and MetaRocq's reducts ([peta_iota_red],
    [peta_unfold_fix], [peta_unfold_cofix], [peta_is_constructor]); the
    parallel reducts of an application ([peta_mkApps_inv]); [peta] and the
    domain erasure ([peta_erase_dom]: [peta] commutes with it;
    [peta_erased]: it keeps erased terms erased). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICCases.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar EtaDefs EtaBasic EtaConfl.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Contexts *)

Definition peta_decl (d d' : context_decl) : Type :=
  match d.(decl_body), d'.(decl_body) with
  | None, None => unit
  | Some b, Some b' => peta b b'
  | _, _ => False
  end.

(** Contexts whose let-bodies are related by [peta]. *)
Definition peta_ctx : context -> context -> Type := All2 peta_decl.

Lemma peta_ctx_refl Γ : peta_ctx Γ Γ.
Proof.
  elim: Γ => [|d Γ ih]; constructor => //.
  rw /peta_decl; case: (decl_body d) => // b; exact: peta_refl.
Qed.

Lemma peta_ctx_app Γ Γ' Δ Δ' :
  peta_ctx Γ Γ' -> peta_ctx Δ Δ' -> peta_ctx (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. by move=> h1 h2; apply: All2_app. Qed.

Lemma peta_ctx_mapi_rec {A} (f : nat -> A -> context_decl) (m m' : list A) n :
  (forall i d, decl_body (f i d) = None) -> #|m| = #|m'| ->
  peta_ctx (mapi_rec f m n) (mapi_rec f m' n).
Proof.
  move=> hf; elim: m m' n => [|d m ih] [|d' m'] n //=; first by constructor.
  move=> [e]; constructor; last exact: ih.
  by rw /peta_decl !hf.
Qed.

Lemma peta_ctx_fix_context_alt (l l' : list (aname × term)) :
  #|l| = #|l'| -> peta_ctx (fix_context_alt l) (fix_context_alt l').
Proof. by move=> e; apply: All2_rev; apply: peta_ctx_mapi_rec. Qed.

Lemma peta_ctx_inst_case_context pars pars' ui ctx :
  All2 peta pars pars' -> noevar_ctx ctx ->
  peta_ctx (inst_case_context pars ui ctx) (inst_case_context pars' ui ctx).
Proof.
  move=> /All2_rev hp; rw /inst_case_context /subst_context -(noevar_ctx_subst_instance ui).
  elim: (subst_instance ui ctx) => [|d Γ ih]; first by constructor.
  move=> /andP[hΓ hd]; rw !fold_context_k_snoc0; constructor; last exact: (ih hΓ).
  move: hd; rw /peta_decl /test_decl /=; case: (decl_body d) => [b|] /=; last by [].
  move=> /andP[hb _]; apply: peta_subst_proof => //; exact: peta_refl.
Qed.

(** ** Applications *)

Lemma peta_mkApps f f' l l' :
  peta f f' -> All2 peta l l' -> peta (mkApps f l) (mkApps f' l').
Proof.
  move=> hf hl; elim: hl f f' hf => //= x y l0 l0' hxy _ ih f f' hf.
  by apply: ih; apply: peta_app.
Qed.

Lemma peta_mkApps_inv f args t : peta (mkApps f args) t ->
  ∑ f' args', [× t = mkApps f' args', peta f f' & All2 peta args args'].
Proof.
  elim/(@rev_ind term): args t => [|a args ih] t /=.
  - by move=> h; exists t, [].
  - rw mkApps_app /= => /peta_tApp_inv [f'' [a' [-> h1 h2]]].
    have [f' [args' [-> hf' ha]]] := ih _ h1.
    exists f', (args' ++ [a']); rw mkApps_app; split => //.
    by apply: All2_app => //; constructor.
Qed.

Lemma peta_mkApps_atom_inv f args t : peta_atom f -> peta (mkApps f args) t ->
  ∑ args', (t = mkApps f args') × All2 peta args args'.
Proof.
  move=> hf /peta_mkApps_inv [f' [args' [-> h ha]]].
  by rw (peta_atom_inv _ _ h hf); exists args'.
Qed.

Definition fixrel (d d' : def term) : Type :=
  peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
  (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg)).

Lemma peta_mkApps_fix_inv mfix idx args t :
  peta (mkApps (tFix mfix idx) args) t ->
  ∑ mfix' args', [× t = mkApps (tFix mfix' idx) args', All2 fixrel mfix mfix' &
    All2 peta args args'].
Proof.
  move=> /peta_mkApps_inv [f' [args' [-> hf ha]]].
  move: hf => /peta_tFix_inv [mfix' [-> hm]].
  by exists mfix', args'.
Qed.

Lemma peta_mkApps_cofix_inv mfix idx args t :
  peta (mkApps (tCoFix mfix idx) args) t ->
  ∑ mfix' args', [× t = mkApps (tCoFix mfix' idx) args', All2 fixrel mfix mfix' &
    All2 peta args args'].
Proof.
  move=> /peta_mkApps_inv [f' [args' [-> hf ha]]].
  move: hf => /peta_tCoFix_inv [mfix' [-> hm]].
  by exists mfix', args'.
Qed.

(** [peta] keeps constructor applications. *)
Lemma peta_is_constructor n args args' :
  All2 peta args args' -> is_constructor n args -> is_constructor n args'.
Proof.
  rw /is_constructor => ha; case E: (nth_error args n) => [x|] //.
  have [x' [-> hx]] := All2_nth_error_Some _ _ ha E; clear E ha.
  rw /isConstruct_app; case Ed: (decompose_app x) => [hd l] /=.
  have ex := mkApps_decompose_app x; rw Ed /= in ex; subst x.
  case: hd Ed hx => // i k ui _ hx _.
  have [l' [-> _]] := peta_mkApps_atom_inv (tConstruct i k ui) _ _ isT hx.
  by rw decompose_app_mkApps.
Qed.

(** ** MetaRocq's reducts *)

Lemma peta_extended_subst Γ Γ' n :
  peta_ctx Γ Γ' -> noevar_ctx Γ ->
  [× All2 peta (extended_subst Γ n) (extended_subst Γ' n),
     context_assumptions Γ = context_assumptions Γ' & #|Γ| = #|Γ'|].
Proof.
  move=> h; elim: h n => [|d d' Γ0 Γ0' hd _ ih] n /=; first by split => //; constructor.
  move=> /andP[hΓ hn]; move: hd hn; rw /peta_decl /test_decl.
  case: (decl_body d) => [b|]; case: (decl_body d') => [b'|] //= hb.
  - move=> /andP[hnb _].
    have [hs hca hl] := ih n hΓ; split; [|by []|by rw hl].
    constructor => //; rw hca (All2_length hs).
    by apply: peta_subst_proof => //; [rw noevar_lift|exact: peta_lift_proof].
  - move=> _; have [hs hca hl] := ih (S n) hΓ; split; [|by rw hca|by rw hl].
    by constructor => //; exact: peta_refl.
Qed.

Lemma peta_iota_red npar p p' args args' br br' :
  All2 peta p.(pparams) p'.(pparams) -> p.(puinst) = p'.(puinst) ->
  All2 peta args args' ->
  br.(bcontext) = br'.(bcontext) -> peta br.(bbody) br'.(bbody) ->
  forallb noevar p.(pparams) -> noevar_ctx br.(bcontext) -> noevar br.(bbody) ->
  peta (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  move=> hp hu ha hctx hb hnp hnc hnb.
  have hnc' := noevar_inst_case_context _ (puinst p) _ hnp hnc.
  have hne := noevar_expand_lets _ _ hnc' hnb.
  move: hne; rw /iota_red /inst_case_branch_context -hu -hctx => hne.
  apply: peta_subst_proof => //; first by apply: All2_rev; exact: All2_skipn.
  have [hs hca hl] := peta_extended_subst _ _ 0
    (peta_ctx_inst_case_context _ _ (puinst p) (bcontext br) hp hnc) hnc'.
  rw /expand_lets /expand_lets_k hca hl.
  by apply: peta_subst_proof => //; [rw noevar_lift|exact: peta_lift_proof].
Qed.

Lemma peta_fix_subst_aux (F G : nat -> term) n :
  (forall i, peta (F i) (G i)) -> All2 peta (fix_subst_aux F n) (fix_subst_aux G n).
Proof. by move=> h; elim: n => [|n ih] /=; constructor. Qed.

Lemma peta_unfold_fix mfix mfix' idx narg fn :
  All2 fixrel mfix mfix' ->
  forallb (test_def noevar noevar) mfix -> unfold_fix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_fix mfix' idx = Some (narg, fn')) × peta fn fn'.
Proof.
  move=> a hm; rw /unfold_fix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [_ [hb [_ er]]]]] := All2_nth_error_Some _ _ a E.
  eexists; split; first by rw er.
  have hd : noevar (dbody d) by move: (forallb_nth_error_some _ _ _ _ hm E) => /andP[].
  apply: peta_subst_proof => //.
  rw /fix_subst (All2_length a).
  by apply: peta_fix_subst_aux => i; constructor.
Qed.

Lemma peta_unfold_cofix mfix mfix' idx narg fn :
  All2 fixrel mfix mfix' ->
  forallb (test_def noevar noevar) mfix -> unfold_cofix mfix idx = Some (narg, fn) ->
  ∑ fn', (unfold_cofix mfix' idx = Some (narg, fn')) × peta fn fn'.
Proof.
  move=> a hm; rw /unfold_cofix; case E: (nth_error mfix idx) => [d|] //= [<- <-].
  have [d' [-> [_ [hb [_ er]]]]] := All2_nth_error_Some _ _ a E.
  eexists; split; first by rw er.
  have hd : noevar (dbody d) by move: (forallb_nth_error_some _ _ _ _ hm E) => /andP[].
  apply: peta_subst_proof => //.
  rw /cofix_subst (All2_length a).
  elim: #|mfix'| => [|n ih] /=; constructor => //; exact: peta_cofix.
Qed.

(** ** The domain erasure *)

Lemma peta_erase_dom t u : peta t u -> peta (erase_dom t) (erase_dom u).
Proof.
  move=> h; move: t u h.
  apply: (peta_rect_all (fun t u => peta (erase_dom t) (erase_dom u))) => /=.
  all: try by intros; constructor.
  - by move=> _ _ t t' [_ h]; rw erase_dom_lift; constructor.
  - by move=> _ A A' B B' [_ h1] [_ h2]; constructor.
  - by move=> _ A A' b b' _ [_ h2]; constructor => //; constructor.
  - by move=> _ d d' A A' b b' [_ h1] [_ h2] [_ h3]; constructor.
  - by move=> f f' a a' [_ h1] [_ h2]; constructor.
  - move=> ci [pars u ctx ret] [pars' u' ctx' ret'] c c' brs brs' /= hp hu hc [_ hr] [_ hcc] hb.
    subst; apply: peta_case => //=.
    + by apply: (All2_map_peta _ _ _ _ _ _ hp) => x y [].
    + by apply: (All2_map_peta _ _ _ _ _ _ hb) => x y [e [_ h]]; split => //=; rw e.
  - by move=> p c c' [_ h]; constructor.
  - move=> mfix mfix' idx a; constructor; apply: (All2_map_peta _ _ _ _ _ _ a).
    by move=> x y [[_ h1] [[_ h2] [e1 e2]]]; rw /erase_def /=; split; [|split].
  - move=> mfix mfix' idx a; constructor; apply: (All2_map_peta _ _ _ _ _ _ a).
    by move=> x y [[_ h1] [[_ h2] [e1 e2]]]; rw /erase_def /=; split; [|split].
  - by move=> p p' h; constructor; apply: (onPrims_map_peta _ _ _ _ _ h) => x y [].
Qed.

Lemma All2_map_id {A} (f : A -> A) (P : A -> A -> Type) l l' :
  All2 P l l' -> (forall x y, P x y -> f x = x -> f y = y) -> map f l = l -> map f l' = l'.
Proof.
  move=> a hf; elim: a => //= x y l0 l0' hxy _ ih [e1 e2].
  by rw (hf _ _ hxy e1) (ih e2).
Qed.

(** [peta] keeps erased terms erased. *)
Lemma peta_erased t u : peta t u -> erased t -> erased u.
Proof.
  move=> h; move: t u h.
  apply: (peta_rect_all (fun t u => erased t -> erased u)); rw /erased /=.
  all: try by [].
  - move=> na A t t' [_ ih] [_ _]; rw erase_dom_lift => /lift_inj; exact: ih.
  - by move=> na A A' B B' [_ h1] [_ h2] [-> /h1 -> /h2 ->].
  - move=> na A A' b b' [hA _] [_ h2] [-> eA /h2 ->]; subst A.
    by rw (peta_atom_inv _ _ hA isT).
  - by move=> na d d' A A' b b' [_ h1] [_ h2] [_ h3] [-> /h1 -> /h2 -> /h3 ->].
  - by move=> f f' a a' [_ h1] [_ h2] [/h1 -> /h2 ->].
  - move=> ci [pars u ctx ret] [pars' u' ctx' ret'] c c' brs brs' /= hp hu hctx [_ hr] [_ hc] hb
      [eci epars eret ec ebrs]; subst u' ctx'.
    rw /map_predicate /= eci (hr eret) (hc ec).
    rw (All2_map_id _ _ _ _ hp (fun x y h => h.2) epars).
    rw /map_branches (All2_map_id _ _ _ _ hb _ ebrs) //.
    move=> [bc bb] [bc' bb'] [/= <- [_ h]]; rw /map_branch /= => -[/h ->] //.
  - by move=> p c c' [_ h] [/h ->].
  - move=> mfix mfix' idx a [e]; congr tFix; apply: (All2_map_id _ _ _ _ a _ e).
    move=> [na ty bo ra] [na' ty' bo' ra'] [[_ h1] [[_ h2] /= [<- <-]]].
    by rw /erase_def /= => -[-> /h1 -> /h2 ->].
  - move=> mfix mfix' idx a [e]; congr tCoFix; apply: (All2_map_id _ _ _ _ a _ e).
    move=> [na ty bo ra] [na' ty' bo' ra'] [[_ h1] [[_ h2] /= [<- <-]]].
    by rw /erase_def /= => -[-> /h1 -> /h2 ->].
  - move=> p p' h; case: h => //= a a' hu [_ hd] [_ ht] hv; cbn.
    move=> /(f_equal (fun t => match t with
      | tPrim (existT _ (primArrayModel a)) => Some a | _ => None end)) /= [e].
    move: a a' hu hd ht hv e => [au aty ad av] [au' aty' ad' av'] /= hu hd ht hv.
    rw /map_array_model /= => -[/ht -> /hd -> ev].
    by rw (All2_map_id _ _ _ _ hv (fun x y h => h.2) ev).
Qed.
