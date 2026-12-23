(** * Eta: basic lemmas on the domain erasure

    The domain erasure [EtaDefs.erase_dom] replaces closed pieces
    ([eta_dom], [eta_ann], [erase_ci]) and forgets the rest of a lambda's
    domain: it commutes with lifting, substitution and universe
    instantiation ([erase_dom_lift], [erase_dom_subst],
    [erase_dom_subst_instance]), hence with the reducts MetaRocq's
    reduction builds ([erase_dom_iota_red], up to a second erasure since
    the contexts of a match are kept, [erase_dom_unfold_fix],
    [erase_dom_unfold_cofix], [erase_dom_is_constructor]); it is
    idempotent ([erase_dom_idem]: its results are [erased]); it keeps
    scoping ([on_free_vars_erase_dom]) and the absence of existential
    variables ([noevar_erase_dom]), and commutes with their erasure
    ([erase_dom_erase_evars]). Also: [peta] is reflexive ([peta_refl]),
    and the erased system depends on the let-bodies of the context only
    ([xes_pres_let_bodies]). The proofs follow those of
    RewMetaCumulWsErase.v for [erase_evars]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICCases PCUICSigmaCalculus PCUICPosition PCUICRedTypeIrrelevance.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewEvar RewMetaCumulWsErase RewMetaRed EtaDefs.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

Definition erase_dom_pred (p : predicate term) : predicate term :=
  map_predicate id erase_dom erase_dom id p.
Definition erase_dom_br (br : branch term) : branch term :=
  map_branch erase_dom id br.
Definition erase_dom_mfix (mfix : mfixpoint term) : mfixpoint term :=
  map (erase_def erase_dom) mfix.

(** ** Commutations *)

Lemma erase_dom_mkApps f l : erase_dom (mkApps f l) = mkApps (erase_dom f) (map erase_dom l).
Proof. by elim: l f => //= a l ih f; rw ih. Qed.

Lemma erase_dom_lift n k t : erase_dom (lift n k t) = lift n k (erase_dom t).
Proof.
  elim/term_forall_list_ind: t k => //=.
  - move=> ev l hl k; rw !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (lift n k x)) (fun x => lift n k (erase_dom x)) _
          hl (fun x h => h k)).
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na A ihA B ihB k; rw ihB.
  - by move=> na d ihd A ihA b ihb k; rw ihd ihA ihb.
  - by move=> g a ihg iha k; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs k.
    rw /map_predicate_k /map_predicate /map_branches /= hc ?map_context_length ?length_map hret !map_map.
    rw (All_map_ext _ (fun x => erase_dom (lift n k x)) (fun x => lift n k (erase_dom x)) _
          hpar (fun x h => h k)).
    congr (tCase _ _ _ _); apply: (All_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch_k /map_branch /= ?map_context_length ?length_map h.
  - by move=> pr c ihc k; rw ihc.
  - move=> m idx hm k; rw length_map !map_map; congr (tFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> m idx hm k; rw length_map !map_map; congr (tCoFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]] k.
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (lift n k x)) (fun x => lift n k (erase_dom x)) _
          h3 (fun x h => h k)).
Qed.

Lemma erase_dom_subst s k t :
  erase_dom (subst s k t) = subst (map erase_dom s) k (erase_dom t).
Proof.
  elim/term_forall_list_ind: t k => //=.
  - move=> m k; case: (_ <=? _) => //; rw nth_error_map length_map.
    case: nth_error => [b|] //=; exact: erase_dom_lift.
  - move=> ev l hl k; rw !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (subst s k x))
          (fun x => subst (map erase_dom s) k (erase_dom x)) _ hl (fun x h => h k)).
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na A ihA B ihB k; rw ihB.
  - by move=> na d ihd A ihA b ihb k; rw ihd ihA ihb.
  - by move=> g a ihg iha k; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs k.
    rw /map_predicate_k /map_predicate /map_branches /= hc ?map_context_length ?length_map hret !map_map.
    rw (All_map_ext _ (fun x => erase_dom (subst s k x))
          (fun x => subst (map erase_dom s) k (erase_dom x)) _ hpar (fun x h => h k)).
    congr (tCase _ _ _ _); apply: (All_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch_k /map_branch /= ?map_context_length ?length_map h.
  - by move=> pr c ihc k; rw ihc.
  - move=> m idx hm k; rw length_map !map_map; congr (tFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> m idx hm k; rw length_map !map_map; congr (tCoFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]] k.
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (subst s k x))
          (fun x => subst (map erase_dom s) k (erase_dom x)) _ h3 (fun x h => h k)).
Qed.

Lemma erase_dom_subst0 s t : erase_dom (subst0 s t) = subst0 (map erase_dom s) (erase_dom t).
Proof. exact: erase_dom_subst. Qed.

Lemma erase_dom_subst1 a t : erase_dom (t {0 := a}) = (erase_dom t) {0 := erase_dom a}.
Proof. exact: erase_dom_subst. Qed.

Lemma erase_dom_subst_instance u t :
  erase_dom (subst_instance u t) = subst_instance u (erase_dom t).
Proof.
  rw /subst_instance /=.
  elim/term_forall_list_ind: t => //=.
  - move=> ev l hl; rw !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (subst_instance_constr_aux u x))
          (fun x => subst_instance_constr_aux u (erase_dom x)) _ hl (fun x h => h)).
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na A ihA B ihB; rw ihB.
  - by move=> na d ihd A ihA b ihb; rw ihd ihA ihb.
  - by move=> g a ihg iha; rw ihg iha.
  - move=> ci [pars v ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    rw /map_predicate /map_branches /= hc hret !map_map.
    rw (All_map_ext _ (fun x => erase_dom (subst_instance_constr_aux u x))
          (fun x => subst_instance_constr_aux u (erase_dom x)) _ hpar (fun x h => h)).
    congr (tCase _ _ _ _); apply: (All_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch /= h.
  - by move=> pr c ihc; rw ihc.
  - move=> m idx hm; rw !map_map; congr (tFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> m idx hm; rw !map_map; congr (tCoFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /erase_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]].
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (subst_instance_constr_aux u x))
          (fun x => subst_instance_constr_aux u (erase_dom x)) _ h3 (fun x h => h)).
Qed.

(** ** Idempotence *)

Lemma erase_dom_idem t : erase_dom (erase_dom t) = erase_dom t.
Proof.
  elim/term_forall_list_ind: t => //=.
  - move=> ev l hl; rw map_map.
    by rw (All_map_ext _ (fun x => erase_dom (erase_dom x)) erase_dom _ hl (fun x h => h)).
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na A ihA B ihB; rw ihB.
  - by move=> na d ihd A ihA b ihb; rw ihd ihA ihb.
  - by move=> g a ihg iha; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    rw /map_predicate /map_branches /= hc hret !map_map.
    rw (All_map_ext _ (fun x => erase_dom (erase_dom x)) erase_dom _ hpar (fun x h => h)).
    congr (tCase _ _ _ _); apply: (All_map_ext _ _ _ _ hbrs) => -[bctx bbod] [h1 h2].
    by rw /map_branch /= h2.
  - by move=> pr c ihc; rw ihc.
  - move=> m idx hm; rw !map_map; congr (tFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /erase_def /= h1 h2.
  - move=> m idx hm; rw !map_map; congr (tCoFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /erase_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]].
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (erase_dom x)) erase_dom _ h3 (fun x h => h)).
Qed.

Lemma erased_erase_dom t : erased (erase_dom t).
Proof. exact: erase_dom_idem. Qed.

Lemma map_erase_dom_idem l : map erase_dom (map erase_dom l) = map erase_dom l.
Proof. rw map_map; apply: map_ext => x; exact: erase_dom_idem. Qed.

(** ** Contexts and the reducts of MetaRocq's reduction *)

Lemma erase_dom_ctx_length Γ : #|erase_dom_ctx Γ| = #|Γ|.
Proof. exact: map_context_length. Qed.

Lemma erase_dom_ctx_app Γ Δ : erase_dom_ctx (Γ ,,, Δ) = erase_dom_ctx Γ ,,, erase_dom_ctx Δ.
Proof. by rw /erase_dom_ctx /map_context /app_context map_app. Qed.

Lemma nth_error_erase_dom_ctx Γ i :
  nth_error (erase_dom_ctx Γ) i = option_map (map_decl erase_dom) (nth_error Γ i).
Proof. exact: nth_error_map. Qed.

Lemma context_assumptions_erase_dom_ctx Γ :
  context_assumptions (erase_dom_ctx Γ) = context_assumptions Γ.
Proof. rw /erase_dom_ctx /map_context; elim: Γ => //= d Γ ->; by case: (decl_body d). Qed.

Lemma erase_dom_ctx_cons d Γ : erase_dom_ctx (d :: Γ) = map_decl erase_dom d :: erase_dom_ctx Γ.
Proof. by []. Qed.

Lemma erase_dom_ctx_subst_context s k Γ :
  erase_dom_ctx (subst_context s k Γ) = subst_context (map erase_dom s) k (erase_dom_ctx Γ).
Proof.
  elim: Γ => [|d Γ ih] //.
  rw subst_context_snoc !erase_dom_ctx_cons subst_context_snoc ih erase_dom_ctx_length /subst_decl.
  rw !compose_map_decl; congr (_ :: _); apply: map_decl_ext => t; exact: erase_dom_subst.
Qed.

Lemma erase_dom_ctx_subst_instance u (Γ : context) :
  erase_dom_ctx (subst_instance u Γ) = subst_instance u (erase_dom_ctx Γ).
Proof.
  have h (Δ : context) : subst_instance u Δ = map (map_decl (subst_instance u)) Δ by [].
  rw /erase_dom_ctx /map_context !h !map_map; apply: map_ext => d.
  rw !compose_map_decl; apply: map_decl_ext => t; exact: erase_dom_subst_instance.
Qed.

Lemma erase_dom_inst_case_context pars u ctx :
  erase_dom_ctx (inst_case_context pars u ctx) =
  inst_case_context (map erase_dom pars) u (erase_dom_ctx ctx).
Proof.
  by rw /inst_case_context erase_dom_ctx_subst_context erase_dom_ctx_subst_instance map_rev.
Qed.

(** The erasure keeps the contexts of a match: the instantiated context
    of an erased match is erased only after instantiation. *)
Lemma erase_dom_inst_case_branch_context p br :
  erase_dom_ctx (inst_case_branch_context p br) =
  erase_dom_ctx (inst_case_branch_context (erase_dom_pred p) (erase_dom_br br)).
Proof.
  by rw /inst_case_branch_context !erase_dom_inst_case_context /= map_erase_dom_idem.
Qed.

Lemma erase_dom_extended_subst Γ n :
  map erase_dom (extended_subst Γ n) = extended_subst (erase_dom_ctx Γ) n.
Proof.
  elim: Γ n => [|d Γ ih] n; first by [].
  rw erase_dom_ctx_cons; case: d => na [b|] ty /=.
  - rw erase_dom_subst erase_dom_lift ih !extended_subst_length erase_dom_ctx_length.
    by rw context_assumptions_erase_dom_ctx.
  - by rw ih.
Qed.

Lemma erase_dom_expand_lets Γ t :
  erase_dom (expand_lets Γ t) = expand_lets (erase_dom_ctx Γ) (erase_dom t).
Proof.
  rw /expand_lets /expand_lets_k erase_dom_subst erase_dom_lift erase_dom_extended_subst.
  by rw context_assumptions_erase_dom_ctx erase_dom_ctx_length.
Qed.

(** The let-bodies of a branch context are erased after the reduction. *)
Lemma erase_dom_iota_red npar p args br :
  erase_dom (iota_red npar p args br) =
  erase_dom (iota_red npar (erase_dom_pred p) (map erase_dom args) (erase_dom_br br)).
Proof.
  rw /iota_red !erase_dom_subst !erase_dom_extended_subst erase_dom_inst_case_branch_context.
  rw !erase_dom_lift -(context_assumptions_erase_dom_ctx (inst_case_branch_context p br)).
  rw -(erase_dom_ctx_length (inst_case_branch_context p br)) erase_dom_inst_case_branch_context.
  rw context_assumptions_erase_dom_ctx erase_dom_ctx_length /= erase_dom_idem !map_rev !map_skipn.
  rw map_erase_dom_idem /inst_case_branch_context /inst_case_context /=.
  by rw !context_assumptions_subst_context !context_assumptions_subst_instance
    !subst_context_length !subst_instance_length.
Qed.

Lemma erase_dom_fix_subst mfix : map erase_dom (fix_subst mfix) = fix_subst (erase_dom_mfix mfix).
Proof. rw /fix_subst /erase_dom_mfix length_map; by elim: #|mfix| => //= n ->. Qed.

Lemma erase_dom_cofix_subst mfix :
  map erase_dom (cofix_subst mfix) = cofix_subst (erase_dom_mfix mfix).
Proof. rw /cofix_subst /erase_dom_mfix length_map; by elim: #|mfix| => //= n ->. Qed.

Lemma erase_dom_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (erase_dom_mfix mfix) idx = Some (narg, erase_dom fn).
Proof.
  rw /unfold_fix {2}/erase_dom_mfix nth_error_map; case: nth_error => [d|] //= [<- <-].
  by rw erase_dom_subst erase_dom_fix_subst.
Qed.

Lemma erase_dom_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  unfold_cofix (erase_dom_mfix mfix) idx = Some (narg, erase_dom fn).
Proof.
  rw /unfold_cofix {2}/erase_dom_mfix nth_error_map; case: nth_error => [d|] //= [<- <-].
  by rw erase_dom_subst erase_dom_cofix_subst.
Qed.

Lemma erase_dom_isConstruct_app t : isConstruct_app (erase_dom t) = isConstruct_app t.
Proof.
  rw /isConstruct_app; case E: (decompose_app t) => [hd l] /=.
  have hnapp := decompose_app_notApp _ _ _ E.
  rw (decompose_app_inv E) erase_dom_mkApps.
  case: hd E hnapp => //= *; rw decompose_app_mkApps //.
Qed.

Lemma erase_dom_is_constructor n args :
  is_constructor n (map erase_dom args) = is_constructor n args.
Proof.
  rw /is_constructor nth_error_map; case: nth_error => //= a.
  exact: erase_dom_isConstruct_app.
Qed.

(** ** Scoping, existential variables *)

Lemma on_free_vars_erase_dom P t : on_free_vars P t -> on_free_vars P (erase_dom t).
Proof.
  elim/term_forall_list_ind: t P => //=.
  - move=> ev l hl P h; exact: (All_forallb_map_impl _ _ _ _ _ hl (fun x h => h P) h).
  - by move=> na A ihA B ihB P /andP[hA hB]; rw ihA // ihB.
  - by move=> na A ihA B ihB P /andP[hA hB]; rw ihB.
  - by move=> na d ihd A ihA b ihb P /and3P[hd hA hb]; rw ihd // ihA // ihb.
  - by move=> g a ihg iha P /andP[hg ha]; rw ihg // iha.
  - move=> ci p [hpar [hctx hret]] c hc brs hbrs P /and5P[h1 h2 h3 h4 h5].
    rw /map_branches ?length_map ?map_context_length; apply/and5P; split.
    + exact: (All_forallb_map_impl _ _ _ _ _ hpar (fun x h => h P) h1).
    + exact: hret.
    + exact: h3.
    + exact: hc.
    + apply: (All_forallb_map_impl _ _ _ _ _ hbrs _ h5) => br [hb1 hb2] /andP[e1 e2] /=.
      rw e1 /=; exact: hb2.
  - move=> m n hm P; rw length_map; apply: (All_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> m n hm P; rw length_map; apply: (All_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> [? []] //= a [h1 [h2 h3]] P /andP[/andP[e1 e2] e3].
    by rw (All_forallb_map_impl _ _ _ _ _ h3 (fun x h => h P) e1) h2 // h1.
Qed.

Lemma is_open_term_erase_dom (Γ : context) t : is_open_term Γ t -> is_open_term Γ (erase_dom t).
Proof. exact: on_free_vars_erase_dom. Qed.

Lemma noevar_erase_dom t : noevar t -> noevar (erase_dom t).
Proof.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A ihA B ihB /andP[hA hB]; rw ihA // ihB.
  - by move=> na A ihA B ihB /andP[hA hB]; rw ihB.
  - by move=> na d ihd A ihA b ihb /andP[/andP[hd hA] hb]; rw ihd // ihA // ihb.
  - by move=> g a ihg iha /andP[hg ha]; rw ihg // iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    move=> /andP[/andP[/andP[/andP[hp hcx] hr] hcc] hb].
    rw /map_branches hret // hc // /= !andbT.
    rw (All_forallb_map_impl _ _ _ _ _ hpar (fun x h => h) hp).
    rw hcx /=.
    apply: (All_forallb_map_impl _ _ _ _ _ hbrs _ hb) => br [h1 h2] /andP[e1 e2] /=.
    by rw (h2 e2) e1.
  - move=> m n hm; apply: (All_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> m n hm; apply: (All_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> [? []] //= a [h1 [h2 h3]] /andP[/andP[e1 e2] e3].
    by rw h1 // h2 // (All_forallb_map_impl _ _ _ _ _ h3 (fun x h => h) e3).
Qed.

(** The two erasures commute ([eta_dom] and [evar_hole] are both closed
    variables). *)
Lemma erase_dom_erase_evars t : erase_dom (erase_evars t) = erase_evars (erase_dom t).
Proof.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na A ihA B ihB; rw ihB.
  - by move=> na d ihd A ihA b ihb; rw ihd ihA ihb.
  - by move=> g a ihg iha; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    rw /map_predicate /map_branches /= hc hret !map_map.
    rw (All_map_ext _ (fun x => erase_dom (erase_evars x)) (fun x => erase_evars (erase_dom x)) _
          hpar (fun x h => h)).
    congr (tCase _ _ _ _); apply: (All_map_ext _ _ _ _ hbrs) => -[bctx bbod] [h1 h2].
    by rw /map_branch /= h2.
  - by move=> pr c ihc; rw ihc.
  - move=> m idx hm; rw !map_map; congr (tFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /erase_def /map_def /= h1 h2.
  - move=> m idx hm; rw !map_map; congr (tCoFix _ _).
    apply: (All_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /erase_def /map_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]].
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (All_map_ext _ (fun x => erase_dom (erase_evars x)) (fun x => erase_evars (erase_dom x)) _
          h3 (fun x h => h)).
Qed.

(** ** Parallel eta *)

Lemma peta_refl t : peta t t.
Proof.
  elim/term_forall_list_ind: t => /=; try by constructor.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs.
    apply: peta_case => //.
    + by elim: hpar => *; constructor.
    + by elim: hbrs => // br brs' [_ h] _ ih; constructor.
  - move=> m n h; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> m n h; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> [? []] /= x h; constructor; try by constructor.
    move: h => [h1 [h2 h3]]; constructor => //.
    by elim: h3 => *; constructor.
Qed.

(** The array model of a primitive array. *)
Definition get_arr (t : term) : option (array_model term) :=
  match t with
  | tPrim (existT _ (primArrayModel a)) => Some a
  | _ => None
  end.

(** ** Induction on [peta] with hypotheses on the nested lists *)

Section Ind.
Context (P : term -> term -> Type).
Let P' t u := (peta t u × P t u)%type.
Hypothesis Heta : forall na A t t', P' t t' ->
  P (tLambda na A (tApp (lift0 1 t) (tRel 0))) t'.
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

Lemma peta_rect_all t u : peta t u -> P t u.
Proof.
  move: t u; fix aux 3 => t u [].
  - by move=> na A t0 t' h; apply: Heta; split => //; exact: aux.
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

Lemma onPrims_map_peta (P : term -> term -> Type) g h p p' :
  onPrims P eq p p' -> (forall x y, P x y -> peta (g x) (h y)) ->
  onPrims peta eq (map_prim g p) (map_prim h p').
Proof.
  case=> [i|f|s|a a' hu hd ht hv] hgh /=; constructor => //=; try exact: hgh.
  all: try by rw hu.
  all: exact: All2_map_both hv hgh.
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
    + by apply: (All2_map_both _ _ _ _ _ _ hp) => x y [].
    + by apply: (All2_map_both _ _ _ _ _ _ hb) => x y [e [_ h]]; split => //=; rw e.
  - by move=> p c c' [_ h]; constructor.
  - move=> mfix mfix' idx a; constructor; apply: (All2_map_both _ _ _ _ _ _ a).
    by move=> x y [[_ h1] [[_ h2] [e1 e2]]]; rw /erase_def /=; split; [|split].
  - move=> mfix mfix' idx a; constructor; apply: (All2_map_both _ _ _ _ _ _ a).
    by move=> x y [[_ h1] [[_ h2] [e1 e2]]]; rw /erase_def /=; split; [|split].
  - by move=> p p' h; constructor; apply: (onPrims_map_peta _ _ _ _ _ h) => x y [].
Qed.

(** ** Parallel eta keeps erased terms erased *)

Lemma peta_tVar_inv i u : peta (tVar i) u -> u = tVar i.
Proof. by move=> h; inversion h. Qed.

Lemma peta_erased t u : peta t u -> erased t -> erased u.
Proof.
  rw /erased; elim/peta_rect_all => {t u} /=; try done.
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

(** ** The erased system depends on the let-bodies of the context only *)

Section Ctx.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma xe1_pres_let_bodies (Σ : global_env_ext) Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> xe1 Σ Γ t u -> xe1 Σ Γ' t u.
Proof.
  move=> hp; case=> {t u} [t u h|t u h].
  - apply: xe1_red; exact: (context_pres_let_bodies_red1x (R := rew_rules_plus R) Σ Γ Γ' t u hp h).
  - exact: xe1_eta.
Qed.

Lemma xes_pres_let_bodies (Σ : global_env_ext) Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> xes Σ Γ t u -> xes Σ Γ' t u.
Proof.
  move=> hp; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; exact: xe1_pres_let_bodies hp h.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

End Ctx.
