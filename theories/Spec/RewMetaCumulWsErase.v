(** * Erasure of the existential variables

    [erase_evars t] replaces every [tEvar] of [t] (including those of the
    contexts of a [tCase]) by a fixed closed term without existential
    variable, [evar_hole]. It is the identity on terms without [tEvar]
    ([erase_evars_noevar]) and its results have none ([noevar_erase_evars]).
    Since [evar_hole] is closed and has no universe, the erasure commutes
    with lifting, substitution and universe instantiation, hence with
    every reduct that MetaRocq's reduction builds ([iota_red],
    [unfold_fix], [unfold_cofix], ...). RewMetaCumulWs.v uses it to map a
    derivation of the extended conversion between terms without [tEvar]
    to one whose intermediate terms have none either. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICCases PCUICSigmaCalculus.
From VMC.Spec Require Import RewRules RewEvar.
Import ListNotations.

Set Default Goal Selector "!".

(** [evar_hole] and [erase_evars] are defined in RewRules.v, since the
    rule condition [rr_erase] mentions them. *)

Definition erase_ctx (Γ : context) : context := map_context erase_evars Γ.
Definition erase_pred (p : predicate term) : predicate term :=
  map_predicate id erase_evars erase_evars (map_context erase_evars) p.
Definition erase_brs (brs : list (branch term)) : list (branch term) :=
  map_branches erase_evars (map_context erase_evars) brs.
Definition erase_br (br : branch term) : branch term :=
  map_branch erase_evars (map_context erase_evars) br.
Definition erase_mfix (mfix : mfixpoint term) : mfixpoint term :=
  map (map_def erase_evars erase_evars) mfix.

(** ** Helpers on lists and contexts *)

Lemma ee_forallb_map {A B} (P : A -> Type) (f : A -> B) (q : B -> bool) l :
  All P l -> (forall x, P x -> q (f x)) -> forallb q (map f l).
Proof. by move=> h hf; elim: h => //= x l' hx _ ->; rw (hf _ hx). Qed.

Lemma ee_forallb_map_impl {A B} (P : A -> Type) (f : A -> B) (p : A -> bool) (q : B -> bool) l :
  All P l -> (forall x, P x -> p x -> q (f x)) -> forallb p l -> forallb q (map f l).
Proof.
  move=> h hf; elim: h => //= x l' hx _ ih /andP[h1 h2].
  by rw (hf _ hx h1) ih.
Qed.

Lemma ee_map_id {A} (P : A -> Type) (f : A -> A) (p : A -> bool) l :
  All P l -> (forall x, P x -> p x -> f x = x) -> forallb p l -> map f l = l.
Proof.
  move=> h hf; elim: h => //= x l' hx _ ih /andP[h1 h2].
  by rw (hf _ hx h1) ih.
Qed.

Lemma ee_map_ext {A B} (P : A -> Type) (f g : A -> B) l :
  All P l -> (forall x, P x -> f x = g x) -> map f l = map g l.
Proof. by move=> h hf; elim: h => //= x l' hx _ ->; rw (hf _ hx). Qed.

Lemma ee_test_decl_map (P : term -> Type) (f : term -> term) (p q : term -> bool) d :
  ondecl P d -> (forall t, P t -> p t -> q (f t)) -> test_decl p d -> test_decl q (map_decl f d).
Proof.
  case: d => na [b|] ty [/= hb ht] hf; rw /test_decl /=.
  - by move=> /andP[e1 e2]; rw (hf _ hb e1) (hf _ ht e2).
  - exact: hf.
Qed.

Lemma ee_test_context_map (P : term -> Type) (f : term -> term) (p q : term -> bool) Γ :
  onctx P Γ -> (forall t, P t -> p t -> q (f t)) -> test_context p Γ ->
  test_context q (map_context f Γ).
Proof.
  rw /map_context => h hf; elim: h => //= d Γ' hd _ ih /andP[h1 h2].
  by rw ih // (ee_test_decl_map _ _ _ _ _ hd hf h2).
Qed.

Lemma ee_test_context_xpredT (Γ : context) : test_context xpredT Γ.
Proof. by elim: Γ => //= d Γ ->; rw /test_decl; case: (decl_body d). Qed.

Lemma ee_test_context_k_map (P : term -> Type) (f : term -> term) (p : nat -> term -> bool) n Γ :
  onctx P Γ -> (forall k t, P t -> p k t -> p k (f t)) -> test_context_k p n Γ ->
  test_context_k p n (map_context f Γ).
Proof.
  rw /map_context => h hf; elim: h => //= d Γ' hd _ ih /andP[h1 h2].
  rw length_map ih //; exact: (ee_test_decl_map _ _ _ _ _ hd (hf _) h2).
Qed.

Lemma ee_map_context_id (P : term -> Type) (f : term -> term) (p : term -> bool) Γ :
  onctx P Γ -> (forall t, P t -> p t -> f t = t) -> test_context p Γ -> map_context f Γ = Γ.
Proof.
  rw /map_context => h hf; elim: h => //= d Γ' hd _ ih /andP[h1 h2]; rw ih //.
  congr (_ :: _); move: hd h2; case: d => na [b|] ty [/= hb ht]; rw /test_decl /map_decl /=.
  - by move=> /andP[e1 e2]; rw (hf _ hb e1) (hf _ ht e2).
  - by move=> e; rw (hf _ ht e).
Qed.

(** ** Results without existential variables; identity on such terms *)

Lemma noevar_erase_evars t : noevar (erase_evars t).
Proof.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A -> B ->.
  - by move=> na A -> B ->.
  - by move=> na d -> A -> b ->.
  - by move=> g a -> ->.
  - move=> ci p [hpar [hctx hret]] c hc brs hbrs.
    rw /map_branches hret hc /= !andbT; apply/andP; split; first (apply/andP; split).
    + exact: (ee_forallb_map _ _ _ _ hpar (fun x h => h)).
    + exact: (ee_test_context_map _ _ _ _ _ hctx (fun x h _ => h) (ee_test_context_xpredT _)).
    + apply: (ee_forallb_map _ _ _ _ hbrs) => br [h1 h2] /=; rw h2 andbT.
      exact: (ee_test_context_map _ _ _ _ _ h1 (fun x h _ => h) (ee_test_context_xpredT _)).
  - move=> m n hm; apply: (ee_forallb_map _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= h1 h2.
  - move=> m n hm; apply: (ee_forallb_map _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]]; rw h1 h2 /=.
    exact: (ee_forallb_map _ _ _ _ h3 (fun x h => h)).
Qed.

Lemma erase_evars_noevar t : noevar t -> erase_evars t = t.
Proof.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A ihA B ihB /andP[hA hB]; rw ihA // ihB.
  - by move=> na A ihA B ihB /andP[hA hB]; rw ihA // ihB.
  - by move=> na d ihd A ihA b ihb /andP[/andP[hd hA] hb]; rw ihd // ihA // ihb.
  - by move=> g a ihg iha /andP[hg ha]; rw ihg // iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    move=> /andP[/andP[/andP[/andP[hp hcx] hr] hcc] hb].
    rw /map_predicate /map_branches /= hc // hret //.
    rw (ee_map_id _ _ _ _ hpar (fun x h => h) hp).
    rw (ee_map_context_id _ _ _ _ hctx (fun x h => h) hcx).
    rw (ee_map_id _ _ _ _ hbrs _ hb) // => -[bctx bbod] [h1 h2] /andP[e1 e2] /=.
    by rw /map_branch /= (h2 e2) (ee_map_context_id _ _ _ _ h1 (fun x h => h) e1).
  - by move=> pr c ihc hc; rw ihc.
  - move=> m n hm h; congr (tFix _ _); apply: (ee_map_id _ _ _ _ hm _ h) => -[na ty bo ra] [h1 h2].
    by rw /test_def /map_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> m n hm h; congr (tCoFix _ _); apply: (ee_map_id _ _ _ _ hm _ h) => -[na ty bo ra] [h1 h2].
    by rw /test_def /map_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> [? []] //= a [h1 [h2 h3]] /andP[/andP[e1 e2] e3].
    rw /mapu_array_model /= h1 // h2 // (ee_map_id _ _ _ _ h3 (fun x h => h) e3).
    by case: a {h1 h2 h3 e1 e2 e3}.
Qed.

Lemma noevar_ctx_erase_ctx Γ : noevar_ctx (erase_ctx Γ).
Proof.
  rw /noevar_ctx /erase_ctx /map_context; elim: Γ => //= d Γ ->.
  rw /test_decl /=; case: (decl_body d) => [b|] /=; by rw !noevar_erase_evars.
Qed.

Lemma erase_ctx_noevar Γ : noevar_ctx Γ -> erase_ctx Γ = Γ.
Proof.
  rw /noevar_ctx /erase_ctx /map_context; elim: Γ => //= d Γ ih /andP[h1 h2].
  rw ih //; congr (_ :: _); move: h2; case: d => na [b|] ty; rw /test_decl /map_decl /=.
  - by move=> /andP[e1 e2]; rw (erase_evars_noevar _ e1) (erase_evars_noevar _ e2).
  - by move=> e; rw (erase_evars_noevar _ e).
Qed.

(** ** Contexts *)

Lemma erase_ctx_length Γ : #|erase_ctx Γ| = #|Γ|.
Proof. exact: map_context_length. Qed.
Lemma erase_ctx_app Γ Δ : erase_ctx (Γ ,,, Δ) = erase_ctx Γ ,,, erase_ctx Δ.
Proof. by rw /erase_ctx /map_context /app_context map_app. Qed.
Lemma erase_ctx_snoc Γ d : erase_ctx (Γ ,, d) = erase_ctx Γ ,, map_decl erase_evars d.
Proof. by []. Qed.
Lemma nth_error_erase_ctx Γ i :
  nth_error (erase_ctx Γ) i = option_map (map_decl erase_evars) (nth_error Γ i).
Proof. exact: nth_error_map. Qed.
Lemma context_assumptions_erase_ctx Γ : context_assumptions (erase_ctx Γ) = context_assumptions Γ.
Proof.
  rw /erase_ctx /map_context; elim: Γ => //= d Γ ->; by case: (decl_body d).
Qed.
Lemma erase_eq_context_upto_names Γ Δ :
  eq_context_upto_names Γ Δ -> eq_context_upto_names (erase_ctx Γ) (erase_ctx Δ).
Proof.
  rw /erase_ctx /map_context; elim=> [|d d' Γ' Δ' hd _ ih] /=; constructor => //.
  case: hd => [na na' T e|na na' b T e].
  - exact: (@compare_vass _ _ (erase_evars T) e).
  - exact: (@compare_vdef _ _ (erase_evars b) (erase_evars T) e).
Qed.

(** ** Scoping *)

Lemma on_free_vars_erase_evars P t : on_free_vars P t -> on_free_vars P (erase_evars t).
Proof.
  elim/term_forall_list_ind: t P => //=.
  - by move=> na A ihA B ihB P /andP[hA hB]; rw ihA // ihB.
  - by move=> na A ihA B ihB P /andP[hA hB]; rw ihA // ihB.
  - by move=> na d ihd A ihA b ihb P /and3P[hd hA hb]; rw ihd // ihA // ihb.
  - by move=> g a ihg iha P /andP[hg ha]; rw ihg // iha.
  - move=> ci p [hpar [hctx hret]] c hc brs hbrs P /and5P[h1 h2 h3 h4 h5].
    rw /map_branches ?length_map ?map_context_length; apply/and5P; split.
    + exact: (ee_forallb_map_impl _ _ _ _ _ hpar (fun x h => h P) h1).
    + exact: hret.
    + exact: (ee_test_context_k_map _ _ _ _ _ hctx (fun k t h => h _) h3).
    + exact: hc.
    + apply: (ee_forallb_map_impl _ _ _ _ _ hbrs _ h5) => br [hb1 hb2] /andP[e1 e2] /=.
      rw ?map_context_length ?length_map (ee_test_context_k_map _ _ _ _ _ hb1 (fun k t h => h _) e1) /=.
      exact: hb2.
  - move=> m n hm P; rw length_map; apply: (ee_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> m n hm P; rw length_map; apply: (ee_forallb_map_impl _ _ _ _ _ hm) => d [h1 h2].
    by rw /test_def /= => /andP[e1 e2]; rw h1 // h2.
  - move=> [? []] //= a [h1 [h2 h3]] P /andP[/andP[e1 e2] e3].
    by rw (ee_forallb_map_impl _ _ _ _ _ h3 (fun x h => h P) e1) h2 // h1.
Qed.

Lemma on_free_vars_decl_erase P d :
  on_free_vars_decl P d -> on_free_vars_decl P (map_decl erase_evars d).
Proof.
  rw /on_free_vars_decl /test_decl /=; case: (decl_body d) => [b|] /=.
  - by move=> /andP[h1 h2]; apply/andP; split; apply: on_free_vars_erase_evars.
  - exact: on_free_vars_erase_evars.
Qed.

Lemma on_free_vars_ctx_erase_ctx P Γ : on_free_vars_ctx P Γ -> on_free_vars_ctx P (erase_ctx Γ).
Proof.
  rw /on_free_vars_ctx /erase_ctx /map_context -map_rev.
  move: 0 (List.rev Γ) => n l; elim: l n => //= d l ih n /andP[h1 h2].
  by rw (on_free_vars_decl_erase _ _ h1) ih.
Qed.

(** ** Commutations *)

Lemma erase_evars_mkApps f l : erase_evars (mkApps f l) = mkApps (erase_evars f) (map erase_evars l).
Proof. by elim: l f => //= a l ih f; rw ih. Qed.

Lemma erase_evars_lift n k t : erase_evars (lift n k t) = lift n k (erase_evars t).
Proof.
  elim/term_forall_list_ind: t k => //=.
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na d ihd A ihA b ihb k; rw ihd ihA ihb.
  - by move=> g a ihg iha k; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs k.
    rw /map_predicate_k /map_predicate /map_branches /= hc ?map_context_length ?length_map hret !map_map.
    rw (ee_map_ext _ (fun x => erase_evars (lift n k x)) (fun x => lift n k (erase_evars x)) _
          hpar (fun x h => h k)).
    congr (tCase _ _ _ _); apply: (ee_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch_k /map_branch /= ?map_context_length ?length_map h.
  - by move=> pr c ihc k; rw ihc.
  - move=> m idx hm k; rw length_map !map_map; congr (tFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> m idx hm k; rw length_map !map_map; congr (tCoFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]] k.
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (ee_map_ext _ (fun x => erase_evars (lift n k x)) (fun x => lift n k (erase_evars x)) _
          h3 (fun x h => h k)).
Qed.

Lemma erase_evars_subst s k t :
  erase_evars (subst s k t) = subst (map erase_evars s) k (erase_evars t).
Proof.
  elim/term_forall_list_ind: t k => //=.
  - move=> m k; case: (_ <=? _) => //; rw nth_error_map length_map.
    case: nth_error => [b|] //=; exact: erase_evars_lift.
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na A ihA B ihB k; rw ihA ihB.
  - by move=> na d ihd A ihA b ihb k; rw ihd ihA ihb.
  - by move=> g a ihg iha k; rw ihg iha.
  - move=> ci [pars u ctx ret] /= [hpar [hctx hret]] c hc brs hbrs k.
    rw /map_predicate_k /map_predicate /map_branches /= hc ?map_context_length ?length_map hret !map_map.
    rw (ee_map_ext _ (fun x => erase_evars (subst s k x))
          (fun x => subst (map erase_evars s) k (erase_evars x)) _ hpar (fun x h => h k)).
    congr (tCase _ _ _ _); apply: (ee_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch_k /map_branch /= ?map_context_length ?length_map h.
  - by move=> pr c ihc k; rw ihc.
  - move=> m idx hm k; rw length_map !map_map; congr (tFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> m idx hm k; rw length_map !map_map; congr (tCoFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]] k.
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (ee_map_ext _ (fun x => erase_evars (subst s k x))
          (fun x => subst (map erase_evars s) k (erase_evars x)) _ h3 (fun x h => h k)).
Qed.

Lemma erase_evars_subst_instance u t :
  erase_evars (subst_instance u t) = subst_instance u (erase_evars t).
Proof.
  rw /subst_instance /=.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na d ihd A ihA b ihb; rw ihd ihA ihb.
  - by move=> g a ihg iha; rw ihg iha.
  - move=> ci [pars v ctx ret] /= [hpar [hctx hret]] c hc brs hbrs.
    rw /map_predicate /map_branches /= hc hret !map_map.
    rw (ee_map_ext _ (fun x => erase_evars (subst_instance_constr_aux u x))
          (fun x => subst_instance_constr_aux u (erase_evars x)) _ hpar (fun x h => h)).
    congr (tCase _ _ _ _); apply: (ee_map_ext _ _ _ _ hbrs) => -[bctx bbod] [_ h].
    by rw /map_branch /= h.
  - by move=> pr c ihc; rw ihc.
  - move=> m idx hm; rw !map_map; congr (tFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> m idx hm; rw !map_map; congr (tCoFix _ _).
    apply: (ee_map_ext _ _ _ _ hm) => -[na ty bo ra] [h1 h2].
    by rw /map_def /= h1 h2.
  - move=> [? []] //= a [h1 [h2 h3]].
    rw /mapu_array_model /= h1 h2 !map_map.
    by rw (ee_map_ext _ (fun x => erase_evars (subst_instance_constr_aux u x))
          (fun x => subst_instance_constr_aux u (erase_evars x)) _ h3 (fun x h => h)).
Qed.

Lemma erase_ctx_cons d Γ : erase_ctx (d :: Γ) = map_decl erase_evars d :: erase_ctx Γ.
Proof. by []. Qed.

Lemma erase_ctx_subst_context s k Γ :
  erase_ctx (subst_context s k Γ) = subst_context (map erase_evars s) k (erase_ctx Γ).
Proof.
  elim: Γ => [|d Γ ih] //.
  rw subst_context_snoc !erase_ctx_cons subst_context_snoc ih erase_ctx_length /subst_decl.
  rw !compose_map_decl; congr (_ :: _); apply: map_decl_ext => t; exact: erase_evars_subst.
Qed.

Lemma erase_ctx_subst_instance u (Γ : context) :
  erase_ctx (subst_instance u Γ) = subst_instance u (erase_ctx Γ).
Proof.
  have h (Δ : context) : subst_instance u Δ = map (map_decl (subst_instance u)) Δ by [].
  rw /erase_ctx /map_context !h !map_map; apply: map_ext => d.
  rw !compose_map_decl; apply: map_decl_ext => t; exact: erase_evars_subst_instance.
Qed.

Lemma erase_inst_case_context pars u ctx :
  erase_ctx (inst_case_context pars u ctx) =
  inst_case_context (map erase_evars pars) u (erase_ctx ctx).
Proof. by rw /inst_case_context erase_ctx_subst_context erase_ctx_subst_instance map_rev. Qed.

Lemma erase_inst_case_predicate_context p :
  erase_ctx (inst_case_predicate_context p) = inst_case_predicate_context (erase_pred p).
Proof. rw /inst_case_predicate_context; exact: erase_inst_case_context. Qed.

Lemma erase_inst_case_branch_context p br :
  erase_ctx (inst_case_branch_context p br) =
  inst_case_branch_context (erase_pred p) (erase_br br).
Proof. rw /inst_case_branch_context; exact: erase_inst_case_context. Qed.

Lemma erase_extended_subst Γ n :
  map erase_evars (extended_subst Γ n) = extended_subst (erase_ctx Γ) n.
Proof.
  elim: Γ n => [|d Γ ih] n; first by [].
  rw erase_ctx_cons; case: d => na [b|] ty /=.
  - rw erase_evars_subst erase_evars_lift ih !extended_subst_length erase_ctx_length.
    by rw context_assumptions_erase_ctx.
  - by rw ih.
Qed.

Lemma erase_expand_lets Γ t :
  erase_evars (expand_lets Γ t) = expand_lets (erase_ctx Γ) (erase_evars t).
Proof.
  rw /expand_lets /expand_lets_k erase_evars_subst erase_evars_lift erase_extended_subst.
  by rw context_assumptions_erase_ctx erase_ctx_length.
Qed.

Lemma erase_iota_red npar p args br :
  erase_evars (iota_red npar p args br) =
  iota_red npar (erase_pred p) (map erase_evars args) (erase_br br).
Proof.
  rw /iota_red erase_evars_subst erase_expand_lets erase_inst_case_branch_context.
  by rw map_rev map_skipn.
Qed.

Lemma erase_fix_context mfix : erase_ctx (fix_context mfix) = fix_context (erase_mfix mfix).
Proof.
  rw /fix_context /erase_ctx /map_context map_rev /erase_mfix /mapi; congr (List.rev _).
  suff h n : map (map_decl erase_evars)
      (mapi_rec (fun i d => vass (dname d) (lift i 0 (dtype d))) mfix n) =
    mapi_rec (fun i d => vass (dname d) (lift i 0 (dtype d)))
      (map (map_def erase_evars erase_evars) mfix) n by exact: h.
  elim: mfix n => //= d m ih n; rw ih; congr (_ :: _).
  by rw /map_decl /= erase_evars_lift.
Qed.

Lemma erase_fix_subst mfix : map erase_evars (fix_subst mfix) = fix_subst (erase_mfix mfix).
Proof. rw /fix_subst /erase_mfix length_map; by elim: #|mfix| => //= n ->. Qed.

Lemma erase_cofix_subst mfix : map erase_evars (cofix_subst mfix) = cofix_subst (erase_mfix mfix).
Proof. rw /cofix_subst /erase_mfix length_map; by elim: #|mfix| => //= n ->. Qed.

Lemma erase_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (erase_mfix mfix) idx = Some (narg, erase_evars fn).
Proof.
  rw /unfold_fix {2}/erase_mfix nth_error_map; case: nth_error => [d|] //= [<- <-].
  by rw erase_evars_subst erase_fix_subst.
Qed.

Lemma erase_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  unfold_cofix (erase_mfix mfix) idx = Some (narg, erase_evars fn).
Proof.
  rw /unfold_cofix {2}/erase_mfix nth_error_map; case: nth_error => [d|] //= [<- <-].
  by rw erase_evars_subst erase_cofix_subst.
Qed.

Lemma erase_isConstruct_app t : isConstruct_app t -> isConstruct_app (erase_evars t).
Proof.
  rw /isConstruct_app; case E: (decompose_app t) => [hd l] /=.
  rw (decompose_app_inv E) erase_evars_mkApps.
  by case: hd E => //= i k u _ _; rw decompose_app_mkApps.
Qed.

Lemma erase_is_constructor n args :
  is_constructor n args -> is_constructor n (map erase_evars args).
Proof.
  rw /is_constructor nth_error_map; case: nth_error => //= a.
  exact: erase_isConstruct_app.
Qed.

(** The condition [RewRules.rew_rules_erase] holds when no side of a
    rule has an existential variable. *)
Lemma rew_rules_erase_noevar `{R : rew_rules} :
  (forall Σ t u, rew_step Σ t u -> noevar t) -> (forall Σ t u, rew_step Σ t u -> noevar u) ->
  rew_rules_erase.
Proof.
move=> h1 h2 Σ t u h.
by rw (erase_evars_noevar t (h1 _ _ _ h)) (erase_evars_noevar u (h2 _ _ _ h)).
Qed.
