(** * Terms without existential variables are stable under reduction

    [RewRules.noevar] is kept by MetaRocq's reduction in a context and an
    environment without existential variables ([red1_noevar],
    [red_noevar]); RewPar.v adds parallel rule steps
    ([RewPar.prew_noevar], from [rr_noevar]). Confluence of the extended reduction is stated on such
    terms (RewConfluence.v). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICInduction PCUICCases
     PCUICSigmaCalculus PCUICRenameDef PCUICInstDef PCUICUnivSubst PCUICOnOne.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules.
Import ListNotations.

Set Default Goal Selector "!".

Section Evar.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** Syntactic lemmas *)

Lemma noevar_mkApps f l : noevar (mkApps f l) = noevar f && forallb noevar l.
Proof.
  elim: l f => [|a l ih] f /=; first by rw andbT.
  by rw ih /= andbA.
Qed.

Lemma noevar_mkApps_head f l : noevar (mkApps f l) -> noevar f.
Proof. by rw noevar_mkApps => /andP[]. Qed.

Lemma noevar_rename f t : noevar (rename f t) = noevar t.
Proof.
  elim/term_forall_list_ind: t f => //=.
  - by move=> na A ihA B ihB f; rw ihA ihB.
  - by move=> na A ihA B ihB f; rw ihA ihB.
  - by move=> na d ihd A ihA b ihb f; rw ihd ihA ihb.
  - by move=> g a ihg iha f; rw ihg iha.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs f.
    rw hret hc forallb_map.
    have -> : forallb (fun x => noevar (rename f x)) (pparams p) = forallb noevar (pparams p).
    { by elim: hpar => //= x l hx _ ih; rw hx ih. }
    congr (_ && _).
    rw forallb_map /=.
    by elim: hbrs => //= br l [_ hb] _ ih; rw hb ih.
  - move=> m n hm f; rw forallb_map; move: (shiftn _ f) => g.
    by elim: hm => //= d l [h1 h2] _ ih; rw /test_def /= h1 h2 ih.
  - move=> m n hm f; rw forallb_map; move: (shiftn _ f) => g.
    by elim: hm => //= d l [h1 h2] _ ih; rw /test_def /= h1 h2 ih.
  - move=> [? []] //= a [h1 [h2 h3]] f.
    rw h1 h2 forallb_map; congr (_ && _).
    by elim: h3 => //= x l hx _ ih; rw hx ih.
Qed.

Lemma noevar_lift n k t : noevar (lift n k t) = noevar t.
Proof. by rw lift_rename noevar_rename. Qed.

Lemma forallb_nth_error_some {A} (p : A -> bool) l i x :
  forallb p l -> nth_error l i = Some x -> p x.
Proof.
  elim: l i => [|y l ih] [|i] //= /andP[hy hl]; [by case=> <-|exact: ih].
Qed.

Lemma noevar_subst s k t : forallb noevar s -> noevar t -> noevar (subst s k t).
Proof.
  move=> hs; elim/term_forall_list_ind: t k => //=.
  - move=> n k _; case: (_ <=? _) => //; case E: nth_error => [b|] //.
    rw noevar_lift; exact: forallb_nth_error_some hs E.
  - by move=> na A ihA B ihB k /andP[hA hB]; rw ihA // ihB.
  - by move=> na A ihA B ihB k /andP[hA hB]; rw ihA // ihB.
  - by move=> na d ihd A ihA b ihb k /andP[/andP[hd hA] hb]; rw ihd // ihA // ihb.
  - by move=> g a ihg iha k /andP[hg ha]; rw ihg // iha.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs k /andP[/andP[/andP[/andP[hp hctx] hr] hcc] hb].
    rw hctx hret // hc // !andbT /= forallb_map; apply/andP; split.
    + by elim: hpar hp => //= x l hx _ ih /andP[h1 h2]; rw hx // ih.
    + rw forallb_map; move: hb; elim: hbrs => //= br l [_ ihb] _ ih /andP[/andP[h1 h2] h3].
      by rw h1 ihb // ih.
  - move=> m n hm k; rw forallb_map; move: (#|m| + k) => j.
    by elim: hm => //= d l [h1 h2] _ ih /andP[/andP[e1 e2] e3]; rw /test_def /= h1 // h2 // ih.
  - move=> m n hm k; rw forallb_map; move: (#|m| + k) => j.
    by elim: hm => //= d l [h1 h2] _ ih /andP[/andP[e1 e2] e3]; rw /test_def /= h1 // h2 // ih.
  - move=> [? []] //= a [h1 [h2 h3]] k /andP[/andP[e1 e2] e3].
    rw h1 // h2 // forallb_map /=.
    by elim: h3 e3 => //= x l hx _ ih /andP[f1 f2]; rw hx // ih.
Qed.

Lemma noevar_subst_instance u t : noevar (subst_instance u t) = noevar t.
Proof.
  rw /subst_instance /=.
  elim/term_forall_list_ind: t => //=.
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na A ihA B ihB; rw ihA ihB.
  - by move=> na d ihd A ihA b ihb; rw ihd ihA ihb.
  - by move=> g a ihg iha; rw ihg iha.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs.
    rw hret hc forallb_map; congr (_ && _ && _ && _ && _).
    + by elim: hpar => //= x l hx _ ih; rw hx ih.
    + rw forallb_map; by elim: hbrs => //= br l [_ hb] _ ih; rw hb ih.
  - move=> m n hm; rw forallb_map.
    by elim: hm => //= d l [h1 h2] _ ih; rw /test_def /= h1 h2 ih.
  - move=> m n hm; rw forallb_map.
    by elim: hm => //= d l [h1 h2] _ ih; rw /test_def /= h1 h2 ih.
  - move=> [? []] //= a [h1 [h2 h3]].
    rw h1 h2 forallb_map; congr (_ && _).
    by elim: h3 => //= x l hx _ ih; rw hx ih.
Qed.

(** ** Contexts *)

Lemma noevar_ctx_snoc Γ d :
  noevar_ctx (Γ ,, d) = noevar_ctx Γ && test_decl noevar d.
Proof. by []. Qed.

Lemma noevar_ctx_app Γ Δ : noevar_ctx (Γ ,,, Δ) = noevar_ctx Γ && noevar_ctx Δ.
Proof. exact: test_context_app. Qed.

Lemma noevar_ctx_nth Γ i body :
  noevar_ctx Γ -> option_map decl_body (nth_error Γ i) = Some (Some body) -> noevar body.
Proof.
  elim: Γ i => [|d Γ ih] [|i] //= /andP[hΓ hd].
  - by case=> e; move: hd; rw /test_decl e /= => /andP[].
  - exact: ih.
Qed.

Lemma noevar_subst_context s k Γ :
  forallb noevar s -> noevar_ctx Γ -> noevar_ctx (subst_context s k Γ).
Proof.
  move=> hs; elim: Γ => [|d Γ ih] //=.
  rw subst_context_snoc noevar_ctx_snoc => /andP[hΓ hd].
  rw ih //=; move: hd; rw /test_decl /=; case: (decl_body d) => [b|] /=.
  - by move=> /andP[h1 h2]; rw !noevar_subst.
  - by move=> h; rw noevar_subst.
Qed.

Lemma noevar_ctx_subst_instance u Γ :
  noevar_ctx (subst_instance u Γ) = noevar_ctx Γ.
Proof.
  elim: Γ => [|d Γ ih] //=; rw ih; congr (_ && _).
  rw /test_decl /=; case: (decl_body d) => [b|] /=; by rw !noevar_subst_instance.
Qed.

Lemma noevar_inst_case_context pars u ctx :
  forallb noevar pars -> noevar_ctx ctx -> noevar_ctx (inst_case_context pars u ctx).
Proof.
  move=> hp hc; apply: noevar_subst_context; first by rw forallb_rev.
  by rw noevar_ctx_subst_instance.
Qed.

Lemma noevar_extended_subst Γ n : noevar_ctx Γ -> forallb noevar (extended_subst Γ n).
Proof.
  elim: Γ n => [|d Γ ih] n //= /andP[hΓ hd].
  case E: (decl_body d) => [b|] /=.
  - rw ih // andbT; apply: noevar_subst; first exact: ih.
    rw noevar_lift; by move: hd; rw /test_decl E /= => /andP[].
  - exact: ih.
Qed.

Lemma noevar_expand_lets Γ t : noevar_ctx Γ -> noevar t -> noevar (expand_lets Γ t).
Proof.
  move=> hΓ ht; rw /expand_lets /expand_lets_k.
  apply: noevar_subst; [exact: noevar_extended_subst|by rw noevar_lift].
Qed.

Lemma noevar_iota_red npar p args br :
  forallb noevar p.(pparams) -> forallb noevar args ->
  noevar_ctx br.(bcontext) -> noevar br.(bbody) ->
  noevar (iota_red npar p args br).
Proof.
  move=> hp ha hc hb; rw /iota_red; apply: noevar_subst.
  - by rw forallb_rev; apply: forallb_skipn.
  - apply: noevar_expand_lets => //; exact: noevar_inst_case_context.
Qed.

Lemma noevar_ctx_forallb Γ : noevar_ctx Γ = forallb (test_decl noevar) Γ.
Proof. by elim: Γ => //= d Γ ->; rw andbC. Qed.

Lemma noevar_fix_context mfix :
  forallb (test_def noevar noevar) mfix -> noevar_ctx (fix_context mfix).
Proof.
  rw /fix_context noevar_ctx_forallb forallb_rev /mapi.
  suff h n : forallb (test_def noevar noevar) mfix -> forallb (test_decl noevar)
    (mapi_rec (fun i d => vass (dname d) (lift i 0 (dtype d))) mfix n) by exact: h.
  elim: mfix n => [|d m ih] n //= /andP[hd hm].
  rw ih // andbT /test_decl /= noevar_lift; by move: hd => /andP[].
Qed.

Lemma noevar_fix_subst mfix :
  forallb (test_def noevar noevar) mfix -> forallb noevar (fix_subst mfix).
Proof.
  rw /fix_subst => h; elim: #|mfix| => //= n ->; by rw andbT.
Qed.

Lemma noevar_cofix_subst mfix :
  forallb (test_def noevar noevar) mfix -> forallb noevar (cofix_subst mfix).
Proof.
  rw /cofix_subst => h; elim: #|mfix| => //= n ->; by rw andbT.
Qed.

Lemma noevar_unfold_fix mfix idx narg fn :
  forallb (test_def noevar noevar) mfix -> unfold_fix mfix idx = Some (narg, fn) -> noevar fn.
Proof.
  rw /unfold_fix => h; case E: nth_error => [d|] // [_ <-].
  apply: noevar_subst; first exact: noevar_fix_subst.
  by move: (forallb_nth_error_some _ _ _ _ h E) => /andP[].
Qed.

Lemma noevar_unfold_cofix mfix idx narg fn :
  forallb (test_def noevar noevar) mfix -> unfold_cofix mfix idx = Some (narg, fn) -> noevar fn.
Proof.
  rw /unfold_cofix => h; case E: nth_error => [d|] // [_ <-].
  apply: noevar_subst; first exact: noevar_cofix_subst.
  by move: (forallb_nth_error_some _ _ _ _ h E) => /andP[].
Qed.

Lemma OnOne2_forallb {A} (p : A -> bool) (Q : A -> A -> Type) l l' :
  OnOne2 Q l l' -> (forall x y, Q x y -> p x -> p y) -> forallb p l -> forallb p l'.
Proof.
  move=> h hQ; elim: h => [x y l0 hxy|x l0 l1 _ ih] /= /andP[h1 h2].
  - by rw (hQ _ _ hxy h1) h2.
  - by rw h1 ih.
Qed.

Lemma noevar_ctx_vass Γ na A : noevar_ctx Γ -> noevar A -> noevar_ctx (Γ ,, vass na A).
Proof. by move=> h1 h2; rw noevar_ctx_snoc h1 /test_decl /= h2. Qed.

Lemma noevar_ctx_vdef Γ na b A :
  noevar_ctx Γ -> noevar b -> noevar A -> noevar_ctx (Γ ,, vdef na b A).
Proof. by move=> h1 h2 h3; rw noevar_ctx_snoc h1 /test_decl /= h2 h3. Qed.

Lemma red1_noevar (Σ : global_env) Γ t u :
  noevar_env Σ -> noevar_ctx Γ -> noevar t -> red1 Σ Γ t u -> noevar u.
Proof.
  move=> hΣ hΓ ht h; move: Γ t u h hΓ ht.
  apply: (red1_ind_all Σ (fun Γ t u => noevar_ctx Γ -> noevar t -> noevar u)).
  - move=> Γ na t b a hΓ /= /andP[/andP[_ hb] ha].
    by apply: noevar_subst => //=; rw ha.
  - move=> Γ na b t b' hΓ /= /andP[/andP[hb _] hb'].
    by apply: noevar_subst => //=; rw hb.
  - move=> Γ i body e hΓ _; rw noevar_lift; exact: noevar_ctx_nth hΓ e.
  - move=> Γ ci c u args p brs br hn _ hΓ /= /andP[/andP[/andP[/andP[hp hctx] hr] hc] hbrs].
    move: hc; rw noevar_mkApps /= => ha.
    move/andP: (forallb_nth_error_some _ _ _ _ hbrs hn) => [h1 h2].
    exact: noevar_iota_red.
  - move=> Γ mfix idx args narg fn hu _ hΓ; rw !noevar_mkApps /= => /andP[hm ha].
    by rw ha andbT; exact: noevar_unfold_fix hm hu.
  - move=> Γ ci p mfix idx args narg fn brs hu hΓ /= /andP[/andP[h1 hc] hb].
    rw h1 hb andbT /=; move: hc; rw !noevar_mkApps /= => /andP[hm ha].
    by rw ha andbT; exact: noevar_unfold_cofix hm hu.
  - move=> Γ p mfix idx args narg fn hu hΓ /=; rw !noevar_mkApps /= => /andP[hm ha].
    by rw ha andbT; exact: noevar_unfold_cofix hm hu.
  - move=> Γ c decl body hd u hb hΓ _; rw noevar_subst_instance; exact: hΣ _ _ _ hd hb.
  - move=> Γ p args u arg hn hΓ /=; rw noevar_mkApps /= => ha.
    exact: forallb_nth_error_some ha hn.
  - by move=> Γ na M M' N _ ih hΓ /= /andP[hM hN]; rw ih.
  - move=> Γ na M M' N _ ih hΓ /= /andP[hN hM]; rw hN ih //; exact: noevar_ctx_vass.
  - by move=> Γ na b t b' r _ ih hΓ /= /andP[/andP[hb ht] hb']; rw ih // ht hb'.
  - by move=> Γ na b t b' r _ ih hΓ /= /andP[/andP[hb ht] hb']; rw ih // hb hb'.
  - move=> Γ na b t b' r _ ih hΓ /= /andP[/andP[hb ht] hb']; rw hb ht ih //.
    exact: noevar_ctx_vdef.
  - move=> Γ ci p params' c brs h hΓ /= /andP[/andP[/andP[/andP[hp hctx] hr] hc] hb].
    rw /set_pparams /= hctx hr hc hb !andbT.
    by apply: OnOne2_forallb h _ hp => x y [_ ihx]; apply: ihx.
  - move=> Γ ci p pret c brs _ ih hΓ /= /andP[/andP[/andP[/andP[hp hctx] hr] hc] hb].
    rw /set_preturn /= hp hctx hc hb ih //.
    by rw noevar_ctx_app hΓ; apply: noevar_inst_case_context.
  - by move=> Γ ci p c c' brs _ ih hΓ /= /andP[/andP[h1 hc] hb]; rw h1 hb ih.
  - move=> Γ ci p c brs brs' h hΓ /= /andP[/andP[/andP[/andP[hp hctx] hr] hc] hb].
    rw hp hctx hr hc /=.
    apply: OnOne2_forallb h _ hb => x y [[_ ihx] e] /andP[h1 h2].
    rw -e h1 /= ihx //.
    by rw noevar_ctx_app hΓ; apply: noevar_inst_case_context.
  - by move=> Γ p c c' _ ih hΓ /= hc; rw ih.
  - by move=> Γ M1 N1 M2 _ ih hΓ /= /andP[h1 h2]; rw ih // h2.
  - by move=> Γ M2 N2 M1 _ ih hΓ /= /andP[h1 h2]; rw ih // h1.
  - by move=> Γ na M1 M2 N1 _ ih hΓ /= /andP[h1 h2]; rw ih // h2.
  - move=> Γ na M2 N2 M1 _ ih hΓ /= /andP[h1 h2]; rw h1 ih //; exact: noevar_ctx_vass.
  - by [].
  - move=> Γ m0 m1 idx h hΓ /= hm.
    apply: OnOne2_forallb h _ hm => x y [[_ ihx] e] /andP[h1 h2].
    by rw /test_def; case: e => _ <- _; rw (ihx hΓ h1) h2.
  - move=> Γ m0 m1 idx h hΓ /= hm.
    have hΓ' : noevar_ctx (Γ ,,, fix_context m0) by rw noevar_ctx_app hΓ noevar_fix_context.
    apply: OnOne2_forallb h _ hm => x y [[_ ihx] e] /andP[h1 h2].
    by rw /test_def; case: e => _ <- _; rw h1 (ihx hΓ' h2).
  - move=> Γ m0 m1 idx h hΓ /= hm.
    apply: OnOne2_forallb h _ hm => x y [[_ ihx] e] /andP[h1 h2].
    by rw /test_def; case: e => _ <- _; rw (ihx hΓ h1) h2.
  - move=> Γ m0 m1 idx h hΓ /= hm.
    have hΓ' : noevar_ctx (Γ ,,, fix_context m0) by rw noevar_ctx_app hΓ noevar_fix_context.
    apply: OnOne2_forallb h _ hm => x y [[_ ihx] e] /andP[h1 h2].
    by rw /test_def; case: e => _ <- _; rw h1 (ihx hΓ' h2).
  - move=> Γ arr v h hΓ /= /andP[/andP[h1 h2] h3]; rw h1 h2 /=.
    by apply: OnOne2_forallb h _ h3 => x y [_ ihx]; apply: ihx.
  - by move=> Γ arr d _ ih hΓ /= /andP[/andP[h1 h2] h3]; rw h1 h3 ih.
  - by move=> Γ arr ty _ ih hΓ /= /andP[/andP[h1 h2] h3]; rw h2 h3 ih.
Qed.

Lemma red_noevar (Σ : global_env) Γ t u :
  noevar_env Σ -> noevar_ctx Γ -> noevar t -> red Σ Γ t u -> noevar u.
Proof.
  move=> hΣ hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: red1_noevar hΣ hΓ hx h.
  - exact: ih2 (ih1 hx).
Qed.

End Evar.
