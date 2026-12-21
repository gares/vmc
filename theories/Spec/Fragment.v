(** * The fragment

    The main theorems only talk about terms that contain no primitive
    value and no primitive constant other than the primitive integers and
    the operations on them that the table of [PrimRed.v] lists. This file
    defines that fragment as a boolean (hence decidable) predicate on
    PCUIC terms, lifts it to local contexts and global environments, and
    proves that it is stable under [lift], [subst], [subst_instance] and
    one-step reduction [red1].

    ** How MetaRocq represents primitives

    - Primitive {e values} (int63, float64, string literals and persistent
      arrays) are the term constructor [tPrim]. Integer literals
      ([tPrim (primInt; primIntModel i)]) are in the fragment; the others
      are excluded everywhere.
    - Primitive {e types} ([int], [float], [string], [array]) are ordinary
      axioms of the global environment whose names are registered in its
      retroknowledge ([Environment.primitive_constant], which [type_Prim] in
      [PCUICTyping] uses to type [tPrim]). References [tConst kn _] to the
      names of [float], [string] and [array] are excluded (see
      [is_primitive_kn]); [int] is in the fragment.
    - Primitive {e operations} ([PrimInt63.add], …) have no representation
      of their own: TemplateRocq quotes a [Primitive] constant body as an
      axiom (a [constant_body] with [cst_body = None]; see
      [template-rocq/src/quoter.ml], [warn_primitive_turned_into_axiom]).
      In a MetaRocq environment they cannot be told apart from user axioms.
      The operations of the table [PrimRed.prim_table] (the integer
      operations of [PrimOps.prim_op]) are in the fragment: the model
      compiles them as Rocq does ([Lprim], [CHECK<OP>INT63]). The other
      [Primitive] constants (the integer operations not yet modelled,
      floats, strings, arrays) are compiled by Rocq to instructions the
      model does not have, so they must be excluded, but only the caller
      knows their names. The predicate is therefore parameterised by a set
      [excl] of excluded constant names: the fragment instantiates it with
      the retroknowledge names of [float], [string] and [array], and a
      later layer can add the names Rocq declares as [Primitive] outside
      the table without changing any lemma here.

    The predicate also checks the terms of case contexts ([pcontext],
    [bcontext]): they hold types, and let-bodies that [red1] can unfold. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICInduction PCUICOnOne
     PCUICReduction.

Set Default Goal Selector "!".
Implicit Types (Σ : global_env) (Γ Δ : context) (t u : term).

(** ** The predicate, for an arbitrary set of excluded constants *)

Section PrimFree.
Context (excl : kername -> bool).

Fixpoint prim_free_t (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tInd _ _ | tConstruct _ _ _ => true
  | tEvar _ l => forallb prim_free_t l
  | tProd _ A B | tLambda _ A B => prim_free_t A && prim_free_t B
  | tLetIn _ b B t => prim_free_t b && prim_free_t B && prim_free_t t
  | tApp u v => prim_free_t u && prim_free_t v
  | tConst kn _ => ~~ excl kn
  | tCase _ p c brs =>
    test_predicate (fun _ => true) prim_free_t p && prim_free_t c &&
    forallb (test_branch prim_free_t prim_free_t) brs
  | tProj _ c => prim_free_t c
  | tFix mfix _ | tCoFix mfix _ => forallb (test_def prim_free_t prim_free_t) mfix
  | tPrim p => match prim_val_tag p with primInt => true | _ => false end
  end.

Local Abbreviation pf := prim_free_t.

(** The [tPrim] case of the induction proofs below: mapping a function on
    a primitive value keeps its tag. *)
Local Ltac prim_case :=
  match goal with p : PCUICPrimitive.prim_val term |- _ =>
    by destruct p as [? []] end.

(** Local contexts: every type and let-body is in the fragment. *)
Definition prim_free_ctx (Γ : context) : bool := test_context pf Γ.

(** Global declarations: every term they contain is in the fragment. *)
Definition prim_free_cst (cb : constant_body) : bool :=
  pf cb.(cst_type) && option_default pf cb.(cst_body) true.

Definition prim_free_ctor (c : constructor_body) : bool :=
  test_context pf c.(cstr_args) && forallb pf c.(cstr_indices) && pf c.(cstr_type).

Definition prim_free_oib (b : one_inductive_body) : bool :=
  test_context pf b.(ind_indices) && pf b.(ind_type) &&
  forallb prim_free_ctor b.(ind_ctors) &&
  forallb (fun p => pf p.(proj_type)) b.(ind_projs).

Definition prim_free_mib (m : mutual_inductive_body) : bool :=
  test_context pf m.(ind_params) && forallb prim_free_oib m.(ind_bodies).

Definition prim_free_gdecl (d : global_decl) : bool :=
  match d with
  | ConstantDecl cb => prim_free_cst cb
  | InductiveDecl m => prim_free_mib m
  end.

Definition prim_free_env Σ : bool :=
  forallb (fun d => prim_free_gdecl d.2) Σ.(declarations).

(** ** Basic properties *)

Lemma prim_free_mkApps f args :
  pf (mkApps f args) = pf f && forallb pf args.
Proof.
  elim: args f => [|a args IH] f /=; first by rw andbT.
  by rw IH /= andbA.
Qed.

Lemma test_context_app (p : term -> bool) Γ Δ :
  test_context p (Γ ,,, Δ) = test_context p Γ && test_context p Δ.
Proof.
  elim: Δ => [|d Δ IH] /=; first by rw andbT.
  by rw IH andbA.
Qed.

Lemma test_context_nth_error (p : term -> bool) Γ n d :
  test_context p Γ -> nth_error Γ n = Some d -> test_decl p d.
Proof.
  elim: Γ n => [|d' Γ IH] [|n] //= /andP[hΓ hd].
  - by case=> <-.
  - exact: IH.
Qed.

(** A context transformer that maps every declaration with a function
    preserving [pf] preserves [prim_free_ctx]. *)
Lemma test_context_fold_context_k (f : nat -> term -> term) Γ :
  (forall k t, pf t -> pf (f k t)) ->
  test_context pf Γ -> test_context pf (fold_context_k f Γ).
Proof.
  move=> hf; elim: Γ => [|d Γ IH] //= /andP[hΓ hd].
  rw fold_context_k_snoc0 /snoc /= IH //=.
  move: hd; rw /test_decl /=; case: d => [na [b|] ty] /=.
  - by case/andP=> hb hty; rw !hf.
  - exact: hf.
Qed.

Lemma test_context_map_context (f : term -> term) Γ :
  (forall t, pf (f t) = pf t) ->
  test_context pf (map_context f Γ) = test_context pf Γ.
Proof.
  move=> hf; elim: Γ => [|[na [b|] ty] Γ IH] //=.
  - by rw IH /test_decl /= !hf.
  - by rw IH /test_decl /= !hf.
Qed.

(** ** Stability under lifting, substitution and universe instantiation *)

Lemma forallb_map_eq {A} (f : A -> A) (P : A -> Type) (p : A -> bool) l :
  All P l -> (forall x, P x -> p (f x) = p x) -> forallb p (map f l) = forallb p l.
Proof. move=> hl hf; rw forallb_map; exact: All_forallb_eq_forallb hl hf. Qed.

Lemma forallb_map_impl {A} (f : A -> A) (P : A -> Type) (p : A -> bool) l :
  All P l -> (forall x, P x -> p x -> p (f x)) -> forallb p l -> forallb p (map f l).
Proof.
  move=> hl hf; elim: hl => [|x l' hx _ IH] //= /andP[px pl].
  by rw hf // IH.
Qed.

Lemma prim_free_lift n k t : pf (lift n k t) = pf t.
Proof.
  induction t in n, k |- * using term_forall_list_ind => //=;
    try by rw ?IHt ?IHt1 ?IHt2 ?IHt3.
  - exact: forallb_map_eq X _.
  - case: X => [hpars [_ hret]].
    rw /test_predicate /= hret IHt (forallb_map_eq _ _ _ _ hpars) //.
    congr (_ && _).
    apply: forallb_map_eq X0 _ => br [_ hb].
    by rw /test_branch /= hb.
  - apply: forallb_map_eq X _ => d [hty hbd].
    by rw /test_def /= hty hbd.
  - apply: forallb_map_eq X _ => d [hty hbd].
    by rw /test_def /= hty hbd.
  - prim_case.
Qed.

Lemma prim_free_subst s k t :
  forallb pf s -> pf t -> pf (subst s k t).
Proof.
  move=> hs.
  induction t in k |- * using term_forall_list_ind => //=;
    try by [ move/andP=> [h1 h2]; rw ?IHt1 ?IHt2
           | move=> /andP[/andP[h1 h2] h3]; rw ?IHt1 ?IHt2 ?IHt3
           | apply: IHt ].
  - move=> _; case: ifP => _ //; case E: nth_error => [b|] //=.
    rw prim_free_lift; exact: nth_error_forallb E hs.
  - by apply: forallb_map_impl X _ => x hx; apply: hx.
  - case: X => [hpars [_ hret]].
    move=> /andP[/andP[hp hc] hbrs]; move: hp.
    rw /test_predicate /= => /andP[/andP[hpars' hctx] hr].
    rw hctx IHt // hret // (forallb_map_impl _ _ _ _ hpars) //=.
    { by move=> x hx; apply: hx. }
    apply: forallb_map_impl X0 _ hbrs => br [_ hb].
    by rw /test_branch /= => /andP[-> /hb ->].
  - apply: forallb_map_impl X _ => d [hty hbd].
    by rw /test_def /= => /andP[/hty -> /hbd ->].
  - apply: forallb_map_impl X _ => d [hty hbd].
    by rw /test_def /= => /andP[/hty -> /hbd ->].
  - prim_case.
Qed.

Lemma prim_free_subst1 b k t : pf b -> pf t -> pf (subst1 b k t).
Proof. by move=> hb; apply: prim_free_subst; rw /= hb. Qed.

Lemma prim_free_subst_instance (ui : Instance.t) t : pf (subst_instance ui t) = pf t.
Proof.
  induction t using term_forall_list_ind => //=;
    try by rw ?IHt ?IHt1 ?IHt2 ?IHt3.
  - exact: forallb_map_eq X _.
  - case: X => [hpars [hctx hret]].
    rw /test_predicate /= hret IHt (forallb_map_eq _ _ _ _ hpars) //.
    congr (_ && _).
    apply: forallb_map_eq X0 _ => br [_ hb].
    by rw /test_branch /= hb.
  - apply: forallb_map_eq X _ => d [hty hbd].
    by rw /test_def /= hty hbd.
  - apply: forallb_map_eq X _ => d [hty hbd].
    by rw /test_def /= hty hbd.
  - prim_case.
Qed.

(** ** Contexts *)

Lemma prim_free_ctx_forallb Γ :
  prim_free_ctx Γ = forallb (test_decl pf) Γ.
Proof. by elim: Γ => [|d Γ IH] //=; rw /prim_free_ctx /= -/(prim_free_ctx Γ) IH andbC. Qed.

Lemma prim_free_ctx_app Γ Δ :
  prim_free_ctx (Γ ,,, Δ) = prim_free_ctx Γ && prim_free_ctx Δ.
Proof. exact: test_context_app. Qed.

Lemma prim_free_ctx_vass Γ na A :
  prim_free_ctx (Γ ,, vass na A) = prim_free_ctx Γ && pf A.
Proof. by []. Qed.

Lemma prim_free_ctx_vdef Γ na b A :
  prim_free_ctx (Γ ,, vdef na b A) = prim_free_ctx Γ && (pf b && pf A).
Proof. by []. Qed.

Lemma prim_free_lift_context n k Γ :
  prim_free_ctx Γ -> prim_free_ctx (lift_context n k Γ).
Proof. by apply: test_context_fold_context_k => k' t; rw prim_free_lift. Qed.

Lemma prim_free_subst_context s k Γ :
  forallb pf s -> prim_free_ctx Γ -> prim_free_ctx (subst_context s k Γ).
Proof. by move=> hs; apply: test_context_fold_context_k => k' t; apply: prim_free_subst. Qed.

Lemma prim_free_subst_instance_context (ui : Instance.t) Γ :
  prim_free_ctx (subst_instance ui Γ) = prim_free_ctx Γ.
Proof. by apply: test_context_map_context => t; rw prim_free_subst_instance. Qed.

Lemma prim_free_inst_case_context params (ui : Instance.t) Γ :
  forallb pf params -> prim_free_ctx Γ ->
  prim_free_ctx (inst_case_context params ui Γ).
Proof.
  move=> hpars hΓ; apply: prim_free_subst_context.
  - by rw forallb_rev.
  - by rw prim_free_subst_instance_context.
Qed.

Lemma prim_free_fix_context mfix :
  forallb (test_def pf pf) mfix -> prim_free_ctx (fix_context mfix).
Proof.
  move=> hmfix; rw prim_free_ctx_forallb /fix_context forallb_rev.
  rw /mapi; set f := fun i d => _; move: 0 => n.
  elim: mfix hmfix n => [|d mfix IH] //= /andP[hd hmfix] n.
  rw IH // andbT /f /test_decl /= prim_free_lift.
  by case/andP: hd.
Qed.

Lemma prim_free_extended_subst Γ n :
  prim_free_ctx Γ -> forallb pf (extended_subst Γ n).
Proof.
  elim: Γ n => [|[na [b|] ty] Γ IH] n //= /andP[hΓ hd] /=.
  - rw IH // andbT; apply: prim_free_subst; first exact: IH.
    rw prim_free_lift; by case/andP: hd.
  - by rw IH.
Qed.

Lemma prim_free_expand_lets Γ t :
  prim_free_ctx Γ -> pf t -> pf (expand_lets Γ t).
Proof.
  move=> hΓ ht; rw /expand_lets /expand_lets_k.
  by apply: prim_free_subst; [exact: prim_free_extended_subst | rw prim_free_lift].
Qed.

Lemma prim_free_fix_subst mfix :
  forallb (test_def pf pf) mfix -> forallb pf (fix_subst mfix).
Proof. by move=> h; rw /fix_subst; elim: #|mfix| => //= n ->; rw h. Qed.

Lemma prim_free_cofix_subst mfix :
  forallb (test_def pf pf) mfix -> forallb pf (cofix_subst mfix).
Proof. by move=> h; rw /cofix_subst; elim: #|mfix| => //= n ->; rw h. Qed.

Lemma prim_free_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  forallb (test_def pf pf) mfix -> pf fn.
Proof.
  rw /unfold_fix; case E: nth_error => [d|] //= [_ <-] h.
  apply: prim_free_subst; first exact: prim_free_fix_subst.
  by case/andP: (nth_error_forallb E h).
Qed.

Lemma prim_free_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  forallb (test_def pf pf) mfix -> pf fn.
Proof.
  rw /unfold_cofix; case E: nth_error => [d|] //= [_ <-] h.
  apply: prim_free_subst; first exact: prim_free_cofix_subst.
  by case/andP: (nth_error_forallb E h).
Qed.

Lemma prim_free_iota_red npar p args br :
  forallb pf p.(pparams) -> forallb pf args -> test_branch pf pf br ->
  pf (iota_red npar p args br).
Proof.
  move=> hpars hargs /andP[hctx hbody]; rw /iota_red.
  apply: prim_free_subst; first by rw forallb_rev; apply: forallb_skipn.
  apply: prim_free_expand_lets => //.
  exact: prim_free_inst_case_context.
Qed.

Lemma prim_free_declared_constant Σ c decl body :
  prim_free_env Σ -> declared_constant Σ c decl -> cst_body decl = Some body ->
  pf body.
Proof.
  move=> /forallb_forall hΣ hdecl hbody.
  move: (hΣ _ hdecl); rw /= /prim_free_cst hbody /=.
  by case/andP.
Qed.

(** ** Preservation by reduction *)

Lemma OnOne2_forallb {A} (P : A -> A -> Type) (p : A -> bool) l l' :
  OnOne2 P l l' -> (forall x y, P x y -> p x -> p y) -> forallb p l -> forallb p l'.
Proof.
  move=> h hP; elim: h => [x y tl hxy|x tl tl' _ IH] /= /andP[hx htl].
  - by rw (hP _ _ hxy hx) htl.
  - by rw hx IH.
Qed.

Lemma prim_free_red1 Σ Γ t u :
  prim_free_env Σ -> red1 Σ Γ t u -> prim_free_ctx Γ -> pf t -> pf u.
Proof.
  move=> hΣ h; induction h using red1_ind_all => hΓ /=.
  (* beta, zeta, rel *)
  - by move=> /andP[/andP[_ hb] ha]; apply: prim_free_subst1.
  - by move=> /andP[/andP[hb _] hb']; apply: prim_free_subst1.
  - move=> _; rw prim_free_lift.
    case E: nth_error H => [d|] //= [hd].
    by move: (test_context_nth_error _ _ _ _ hΓ E); rw /test_decl hd /= => /andP[].
  (* iota *)
  - move=> /andP[/andP[/andP[/andP[/andP[_ hpars] _] _] hc] hbrs].
    move: hc; rw prim_free_mkApps => /andP[_ hargs].
    exact: prim_free_iota_red hpars hargs (nth_error_forallb H hbrs).
  (* fix, cofix *)
  - rw !prim_free_mkApps => /andP[hfix ->]; rw andbT.
    exact: prim_free_unfold_fix H hfix.
  - move=> /andP[/andP[-> hc] ->]; rw andbT /=.
    move: hc; rw !prim_free_mkApps => /andP[hfix ->]; rw andbT.
    exact: prim_free_unfold_cofix H hfix.
  - rw !prim_free_mkApps => /andP[hfix ->]; rw andbT.
    exact: prim_free_unfold_cofix H hfix.
  (* delta, proj *)
  - move=> _; rw prim_free_subst_instance; exact: prim_free_declared_constant H H0.
  - by rw prim_free_mkApps => /andP[_ hargs]; apply: nth_error_forallb H hargs.
  (* congruences *)
  - by move=> /andP[hM ->]; rw IHh.
  - by move=> /andP[hN hM]; rw hN IHh // prim_free_ctx_vass hΓ hN.
  - by move=> /andP[/andP[hb ->] ->]; rw IHh.
  - by move=> /andP[/andP[-> ht] ->]; rw IHh.
  - by move=> /andP[/andP[hb ht] hb']; rw hb ht IHh // prim_free_ctx_vdef hΓ hb ht.
  - move=> /andP[/andP[hp ->] ->]; rw !andbT; move: hp.
    rw /test_predicate /set_pparams /= => /andP[/andP[hpars ->] ->].
    rw !andbT; apply: OnOne2_forallb X _ hpars => x y [_ IH]; exact: IH.
  - move=> /andP[/andP[hp ->] ->]; rw !andbT; move: hp.
    rw /test_predicate /set_preturn /= => /andP[/andP[hpars hctx] hret].
    rw hpars hctx IHh // prim_free_ctx_app hΓ.
    exact: prim_free_inst_case_context.
  - by move=> /andP[/andP[-> hc] ->]; rw IHh.
  - move=> /andP[/andP[hp ->] hbrs]; rw hp /=.
    move: (hp); rw /test_predicate => /andP[/andP[/andP[_ hpars] _] _].
    apply: OnOne2_forallb X _ hbrs => x y [[_ IH] hctx] /andP[hx hbody].
    rw /test_branch -hctx hx IH // prim_free_ctx_app hΓ.
    exact: prim_free_inst_case_context.
  - exact: IHh.
  - by move=> /andP[hM ->]; rw IHh.
  - by move=> /andP[-> hM]; rw IHh.
  - by move=> /andP[hM ->]; rw IHh.
  - by move=> /andP[hM hN]; rw hM IHh // prim_free_ctx_vass hΓ hM.
  - by apply: OnOne2_forallb X _ => x y [_ IH]; apply: IH.
  (* fixpoint and cofixpoint bodies and types *)
  - apply: OnOne2_forallb X _ => x y [[_ IH] [_ hbd _]].
    by rw /test_def -hbd => /andP[hty ->]; rw IH.
  - move=> hm; have hΓ' : prim_free_ctx (Γ ,,, fix_context mfix0).
    { by rw prim_free_ctx_app hΓ prim_free_fix_context. }
    apply: OnOne2_forallb X _ hm => x y [[_ IH] [_ hty _]].
    by rw /test_def -hty => /andP[-> hbd]; rw IH.
  - apply: OnOne2_forallb X _ => x y [[_ IH] [_ hbd _]].
    by rw /test_def -hbd => /andP[hty ->]; rw IH.
  - move=> hm; have hΓ' : prim_free_ctx (Γ ,,, fix_context mfix0).
    { by rw prim_free_ctx_app hΓ prim_free_fix_context. }
    apply: OnOne2_forallb X _ hm => x y [[_ IH] [_ hty _]].
    by rw /test_def -hty => /andP[-> hbd]; rw IH.
  (* primitive arrays: excluded *)
  - by [].
  - by [].
  - by [].
Qed.

Lemma prim_free_red Σ Γ t u :
  prim_free_env Σ -> red Σ Γ t u -> prim_free_ctx Γ -> pf t -> pf u.
Proof.
  move=> hΣ h hΓ; elim: h => [x y /prim_free_red1|x|x y z _ IH1 _ IH2] //.
  - exact.
  - by move=> /IH1 /IH2.
Qed.

End PrimFree.

(** ** The fragment of the main theorems

    The excluded constants are the primitive types other than [int]
    registered in the retroknowledge of [Σ]. *)

Definition is_primitive_kn Σ (kn : kername) : bool :=
  existsb (fun p => primitive_constant Σ p == Some kn)
    [primFloat; primString; primArray].

Definition fragment_term Σ : term -> bool := prim_free_t (is_primitive_kn Σ).
Definition fragment_ctx Σ : context -> bool := prim_free_ctx (is_primitive_kn Σ).
Definition fragment_env Σ : bool := prim_free_env (is_primitive_kn Σ) Σ.

Lemma fragment_tPrim Σ p :
  fragment_term Σ (tPrim p) = match prim_val_tag p with primInt => true | _ => false end.
Proof. by []. Qed.

Lemma fragment_tConst Σ kn (ui : Instance.t) :
  fragment_term Σ (tConst kn ui) = ~~ is_primitive_kn Σ kn.
Proof. by []. Qed.

Lemma fragment_lift Σ n k t : fragment_term Σ (lift n k t) = fragment_term Σ t.
Proof. exact: prim_free_lift. Qed.

Lemma fragment_subst Σ s k t :
  forallb (fragment_term Σ) s -> fragment_term Σ t -> fragment_term Σ (subst s k t).
Proof. exact: prim_free_subst. Qed.

Lemma fragment_red1 Σ Γ t u :
  fragment_env Σ -> fragment_ctx Σ Γ -> red1 Σ Γ t u ->
  fragment_term Σ t -> fragment_term Σ u.
Proof. by move=> hΣ hΓ h; apply: prim_free_red1 h hΓ. Qed.

Lemma fragment_red Σ Γ t u :
  fragment_env Σ -> fragment_ctx Σ Γ -> red Σ Γ t u ->
  fragment_term Σ t -> fragment_term Σ u.
Proof. by move=> hΣ hΓ h; apply: prim_free_red h hΓ. Qed.
