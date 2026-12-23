(** * Commutation of the rules with MetaRocq's reduction

    A [red1] step and a parallel rule step ([RewRules.prew]) from the same
    term close with one parallel rule step and MetaRocq reduction
    ([red1_prew]): a [red1] redex is not destroyed by rule steps (they
    never rewrite a constructor, a [fix], a [cofix], a [λ] or a [let]);
    rule steps duplicated or moved by a [red1] step are replayed in
    parallel on every copy ([RewPar.prew_subst]); a [red1] step inside a
    left-hand side is [rr_red1]. The context of the [red1] step is
    related by [prew] on its let-bodies to that of the result
    ([RewPar.prew_ctx]). By the strip lemma ([red_prew_strip]) MetaRocq's
    reduction and the rule steps commute ([red_rews_commute]).

    The proof is by induction on [red1] ([red1_ind_all]), one lemma per
    constructor ([c_beta], ..., [c_array_type]) for the property
    [commP]. The terms have no existential variable ([RewRules.noevar]):
    [prew] does not go under [tEvar] while [red1] does, so the [evar_red]
    case is excluded ([c_evar]). The delicate case is a rule step at the
    root of an application whose arguments [red1] reduces ([c_app_l],
    [c_app_r]): a symbol has no body ([no_body], from [rr_head] and
    the uniqueness of declarations in a well-formed environment), so
    [red1] from a symbol application stays one ([red1_mkApps_tConst],
    [red_mkApps_tConst]), and the rule is replayed on the reduced
    arguments ([rew_step_red_args], iterating [rr_red1]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICInduction PCUICCases
     PCUICGlobalEnv PCUICOnOne PCUICClosedTyp PCUICOnFreeVarsConv.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewPar RewParConfl RewEvar.
Import ListNotations.

Set Default Goal Selector "!".

Section Commute.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** Lists and applications *)

Lemma rev_rect' {A} (P : list A -> Type) :
  P [] -> (forall x l, P l -> P (l ++ [x])) -> forall l, P l.
Proof.
  move=> h0 hs l; rw -[l]List.rev_involutive.
  by elim: (List.rev l) => //= x l' ih; apply: hs.
Qed.

Lemma mkApps_tConst_eq kn ui kn' ui' l l' :
  mkApps (tConst kn ui) l = mkApps (tConst kn' ui') l' -> [/\ kn = kn', ui = ui' & l = l'].
Proof. by move=> /mkApps_eq_inj [] // [-> ->] ->. Qed.

Lemma mkApps_fix_tConst mfix idx args kn ui l :
  mkApps (tFix mfix idx) args <> mkApps (tConst kn ui) l.
Proof.
  move=> e; have := mkApps_eq_inj e.
  by move=> /(_ isT isT) [e1 _]; discriminate e1.
Qed.

(** A head that is neither an application nor a symbol is not a symbol
    application. *)
Lemma mkApps_tConst_neq f kn ui l :
  ~~ isApp f -> (forall kn' ui', f <> tConst kn' ui') -> f <> mkApps (tConst kn ui) l.
Proof.
  move=> hf hc e; have [] := mkApps_eq_inj (l := []) (t := f) e hf erefl.
  by move=> /hc.
Qed.

Lemma tApp_mkApps_tConst f a kn ui args :
  tApp f a = mkApps (tConst kn ui) args ->
  ∑ args0, (args = args0 ++ [a]) × (f = mkApps (tConst kn ui) args0).
Proof.
  elim/(@rev_rect' term): args => // x l _; rw mkApps_app /= => -[-> ->].
  by exists l.
Qed.

Lemma tApp_mkApps_tConst_false f a kn ui args :
  ~~ isApp f -> (forall kn' ui', f <> tConst kn' ui') ->
  tApp f a = mkApps (tConst kn ui) args -> False.
Proof.
  move=> hf hc /tApp_mkApps_tConst [args0 [_ e]].
  exact: mkApps_tConst_neq hf hc e.
Qed.

Lemma prew_mkApps (Σ : global_env) f f' l l' :
  prew Σ f f' -> All2 (prew Σ) l l' -> prew Σ (mkApps f l) (mkApps f' l').
Proof.
  move=> hf hl; elim: hl f f' hf => //= x y l0 l0' h _ ih f f' hf.
  by apply: ih; apply: prew_app.
Qed.

Lemma All2_red_refl (Σ : global_env) Γ l : All2 (red Σ Γ) l l.
Proof. by elim: l => [|x l ih]; constructor. Qed.

Lemma All2_red_trans (Σ : global_env) Γ l l' l'' :
  All2 (red Σ Γ) l l' -> All2 (red Σ Γ) l' l'' -> All2 (red Σ Γ) l l''.
Proof.
  move=> h; elim: h l'' => [|x y l0 l0' r _ ih] l'' h'.
  - by depelim h'; constructor.
  - by depelim h'; constructor; [eapply red_trans; eauto|eauto].
Qed.

(** One step on one list element, the other elements related by a
    reflexive relation. *)
Lemma All2_cons_l {A B} {P : A -> B -> Type} x l l2 :
  All2 P (x :: l) l2 -> ∑ y l', (l2 = y :: l') × P x y × All2 P l l'.
Proof. by move=> h; depelim h; do 2 eexists; split; [reflexivity|split; eassumption]. Qed.

Lemma OnOne2_commute {A} {Q Pr Rd : A -> A -> Type} (N : A -> bool) {l l1 l2} :
  OnOne2 Q l l1 -> All2 Pr l l2 -> forallb N l ->
  (forall x y z, N x -> Q x y -> Pr x z -> ∑ w, Pr y w × Rd z w) ->
  (forall x, Rd x x) ->
  ∑ l3, All2 Pr l1 l3 × All2 Rd l2 l3.
Proof.
  move=> h; elim: h l2 => {l l1} [x y l hq|x l l' _ ih] l2 h2 /= /andP[hx hl] hstep hrefl.
  - have [z [l2' [-> [hp hl2]]]] := All2_cons_l _ _ _ h2.
    have [w [hw1 hw2]] := hstep _ _ _ hx hq hp.
    exists (w :: l2'); split; constructor => //.
    by elim: l2' {hl2} => [|a l2' ih]; constructor.
  - have [z [l2' [-> [hp hl2]]]] := All2_cons_l _ _ _ h2.
    have [l3 [h1 h3]] := ih _ hl2 hl hstep hrefl.
    by exists (z :: l3); split; constructor.
Qed.

Lemma All2_singleton_l {A B} {P : A -> B -> Type} x l :
  All2 P [x] l -> ∑ y, (l = [y]) × P x y.
Proof.
  case: l => [|y [|z l]] h.
  - by depelim h.
  - by exists y; split => //; depelim h.
  - by depelim h; depelim h.
Qed.

(** ** Symbols *)

Definition no_body (Σ : global_env) kn :=
  forall cb, declared_constant Σ kn cb -> cst_body cb = None.

Lemma rew_step_no_body (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} kn ui args u :
  rew_env Σ -> rew_step Σ (mkApps (tConst kn ui) args) u -> no_body Σ kn.
Proof.
  move=> henv hr cb hcb.
  have [kn' [ui' [args' [cb' [/mkApps_tConst_eq [<- _ _] hd hb]]]]] := rr_head HR _ _ _ henv hr.
  have e := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hcb).
  by rw -e.
Qed.

(** [red1] from a symbol application: inside the arguments only. *)
Lemma red1_mkApps_tConst (Σ : global_env) Γ kn ui l u :
  no_body Σ kn -> red1 Σ Γ (mkApps (tConst kn ui) l) u ->
  ∑ l', (u = mkApps (tConst kn ui) l') × OnOne2 (red1 Σ Γ) l l'.
Proof.
  move=> nb; elim/(@rev_rect' term): l u => [|x l ih] u /=.
  - move E: (tConst kn ui) => t h; case: h E => //.
    + move=> mfix idx args narg fn _ _ /esym E.
      case: (mkApps_fix_tConst _ _ _ _ _ [] E).
    + by move=> c decl body isdecl u0 hb [ec _]; subst c; rw (nb _ isdecl) in hb.
  - rw mkApps_app /=; move E: (tApp _ x) => t h; case: h E => //.
    + move=> na A b a [e _].
      case: (mkApps_tConst_neq (tLambda na A b) kn ui l erefl
        (fun _ _ => ltac:(discriminate)) (esym e)).
    + move=> mfix idx args narg fn _ _ E.
      rw -[tApp _ _](mkApps_app _ l [x]) in E.
      case: (mkApps_fix_tConst _ _ _ _ _ _ (esym E)).
    + move=> M1 N1 M2 h [eM eN]; subst M1 M2.
      have [l' [-> hl]] := ih _ h.
      exists (l' ++ [x]); rw mkApps_app; split => //.
      exact: OnOne2_app_r.
    + move=> M2 N2 M1 h [eM eN]; subst M1 M2.
      exists (l ++ [N2]); rw mkApps_app; split => //.
      by apply: OnOne2_app; constructor.
Qed.

Lemma red_mkApps_tConst (Σ : global_env) Γ kn ui l u :
  no_body Σ kn -> red Σ Γ (mkApps (tConst kn ui) l) u ->
  ∑ l', (u = mkApps (tConst kn ui) l') × All2 (red Σ Γ) l l'.
Proof.
  move=> nb h; move E: (mkApps _ l) h => t h; elim: h l E => {t u}.
  - move=> x y h l ex; subst x; have [l' [-> hl]] := red1_mkApps_tConst _ _ _ _ _ _ nb h.
    exists l'; split => //.
    elim: hl => [a b l0 r|a l0 l0' _ ih]; constructor => //.
    all: by [apply: rt_step | exact: All2_red_refl | exact: rt_refl].
  - by move=> x l ex; subst x; exists l; split => //; exact: All2_red_refl.
  - move=> x y z _ ih1 _ ih2 l E.
    have [l' [ey h1]] := ih1 _ E; have [l'' [-> h2]] := ih2 _ (esym ey).
    by exists l''; split => //; exact: All2_red_trans h1 h2.
Qed.

(** ** Well-formed case contexts ([on_free_vars xpredT])

    [rr_red1] applies to arguments, in a context, whose case contexts
    are well formed; they are kept by MetaRocq's reduction and by
    parallel rule steps. *)

Lemma fvT_shift k t : on_free_vars (shiftnP k xpredT) t = on_free_vars xpredT t.
Proof. by apply: on_free_vars_ext; exact: shiftnP_xpredT. Qed.

Lemma fvT_shiftI k t : on_free_vars (shiftnP k xpredT) t -> on_free_vars xpredT t.
Proof. by rw fvT_shift. Qed.

Lemma forallb_andb2 {A} (f g : A -> bool) l :
  forallb f l -> forallb g l -> forallb (fun x => f x && g x) l.
Proof. by elim: l => //= x l ih /andP[-> h1] /andP[-> h2]; exact: ih. Qed.

Lemma ctxT_shift k Δ : on_free_vars_ctx (shiftnP k xpredT) Δ = on_free_vars_ctx xpredT Δ.
Proof.
  rw /on_free_vars_ctx; apply: alli_ext => i d; rw /on_free_vars_decl /test_decl.
  have e t : on_free_vars (shiftnP i (shiftnP k xpredT)) t = on_free_vars (shiftnP i xpredT) t.
  { by apply: on_free_vars_ext => j; rw shiftnP_add !shiftnP_xpredT. }
  by case: (decl_body d) => [b|] /=; rw !e.
Qed.

Lemma ctxT_on_ctx Γ : on_free_vars_ctx xpredT Γ -> on_ctx_free_vars xpredT Γ.
Proof.
  move=> h; rw -on_free_vars_ctx_on_ctx_free_vars in h.
  by rw -(on_ctx_free_vars_proper _ _ (shiftnP_xpredT #|Γ|) Γ Γ eq_refl).
Qed.

Lemma ctxT_app Γ Δ :
  on_free_vars_ctx xpredT Γ -> on_free_vars_ctx xpredT Δ -> on_free_vars_ctx xpredT (Γ ,,, Δ).
Proof. by move=> h1 h2; rw on_free_vars_ctx_app h1 ctxT_shift h2. Qed.

Lemma ctxT_vass Γ na A :
  on_free_vars_ctx xpredT Γ -> on_free_vars xpredT A -> on_free_vars_ctx xpredT (Γ ,, vass na A).
Proof.
  by move=> h hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= fvT_shift hA.
Qed.

Lemma ctxT_vdef Γ na d A :
  on_free_vars_ctx xpredT Γ -> on_free_vars xpredT d -> on_free_vars xpredT A ->
  on_free_vars_ctx xpredT (Γ ,, vdef na d A).
Proof.
  by move=> h hd hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= !fvT_shift hA hd.
Qed.

Lemma red_fvT (Σ : global_env) {wfΣ : wf Σ} Γ t u :
  on_free_vars_ctx xpredT Γ -> on_free_vars xpredT t -> red Σ Γ t u -> on_free_vars xpredT u.
Proof.
  move=> hΓ ht h.
  exact: (@PCUICClosedTyp.red_on_free_vars _ _ (Σ, Monomorphic_ctx) _ _ _ wfΣ h ht (ctxT_on_ctx _ hΓ)).
Qed.

Lemma All2_prew_fvT (HR : rew_rules_ok R) (Σ : global_env) l l' :
  All2 (prew Σ) l l' -> forallb (on_free_vars xpredT) l -> forallb (on_free_vars xpredT) l'.
Proof.
  elim=> //= x y l0 l0' hxy _ ih /andP[hx hl].
  by rw (prew_on_free_vars HR _ _ _ _ hxy hx) (ih hl).
Qed.

Lemma ctxT_inst_case (HR : rew_rules_ok R) (Σ : global_env) Γ pars pars' ui ctx :
  on_free_vars_ctx xpredT Γ -> forallb (on_free_vars xpredT) pars ->
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pars| ctx ->
  All2 (prew Σ) pars pars' ->
  on_free_vars_ctx xpredT (Γ ,,, inst_case_context pars' ui ctx).
Proof.
  move=> hΓ hp hc ha; apply: on_free_vars_ctx_inst_case_context => //.
  - by have := All2_prew_fvT HR _ _ _ ha hp; apply: forallb_impl => x _; rw fvT_shift.
  - by rw -(All2_length ha) -test_context_k_closed_on_free_vars_ctx.
Qed.

(** Iterating [rr_red1]: a left-hand side whose arguments reduce. *)
Lemma rew_step_red_one (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ kn ui pre x y l u :
  rew_env Σ -> on_free_vars_ctx xpredT Γ -> forallb (on_free_vars xpredT) (pre ++ x :: l) ->
  rew_step Σ (mkApps (tConst kn ui) (pre ++ x :: l)) u -> red Σ Γ x y ->
  ∑ u', rew_step Σ (mkApps (tConst kn ui) (pre ++ y :: l)) u' × red Σ Γ u u'.
Proof.
  move=> henv hΓ + + h; elim: h u => {x y}.
  - move=> x y h u hw hr.
    apply: (rr_red1 HR _ _ _ _ _ _ _ henv (ctxT_on_ctx _ hΓ) hw hr).
    by apply: OnOne2_app; constructor.
  - by move=> x u _ hr; exists u; split => //; exact: rt_refl.
  - move=> x y z hxy ih1 _ ih2 u hw hr.
    have [u1 [hr1 h1]] := ih1 _ hw hr.
    have hw1 : forallb (on_free_vars xpredT) (pre ++ y :: l).
    { move: hw; rw !forallb_app /= => /andP[-> /andP[hx ->]].
      by rw (red_fvT Σ Γ x y hΓ hx hxy). }
    have [u2 [hr2 h2]] := ih2 _ hw1 hr1.
    by exists u2; split => //; exact: red_trans h1 h2.
Qed.

Lemma rew_step_red_args_gen (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ kn ui pre args
    args' u :
  rew_env Σ -> on_free_vars_ctx xpredT Γ -> forallb (on_free_vars xpredT) (pre ++ args) ->
  rew_step Σ (mkApps (tConst kn ui) (pre ++ args)) u ->
  All2 (red Σ Γ) args args' ->
  ∑ u', rew_step Σ (mkApps (tConst kn ui) (pre ++ args')) u' × red Σ Γ u u'.
Proof.
  move=> henv hΓ hw hr h; elim: h pre u hw hr => [|x y l l' hxy _ ih] pre u hw hr.
  - by exists u; split => //; exact: rt_refl.
  - have [u1 [hr1 h1]] := rew_step_red_one HR Σ Γ kn ui pre x y l u henv hΓ hw hr hxy.
    have e : pre ++ y :: l = (pre ++ [y]) ++ l by rw -app_assoc.
    rw e in hr1.
    have hw1 : forallb (on_free_vars xpredT) ((pre ++ [y]) ++ l).
    { move: hw; rw -app_assoc !forallb_app /= => /andP[-> /andP[hx ->]].
      by rw (red_fvT Σ Γ x y hΓ hx hxy). }
    have [u2 [hr2 h2]] := ih _ _ hw1 hr1.
    move: hr2; rw -app_assoc /= => hr2.
    by exists u2; split => //; exact: red_trans h1 h2.
Qed.

Lemma rew_step_red_args (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ kn ui args args' u :
  rew_env Σ -> on_free_vars_ctx xpredT Γ -> forallb (on_free_vars xpredT) args ->
  rew_step Σ (mkApps (tConst kn ui) args) u -> All2 (red Σ Γ) args args' ->
  ∑ u', rew_step Σ (mkApps (tConst kn ui) args') u' × red Σ Γ u u'.
Proof. exact: (rew_step_red_args_gen HR Σ Γ kn ui []). Qed.

(** ** Contexts *)

Lemma prew_ctx_vass (Σ : global_env) Γ Γ' na na' A A' :
  prew_ctx Σ Γ Γ' -> prew_ctx Σ (Γ ,, vass na A) (Γ' ,, vass na' A').
Proof. by move=> h; constructor. Qed.

Lemma prew_ctx_vdef (Σ : global_env) Γ Γ' na na' d d' A A' :
  prew_ctx Σ Γ Γ' -> prew Σ d d' -> prew_ctx Σ (Γ ,, vdef na d A) (Γ' ,, vdef na' d' A').
Proof. by move=> h hd; constructor. Qed.

Lemma prew_ctx_app (Σ : global_env) Γ Γ' Δ Δ' :
  prew_ctx Σ Γ Γ' -> prew_ctx Σ Δ Δ' -> prew_ctx Σ (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. by move=> h1 h2; apply: All2_app. Qed.

Lemma prew_ctx_mapi_rec (Σ : global_env) (f : nat -> def term -> context_decl)
    (m m' : mfixpoint term) n :
  (forall i d, decl_body (f i d) = None) -> #|m| = #|m'| ->
  prew_ctx Σ (mapi_rec f m n) (mapi_rec f m' n).
Proof.
  move=> hf; elim: m m' n => [|d m ih] [|d' m'] n //=; first by constructor.
  move=> [e]; constructor; last exact: ih.
  by rw /prew_decl !hf.
Qed.

Lemma prew_ctx_fix_context (Σ : global_env) (m m' : mfixpoint term) :
  #|m| = #|m'| -> prew_ctx Σ (fix_context m) (fix_context m').
Proof. by move=> e; apply: All2_rev; apply: prew_ctx_mapi_rec. Qed.

(** ** Inversion helpers *)

Lemma prew_mkApps_construct_inv (Σ : global_env) i k u args t :
  prew Σ (mkApps (tConstruct i k u) args) t ->
  ∑ args', (t = mkApps (tConstruct i k u) args') × All2 (prew Σ) args args'.
Proof.
  move=> h.
  have [f' [args' [-> hf ha]]] :=
    prew_mkApps_inv Σ (tConstruct i k u) args t erefl (fun _ _ => ltac:(discriminate)) h.
  have -> := prew_atom_inv Σ (tConstruct i k u) f' I hf.
  by exists args'.
Qed.

Definition fixrel (Σ : global_env) (d d' : def term) : Type :=
  prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
  (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg)).

Lemma All2_forallb_impl {A B} (P : A -> B -> Type) (f : A -> bool) (g : B -> bool) l l' :
  All2 P l l' -> (forall x y, P x y -> f x -> g y) -> forallb f l -> forallb g l'.
Proof. by move=> h hfg; elim: h => //= x y l0 l0' hxy _ ih /andP[/(hfg _ _ hxy) -> /ih]. Qed.

Lemma ctxT_fix (HR : rew_rules_ok R) (Σ : global_env) mfix mfix' :
  All2 (fixrel Σ) mfix mfix' ->
  forallb (test_def (on_free_vars xpredT) (on_free_vars (shiftnP #|mfix| xpredT))) mfix ->
  on_free_vars_ctx xpredT (fix_context mfix').
Proof.
  move=> h hw; apply: on_free_vars_fix_context; apply: forallb_All.
  have {}hw : forallb (test_def (on_free_vars xpredT) (on_free_vars xpredT)) mfix.
  { by move: hw; apply: forallb_impl => d _; rw /test_def fvT_shift. }
  have -> : #|mfix'| = #|mfix| by rw (All2_length h).
  move: hw; apply: (All2_forallb_impl _ _ _ _ _ h) => d d' [ht [hb _]] /andP[hwt hwb].
  by rw /test_def fvT_shift (prew_on_free_vars HR _ _ _ _ ht hwt) (prew_on_free_vars HR _ _ _ _ hb hwb).
Qed.

Lemma prew_mkApps_fix_inv (Σ : global_env) mfix idx args t :
  prew Σ (mkApps (tFix mfix idx) args) t ->
  ∑ mfix' args', [× t = mkApps (tFix mfix' idx) args', All2 (fixrel Σ) mfix mfix' &
    All2 (prew Σ) args args'].
Proof.
  move=> h.
  have [f' [args' [-> hf ha]]] :=
    prew_mkApps_inv Σ (tFix mfix idx) args t erefl (fun _ _ => ltac:(discriminate)) h.
  move: hf => /prew_tFix_inv [mfix' [-> hm]].
  by exists mfix', args'.
Qed.

Lemma prew_mkApps_cofix_inv (Σ : global_env) mfix idx args t :
  prew Σ (mkApps (tCoFix mfix idx) args) t ->
  ∑ mfix' args', [× t = mkApps (tCoFix mfix' idx) args', All2 (fixrel Σ) mfix mfix' &
    All2 (prew Σ) args args'].
Proof.
  move=> h.
  have [f' [args' [-> hf ha]]] :=
    prew_mkApps_inv Σ (tCoFix mfix idx) args t erefl (fun _ _ => ltac:(discriminate)) h.
  move: hf => /prew_tCoFix_inv [mfix' [-> hm]].
  by exists mfix', args'.
Qed.

Lemma prew_array_inv (Σ : global_env) arr t :
  prew Σ (tPrim (primArray; primArrayModel arr)) t ->
  ∑ arr', (t = tPrim (primArray; primArrayModel arr')) ×
    [× arr.(array_universe) = arr'.(array_universe),
       prew Σ arr.(array_default) arr'.(array_default),
       prew Σ arr.(array_type) arr'.(array_type) &
       All2 (prew Σ) arr.(array_value) arr'.(array_value)].
Proof.
  move=> /prew_tPrim_inv [p' [-> h]].
  depelim h.
  by exists a'; split.
Qed.

Lemma rr (Σ : global_env) Γ t : red Σ Γ t t.
Proof. exact: rt_refl. Qed.

(** ** The cases of [red1_prew] *)

(** The property, for a [red1] step from [t] to [t1] in [Γ]. *)
Definition commP (Σ : global_env) Γ t t1 : Type :=
  noevar t -> on_free_vars xpredT t -> forall Γ' t2, on_free_vars_ctx xpredT Γ' ->
  prew_ctx Σ Γ Γ' -> prew Σ t t2 ->
  ∑ v, prew Σ t1 v × red Σ Γ' t2 v.

Section Cases.
Context (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} (henv : rew_env Σ).

Lemma c_beta Γ na A b a : commP Σ Γ (tApp (tLambda na A b) a) (b {0 := a}).
Proof.
  move=> /= /andP[/andP[_ hnb] _] _ Γ' t2 _ hΓ
    /prew_tApp_inv [[f' [a' [-> hf ha]]]|[kn [ui [args [args' [E _ _]]]]]].
  - move: hf => /prew_tLambda_inv [A' [b' [-> _ hb]]].
    exists (b' {0 := a'}); split; first exact: (prew_subst10 HR).
    by apply: rt_step; apply: red_beta.
  - by exfalso; apply: tApp_mkApps_tConst_false E => // ? ? [].
Qed.

Lemma c_zeta Γ na b A b' : commP Σ Γ (tLetIn na b A b') (b' {0 := b}).
Proof.
  move=> /= /andP[_ hnb] _ Γ' t2 _ hΓ /prew_tLetIn_inv [d2 [A2 [b2 [-> hd _ hb]]]].
  exists (b2 {0 := d2}); split; first exact: (prew_subst10 HR).
  by apply: rt_step; apply: red_zeta.
Qed.

Lemma c_rel Γ i body :
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  commP Σ Γ (tRel i) (lift0 (S i) body).
Proof.
  move=> hi _ _ Γ' t2 _ hΓ h.
  have -> := prew_atom_inv Σ (tRel i) t2 I h.
  move: hi; case E: (nth_error Γ i) => [d|] //= [hb].
  have [d' [E' hd]] := All2_nth_error_Some _ _ hΓ E.
  move: hd; rw /prew_decl hb; case hb': (decl_body d') => [b'|] // hp.
  exists (lift0 (S i) b'); split; first exact: (prew_lift HR).
  by apply: rt_step; apply: red_rel; rw E' /= hb'.
Qed.

Lemma c_iota Γ ci c u args p brs br :
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  commP Σ Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
    (iota_red ci.(ci_npar) p args br).
Proof.
  move=> hbr hlen /= /andP[/andP[/andP[/andP[hnp _] _] _] hnbrs] _ Γ' t2 _ hΓ
    /prew_tCase_inv [p' [c' [brs' [-> hpar [hu hctx] [hret hc] hbrs]]]].
  move/andP: (forallb_nth_error_some _ _ _ _ hnbrs hbr) => [hnc hnb].
  have [args' [-> hargs]] := prew_mkApps_construct_inv _ _ _ _ _ _ hc.
  have [br' [hbr' [ectx hbody]]] := All2_nth_error_Some _ _ hbrs hbr.
  exists (iota_red ci.(ci_npar) p' args' br'); split.
  - exact: (prew_iota_red HR).
  - apply: rt_step; apply: red_iota => //.
    by rw -(All2_length hargs) hlen ectx.
Qed.

Lemma c_fix Γ mfix idx args narg fn :
  unfold_fix mfix idx = Some (narg, fn) -> is_constructor narg args = true ->
  commP Σ Γ (mkApps (tFix mfix idx) args) (mkApps fn args).
Proof.
  move=> hu hc hn; move: hn; rw noevar_mkApps /= => /andP[hnm _] _ Γ' t2 _ hΓ
    /prew_mkApps_fix_inv [mfix' [args' [-> hm ha]]].
  have [fn' [hu' hfn]] := prew_unfold_fix HR Σ _ _ _ _ _ hm hnm hu.
  exists (mkApps fn' args'); split; first exact: prew_mkApps.
  apply: rt_step; apply: red_fix hu' _.
  exact: prew_is_constructor ha hc.
Qed.

Lemma c_cofix_case Γ ci p mfix idx args narg fn brs :
  unfold_cofix mfix idx = Some (narg, fn) ->
  commP Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) (tCase ci p (mkApps fn args) brs).
Proof.
  move=> hu hn _ Γ' t2 _ hΓ
    /prew_tCase_inv [p' [c' [brs' [-> hpar [eu hctx] [hret hc] hbrs]]]].
  have hnm : forallb (test_def noevar noevar) mfix.
  { by move: hn => /= /andP[/andP[_ /noevar_mkApps_head]]. }
  move: hc => /prew_mkApps_cofix_inv [mfix' [args' [-> hm ha]]].
  have [fn' [hu' hfn]] := prew_unfold_cofix HR Σ _ _ _ _ _ hm hnm hu.
  exists (tCase ci p' (mkApps fn' args') brs'); split.
  - by apply: prew_case => //; apply: prew_mkApps.
  - by apply: rt_step; apply: red_cofix_case hu'.
Qed.

Lemma c_cofix_proj Γ p mfix idx args narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  commP Σ Γ (tProj p (mkApps (tCoFix mfix idx) args)) (tProj p (mkApps fn args)).
Proof.
  move=> hu hn; move: hn; rw /= noevar_mkApps /= => /andP[hnm _] _ Γ' t2 _ hΓ
    /prew_tProj_inv [c' [-> /prew_mkApps_cofix_inv [mfix' [args' [-> hm ha]]]]].
  have [fn' [hu' hfn]] := prew_unfold_cofix HR Σ _ _ _ _ _ hm hnm hu.
  exists (tProj p (mkApps fn' args')); split.
  - by apply: prew_proj; apply: prew_mkApps.
  - by apply: rt_step; apply: red_cofix_proj hu'.
Qed.

Lemma c_delta Γ c decl body :
  declared_constant Σ c decl -> forall u, cst_body decl = Some body ->
  commP Σ Γ (tConst c u) (subst_instance u body).
Proof.
  move=> hd u hb _ _ Γ' t2 _ hΓ /prew_tConst_inv [->|hr].
  - exists (subst_instance u body); split; first exact: prew_refl.
    by apply: rt_step; exact: (red_delta Σ Γ' c decl body hd u hb).
  - exfalso; have nb := rew_step_no_body (wfΣ := wfΣ) HR Σ c u [] t2 henv hr.
    by rw nb in hb.
Qed.

Lemma c_proj Γ p args u arg :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  commP Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)) arg.
Proof.
  move=> hn _ _ Γ' t2 _ hΓ /prew_tProj_inv [c' [-> /prew_mkApps_construct_inv [args' [-> ha]]]].
  have [arg' [hn' harg]] := All2_nth_error_Some _ _ ha hn.
  by exists arg'; split => //; apply: rt_step; apply: red_proj.
Qed.

Lemma c_abs_l Γ na M M' N :
  red1 Σ Γ M M' -> commP Σ Γ M M' -> commP Σ Γ (tLambda na M N) (tLambda na M' N).
Proof.
  move=> _ ih /= /andP[hnM _] /andP[hwM _] Γ' t2 hwΓ hΓ /prew_tLambda_inv [M2 [N2 [-> hM hN]]].
  have [v [hv hr]] := ih hnM hwM _ _ hwΓ hΓ hM.
  exists (tLambda na v N2); split; first exact: prew_lambda.
  exact: red_abs hr (rr _ _ _).
Qed.

Lemma c_abs_r Γ na M M' N :
  red1 Σ (Γ ,, vass na N) M M' -> commP Σ (Γ ,, vass na N) M M' ->
  commP Σ Γ (tLambda na N M) (tLambda na N M').
Proof.
  move=> _ ih /= /andP[_ hnM] /andP[hwN hwM] Γ' t2 hwΓ hΓ /prew_tLambda_inv [N2 [M2 [-> hN hM]]].
  move/fvT_shiftI in hwM.
  have hwΓ2 := ctxT_vass Γ' na N2 hwΓ (prew_on_free_vars HR _ _ _ _ hN hwN).
  have [v [hv hr]] := ih hnM hwM _ _ hwΓ2 (prew_ctx_vass Σ _ _ na na N N2 hΓ) hM.
  exists (tLambda na N2 v); split; first exact: prew_lambda.
  exact: red_abs (rr _ _ _) hr.
Qed.

Lemma c_letin_def Γ na b t b' r :
  red1 Σ Γ b r -> commP Σ Γ b r -> commP Σ Γ (tLetIn na b t b') (tLetIn na r t b').
Proof.
  move=> _ ih /= /andP[/andP[hnb _] _] /and3P[hwb _ _] Γ' t2 hwΓ hΓ /prew_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
  have [v [hv hr]] := ih hnb hwb _ _ hwΓ hΓ hd.
  exists (tLetIn na v A2 b2); split; first exact: prew_letin.
  exact: red_letin hr (rr _ _ _) (rr _ _ _).
Qed.

Lemma c_letin_ty Γ na b t b' r :
  red1 Σ Γ t r -> commP Σ Γ t r -> commP Σ Γ (tLetIn na b t b') (tLetIn na b r b').
Proof.
  move=> _ ih /= /andP[/andP[_ hnt] _] /and3P[_ hwt _] Γ' t2 hwΓ hΓ /prew_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
  have [v [hv hr]] := ih hnt hwt _ _ hwΓ hΓ hA.
  exists (tLetIn na d2 v b2); split; first exact: prew_letin.
  exact: red_letin (rr _ _ _) hr (rr _ _ _).
Qed.

Lemma c_letin_body Γ na b t b' r :
  red1 Σ (Γ ,, vdef na b t) b' r -> commP Σ (Γ ,, vdef na b t) b' r ->
  commP Σ Γ (tLetIn na b t b') (tLetIn na b t r).
Proof.
  move=> _ ih /= /andP[_ hnb] /and3P[hwd hwA hwb] Γ' t2 hwΓ hΓ /prew_tLetIn_inv [d2 [A2 [b2 [-> hd hA hb]]]].
  move/fvT_shiftI in hwb.
  have hwΓ2 := ctxT_vdef Γ' na d2 A2 hwΓ (prew_on_free_vars HR _ _ _ _ hd hwd)
    (prew_on_free_vars HR _ _ _ _ hA hwA).
  have [v [hv hr]] := ih hnb hwb _ _ hwΓ2 (prew_ctx_vdef Σ _ _ na na b d2 t A2 hΓ hd) hb.
  exists (tLetIn na d2 A2 v); split; first exact: prew_letin.
  exact: red_letin (rr _ _ _) (rr _ _ _) hr.
Qed.

Lemma c_case_param Γ ci p params' c brs :
  OnOne2 (Trel_conj (red1 Σ Γ) (commP Σ Γ)) p.(pparams) params' ->
  commP Σ Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
Proof.
  move=> h /= /andP[/andP[/andP[/andP[hnp _] _] _] _] /and5P[hwp _ _ _ _] Γ' t2 hwΓ hΓ
    /prew_tCase_inv [p2 [c2 [brs2 [-> hpar [hu hctx] [hret hc] hbrs]]]].
  have [pars3 [h1 h2]] := OnOne2_commute (fun x => noevar x && on_free_vars xpredT x) h hpar
    (forallb_andb2 _ _ _ hnp hwp)
    (fun x y z hn hq hp => hq.2 (andP hn).1 (andP hn).2 _ _ hwΓ hΓ hp) (rr Σ Γ').
  exists (tCase ci (set_pparams p2 pars3) c2 brs2); split.
  - exact: prew_case.
  - exact: red_case_pars.
Qed.

Lemma c_case_return Γ ci p preturn' c brs :
  red1 Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) preturn' ->
  commP Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) preturn' ->
  commP Σ Γ (tCase ci p c brs) (tCase ci (set_preturn p preturn') c brs).
Proof.
  move=> _ ih /= /andP[/andP[/andP[/andP[hnp hnctx] hnr] _] _] /and5P[hwp hwr hwctx _ _] Γ' t2 hwΓ hΓ
    /prew_tCase_inv [p2 [c2 [brs2 [-> hpar [hu hctx] [hret hc] hbrs]]]].
  have hΓ2 : prew_ctx Σ (Γ ,,, inst_case_predicate_context p)
      (Γ' ,,, inst_case_predicate_context p2).
  { apply: prew_ctx_app hΓ _; rw /inst_case_predicate_context hu hctx.
    by apply: (prew_ctx_inst_case_context HR) => //; rw -hctx. }
  have hwΓ2 : on_free_vars_ctx xpredT (Γ' ,,, inst_case_predicate_context p2).
  { rw /inst_case_predicate_context -hctx.
    exact: ctxT_inst_case HR Σ _ _ _ _ _ hwΓ hwp hwctx hpar. }
  move/fvT_shiftI in hwr.
  have [v [hv hr]] := ih hnr hwr _ _ hwΓ2 hΓ2 hret.
  exists (tCase ci (set_preturn p2 v) c2 brs2); split.
  - exact: prew_case.
  - exact: red_case_p.
Qed.

Lemma c_case_discr Γ ci p c c' brs :
  red1 Σ Γ c c' -> commP Σ Γ c c' -> commP Σ Γ (tCase ci p c brs) (tCase ci p c' brs).
Proof.
  move=> _ ih /= /andP[/andP[_ hnc] _] /and5P[_ _ _ hwc _] Γ' t2 hwΓ hΓ
    /prew_tCase_inv [p2 [c2 [brs2 [-> hpar [hu hctx] [hret hc] hbrs]]]].
  have [v [hv hr]] := ih hnc hwc _ _ hwΓ hΓ hc.
  exists (tCase ci p2 v brs2); split.
  - exact: prew_case.
  - exact: red_case_c.
Qed.

Lemma c_case_brs Γ ci p c brs brs' :
  OnOne2 (fun br br' =>
    on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, inst_case_branch_context p br))
      (commP Σ (Γ ,,, inst_case_branch_context p br))) bbody bcontext br br') brs brs' ->
  commP Σ Γ (tCase ci p c brs) (tCase ci p c brs').
Proof.
  move=> h /= /andP[/andP[/andP[/andP[hnp _] _] _] hnb] /and5P[hwp _ _ _ hwb] Γ' t2 hwΓ hΓ
    /prew_tCase_inv [p2 [c2 [brs2 [-> hpar [hu hctx] [hret hc] hbrs]]]].
  have hstep x y z :
    (test_context noevar x.(bcontext) && noevar x.(bbody)) &&
    (test_context_k (fun k => on_free_vars (closedP k xpredT)) #|pparams p| x.(bcontext) &&
     on_free_vars (shiftnP #|x.(bcontext)| xpredT) x.(bbody)) ->
    on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, inst_case_branch_context p x))
      (commP Σ (Γ ,,, inst_case_branch_context p x))) bbody bcontext x y ->
    (bcontext x = bcontext z) × prew Σ (bbody x) (bbody z) ->
    ∑ w, ((bcontext y = bcontext w) × prew Σ (bbody y) (bbody w)) ×
      on_Trel_eq (red Σ (Γ' ,,, inst_case_branch_context p2 z)) bbody bcontext z w.
  { move=> /andP[/andP[hnxc hnx] /andP[hwxc hwx]] [[_ ih] ey] [ez hz].
    move/fvT_shiftI in hwx.
    have hwΓ2 : on_free_vars_ctx xpredT (Γ' ,,, inst_case_branch_context p2 z).
    { rw /inst_case_branch_context -ez.
      exact: ctxT_inst_case HR Σ _ _ _ _ _ hwΓ hwp hwxc hpar. }
    have hΓ2 : prew_ctx Σ (Γ ,,, inst_case_branch_context p x)
        (Γ' ,,, inst_case_branch_context p2 z).
    { apply: prew_ctx_app hΓ _; rw /inst_case_branch_context hu ez.
      by apply: (prew_ctx_inst_case_context HR) => //; rw -ez. }
    have [v [hv hr]] := ih hnx hwx _ _ hwΓ2 hΓ2 hz.
    exists {| bcontext := bcontext z; bbody := v |}; split; split => //=.
    by rw -ey. }
  have [brs3 [h1 h2]] := OnOne2_commute _ h hbrs (forallb_andb2 _ _ _ hnb hwb) hstep (fun z => (rr _ _ _, erefl)).
  exists (tCase ci p2 c2 brs3); split.
  - exact: prew_case.
  - exact: red_case_brs.
Qed.

Lemma c_proj_red Γ p c c' :
  red1 Σ Γ c c' -> commP Σ Γ c c' -> commP Σ Γ (tProj p c) (tProj p c').
Proof.
  move=> _ ih /= hn hw Γ' t2 hwΓ hΓ /prew_tProj_inv [c2 [-> hc]].
  have [v [hv hr]] := ih hn hw _ _ hwΓ hΓ hc.
  exists (tProj p v); split; first exact: prew_proj.
  exact: red_proj_c.
Qed.

Lemma c_prod_l Γ na M1 M2 N1 :
  red1 Σ Γ M1 N1 -> commP Σ Γ M1 N1 -> commP Σ Γ (tProd na M1 M2) (tProd na N1 M2).
Proof.
  move=> _ ih /= /andP[hn _] /andP[hw _] Γ' t2 hwΓ hΓ /prew_tProd_inv [A2 [B2 [-> hA hB]]].
  have [v [hv hr]] := ih hn hw _ _ hwΓ hΓ hA.
  exists (tProd na v B2); split; first exact: prew_prod.
  exact: red_prod hr (rr _ _ _).
Qed.

Lemma c_prod_r Γ na M2 N2 M1 :
  red1 Σ (Γ ,, vass na M1) M2 N2 -> commP Σ (Γ ,, vass na M1) M2 N2 ->
  commP Σ Γ (tProd na M1 M2) (tProd na M1 N2).
Proof.
  move=> _ ih /= /andP[_ hn] /andP[hwA hw] Γ' t2 hwΓ hΓ /prew_tProd_inv [A2 [B2 [-> hA hB]]].
  move/fvT_shiftI in hw.
  have hwΓ2 := ctxT_vass Γ' na A2 hwΓ (prew_on_free_vars HR _ _ _ _ hA hwA).
  have [v [hv hr]] := ih hn hw _ _ hwΓ2 (prew_ctx_vass Σ _ _ na na M1 A2 hΓ) hB.
  exists (tProd na A2 v); split; first exact: prew_prod.
  exact: red_prod (rr _ _ _) hr.
Qed.

Lemma c_evar Γ ev l l' :
  OnOne2 (Trel_conj (red1 Σ Γ) (commP Σ Γ)) l l' -> commP Σ Γ (tEvar ev l) (tEvar ev l').
Proof. by []. Qed.

Lemma c_fix_ty Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (Trel_conj (red1 Σ Γ) (commP Σ Γ)) dtype
    (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  commP Σ Γ (tFix mfix0 idx) (tFix mfix1 idx).
Proof.
  move=> h /= hn hw Γ' t2 hwΓ hΓ /prew_tFix_inv [mfix2 [-> hm]].
  have hstep x y z : test_def noevar noevar x &&
      test_def (on_free_vars xpredT) (on_free_vars (shiftnP #|mfix0| xpredT)) x ->
    on_Trel_eq (Trel_conj (red1 Σ Γ) (commP Σ Γ)) dtype
      (fun x => (dname x, dbody x, rarg x)) x y -> fixrel Σ x z ->
    ∑ w, fixrel Σ y w ×
      on_Trel_eq (red Σ Γ') dtype (fun x => (dname x, dbody x, rarg x)) z w.
  { move=> /andP[/andP[hnx _] /andP[hwx _]] [[_ ih] [= en eb er]] [ht [hb [ezn ezr]]].
    have [v [hv hr]] := ih hnx hwx _ _ hwΓ hΓ ht.
    exists {| dname := dname z; dtype := v; dbody := dbody z; rarg := rarg z |}.
    split; [split; [|split; [|split]] | split].
    all: try done.
    - by rw -eb.
    - by rw -en.
    - by rw -er. }
  have [mfix3 [h1 h2]] := OnOne2_commute _ h hm (forallb_andb2 _ _ _ hn hw) hstep (fun z => (rr _ _ _, erefl)).
  exists (tFix mfix3 idx); split; first exact: prew_fix.
  exact: red_fix_ty.
Qed.

Lemma c_fix_body Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, fix_context mfix0))
    (commP Σ (Γ ,,, fix_context mfix0))) dbody
    (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1 ->
  commP Σ Γ (tFix mfix0 idx) (tFix mfix1 idx).
Proof.
  move=> h /= hn hw Γ' t2 hwΓ hΓ /prew_tFix_inv [mfix2 [-> hm]].
  have hΓ2 := prew_ctx_app Σ _ _ _ _ hΓ (prew_ctx_fix_context Σ mfix0 mfix2 (All2_length hm)).
  have hwΓ2 : on_free_vars_ctx xpredT (Γ' ,,, fix_context mfix2).
  { exact: ctxT_app hwΓ (ctxT_fix HR Σ _ _ hm hw). }
  have hstep x y z : test_def noevar noevar x &&
      test_def (on_free_vars xpredT) (on_free_vars (shiftnP #|mfix0| xpredT)) x ->
    on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, fix_context mfix0))
      (commP Σ (Γ ,,, fix_context mfix0))) dbody
      (fun x => (dname x, dtype x, rarg x)) x y -> fixrel Σ x z ->
    ∑ w, fixrel Σ y w ×
      on_Trel_eq (red Σ (Γ' ,,, fix_context mfix2)) dbody
        (fun x => (dname x, dtype x, rarg x)) z w.
  { move=> /andP[/andP[_ hnx] /andP[_ hwx]] [[_ ih] [= en et er]] [ht [hb [ezn ezr]]].
    move/fvT_shiftI in hwx.
    have [v [hv hr]] := ih hnx hwx _ _ hwΓ2 hΓ2 hb.
    exists {| dname := dname z; dtype := dtype z; dbody := v; rarg := rarg z |}.
    split; [split; [|split; [|split]] | split].
    all: try done.
    - by rw -et.
    - by rw -en.
    - by rw -er. }
  have [mfix3 [h1 h2]] := OnOne2_commute _ h hm (forallb_andb2 _ _ _ hn hw) hstep (fun z => (rr _ _ _, erefl)).
  exists (tFix mfix3 idx); split; first exact: prew_fix.
  exact: red_fix_body.
Qed.

Lemma c_cofix_ty Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (Trel_conj (red1 Σ Γ) (commP Σ Γ)) dtype
    (fun x => (dname x, dbody x, rarg x))) mfix0 mfix1 ->
  commP Σ Γ (tCoFix mfix0 idx) (tCoFix mfix1 idx).
Proof.
  move=> h /= hn hw Γ' t2 hwΓ hΓ /prew_tCoFix_inv [mfix2 [-> hm]].
  have hstep x y z : test_def noevar noevar x &&
      test_def (on_free_vars xpredT) (on_free_vars (shiftnP #|mfix0| xpredT)) x ->
    on_Trel_eq (Trel_conj (red1 Σ Γ) (commP Σ Γ)) dtype
      (fun x => (dname x, dbody x, rarg x)) x y -> fixrel Σ x z ->
    ∑ w, fixrel Σ y w ×
      on_Trel_eq (red Σ Γ') dtype (fun x => (dname x, dbody x, rarg x)) z w.
  { move=> /andP[/andP[hnx _] /andP[hwx _]] [[_ ih] [= en eb er]] [ht [hb [ezn ezr]]].
    have [v [hv hr]] := ih hnx hwx _ _ hwΓ hΓ ht.
    exists {| dname := dname z; dtype := v; dbody := dbody z; rarg := rarg z |}.
    split; [split; [|split; [|split]] | split].
    all: try done.
    - by rw -eb.
    - by rw -en.
    - by rw -er. }
  have [mfix3 [h1 h2]] := OnOne2_commute _ h hm (forallb_andb2 _ _ _ hn hw) hstep (fun z => (rr _ _ _, erefl)).
  exists (tCoFix mfix3 idx); split; first exact: prew_cofix.
  exact: red_cofix_ty.
Qed.

Lemma c_cofix_body Γ mfix0 mfix1 idx :
  OnOne2 (on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, fix_context mfix0))
    (commP Σ (Γ ,,, fix_context mfix0))) dbody
    (fun x => (dname x, dtype x, rarg x))) mfix0 mfix1 ->
  commP Σ Γ (tCoFix mfix0 idx) (tCoFix mfix1 idx).
Proof.
  move=> h /= hn hw Γ' t2 hwΓ hΓ /prew_tCoFix_inv [mfix2 [-> hm]].
  have hΓ2 := prew_ctx_app Σ _ _ _ _ hΓ (prew_ctx_fix_context Σ mfix0 mfix2 (All2_length hm)).
  have hwΓ2 : on_free_vars_ctx xpredT (Γ' ,,, fix_context mfix2).
  { exact: ctxT_app hwΓ (ctxT_fix HR Σ _ _ hm hw). }
  have hstep x y z : test_def noevar noevar x &&
      test_def (on_free_vars xpredT) (on_free_vars (shiftnP #|mfix0| xpredT)) x ->
    on_Trel_eq (Trel_conj (red1 Σ (Γ ,,, fix_context mfix0))
      (commP Σ (Γ ,,, fix_context mfix0))) dbody
      (fun x => (dname x, dtype x, rarg x)) x y -> fixrel Σ x z ->
    ∑ w, fixrel Σ y w ×
      on_Trel_eq (red Σ (Γ' ,,, fix_context mfix2)) dbody
        (fun x => (dname x, dtype x, rarg x)) z w.
  { move=> /andP[/andP[_ hnx] /andP[_ hwx]] [[_ ih] [= en et er]] [ht [hb [ezn ezr]]].
    move/fvT_shiftI in hwx.
    have [v [hv hr]] := ih hnx hwx _ _ hwΓ2 hΓ2 hb.
    exists {| dname := dname z; dtype := dtype z; dbody := v; rarg := rarg z |}.
    split; [split; [|split; [|split]] | split].
    all: try done.
    - by rw -et.
    - by rw -en.
    - by rw -er. }
  have [mfix3 [h1 h2]] := OnOne2_commute _ h hm (forallb_andb2 _ _ _ hn hw) hstep (fun z => (rr _ _ _, erefl)).
  exists (tCoFix mfix3 idx); split; first exact: prew_cofix.
  exact: red_cofix_body.
Qed.

Lemma c_array_val Γ arr value :
  OnOne2 (Trel_conj (red1 Σ Γ) (commP Σ Γ)) (array_value arr) value ->
  commP Σ Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_value arr value))).
Proof.
  move=> h /= /andP[_ hn] /andP[/andP[hw _] _] Γ' t2 hwΓ hΓ /prew_array_inv [arr' [-> [eu hd ht hv]]].
  have [vals [h1 h2]] := OnOne2_commute (fun x => noevar x && on_free_vars xpredT x) h hv
    (forallb_andb2 _ _ _ hn hw)
    (fun x y z hn hq hp => hq.2 (andP hn).1 (andP hn).2 _ _ hwΓ hΓ hp) (rr Σ Γ').
  exists (tPrim (primArray; primArrayModel (set_array_value arr' vals))); split.
  - by apply: prew_prim; constructor.
  - exact: red_primArray_value.
Qed.

Lemma c_array_def Γ arr d :
  red1 Σ Γ (array_default arr) d -> commP Σ Γ (array_default arr) d ->
  commP Σ Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_default arr d))).
Proof.
  move=> _ ih /= /andP[/andP[_ hn] _] /andP[/andP[_ hw] _] Γ' t2 hwΓ hΓ /prew_array_inv [arr' [-> [eu hd ht hv]]].
  have [v [hv' hr]] := ih hn hw _ _ hwΓ hΓ hd.
  exists (tPrim (primArray; primArrayModel (set_array_default arr' v))); split.
  - by apply: prew_prim; constructor.
  - exact: red_primArray_default.
Qed.

Lemma c_array_type Γ arr ty :
  red1 Σ Γ (array_type arr) ty -> commP Σ Γ (array_type arr) ty ->
  commP Σ Γ (tPrim (primArray; primArrayModel arr))
    (tPrim (primArray; primArrayModel (set_array_type arr ty))).
Proof.
  move=> _ ih /= /andP[/andP[hn _] _] /andP[_ hw] Γ' t2 hwΓ hΓ /prew_array_inv [arr' [-> [eu hd ht hv]]].
  have [v [hv' hr]] := ih hn hw _ _ hwΓ hΓ ht.
  exists (tPrim (primArray; primArrayModel (set_array_type arr' v))); split.
  - by apply: prew_prim; constructor.
  - exact: red_primArray_type.
Qed.

(** A rule step at the root of an application: the reduced argument is
    the last one ([c_app_r]) or among the previous ones ([c_app_l]);
    the rule is replayed after the [red] steps of the arguments
    ([rew_step_red_args], from [rr_red1]). *)
Lemma c_app_l Γ M1 N1 M2 :
  red1 Σ Γ M1 N1 -> commP Σ Γ M1 N1 -> commP Σ Γ (tApp M1 M2) (tApp N1 M2).
Proof.
  move=> hred ih /= /andP[hn1 _] /andP[hw1 hw2] Γ' t2 hwΓ hΓ
    /prew_tApp_inv [[f' [a' [-> hf ha]]]|[kn [ui [args [args2 [E ha hr]]]]]].
  - have [v [hv hr]] := ih hn1 hw1 _ _ hwΓ hΓ hf.
    exists (tApp v a'); split; first exact: prew_app.
    exact: red_app hr (rr _ _ _).
  - have [args0 [eargs eM]] := tApp_mkApps_tConst _ _ _ _ _ E; subst args M1.
    have nb := rew_step_no_body (wfΣ := wfΣ) HR Σ _ _ _ _ henv hr.
    have [r1 [r2 [er [ha0 ha1]]]] := All2_app_inv_l _ _ _ _ _ _ ha; subst args2.
    have [a2 [er2 hM2]] := All2_singleton_l _ _ ha1; subst r2.
    have [args0' [eN hl]] := red1_mkApps_tConst _ _ _ _ _ _ nb hred; subst N1.
    have [v [hv hrv]] := ih hn1 hw1 _ (mkApps (tConst kn ui) r1) hwΓ hΓ
      (prew_mkApps _ _ _ _ _ (prew_const Σ kn ui) ha0).
    have [l3 [ev hl3]] := red_mkApps_tConst _ _ _ _ _ _ nb hrv; subst v.
    have hlt : #|args0'| < #|r1 ++ [a2]|.
    { rw length_app /= -(All2_length ha0) -(OnOne2_length hl); lia. }
    have [args3 [/mkApps_tConst_eq [_ _ e3] hp3]] :=
      prew_mkApps_tConst_inv HR Σ kn ui ui args0' (r1 ++ [a2]) t2 _ hr hlt hv.
    subst args3.
    have hall : All2 (red Σ Γ') (r1 ++ [a2]) (l3 ++ [a2]).
    { apply: All2_app => //; apply: All2_cons; [exact: rr|exact: All2_nil]. }
    have hwa : forallb (on_free_vars xpredT) (r1 ++ [a2]).
    { apply: (All2_prew_fvT HR _ _ _ ha).
      have hw1' : on_free_vars xpredT (mkApps (tConst kn ui) args0) := hw1.
      have hw2' : on_free_vars xpredT M2 := hw2.
      rw forallb_app /= hw2' andb_true_r.
      rw andb_true_r; move: hw1'; rw on_free_vars_mkApps => /andP[] //. }
    have [u' [hr' hred']] :=
      rew_step_red_args HR Σ (wfΣ := wfΣ) Γ' _ _ _ _ _ henv hwΓ hwa hr hall.
    exists u'; split => //.
    have -> : tApp (mkApps (tConst kn ui) args0') M2 = mkApps (tConst kn ui) (args0' ++ [M2]).
    { by rw mkApps_app. }
    apply: prew_rule hr'; apply: All2_app => //.
    all: by apply: All2_cons; [exact: hM2|exact: All2_nil].
Qed.

Lemma c_app_r Γ M2 N2 M1 :
  red1 Σ Γ M2 N2 -> commP Σ Γ M2 N2 -> commP Σ Γ (tApp M1 M2) (tApp M1 N2).
Proof.
  move=> hred ih /= /andP[_ hn2] /andP[hw1 hw2] Γ' t2 hwΓ hΓ
    /prew_tApp_inv [[f' [a' [-> hf ha]]]|[kn [ui [args [args2 [E ha hr]]]]]].
  - have [v [hv hr]] := ih hn2 hw2 _ _ hwΓ hΓ ha.
    exists (tApp f' v); split; first exact: prew_app.
    exact: red_app (rr _ _ _) hr.
  - have [args0 [eargs eM]] := tApp_mkApps_tConst _ _ _ _ _ E; subst args M1.
    have [r1 [r2 [er [ha0 ha1]]]] := All2_app_inv_l _ _ _ _ _ _ ha; subst args2.
    have [a2 [er2 hM2]] := All2_singleton_l _ _ ha1; subst r2.
    have [w [hw hrw]] := ih hn2 hw2 _ _ hwΓ hΓ hM2.
    have hall : All2 (red Σ Γ') (r1 ++ [a2]) (r1 ++ [w]).
    { apply: All2_app; first exact: All2_red_refl.
      by apply: All2_cons; [exact: hrw|exact: All2_nil]. }
    have hwa : forallb (on_free_vars xpredT) (r1 ++ [a2]).
    { apply: (All2_prew_fvT HR _ _ _ ha).
      have hw1' : on_free_vars xpredT (mkApps (tConst kn ui) args0) := hw1.
      have hw2' : on_free_vars xpredT M2 := hw2.
      rw forallb_app /= hw2' andb_true_r.
      rw andb_true_r; move: hw1'; rw on_free_vars_mkApps => /andP[] //. }
    have [u' [hr' hred']] :=
      rew_step_red_args HR Σ (wfΣ := wfΣ) Γ' _ _ _ _ _ henv hwΓ hwa hr hall.
    exists u'; split => //.
    have -> : tApp (mkApps (tConst kn ui) args0) N2 = mkApps (tConst kn ui) (args0 ++ [N2]).
    { by rw mkApps_app. }
    apply: prew_rule hr'; apply: All2_app => //.
    all: by apply: All2_cons; [exact: hw|exact: All2_nil].
Qed.

Lemma red1_commP Γ t t1 : red1 Σ Γ t t1 -> commP Σ Γ t t1.
Proof.
  apply: (red1_ind_all Σ (commP Σ)).
  - exact: c_beta.
  - exact: c_zeta.
  - exact: c_rel.
  - exact: c_iota.
  - exact: c_fix.
  - exact: c_cofix_case.
  - exact: c_cofix_proj.
  - exact: c_delta.
  - exact: c_proj.
  - exact: c_abs_l.
  - exact: c_abs_r.
  - exact: c_letin_def.
  - exact: c_letin_ty.
  - exact: c_letin_body.
  - exact: c_case_param.
  - exact: c_case_return.
  - exact: c_case_discr.
  - exact: c_case_brs.
  - exact: c_proj_red.
  - exact: c_app_l.
  - exact: c_app_r.
  - exact: c_prod_l.
  - exact: c_prod_r.
  - exact: c_evar.
  - exact: c_fix_ty.
  - exact: c_fix_body.
  - exact: c_cofix_ty.
  - exact: c_cofix_body.
  - exact: c_array_val.
  - exact: c_array_def.
  - exact: c_array_type.
Qed.

End Cases.

(** ** Main statements *)

Lemma red1_prew (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ Γ' t t1 t2 :
  rew_env Σ -> noevar t -> on_free_vars xpredT t -> on_free_vars_ctx xpredT Γ' ->
  red1 Σ Γ t t1 -> prew_ctx Σ Γ Γ' -> prew Σ t t2 ->
  ∑ v, prew Σ t1 v × red Σ Γ' t2 v.
Proof.
  move=> henv hn hw hwΓ h hΓ.
  exact: (red1_commP (wfΣ := wfΣ) HR Σ henv _ _ _ h hn hw _ _ hwΓ hΓ).
Qed.

(** Strip lemma. *)
Lemma red_prew_strip (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ t t1 t2 :
  rew_env Σ -> noevar_env Σ -> noevar_ctx Γ -> on_free_vars_ctx xpredT Γ -> noevar t ->
  on_free_vars xpredT t -> red Σ Γ t t1 -> prew Σ t t2 -> ∑ v, prew Σ t1 v × red Σ Γ t2 v.
Proof.
  move=> henv hΣ hΓ hwΓ hn hw h; elim: h hn hw t2 => {t t1}.
  - move=> x y h hn hw t2 hp.
    exact: (red1_prew (wfΣ := wfΣ) HR Σ Γ Γ x y t2 henv hn hw hwΓ h (prew_ctx_refl Σ Γ) hp).
  - by move=> x _ _ t2 hp; exists t2; split => //; exact: rr.
  - move=> x y z hxy ih1 _ ih2 hn hw t2 hp.
    have [v1 [hv1 hr1]] := ih1 hn hw _ hp.
    have [v2 [hv2 hr2]] := ih2 (red_noevar Σ Γ x y hΣ hΓ hn hxy)
      (red_fvT (wfΣ := wfΣ) Σ Γ x y hwΓ hw hxy) _ hv1.
    by exists v2; split => //; exact: red_trans hr1 hr2.
Qed.

(** [red] and [rews] commute. *)
Lemma red_rews_commute (HR : rew_rules_ok R) (Σ : global_env) {wfΣ : wf Σ} Γ t t1 t2 :
  rew_env Σ -> noevar_env Σ -> noevar_ctx Γ -> on_free_vars_ctx xpredT Γ -> noevar t ->
  on_free_vars xpredT t -> red Σ Γ t t1 -> rews Σ Γ t t2 ->
  ∑ v, rews Σ Γ t1 v × red Σ Γ t2 v.
Proof.
  move=> henv hΣ hΓ hwΓ hn hw h /(rews_prews HR Σ Γ t t2 henv) hp.
  suff [v [hv hr]] : ∑ v, clos_refl_trans (@prew R Σ) t1 v × red Σ Γ t2 v.
  { by exists v; split => //; exact: prews_rews hv. }
  elim: hp t1 h hn hw => {t t2}.
  - move=> x y hxy t1 h hn hw.
    have [v [hv hr]] := red_prew_strip (wfΣ := wfΣ) HR Σ Γ x t1 y henv hΣ hΓ hwΓ hn hw h hxy.
    by exists v; split; [constructor 1|].
  - by move=> x t1 h _ _; exists t1; split => //; exact: rt_refl.
  - move=> x y z hxy ih1 _ ih2 t1 h hn hw.
    have [v1 [hv1 hr1]] := ih1 _ h hn hw.
    have /andP[hny hwy] : noevar y && on_free_vars xpredT y.
    { clear ih1 ih2 h hv1 hr1; elim: hxy hn hw => [a b hab|a|a b c _ i1 _ i2] ha hwa.
      - by rw (prew_noevar HR Σ a b ha hab) (prew_on_free_vars HR _ _ _ _ hab hwa).
      - by rw ha hwa.
      - by move: (i1 ha hwa) => /andP[hb hwb]; exact: i2 hb hwb. }
    have [v2 [hv2 hr2]] := ih2 _ hr1 hny hwy.
    by exists v2; split => //; exact: rt_trans hv1 hv2.
Qed.

End Commute.
