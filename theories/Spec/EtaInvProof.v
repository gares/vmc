(** * Eta: the inversions of [RewMeta.eta_inv_x]

    [eix_heads_proof] and [eix_prod_proof], the two fields of
    [RewMeta.eta_inv_x]: [=ηx] gives a common reduct of the erasures in
    the erased system ([convηx_ejoin_proof], EtaJoin.v), and back
    ([ejoin_convηx_proof], EtaJoinBack.v); a typed type whose erasure
    reduces to a product reduces to a product
    ([postpone_prod_gen_proof], EtaPostponeGenFinal.v).
    - The auxiliary rules have a symbol at the head of their left-hand
      side, a prefix of a rule's ([eta_rule_lhs]), so a step of the
      extended reduction with them, from a product, an applied inductive
      type or an applied symbol that no rule rewrites, is a congruence
      ([red1xp_prod_inv], [red1xp_ind_inv], [red1xp_axiom_inv]); so is an
      eta step ([peta_mkApps_inv]). Hence the reducts of such an erased
      head in the erased system are heads of the same shape, with reducts
      as components ([xes_prod_inv], [xes_ind_inv], [xes_axiom_inv]).
    - Equality up to universes relates heads of the same shape
      ([eq_term_upto_univ_mkApps_l_inv]).
    - A primitive type constant at the head of a typed term is such a
      symbol: it is declared ([typed_head_declared]), so it has no body
      ([prim_consts_wf]), and no rule rewrites it ([re_prim_type]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICNormal PCUICRedTypeIrrelevance.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import ConvEta EtaInv PrimRed RewRules RewTyping RewPrim RewMeta
     RewMetaProved RewPar RewParConfl RewCommute RewConfluence RewMetaRed RewMetaInj RewMetaInv
     RewTypingClosed RewMetaSRAll RewEvar EtaDefs EtaBasic EtaConfl EtaDom EtaJoin EtaJoinBack
     EtaPostponeGenFinal.
Import ListNotations.

Set Default Goal Selector "!".

Section Proof.
Context `{R : rew_rules} {cf : checker_flags}.

(** ** The left-hand sides of the auxiliary rules *)

Lemma lift_mkApps_tConst_inv n k t kn ui l :
  lift n k t = mkApps (tConst kn ui) l -> ∑ l', t = mkApps (tConst kn ui) l'.
Proof.
  elim/(@rev_ind term): l t => [|a l ih] t /=.
  - case: t => //= kn' ui' [-> ->]; by exists [].
  - rw mkApps_app /=; case: t => //= f x [ef _]; have [l' ->] := ih _ ef.
    by exists (l' ++ [x]); rw mkApps_app.
Qed.

Lemma app_lift_tConst_inv t kn ui args :
  tApp (lift0 1 t) (tRel 0) = mkApps (tConst kn ui) args ->
  ∑ l', t = mkApps (tConst kn ui) l'.
Proof.
  elim/(@rev_ind term): args => [|a args _] //=.
  rw mkApps_app /= => -[e _]; exact: lift_mkApps_tConst_inv e.
Qed.

(** The left-hand side of an auxiliary rule is a symbol applied to
    arguments, a prefix of the left-hand side of a rule. *)
Lemma eta_rule_lhs (HR : rew_rules_ok R) (Σ : global_env) t u :
  rew_env Σ -> eta_rule Σ t u ->
  ∑ kn ui args args' r, (t = mkApps (tConst kn ui) args) × rew_step Σ (mkApps (tConst kn ui) args') r.
Proof.
  move=> hE; elim=> {t u} [na D t r hr|na D t r _ [kn [ui [args [args' [r' [e hr]]]]]]].
  - have [kn [ui [args e]]] := rew_step_lhs HR Σ _ _ hE hr.
    have [l' ->] := app_lift_tConst_inv _ _ _ _ e.
    by exists kn, ui, l', args, r; split => //; rw -e.
  - have [l' ->] := app_lift_tConst_inv _ _ _ _ e.
    by exists kn, ui, l', args', r'.
Qed.

Lemma rewp_lhs (HR : rew_rules_ok R) (Σ : global_env) t u :
  rew_env Σ -> @rew_step (rew_rules_plus R) Σ t u -> ∑ kn ui args, t = mkApps (tConst kn ui) args.
Proof.
  move=> hE /= [h|h].
  - exact: rew_step_lhs HR Σ _ _ hE h.
  - by have [kn [ui [args [_ [_ [e _]]]]]] := eta_rule_lhs HR Σ _ _ hE h; exists kn, ui, args.
Qed.

(** A symbol that no rule rewrites is rewritten by no auxiliary rule. *)
Lemma rewp_axiom (HR : rew_rules_ok R) (Σ : global_env) kn :
  rew_env Σ -> (forall ui args u, rew_step Σ (mkApps (tConst kn ui) args) u -> False) ->
  forall ui args u, @rew_step (rew_rules_plus R) Σ (mkApps (tConst kn ui) args) u -> False.
Proof.
  move=> hE hn ui args u /= [h|h]; first exact: hn h.
  have [kn' [ui' [args' [args'' [r [e hr]]]]]] := eta_rule_lhs HR Σ _ _ hE h.
  move: e => /mkApps_eq_inj /(_ isT isT) [[ek eu] _]; subst kn' ui'.
  exact: hn hr.
Qed.

(** As [RewParConfl.rew1_prew], with the auxiliary rules. *)
Lemma rew1p_prew (HR : rew_rules_ok R) (Σ : global_env) Γ t u :
  rew_env Σ -> @rew1 (rew_rules_plus R) Σ Γ t u -> @prew (rew_rules_plus R) Σ t u.
Proof.
  move=> hΣ; elim=> {Γ t u} [Γ t u hr|Γ π t u _ ih].
  - have [kn [ui [args e]]] := rewp_lhs HR Σ t u hΣ hr; subst t.
    exact: prew_rule (All2_prew_refl _ _) hr.
  - exact: prew_zipc.
Qed.

(** ** One extended step from a head: a congruence *)

Lemma red1xp_prod_inv (HR : rew_rules_ok R) (Σ : global_env) Γ na A B T :
  rew_env Σ -> red1xp Σ Γ (tProd na A B) T ->
  ∑ A' B', [× T = tProd na A' B', redxp Σ Γ A A' & redxp Σ (Γ ,, vass na A) B B'].
Proof.
  move=> hE /red1x_red1_rew1 [h|h].
  - depelim h; solve_discr.
    + by exists N1, B; split; [|exact: rt_step (red1x_red1 _ _ _ _ h)|exact: rt_refl].
    + by exists A, N2; split; [|exact: rt_refl|exact: rt_step (red1x_red1 _ _ _ _ h)].
  - have /prew_tProd_inv [A' [B' [-> hA hB]]] := rew1p_prew HR Σ Γ _ _ hE h.
    by exists A', B'; split => //; apply: prew_redx.
Qed.

Lemma red1xp_ind_inv (HR : rew_rules_ok R) (Σ : global_env) Γ ind u args T :
  rew_env Σ -> red1xp Σ Γ (mkApps (tInd ind u) args) T ->
  ∑ args', (T = mkApps (tInd ind u) args') × All2 (redxp Σ Γ) args args'.
Proof.
  move=> hE /red1x_red1_rew1 [h|h].
  - have [args' [-> ha]] := red1_mkApps_tInd_inv Σ Γ ind u args T h.
    by exists args'; split => //; apply: OnOne2_red1_All2_redx.
  - have hp := rew1p_prew HR Σ Γ _ _ hE h.
    have [f' [args' [-> hf ha]]] :=
      prew_mkApps_inv (R := rew_rules_plus R) Σ (tInd ind u) args T isT (fun _ _ => ltac:(discriminate)) hp.
    rw (@prew_atom_inv _ Σ (tInd ind u) f' I hf).
    by exists args'; split => //; apply: All2_prew_redx.
Qed.

Lemma red1xp_axiom_inv (HR : rew_rules_ok R) (Σ : global_env) Γ kn ui args T :
  rew_env Σ -> no_body Σ kn ->
  (forall ui' args' u', rew_step Σ (mkApps (tConst kn ui') args') u' -> False) ->
  red1xp Σ Γ (mkApps (tConst kn ui) args) T ->
  ∑ args', (T = mkApps (tConst kn ui) args') × All2 (redxp Σ Γ) args args'.
Proof.
  move=> hE hb hn /red1x_red1_rew1 [h|h].
  - have [args' [-> ha]] := red1_mkApps_tConst Σ Γ kn ui args T hb h.
    by exists args'; split => //; apply: OnOne2_red1_All2_redx.
  - have [args' [-> ha]] := prew_mkApps_axiom Σ kn ui args T (rewp_axiom HR Σ kn hE hn)
      (rew1p_prew HR Σ Γ _ _ hE h).
    by exists args'; split => //; apply: All2_prew_redx.
Qed.

(** ** The erased system from a head *)

Lemma etas_xes (Σ : global_env) Γ t u : etas t u -> xes Σ Γ t u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - exact: rt_step (xe1_eta _ _ _ _ h).
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma peta_xes (Σ : global_env) Γ t u : peta t u -> xes Σ Γ t u.
Proof. by move=> h; apply: etas_xes; exact: peta_etas_proof. Qed.

Lemma redxp_xes (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env) Γ t u :
  rew_env Σ -> redxp Σ Γ t u -> xes Σ Γ (erase_dom t) (erase_dom u).
Proof.
  move=> hE; elim=> [x y h|x|x y z _ ih1 _ ih2].
  - case: (red1xp_erase_proof HR HE Σ Γ x y hE h) => [->|[u0 [h0 ->]]]; first exact: rt_refl.
    exact: rt_step (xe1_red _ _ _ _ h0).
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma xes_erased (Σ : global_env) Γ t u : erased t -> xes Σ Γ t u -> erased u.
Proof.
  move=> + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - case: x y / h hx => [x u0 _|x y h] hx; first exact: erased_erase_dom.
    exact: peta_erased (eta1_peta_proof _ _ h) hx.
  - exact: ih2 (ih1 hx).
Qed.

Lemma All2_xes_trans (Σ : global_env) Γ l l' l'' :
  All2 (xes Σ Γ) l l' -> All2 (xes Σ Γ) l' l'' -> All2 (xes Σ Γ) l l''.
Proof.
  move=> h; elim: h l'' => {l l'} [|x y l l' r _ ih] l'' h'; first exact: h'.
  inversion h' as [|? z ? l1 r' h'']; subst.
  by constructor; [exact: rt_trans r r'|exact: ih].
Qed.

Lemma All2_xes_refl (Σ : global_env) Γ l : All2 (xes Σ Γ) l l.
Proof. by elim: l => [|x l ih]; constructor => //; exact: rt_refl. Qed.

Lemma All2_redxp_xes (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env) Γ l l' :
  rew_env Σ -> map erase_dom l = l -> All2 (redxp Σ Γ) l l' -> All2 (xes Σ Γ) l (map erase_dom l').
Proof.
  move=> hE + h; elim: h => {l l'} [|x y l l' r _ ih] //= [ex el].
  constructor; last exact: ih el.
  by rw -{1}ex; exact: redxp_xes.
Qed.

Lemma peta_mkApps_inv f args u : peta_atom f -> peta (mkApps f args) u ->
  ∑ args', (u = mkApps f args') × All2 peta args args'.
Proof.
  move=> hf; elim/(@rev_ind term): args u => [|a args ih] u /=.
  - by move=> h; exists []; rw (peta_atom_inv _ _ h hf).
  - rw mkApps_app /= => /peta_tApp_inv [f' [a' [-> h1 h2]]].
    have [args' [-> ha]] := ih _ h1.
    exists (args' ++ [a']); rw mkApps_app; split => //.
    by apply: All2_app => //; constructor.
Qed.

Lemma erased_mkApps f args : ~~ isApp f -> erase_dom f = f -> erased (mkApps f args) ->
  map erase_dom args = args.
Proof.
  move=> hf ef; rw /erased erase_dom_mkApps ef => /mkApps_eq_inj.
  by case/(_ hf hf).
Qed.

(** One step from an applied atom whose extended steps are congruences. *)
Lemma xe1_mkApps_inv (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env) Γ f args T :
  rew_env Σ -> peta_atom f -> erase_dom f = f ->
  (forall T', red1xp Σ Γ (mkApps f args) T' ->
    ∑ args', (T' = mkApps f args') × All2 (redxp Σ Γ) args args') ->
  erased (mkApps f args) -> xe1 Σ Γ (mkApps f args) T ->
  ∑ args', (T = mkApps f args') × All2 (xes Σ Γ) args args'.
Proof.
  move=> hE hf ef hstep herd.
  have hf' : ~~ isApp f by case: f hf {ef hstep herd}.
  have ea := erased_mkApps _ _ hf' ef herd.
  move eT: (mkApps f args) => t0 h; case: t0 T / h eT => [t0 u0 h|t0 u0 h] eT; subst t0.
  - have [args' [-> ha]] := hstep _ h.
    exists (map erase_dom args'); split; first by rw erase_dom_mkApps ef.
    exact: All2_redxp_xes.
  - have [args' [-> ha]] := peta_mkApps_inv _ _ _ hf (eta1_peta_proof _ _ h).
    exists args'; split => //.
    by apply: (All2_impl ha) => x y; apply: peta_xes.
Qed.

Lemma xes_mkApps_inv (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env) Γ f args T :
  rew_env Σ -> peta_atom f -> erase_dom f = f ->
  (forall args T', red1xp Σ Γ (mkApps f args) T' ->
    ∑ args', (T' = mkApps f args') × All2 (redxp Σ Γ) args args') ->
  erased (mkApps f args) -> xes Σ Γ (mkApps f args) T ->
  ∑ args', (T = mkApps f args') × All2 (xes Σ Γ) args args'.
Proof.
  move=> hE hf ef hstep herd h; move E: (mkApps f args) h herd => t0 h.
  elim: h args E => {t0 T} [x y r|x|x y z h1 ih1 _ ih2] args E herd; subst x.
  - exact: xe1_mkApps_inv HR HE Σ Γ f args y hE hf ef (hstep args) herd r.
  - by exists args; split => //; apply: All2_xes_refl.
  - have [args1 [? r1]] := ih1 _ erefl herd; subst y.
    have [args2 [-> r2]] := ih2 _ erefl (xes_erased _ _ _ _ herd h1).
    by exists args2; split => //; apply: All2_xes_trans r1 r2.
Qed.

Lemma xes_vass_irr (Σ : global_env_ext) Γ na A na0 A0 t u :
  xes Σ (Γ ,, vass na A) t u -> xes Σ (Γ ,, vass na0 A0) t u.
Proof.
  apply: xes_pres_let_bodies.
  by constructor; [exact: All2_fold_pres_refl'|exact: tt].
Qed.

Lemma xe1_prod_inv (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext) Γ na A B T :
  rew_env Σ -> erased (tProd na A B) -> xe1 Σ Γ (tProd na A B) T ->
  ∑ na' A' B', [× T = tProd na' A' B', xes Σ Γ A A' &
    forall na0 A0, xes Σ (Γ ,, vass na0 A0) B B'].
Proof.
  move=> hE; rw /erased /= => -[_ eA eB].
  move eT: (tProd na A B) => t0 h; case: t0 T / h eT => [t0 u0 h|t0 u0 h] eT; subst t0.
  - have [A' [B' [-> hA hB]]] := red1xp_prod_inv HR Σ Γ na A B u0 hE h.
    exists eta_ann, (erase_dom A'), (erase_dom B'); split => //.
    + by rw -{1}eA; exact: redxp_xes.
    + move=> na0 A0; apply: (xes_vass_irr _ _ na A); rw -{1}eB; exact: redxp_xes HR HE Σ _ _ _ hE hB.
  - have [A' [B' [-> hA hB]]] := peta_tProd_inv _ _ _ _ (eta1_peta_proof _ _ h).
    by exists na, A', B'; split => //; [exact: peta_xes|move=> *; exact: peta_xes].
Qed.

Lemma xes_prod_inv (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext) Γ na A B T :
  rew_env Σ -> erased (tProd na A B) -> xes Σ Γ (tProd na A B) T ->
  ∑ na' A' B', [× T = tProd na' A' B', xes Σ Γ A A' &
    forall na0 A0, xes Σ (Γ ,, vass na0 A0) B B'].
Proof.
  move=> hE herd h; move E: (tProd na A B) h herd => t0 h.
  elim: h na A B E => {t0 T} [x y r|x|x y z h1 ih1 _ ih2] na A B E herd; subst x.
  - exact: xe1_prod_inv HR HE Σ Γ na A B y hE herd r.
  - by exists na, A, B; split; [|exact: rt_refl|move=> *; exact: rt_refl].
  - have [na1 [A1 [B1 [? rA1 rB1]]]] := ih1 _ _ _ erefl herd; subst y.
    have [na2 [A2 [B2 [-> rA2 rB2]]]] := ih2 _ _ _ erefl (xes_erased _ _ _ _ herd h1).
    exists na2, A2, B2; split; [by []|exact: rt_trans rA1 rA2|].
    by move=> na0 A0; exact: rt_trans (rB1 na0 A0) (rB2 na0 A0).
Qed.

(** ** Contexts, scoping, conversion *)

Lemma ctx_eta_x_pres (Σ : global_env_ext) Γ Γ' :
  All2_fold (ctx_eta_x_decl Σ) Γ Γ' -> All2_fold (fun _ _ => pres_let_bodies) Γ Γ'.
Proof.
  elim=> [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies Eb; case: (decl_body d').
Qed.

Lemma ctx_eta_x_pres_sym (Σ : global_env_ext) Γ Γ' :
  All2_fold (ctx_eta_x_decl Σ) Γ Γ' -> All2_fold (fun _ _ => pres_let_bodies) Γ' Γ.
Proof.
  elim=> [|d d' Γ0 Γ0' _ IH [Eb _]]; constructor => //.
  by rw /pres_let_bodies -Eb; case: (decl_body d).
Qed.

Lemma is_open_term_length (Γ Γ' : context) t :
  #|Γ| = #|Γ'| -> is_open_term Γ t -> is_open_term Γ' t.
Proof. by move=> e; rw !is_open_term_closedn_x e. Qed.

Lemma redx_convηx (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝x* u -> Σ ;;; Γ |- t =ηx u.
Proof.
  move=> hΓ + h; elim: h => [x y h|x|x y z h1 ih1 _ ih2] hx.
  - exact: red1x_convSpecηx.
  - exact: convηx_eta (convSpecη_refl _ _ _).
  - have hy : is_open_term Γ y := redx_open HR Σ (wfΣ := wfΣ) Γ x y hΓ hx h1.
    exact (convηx_trans Σ Γ x y z hΓ hy (ih1 hx) (ih2 hy)).
Qed.

(** ** Heads in the erased system *)

Lemma mkApps_tConst_not_prod kn ui args na A B : mkApps (tConst kn ui) args <> tProd na A B.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

(** The reducts of an erased type head, with the components related. *)
Inductive hview (Σ : global_env_ext) (Γ : context) : term -> term -> Prop :=
| hv_prod na A B na' A' B' :
    xes Σ Γ (erase_dom A) A' -> (forall na0 A0, xes Σ (Γ ,, vass na0 A0) (erase_dom B) B') ->
    hview Σ Γ (tProd na A B) (tProd na' A' B')
| hv_ind i u args args' :
    All2 (fun a a' => xes Σ Γ (erase_dom a) a') args args' ->
    hview Σ Γ (mkApps (tInd i u) args) (mkApps (tInd i u) args')
| hv_prim k u args args' :
    prim_type_const Σ k ->
    All2 (fun a a' => xes Σ Γ (erase_dom a) a') args args' ->
    hview Σ Γ (mkApps (tConst k u) args) (mkApps (tConst k u) args').

Lemma All2_map_erase_xes (Σ : global_env_ext) Γ args args' :
  All2 (xes Σ Γ) (map erase_dom args) args' ->
  All2 (fun a a' => xes Σ Γ (erase_dom a) a') args args'.
Proof.
  elim: args args' => [|a args ih] args' /= h; depelim h; constructor => //; exact: ih.
Qed.

Lemma type_head_hview (HR : rew_rules_ok R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ h v :
  rew_env Σ -> prim_consts_wf Σ -> type_head Σ h -> xes Σ Γ (erase_dom h) v ->
  (forall k u args, h = mkApps (tConst k u) args -> exists cdecl, declared_constant Σ k cdecl) ->
  hview Σ Γ h v.
Proof.
  move=> hE hP; case=> [na A B|i u args|k u args hk] r hD.
  - have [na' [A' [B' [-> hA hB]]]] :=
      xes_prod_inv HR HE Σ Γ _ _ _ _ hE (erased_erase_dom (tProd na A B)) r.
    exact: hv_prod.
  - move: r; rw erase_dom_mkApps /= => r.
    have := erased_erase_dom (mkApps (tInd i u) args); rw erase_dom_mkApps /= => herd.
    have [args' [-> ha]] := xes_mkApps_inv HR HE Σ Γ (tInd i u) _ v hE isT erefl
      (fun args T h => red1xp_ind_inv HR Σ Γ i u args T hE h) herd r.
    by apply: hv_ind; apply: All2_map_erase_xes.
  - move: r; rw erase_dom_mkApps /= => r.
    have := erased_erase_dom (mkApps (tConst k u) args); rw erase_dom_mkApps /= => herd.
    have [tag htag] := hk.
    have [cdecl hd] := hD k u args erefl.
    have hinv := hP _ _ _ htag hd.
    have hb : no_body Σ k := primitive_invariants_no_body Σ (wfΣ := wfΣ) _ _ _ hd hinv.
    have hn : forall ui' args' u', rew_step Σ (mkApps (tConst k ui') args') u' -> False.
    { by move=> ui' args' u' hr; exact: re_prim_type HE Σ k cdecl tag ui' args' u' wfΣ hE hd hinv hr. }
    have [args' [-> ha]] := xes_mkApps_inv HR HE Σ Γ (tConst k u) _ v hE isT erefl
      (fun args T h => red1xp_axiom_inv HR Σ Γ k u args T hE hb hn h) herd r.
    by apply: hv_prim => //; apply: All2_map_erase_xes.
Qed.

Lemma typed_head_declared (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ h T :
  rew_env Σ -> Σ ;;; Γ |-x h : T ->
  forall k u args, h = mkApps (tConst k u) args -> exists cdecl, declared_constant Σ k cdecl.
Proof.
  move=> hE ht k u args e; subst h.
  have [A [hf _]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) Γ _ _ _ hE ht.
  have [cdecl [_ hd _ _]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) Γ _ _ _ hE hf.
  by exists cdecl.
Qed.

(** ** Comparing the reducts of two heads *)

Lemma eq_mkApps_const_l {Σ : global_env} cu cs pb k u args t :
  eq_term_upto_univ Σ cu cs pb (mkApps (tConst k u) args) t ->
  ∑ u' args', (t = mkApps (tConst k u') args') × All2 (eq_term_upto_univ Σ cu cs Conv) args args'.
Proof.
  move/eq_term_upto_univ_mkApps_l_inv => [u0 [l [[h1 h2] ->]]].
  have [u' [-> _]] := eq_napp_const_l _ _ _ _ _ _ _ _ h1.
  by exists u', l.
Qed.

Lemma noevar_mkApps_args f l : noevar (mkApps f l) -> forallb noevar l.
Proof. by rw noevar_mkApps => /andP []. Qed.

Lemma args_convηx (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ args1 args2 args1' args2' :
  rew_env Σ -> is_closed_context Γ -> noevar_ctx Γ ->
  forallb (is_open_term Γ) args1 -> forallb (is_open_term Γ) args2 ->
  forallb noevar args1 -> forallb noevar args2 ->
  All2 (fun a a' => xes Σ Γ (erase_dom a) a') args1 args1' ->
  All2 (fun a a' => xes Σ Γ (erase_dom a) a') args2 args2' ->
  All2 (compare_eta Σ.1 (global_ext_constraints Σ)) args1' args2' ->
  Forall2 (fun a1 a2 => ∥ Σ ;;; Γ |- a1 =ηx a2 ∥) args1 args2.
Proof.
  move=> hE hΓ hnΓ + + + + h1; elim: h1 args2 args2' => {args1 args1'}
    [|a a' l l' ha _ ih] args2 args2' /= ho1 ho2 hn1 hn2 h2 he.
  - by depelim he; depelim h2.
  - depelim he; depelim h2.
    move: ho1 ho2 hn1 hn2 => /andP [oa ol] /= /andP [ob om] /andP [na nl] /andP [nb nm].
    constructor; last exact: ih ol om nl nm h2 he.
    constructor; apply: (ejoin_convηx_proof HR Σ Γ _ _ hE hΓ hnΓ oa ob na nb).
    by exists a', y; split.
Qed.

Lemma hview_compare (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ h1 h2 v w :
  rew_env Σ -> is_closed_context Γ -> noevar_ctx Γ -> is_open_term Γ h1 -> is_open_term Γ h2 ->
  noevar h1 -> noevar h2 -> hview Σ Γ h1 v -> hview Σ Γ h2 w ->
  compare_eta Σ.1 (global_ext_constraints Σ) v w -> eta_heads_x Σ Γ h1 h2.
Proof.
  move=> hE hΓ hnΓ o1 o2 n1 n2 hv1; case: h1 v / hv1 o1 n1 =>
    [na1 A1 B1 na1' A1' B1' hA1 hB1|i1 u1 args1 args1' ha1|k1 u1 args1 args1' hk1 ha1] o1 n1 hv2;
  case: h2 w / hv2 o2 n2 =>
    [na2 A2 B2 na2' A2' B2' hA2 hB2|i2 u2 args2 args2' ha2|k2 u2 args2 args2' hk2 ha2] o2 n2 e.
  - have [na' [A' [B' [[_ <- <-] _ eA eB]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ e.
    have [oA1 oB1] := open_prod_inv _ _ _ _ o1; have [oA2 oB2] := open_prod_inv _ _ _ _ o2.
    move: n1 n2 => /andP [nA1 nB1] /andP [nA2 nB2].
    apply: ehx_prod; constructor.
    + apply: (ejoin_convηx_proof HR Σ Γ _ _ hE hΓ hnΓ oA1 oA2 nA1 nA2).
      by exists A1', A2'; split.
    + have hΓ' : is_closed_context (Γ ,, vass na1 A1) by exact: on_free_vars_ctx_snoc_ass.
      have oB2' : is_open_term (Γ ,, vass na1 A1) B2 by exact: is_open_term_length oB2.
      apply: (ejoin_convηx_proof HR Σ _ _ _ hE hΓ' (noevar_ctx_vass _ _ _ hnΓ nA1) oB1 oB2' nB1 nB2).
      by exists B1', B2'; split; [exact: hB1|exact: hB2|].
  - have [na' [A' [B' [E _ _ _]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ e.
    by case: (mkApps_tInd_not_prod _ _ _ _ _ _ E).
  - have [na' [A' [B' [E _ _ _]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ e.
    by case: (mkApps_tConst_not_prod _ _ _ _ _ _ E).
  - have [u' [args' [E _ _]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ e.
    by case: (mkApps_tInd_not_prod _ _ _ _ _ _ (esym E)).
  - have [u' [args' [E _ he]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ e.
    move: E => /mkApps_eq_inj /(_ isT isT) [[ei _] ea]; subst i2 args2'.
    apply: ehx_ind.
    exact: (args_convηx HR Σ Γ _ _ _ _ hE hΓ hnΓ (open_mkApps_inv _ _ _ o1)
      (open_mkApps_inv _ _ _ o2) (noevar_mkApps_args _ _ n1) (noevar_mkApps_args _ _ n2) ha1 ha2 he).
  - have [u' [args' [E _ _]]] := eq_mkApps_ind_l _ _ _ _ _ _ _ _ e.
    by case: (mkApps_tInd_not_tConst _ _ _ _ _ _ (esym E)).
  - have [u' [args' [E _]]] := eq_mkApps_const_l _ _ _ _ _ _ _ e.
    by case: (mkApps_tConst_not_prod _ _ _ _ _ _ (esym E)).
  - have [u' [args' [E _]]] := eq_mkApps_const_l _ _ _ _ _ _ _ e.
    by case: (mkApps_tInd_not_tConst _ _ _ _ _ _ E).
  - have [u' [args' [E he]]] := eq_mkApps_const_l _ _ _ _ _ _ _ e.
    move: E => /mkApps_eq_inj /(_ isT isT) [[ek _] ea]; subst k2 args2'.
    apply: ehx_prim => //.
    exact: (args_convηx HR Σ Γ _ _ _ _ hE hΓ hnΓ (open_mkApps_inv _ _ _ o1)
      (open_mkApps_inv _ _ _ o2) (noevar_mkApps_args _ _ n1) (noevar_mkApps_args _ _ n2) ha1 ha2 he).
Qed.

(** ** The inversions *)

Lemma ctx_eta_x_length (Σ : global_env_ext) Γ Γ' : All2_fold (ctx_eta_x_decl Σ) Γ Γ' -> #|Γ| = #|Γ'|.
Proof. exact: All2_fold_length. Qed.

Lemma eix_heads_proof (MB : rew_meta R) (HT : rew_rules_typed R) (HE : rew_rules_eta R)
    (Σ : global_env_ext) {wfΣ : wf Σ} :
  rew_env Σ -> prim_consts_wf Σ ->
  forall Γ Γ2 T1 T2 s1 s2 h1 h2,
    ctx_eta_x Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηx T2 -> Σ ;;; Γ |- T1 ⇝x* h1 -> Σ ;;; Γ2 |- T2 ⇝x* h2 ->
    type_head Σ h1 -> type_head Σ h2 -> eta_heads_x Σ Γ h1 h2.
Proof.
  move=> hE hP Γ Γ2 T1 T2 s1 s2 h1 h2 [hc] ht1 ht2 hconv r1 r2 th1 th2.
  have HR := rm_ok MB.
  have SR := rew_sr_goal_proof HR HT (rm_guard MB).
  have [hΓ oT1 _] := typing_x_closed Σ Γ T1 _ hE ht1.
  have [hnΓ _ _] := typing_x_noevar Σ Γ T1 _ ht1.
  have th1' := rsr_subject_reduction SR Σ wfΣ Γ T1 h1 _ hE ht1 r1.
  have [_ oh1 _] := typing_x_closed Σ Γ h1 _ hE th1'.
  have [_ nh1 _] := typing_x_noevar Σ Γ h1 _ th1'.
  have th2' := rsr_subject_reduction SR Σ wfΣ Γ2 T2 h2 _ hE ht2 r2.
  have [_ oh2 _] := typing_x_closed Σ Γ2 h2 _ hE th2'.
  have [_ nh2 _] := typing_x_noevar Σ Γ2 h2 _ th2'.
  have [_ oT2 _] := typing_x_closed Σ Γ2 T2 _ hE ht2.
  have hl := esym (ctx_eta_x_length _ _ _ hc).
  have {}oh2 := is_open_term_length _ _ _ hl oh2.
  have {}oT2 := is_open_term_length _ _ _ hl oT2.
  have r2' := context_pres_let_bodies_redx Σ Γ2 Γ T2 h2 (ctx_eta_x_pres_sym _ _ _ hc) r2.
  have conv : Σ ;;; Γ |- h1 =ηx h2.
  { apply: (convηx_trans Σ Γ h1 T1 h2 hΓ oT1).
    - exact: convηx_sym (redx_convηx HR Σ Γ _ _ hΓ oT1 r1).
    - exact: (convηx_trans Σ Γ T1 T2 h2 hΓ oT2 hconv (redx_convηx HR Σ Γ _ _ hΓ oT2 r2')). }
  have [v [w [rv rw e]]] := convηx_ejoin_proof HR HE Σ Γ h1 h2 hE hΓ hnΓ oh1 oh2 nh1 nh2 conv.
  exact: (hview_compare HR Σ (wfΣ := wfΣ) Γ h1 h2 v w hE hΓ hnΓ oh1 oh2 nh1 nh2
    (type_head_hview HR HE Σ Γ h1 v hE hP th1 rv (typed_head_declared MB Σ Γ h1 _ hE th1'))
    (type_head_hview HR HE Σ Γ h2 w hE hP th2 rw (typed_head_declared MB Σ Γ2 h2 _ hE th2')) e).
Qed.

Lemma eix_prod_proof (MB : rew_meta R) (HT : rew_rules_typed R) (HE : rew_rules_eta R)
    (Σ : global_env_ext) {wfΣ : wf Σ} :
  rew_env Σ ->
  forall Γ Γ2 T1 T2 s1 s2,
    ctx_eta_x Σ Γ Γ2 -> Σ ;;; Γ |-x T1 : tSort s1 -> Σ ;;; Γ2 |-x T2 : tSort s2 ->
    Σ ;;; Γ |- T1 =ηx T2 ->
    (exists na1 A1 B1, ∥ Σ ;;; Γ |- T1 ⇝x* tProd na1 A1 B1 ∥) <->
    (exists na2 A2 B2, ∥ Σ ;;; Γ2 |- T2 ⇝x* tProd na2 A2 B2 ∥).
Proof.
  move=> hE Γ Γ2 T1 T2 s1 s2 [hc] ht1 ht2 hconv.
  have HR := rm_ok MB.
  have SR := rew_sr_goal_proof HR HT (rm_guard MB).
  have [hΓ oT1 _] := typing_x_closed Σ Γ T1 _ hE ht1.
  have [hnΓ nT1 _] := typing_x_noevar Σ Γ T1 _ ht1.
  have [_ oT2 _] := typing_x_closed Σ Γ2 T2 _ hE ht2.
  have [_ nT2 _] := typing_x_noevar Σ Γ2 T2 _ ht2.
  have hl := esym (ctx_eta_x_length _ _ _ hc).
  have {}oT2 := is_open_term_length _ _ _ hl oT2.
  split.
  - move=> [na1 [A1 [B1 [r1]]]].
    have tp := rsr_subject_reduction SR Σ wfΣ Γ T1 _ _ hE ht1 r1.
    have [_ op _] := typing_x_closed Σ Γ _ _ hE tp.
    have [_ np _] := typing_x_noevar Σ Γ _ _ tp.
    have conv : Σ ;;; Γ |- tProd na1 A1 B1 =ηx T2.
    { exact: (convηx_trans Σ Γ _ T1 T2 hΓ oT1
        (convηx_sym _ _ _ _ (redx_convηx HR Σ Γ _ _ hΓ oT1 r1)) hconv). }
    have [v [w [rv rw e]]] := convηx_ejoin_proof HR HE Σ Γ _ _ hE hΓ hnΓ op oT2 np nT2 conv.
    have [na' [A' [B' [E _ _]]]] :=
      xes_prod_inv HR HE Σ Γ _ _ _ _ hE (erased_erase_dom (tProd na1 A1 B1)) rv; subst v.
    have [na'' [A'' [B'' [ew _ _ _]]]] := eq_napp_prod_l _ _ _ _ _ _ _ _ _ e; subst w.
    have rw' := xes_pres_let_bodies Σ Γ Γ2 _ _ (ctx_eta_x_pres _ _ _ hc) rw.
    exact (postpone_prod_gen_proof MB HT HE Σ (wfΣ := wfΣ) Γ2 T2 s2 _ _ _ hE ht2 rw').
  - move=> [na2 [A2 [B2 [r2]]]].
    have tp := rsr_subject_reduction SR Σ wfΣ Γ2 T2 _ _ hE ht2 r2.
    have [_ op _] := typing_x_closed Σ Γ2 _ _ hE tp.
    have [_ np _] := typing_x_noevar Σ Γ2 _ _ tp.
    have {}op := is_open_term_length _ _ _ hl op.
    have r2' := context_pres_let_bodies_redx Σ Γ2 Γ T2 _ (ctx_eta_x_pres_sym _ _ _ hc) r2.
    have conv : Σ ;;; Γ |- T1 =ηx tProd na2 A2 B2.
    { exact: (convηx_trans Σ Γ T1 T2 _ hΓ oT2 hconv (redx_convηx HR Σ Γ _ _ hΓ oT2 r2')). }
    have [v [w [rv rw e]]] := convηx_ejoin_proof HR HE Σ Γ _ _ hE hΓ hnΓ oT1 op nT1 np conv.
    have [na' [A' [B' [E _ _]]]] :=
      xes_prod_inv HR HE Σ Γ _ _ _ _ hE (erased_erase_dom (tProd na2 A2 B2)) rw; subst w.
    have [na'' [A'' [B'' [ev _ _ _]]]] := eq_napp_prod_r _ _ _ _ _ _ _ _ _ e; subst v.
    exact (postpone_prod_gen_proof MB HT HE Σ (wfΣ := wfΣ) Γ T1 s1 _ _ _ hE ht1 rv).
Qed.

End Proof.
