(** * Primitive integers as rewrite rules

    The rules of the primitive operations on integers ([PrimRed.prim_step])
    form a set of rewrite rules in the sense of RewRules.v (the symbols
    are the constants of the table) ([prim_rules]; the
    environment hypotheses are [PrimRed.prim_table_wf]), and the
    relations of PrimRed.v are the generic ones for this instance:
    [red1p] / [red1x] ([red1p_red1x], [red1x_red1p]), [redp] / [redx],
    [=ηp] / [=ηx], [≤ηp] / [≤ηx], [pbηp] / [pbηx]. [prim_rules_ok]: the
    rules satisfy the structural conditions [rew_rules_ok], on which
    the confluence of RewConfluence.v rests (an instance of the class);
    [prim_rules_eq_term]: the condition [rr_eq_term], since the
    left-hand sides are symbols at the empty instance applied to
    literals; the condition [rr_erase] holds since no side of a rule
    has an existential variable ([prim_step_noevar_l],
    [prim_step_noevar_r]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICPosition PCUICSigmaCalculus
     PCUICOnFreeVars PCUICUnivSubst PCUICGlobalEnv PCUICParallelReduction PCUICEquality.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import PrimOps ArrOps ConvEta CumulEta PrimRed RewRules RewEvar RewPar
     RewMetaCumulWsErase.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** That each symbol is declared once. MetaRocq's [declared_constant]
    is membership in the list of declarations, so without this condition
    a duplicate declaration of a symbol with a body would make it a
    MetaRocq redex too. Only [red1x_lits] (a redex has no extended step
    but the rule) needs it; the conditions [rew_rules_ok] do not, since
    they only look at steps inside the arguments, literals. A
    well-formed environment has fresh names ([prim_symbols_unique_wf]). *)
Definition prim_symbols_unique `{PT : prim_table} (Σ : global_env) : Prop :=
  forall kn op cb cb', pt_op kn = Some op ->
    declared_constant Σ kn cb -> declared_constant Σ kn cb' -> cb = cb'.

(** What the integer rules need of the environment: the hypotheses of the
    table. *)
#[export] Instance prim_rules `{PT : prim_table} : rew_rules :=
  {| rew_step := fun _ => prim_step;
     rew_env := prim_table_wf |}.

Lemma prim_symbols_unique_wf `{PT : prim_table} {cf : checker_flags} (Σ : global_env) {wfΣ : wf Σ} :
  prim_symbols_unique Σ.
Proof.
  move=> kn op cb cb' _ h1 h2.
  exact: declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) h1)
    (declared_constant_to_gen (wfΣ := wfΣ) h2).
Qed.

Section Prim.
Context `{PT : prim_table} {cf : checker_flags}.
Implicit Types (Σ : global_env_ext) (Γ : context) (t u : term) (pb : conv_pb).

(** ** The relations of PrimRed.v are the instance *)

Lemma red1p_red1x (Σ : global_env) Γ t u :
  Σ ;;; Γ |- t ⇝p u -> @red1x prim_rules Σ Γ t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u _ ih].
  - exact: red1x_red1.
  - exact: (@red1x_rew prim_rules).
  - exact: red1x_ctx.
Qed.

Lemma red1x_red1p (Σ : global_env) Γ t u :
  @red1x prim_rules Σ Γ t u -> Σ ;;; Γ |- t ⇝p u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u _ ih].
  - exact: red1p_red1.
  - exact: red1p_prim.
  - exact: red1p_ctx.
Qed.

Lemma redp_redx (Σ : global_env) Γ t u :
  Σ ;;; Γ |- t ⇝p* u -> @redx prim_rules Σ Γ t u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1p_red1x.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma redx_redp (Σ : global_env) Γ t u :
  @redx prim_rules Σ Γ t u -> Σ ;;; Γ |- t ⇝p* u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1x_red1p.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma convSpecηp_convSpecηx Σ Γ t u :
  Σ ;;; Γ |- t =ηp u -> @convSpecηx prim_rules _ Σ Γ t u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ t u _ ih|Γ t u v hΓ hu _ ih1 _ ih2|Γ π t u _ ih].
  - exact: convηx_eta.
  - exact: (@convηx_rew prim_rules).
  - exact: convηx_sym.
  - exact: convηx_trans ih1 ih2.
  - exact: convηx_ctx.
Qed.

Lemma convSpecηx_convSpecηp Σ Γ t u :
  @convSpecηx prim_rules _ Σ Γ t u -> Σ ;;; Γ |- t =ηp u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ t u _ ih|Γ t u v hΓ hu _ ih1 _ ih2|Γ π t u _ ih].
  - exact: convηp_eta.
  - exact: convηp_prim.
  - exact: convηp_sym.
  - exact: convηp_trans ih1 ih2.
  - exact: convηp_ctx.
Qed.

Lemma cumulSpecηp_cumulSpecηx Σ Γ t u :
  Σ ;;; Γ |- t ≤ηp u -> @cumulSpecηx prim_rules _ Σ Γ t u.
Proof.
  elim=> {t u} [t u h|t u h|t u v hΓ hu _ ih1 _ ih2].
  - by apply: cumulηx_conv; exact: convSpecηp_convSpecηx.
  - exact: cumulηx_spec.
  - exact: cumulηx_trans ih1 ih2.
Qed.

Lemma cumulSpecηx_cumulSpecηp Σ Γ t u :
  @cumulSpecηx prim_rules _ Σ Γ t u -> Σ ;;; Γ |- t ≤ηp u.
Proof.
  elim=> {t u} [t u h|t u h|t u v hΓ hu _ ih1 _ ih2].
  - by apply: cumulηp_conv; exact: convSpecηx_convSpecηp.
  - exact: cumulηp_spec.
  - exact: cumulηp_trans ih1 ih2.
Qed.

Lemma pbηp_pbηx pb Σ Γ t u : pbηp pb Σ Γ t u -> @pbηx prim_rules _ pb Σ Γ t u.
Proof. by case: pb => /=; [exact: convSpecηp_convSpecηx | exact: cumulSpecηp_cumulSpecηx]. Qed.

Lemma pbηx_pbηp pb Σ Γ t u : @pbηx prim_rules _ pb Σ Γ t u -> pbηp pb Σ Γ t u.
Proof. by case: pb => /=; [exact: convSpecηx_convSpecηp | exact: cumulSpecηx_cumulSpecηp]. Qed.

(** ** The structural conditions *)

Lemma prim_redex_inv {kn ui args kn' xs} :
  mkApps (tConst kn ui) args = mkApps (tConst kn' []) (map (fun i => tInt i) xs) ->
  [/\ kn = kn', ui = [] & args = map (fun i => tInt i) xs].
Proof.
  move/mkApps_eq_inj => /(_ erefl erefl) [[-> ->] ->]; by split.
Qed.

Lemma prim_res_term_inst σ r : inst σ (prim_res_term r) = prim_res_term r.
Proof. by case: r => [i|[]|[]|[]|[]]. Qed.

Lemma prim_res_term_subst_instance ui r :
  subst_instance ui (prim_res_term r) = prim_res_term r.
Proof. by case: r => [i|[]|[]|[]|[]]. Qed.

(** ** A redex has no other step than the rule *)

(** The shapes met inside a redex [mkApps (tConst kn ui) (map tInt xs)]:
    a shorter application of the symbol, or a literal. *)

Lemma mkApps_lits_snoc kn ui ys y :
  mkApps (tConst kn ui) (map (fun i => tInt i) (ys ++ [y])) =
  tApp (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) (tInt y).
Proof. by rw map_app mkApps_app. Qed.

Lemma app_lits_inv kn ui ys X Y :
  tApp X Y = mkApps (tConst kn ui) (map (fun i => tInt i) ys) ->
  ∑ ys0 y, [× ys = ys0 ++ [y], X = mkApps (tConst kn ui) (map (fun i => tInt i) ys0) & Y = tInt y].
Proof.
  case: (nil_or_snoc ys) => [->|[ys0 [y ->]]] //.
  by rw mkApps_lits_snoc => - [-> ->]; exists ys0, y.
Qed.

Lemma tPrim_array_int a i : tPrim (primArray; primArrayModel a) = tInt i -> False.
Proof. by case. Qed.

Lemma mkApps_fix_tInt mfix idx args i : mkApps (tFix mfix idx) args = tInt i -> False.
Proof.
  case: (nil_or_snoc args) => [->|[l [a ->]]] //; by rw mkApps_app.
Qed.

Ltac lit_absurd :=
  move=> *; exfalso; solve [ eapply mkApps_fix_tInt; (eassumption || (symmetry; eassumption))
                  | eapply mkApps_fix_tConst; (eassumption || (symmetry; eassumption))
                  | eapply tPrim_array_int; (eassumption || (symmetry; eassumption)) ].

Lemma fill_hole_lits t c kn ui ys :
  fill_hole t c = mkApps (tConst kn ui) (map (fun i => tInt i) ys) ->
  (∑ ys0, (t = mkApps (tConst kn ui) (map (fun i => tInt i) ys0)) × (S #|ys0| = #|ys|)) +
  (∑ i, t = tInt i).
Proof.
  case: (nil_or_snoc ys) => [->|[ys0 [y ->]]]; first by case: c.
  rw mkApps_lits_snoc length_app /= Nat.add_1_r.
  case: c => //=.
  - by move=> v [-> _]; left; exists ys0.
  - by move=> v [_ ->]; right; exists y.
  - by move=> mfix idx args [/mkApps_fix_const].
  - by move=> mfix idx args [/mkApps_cofix_const].
Qed.

Lemma fill_hole_tInt t c i : fill_hole t c = tInt i -> False.
Proof. by case: c => //= *; apply: tPrim_array_int; eassumption. Qed.

Lemma zipc_tInt t π i : zipc t π = tInt i -> π = [].
Proof.
  elim: π t => [//|c π ih] t /= h.
  have ? := ih _ h; subst π.
  exact: (False_rect _ (fill_hole_tInt _ _ _ h)).
Qed.

Lemma zipc_lits t π kn ui ys :
  zipc t π = mkApps (tConst kn ui) (map (fun i => tInt i) ys) ->
  (π = []) +
  (∑ ys0, (t = mkApps (tConst kn ui) (map (fun i => tInt i) ys0)) × (#|ys0| < #|ys|)) +
  (∑ i, t = tInt i).
Proof.
  elim: π t ys => [|c π ih] t ys /=; first by left; left.
  move=> h; case: (ih _ _ h) => [[eπ|[ys1 [e hl]]]|[i e]].
  - subst π; case: (fill_hole_lits _ _ _ _ _ h) => [[ys0 [-> hl]]|[i ->]].
    + by left; right; exists ys0; split => //; lia.
    + by right; exists i.
  - case: (fill_hole_lits _ _ _ _ _ e) => [[ys0 [-> hl']]|[i ->]].
    + by left; right; exists ys0; split => //; lia.
    + by right; exists i.
  - exact: (False_rect _ (fill_hole_tInt _ _ _ e)).
Qed.

(** MetaRocq's reduction: a literal and a bodiless constant applied to
    literals are normal. *)

Lemma red1_tInt (Σ : global_env) Γ i t' : red1 Σ Γ (tInt i) t' -> False.
Proof.
  move E: (tInt i) => s h; case: h E => //; lit_absurd.
Qed.

Lemma red1_const_lits (Σ : global_env) Γ kn ui ys cb t' :
  declared_constant Σ kn cb -> cst_body cb = None ->
  (forall cb', declared_constant Σ kn cb' -> cb' = cb) ->
  red1 Σ Γ (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) t' -> False.
Proof.
  move=> hd hb hu; elim/(@rev_ind PrimInt63.int): ys t' => [|y ys ih] t'.
  - move=> /= h; move E: (tConst kn ui) h => s h; case: h E => //; last first.
    { move=> c decl body isdecl u hbody [ec eu]; subst c.
      by have e := hu _ isdecl; subst decl; rw hb in hbody. }
    lit_absurd.
  - rw mkApps_lits_snoc.
    move E: (tApp (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) (tInt y)) => s h.
    case: h E => //.
    + by move=> na t b a [] /esym /mkApps_const_head /=.
    + move=> mfix idx args narg fn _ _ E.
      by rw -mkApps_lits_snoc in E; exact: mkApps_fix_const (esym E).
    + by move=> M1 N1 M2 h [eM eN]; subst M1; exact: ih h.
    + by move=> M2 N2 M1 h [eM eN]; subst M2; exact: red1_tInt h.
Qed.

Lemma pred1_tInt (Σ : global_env) Γ Γ' i t' : pred1 Σ Γ Γ' (tInt i) t' -> t' = tInt i.
Proof.
  move E: (tInt i) => s h; case: h E => //.
  all: try lit_absurd.
  move=> p p' _ hp ep.
  have ? : p = (primInt; primIntModel i) by injection ep.
  by subst p; depelim hp.
Qed.

Lemma pred1_const_lits (Σ : global_env) Γ Γ' kn ui ys cb t' :
  declared_constant Σ kn cb -> cst_body cb = None ->
  (forall cb', declared_constant Σ kn cb' -> cb' = cb) ->
  pred1 Σ Γ Γ' (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) t' ->
  t' = mkApps (tConst kn ui) (map (fun i => tInt i) ys).
Proof.
  move=> hd hb hu; elim/(@rev_ind PrimInt63.int): ys t' => [|y ys ih] t'.
  - move=> /= h; move E: (tConst kn ui) h => s h; case: h E => //; last first.
    { move=> c decl body isdecl u _ hbody [ec eu]; subst c.
      by have e := hu _ isdecl; subst decl; rw hb in hbody. }
    lit_absurd.
  - rw mkApps_lits_snoc.
    move E: (tApp (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) (tInt y)) => s h.
    case: h E => //.
    + by move=> na t0 t1 b0 b1 a0 a1 _ _ _ [] /esym /mkApps_const_head /=.
    + move=> mfix0 mfix1 idx args0 args1 narg fn _ _ _ _ _ _ E.
      by rw -mkApps_lits_snoc in E; case: (mkApps_fix_const _ _ _ _ _ _ (esym E)).
    + by move=> M0 M1 N0 N1 hM hN [eM eN]; subst M0 N0; rw (ih _ hM) (pred1_tInt _ _ _ _ _ hN).
Qed.

(** The extended reduction: in a redex (at most the arity of literals),
    the only step is the rule at the head. *)

Lemma map_tInt_inj xs ys : map (fun i => tInt i) xs = map (fun i => tInt i) ys -> xs = ys.
Proof. elim: xs ys => [|x xs ih] [|y ys] //= [] -> e; by rw (ih _ e). Qed.

(** The rules on arrays are about other constants. *)
Lemma arr_step_head_inv kn ui args u :
  arr_step (mkApps (tConst kn ui) args) u -> exists op, pt_arr_op kn = Some op.
Proof.
  move E: (mkApps _ _) => t h; case: h E => kn' op u0 A args' r hop _ E.
  move/mkApps_eq_inj: E => /(_ erefl erefl) [[e _] _]; subst kn'; by exists op.
Qed.

Lemma arr_step_not_op kn ui args u :
  pt_op kn <> None -> arr_step (mkApps (tConst kn ui) args) u -> False.
Proof. by move=> /pt_op_arr_op ha /arr_step_head_inv [op]; rw ha. Qed.

Lemma prim_step_inv kn ui ys u : pt_arr_op kn = None ->
  prim_step (mkApps (tConst kn ui) (map (fun i => tInt i) ys)) u ->
  ∑ op r, [× pt_op kn = Some op, prim_op_eval op ys = Some r & u = prim_res_term r].
Proof.
  move=> ha; move E: (mkApps _ _) => t h; case: h E => [kn' op xs r hop hev|t' u' h] E.
  - have [e _ hxs] := prim_redex_inv E; subst kn'.
    by have ? := map_tInt_inj _ _ hxs; subst ys; exists op, r.
  - by exfalso; subst t'; case/arr_step_head_inv: h => op; rw ha.
Qed.

(** ** The views of [arr_eval] on terms *)

Lemma term_int_inv t i : term_int t = Some i -> t = tInt i.
Proof. by case: t => // -[tag m]; case: m => //= i0 [<-]. Qed.

Lemma term_arr_inv t l d : term_arr t = Some (l, d) ->
  ∑ w ty, (t = arr_lit w ty d l) × (#|l| <= max_length_nat).
Proof.
  case: t => // -[tag m]; case: m => //= a; case: ifP => // /Nat.leb_le h [<- <-].
  by exists (array_universe a), (array_type a); split => //; case: a {h}.
Qed.

Lemma term_arr_lit w ty d l : #|l| <= max_length_nat -> term_arr (arr_lit w ty d l) = Some (l, d).
Proof. by move/Nat.leb_le => /= ->. Qed.

Lemma mkApps_const_tPrim kn ui args p : mkApps (tConst kn ui) args = tPrim p -> False.
Proof. by case: (nil_or_snoc args) => [->|[l [a ->]]] //; rw mkApps_app. Qed.

(** A rule on arrays commutes with a map on terms that keeps the integer
    literals and maps the constants, applications and array literals
    componentwise. *)
Lemma arr_step_map (f : term -> term) (g : Universe.t -> Universe.t) t u :
  (forall kn v args, f (mkApps (tConst kn [v]) args) = mkApps (tConst kn [g v]) (map f args)) ->
  (forall i, f (tInt i) = tInt i) ->
  (forall v A d l, f (arr_lit v A d l) = arr_lit (g v) (f A) (f d) (map f l)) ->
  arr_step t u -> arr_step (f t) (f u).
Proof.
  move=> hc hi ha [kn op v A args r hop hev].
  pose Rel x y := (y = f x).
  have hall : All2 Rel args (map f args) by elim: (args) => //= x xs ih; constructor.
  have hri : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> t0 t' i -> /term_int_inv ->; rw hi. }
  have hra : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t' l d -> /term_arr_inv [w [ty [-> hl]]]; rw ha; exists (map f l), (f d).
    split; first by rw term_arr_lit // length_map.
    split => //; by elim: (l) => //= x xs ih; constructor. }
  have [r' [hev' hr]] := arr_eval_rel Rel op args (map f args) r hri hra hall hev.
  rw hc /=.
  suff -> : f (arr_res_term v A r) = arr_res_term (g v) (f A) r' by exact: arr_step_intro hop hev'.
  case: r r' hr {hev hev'} => [x|i|l d] [x'|i'|l' d'] //= hr.
  all: try by rw hr.
  all: try by rw -hr hi.
  case: hr => hl hd; rw ha hd; congr arr_lit.
  by elim: hl => //= x y l0 l0' -> _ ->.
Qed.

(** Determinism of the rules on arrays. *)
Lemma arr_step_det t u u' : arr_step t u -> arr_step t u' -> u = u'.
Proof using PT.
  case=> kn op v A args r hop hev h; move E: (mkApps _ _) h => t0 h.
  case: h E => kn' op' v' A' args' r' hop' hev' /mkApps_eq_inj /(_ erefl erefl) [[? ?] [? ?]].
  subst; move: hop'; rw hop => -[?]; subst op'; by move: hev'; rw hev => -[->].
Qed.

Lemma prim_step_det t u u' : prim_step t u -> prim_step t u' -> u = u'.
Proof.
  case=> [kn op xs r hop hev|t0 u0 h].
  - have ha : pt_arr_op kn = None by apply: pt_op_arr_op; rw hop.
    move/(prim_step_inv _ _ _ _ ha) => [op' [r' [hop' hev' ->]]].
    by move: hop' hev'; rw hop => - [<-]; rw hev => - [->].
  - move=> h'; case: h' h => [kn op xs r hop _|t1 u1 h'] h; last exact: arr_step_det h h'.
    by case: (arr_step_not_op kn _ _ _ ltac:(by rw hop) h).
Qed.

Lemma red1x_tInt (Σ : global_env) Γ i t' : @red1x prim_rules Σ Γ (tInt i) t' -> False.
Proof.
  move E: (tInt i) => s h; elim: h i E => {Γ s t'} [Γ s u h|Γ s u h|Γ π s u _ ih] i E.
  - by subst s; exact: red1_tInt h.
  - case: h E => [kn op xs r _ _ /mkApps_const_head //|t0 u0 h E].
    by case: h E => kn op u1 A args r _ _ /mkApps_const_head.
  - by have ? := zipc_tInt _ _ _ (esym E); subst π; exact: ih _ E.
Qed.

Lemma red1x_lits (Σ : global_env) (HT : prim_table_wf Σ) (HU : prim_symbols_unique Σ) Γ kn op ys s' :
  pt_op kn = Some op -> #|ys| <= prim_arity op ->
  @red1x prim_rules Σ Γ (mkApps (tConst kn []) (map (fun i => tInt i) ys)) s' ->
  prim_step (mkApps (tConst kn []) (map (fun i => tInt i) ys)) s'.
Proof.
  move=> hop hl; move E: (mkApps (tConst kn []) (map (fun i => tInt i) ys)) => s h.
  elim: h ys E hl => {Γ s s'} [Γ s u h|Γ s u h|Γ π s u h ih] ys E hl.
  - subst s; exfalso.
    have [kint [cb [_ [hd [hb _]]]]] := ptw_op _ HT _ _ hop.
    apply: (red1_const_lits _ _ _ _ _ _ _ hd hb _ h).
    by move=> cb' hd'; exact: HU _ _ _ _ hop hd' hd.
  - by subst s.
  - case: (zipc_lits _ _ _ _ _ (esym E)) => [[eπ|[ys0 [es hl0]]]|[i es]].
    + by subst π; exact: ih _ E hl.
    + subst s.
      have ha : pt_arr_op kn = None by apply: pt_op_arr_op; rw hop.
      have /(prim_step_inv _ _ _ _ ha) [op' [r [hop' hev _]]] := ih _ erefl ltac:(lia).
      move: hop'; rw hop => - [?]; subst op'.
      have := prim_op_eval_arity _ _ _ hev; lia.
    + by subst s; case: (red1x_tInt _ _ _ _ h).
Qed.

(** The arguments of a redex, literals, have no MetaRocq step and no
    parallel rule step but the identity. *)

Lemma OnOne2_red1_lits (Σ : global_env) Γ xs args' :
  OnOne2 (red1 Σ Γ) (map (fun i => tInt i) xs) args' -> False.
Proof.
  move E: (map _ xs) => l h; elim: h xs E => [hd hd' tl h|hd tl tl' _ ih] [|x xs] //= [eh et].
  - by subst hd; exact: red1_tInt h.
  - exact: ih _ et.
Qed.

Lemma All2_prew_lits (Σ : global_env) xs args' :
  All2 (@prew prim_rules Σ) (map (fun i => tInt i) xs) args' -> args' = map (fun i => tInt i) xs.
Proof.
  elim: xs args' => [|x xs ih] args' /= h; first by depelim h.
  depelim h; by rw (prew_tPrim_int_inv _ _ _ p) (ih _ h).
Qed.

(** ** The integer rules are compatible with equality up to universes

    Their left-hand sides are a symbol at the empty universe instance
    applied to literals, which are only equal up to universes to
    themselves. *)
Lemma eq_term_tInts_l (Σ' : global_env) cu cs xs l :
  All2 (eq_term_upto_univ Σ' cu cs Conv) (map (fun i => tInt i) xs) l -> l = map (fun i => tInt i) xs.
Proof.
elim: xs l => [|x xs ih] l h; inversion h as [|? y ? l' hy h']; subst => //=.
rw (ih _ h').
have [p' [-> hp]] := eq_napp_prim_l _ _ _ _ _ _ _ hy.
by depelim hp.
Qed.

(** ** The conditions on the rules on arrays

    The arguments of a redex on arrays are not all literals (the type
    parameter, the elements, the default and the element argument of
    [make] and [set] are any terms), so each condition of [rew_rules_ok]
    is a statement of its own. *)

Lemma arr_step_arity kn ui ui' args args' u u' :
  arr_step (mkApps (tConst kn ui) args) u ->
  arr_step (mkApps (tConst kn ui') args') u' -> #|args| = #|args'|.
Proof using PT.
  move E1: (mkApps _ args) => t1 h1; move E2: (mkApps _ args') => t2 h2.
  case: h1 E1 => kn1 op1 v1 A1 args1 r1 hop1 hev1 /mkApps_eq_inj /(_ erefl erefl) [[? _] ->].
  case: h2 E2 => kn2 op2 v2 A2 args2 r2 hop2 hev2 /mkApps_eq_inj /(_ erefl erefl) [[? _] ->].
  subst; move: hop2; rw hop1 => -[?]; subst op2.
  by rw /= (arr_eval_nargs _ _ _ _ _ hev1) (arr_eval_nargs _ _ _ _ _ hev2).
Qed.

Lemma arr_step_inst σ t u : arr_step t u -> arr_step (inst σ t) (inst σ u).
Proof using PT.
  apply: (arr_step_map (inst σ) id) => //.
  by move=> kn v args; rw inst_mkApps.
Qed.

Lemma arr_step_subst_instance ui t u :
  arr_step t u -> arr_step (subst_instance ui t) (subst_instance ui u).
Proof using PT.
  apply: (arr_step_map (subst_instance ui) (subst_instance_universe ui)) => //.
  by move=> kn v args; rw subst_instance_mkApps.
Qed.

Lemma red_tInt_inv (Σ : global_env) Γ i t : red Σ Γ (tInt i) t -> t = tInt i.
Proof.
  move E: (tInt i) => s h; elim: h E => [x y r|x|x y z _ ih1 _ ih2] E; subst x => //.
  - by case: (red1_tInt _ _ _ _ r).
  - by rw (ih1 erefl) in ih2; exact: ih2.
Qed.

Lemma red1_arr_lit_inv (Σ : global_env) Γ w ty d l t : red1 Σ Γ (arr_lit w ty d l) t ->
  ∑ ty' d' l', (t = arr_lit w ty' d' l') × red Σ Γ ty ty' × red Σ Γ d d' × All2 (red Σ Γ) l l'.
Proof.
  move E: (arr_lit w ty d l) => s h; case: h E => //.
  - move=> mfix idx args narg fn _ _ E; exfalso; move: E.
    by case: (nil_or_snoc args) => [->|[l0 [a0 ->]]] //; rw mkApps_app.
  - move=> arr value hr e.
    have ea : arr = {| array_universe := w; array_type := ty; array_default := d;
      array_value := l |} by case: e.
    subst arr; exists ty, d, value; split; first by [].
    split; first reflexivity. split; first reflexivity.
    have := @OnOne2_All2 _ _ _ _ (red Σ Γ) hr.
    by apply => [x y|x]; [exact: red1_red|reflexivity].
  - move=> arr def hr e.
    have ea : arr = {| array_universe := w; array_type := ty; array_default := d;
      array_value := l |} by case: e.
    subst arr; exists ty, def, l; split; first by [].
    split; first reflexivity. split; first exact: red1_red.
    by apply: All2_refl => x; reflexivity.
  - move=> arr ty0 hr e.
    have ea : arr = {| array_universe := w; array_type := ty; array_default := d;
      array_value := l |} by case: e.
    subst arr; exists ty0, d, l; split; first by [].
    split; first exact: red1_red. split; first reflexivity.
    by apply: All2_refl => x; reflexivity.
Qed.

Lemma red_arr_lit_inv (Σ : global_env) Γ w ty d l t : red Σ Γ (arr_lit w ty d l) t ->
  ∑ ty' d' l', (t = arr_lit w ty' d' l') × red Σ Γ ty ty' × red Σ Γ d d' × All2 (red Σ Γ) l l'.
Proof.
  move E: (arr_lit w ty d l) => s h.
  elim: h ty d l E => {s t} [x y r|x|x y z _ ih1 _ ih2] ty d l E; subst x.
  - exact: red1_arr_lit_inv r.
  - exists ty, d, l; split => //; split; first reflexivity; split; first reflexivity.
    by apply: All2_refl => ?; reflexivity.
  - have [ty1 [d1 [l1 [e1 [h1 [h2 h3]]]]]] := ih1 _ _ _ erefl.
    have [ty2 [d2 [l2 [e2 [h1' [h2' h3']]]]]] := ih2 _ _ _ (esym e1).
    exists ty2, d2, l2; split => //; split; first by transitivity ty1.
    split; first by transitivity d1.
    elim: h3 l2 h3' {h1 h2 h1' h2' e1 e2 ih1 ih2} => [|a b la lb hab _ ih] l2 h;
      depelim h; constructor; last exact: ih.
    by transitivity b.
Qed.

Lemma arr_step_red1 (Σ : global_env) Γ kn ui args args' u : prim_table_wf Σ ->
  on_ctx_free_vars xpredT Γ -> forallb (on_free_vars xpredT) args ->
  arr_step (mkApps (tConst kn ui) args) u -> OnOne2 (red1 Σ Γ) args args' ->
  ∑ u', arr_step (mkApps (tConst kn ui) args') u' × red Σ Γ u u'.
Proof using PT.
  move=> _ _ _ h hr; move E: (mkApps _ args) h => t h.
  case: h E => kn' op v A args0 r hop hev /mkApps_eq_inj /(_ erefl erefl) [[? ?] ?]; subst.
  have := @OnOne2_All2 _ _ _ _ (red Σ Γ) hr.
  move=> /(_ (fun x y h => red1_red _ _ _ _ h) (fun x => rt_refl _ x)) hall.
  depelim hall.
  pose Rel := red Σ Γ.
  have hri : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> t0 t1 i ht /term_int_inv e0; subst t0; rw (red_tInt_inv _ _ _ _ ht). }
  have hra : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t1 l d ht /term_arr_inv [w [ty [e0 hl]]]; subst t0.
    have [ty' [d' [l2 [-> [_ [hd hl']]]]]] := red_arr_lit_inv _ _ _ _ _ _ _ ht.
    exists l2, d'; split; last by split.
    by apply: term_arr_lit; rw -(All2_length hl'). }
  have [r' [hev' hr']] := arr_eval_rel Rel op args0 l' r hri hra hall hev.
  exists (arr_res_term v y r'); split; first exact: arr_step_intro hop hev'.
  case: r r' hr' {hev hev'} => [x|i|l d] [x'|i'|l0 d'] //= hr'.
  all: try by subst; reflexivity.
  by case: hr' => hl hd; apply: red_primArray_congr.
Qed.

Lemma arr_step_prew (Σ : global_env) kn ui args args' u : prim_table_wf Σ ->
  arr_step (mkApps (tConst kn ui) args) u -> All2 (@prew prim_rules Σ) args args' ->
  ∑ u', arr_step (mkApps (tConst kn ui) args') u' × @prew prim_rules Σ u u'.
Proof using PT.
  move=> _ h hp; move E: (mkApps _ args) h => t h.
  case: h E => kn' op v A args0 r hop hev /mkApps_eq_inj /(_ erefl erefl) [[? ?] ?]; subst.
  depelim hp.
  pose Rel := @prew (@prim_rules PT) Σ.
  have hri : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> t0 t1 i ht /term_int_inv e0; subst t0; rw (prew_tPrim_int_inv _ _ _ ht). }
  have hra : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t1 l d ht /term_arr_inv [w [ty [e0 hl]]]; subst t0.
    have [p' [-> hp']] := prew_tPrim_inv _ _ _ ht.
    depelim hp'.
    exists (array_value a'), (array_default a'); split; last by split.
    move: a0 => /= /All2_length hl'; clear e p0 p1; case: a' hl' => w' ty' d' l2 /= hl'.
    by apply: (term_arr_lit w' ty' d' l2); rw -hl'. }
  have [r' [hev' hr']] := arr_eval_rel Rel op args0 l' r hri hra hp hev.
  exists (arr_res_term v y r'); split; first exact: arr_step_intro hop hev'.
  case: r r' hr' {hev hev'} => [x|i|l d] [x'|i'|l0 d'] //= hr'.
  all: try by subst; exact: prew_refl.
  by case: hr' => hl hd; constructor; constructor.
Qed.

Lemma arr_step_noevar t u : arr_step t u -> noevar t -> noevar u.
Proof using PT.
  case=> kn op v A args r _ hev; rw noevar_mkApps /= => /andP [hA hargs].
  pose Rel x y := ((x = y) * noevar x)%type.
  have hall : All2 Rel args args.
  { by elim: args hargs {hev} => //= x xs ih /andP [hx hxs]; constructor; [split|exact: ih]. }
  have hi : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> ? ? ? [<- _]. }
  have ha : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t' l d [<- ht] /term_arr_inv [w [ty [e hl]]]; subst t0; exists l, d.
    split; first exact: term_arr_lit.
    move: ht => /= /andP [/andP [_ hd] hl']; split; last by split.
    by elim: l hl' {hl} => //= x xs ih /andP [hx hxs]; constructor; [split|exact: ih]. }
  have [r' [hev' hr]] := arr_eval_rel Rel op args args r hi ha hall hev.
  rw hev in hev'; case: hev' hr => <-; case: r {hev} => [x [_ hx]|i _|l d [hl [_ hd]]] //=.
  rw hA hd /=.
  by elim: hl => //= x y l0 l0' [e hx] _ ih; subst y; rw hx ih.
Qed.

Lemma arr_step_eq_term (Σ Σ' : global_env) (cu : conv_pb -> Universe.t -> Universe.t -> Prop)
    (cs : conv_pb -> sort -> sort -> Prop) t t' u :
  RelationClasses.Reflexive (cu Conv) -> RelationClasses.Reflexive (cs Conv) ->
  arr_step t u -> eq_term_upto_univ Σ' cu cs Conv t t' ->
  ∑ u', arr_step t' u' × eq_term_upto_univ Σ' cu cs Conv u u'.
Proof using PT.
  move=> rcu rcs [kn op v A args r hop hev] h.
  have [u0 [l' [[h1 h2] ->]]] := eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h.
  have [ui' [-> hui]] := eq_napp_const_l _ _ _ _ _ _ _ _ h1.
  case: ui' hui => [|v' [|? ?]] hui; try by exfalso; inversion hui; subst;
    match goal with H : Forall2 _ _ _ |- _ => inversion H end.
  have hv : cu Conv v v' by inversion hui.
  depelim h2.
  pose Rel := eq_term_upto_univ Σ' cu cs Conv.
  have hri : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> t0 t1 i ht /term_int_inv e0; subst t0; depelim ht; depelim o. }
  have hra : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t1 l d ht /term_arr_inv [w [ty [e0 hl]]]; subst t0; depelim ht; depelim o.
    exists (array_value a'), (array_default a'); split; last by split.
    move: a0 => /= /All2_length hl'; clear c e0 e1; case: a' hl' => w' ty' d' l' /= hl'.
    by apply: (term_arr_lit w' ty' d' l'); rw -hl'. }
  have [r' [hev' hr]] := arr_eval_rel Rel op args l'0 r hri hra h2 hev.
  exists (arr_res_term v' y r'); split; first exact: arr_step_intro hop hev'.
  case: r r' hr {hev hev'} => [x|i|l d] [x'|i'|l' d'] //= hr.
  all: try by subst; reflexivity.
  by case: hr => hl hd; constructor; constructor.
Qed.

Lemma arr_step_erase t u : arr_step t u -> arr_step (erase_evars t) (erase_evars u).
Proof using PT.
  apply: (arr_step_map erase_evars id) => //.
  by move=> kn v args; rw erase_evars_mkApps.
Qed.

(** ** The conditions on all the rules *)

Lemma prim_rules_eq_term : @rew_rules_eq_term prim_rules.
Proof.
move=> Σ Σ' cu cs t t' u rcu rcs [kn op xs r hop hev|t0 u0 ha] h; last first.
{ have [u' [h1 h2]] := arr_step_eq_term Σ Σ' cu cs _ _ _ rcu rcs ha h.
  by exists u'; split => //; exact: prim_step_arr. }
have [u0 [l' [[h1 h2] ->]]] := eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ h.
have [ui' [-> hui]] := eq_napp_const_l _ _ _ _ _ _ _ _ h1.
have -> : ui' = [] by case: ui' hui => // a l; rw /cmp_universe_instance /= => h0; inversion h0.
rw (eq_term_tInts_l _ _ _ _ _ h2).
exists (prim_res_term r); split; first exact: (prim_step_intro kn op xs r hop hev).
reflexivity.
Qed.

(** No side of an integer rule has an existential variable. *)
Lemma prim_step_noevar_l kn op xs r : pt_op kn = Some op -> prim_op_eval op xs = Some r ->
  noevar (mkApps (tConst kn []) (map (fun i => tInt i) xs)).
Proof. move=> _ _; rw noevar_mkApps /=; by elim: xs => //= x xs ->. Qed.

Lemma prim_step_noevar_r kn op xs r : pt_op kn = Some op -> prim_op_eval op xs = Some r ->
  noevar (prim_res_term r).
Proof. by move=> _ _; case: r => [i|[]|[]|[]|[]]. Qed.

Lemma prim_rules_ok : rew_rules_ok prim_rules.
Proof.
  split.
  - (* head: the constant of the table, declared without body *)
    move=> Σ t u /= HT [kn op xs r hop _|t0 u0 h].
    + 
      have [kint [cb [_ [hd [hb _]]]]] := ptw_op _ HT _ _ hop.
      by exists kn, [], (map (fun i => tInt i) xs), cb; split.
    + case: h => kn op u1 A args r hop _.
      have [kint [cb [_ [hd [hb _]]]]] := ptw_arr_op _ HT _ _ hop.
      by exists kn, [u1], (A :: args), cb; split.
  - (* arity: the arity of the operation *)
    move=> Σ kn ui ui' args args' u u' /= h1 h2.
    move E1: (mkApps _ args) h1 => t1 h1; move E2: (mkApps _ args') h2 => t2 h2.
    case: h1 E1 => [kn1 op1 xs1 r1 hop1 hev1|t1' u1' h1] E1;
      case: h2 E2 => [kn2 op2 xs2 r2 hop2 hev2|t2' u2' h2] E2.
    + have [e1 _ ->] := prim_redex_inv E1; have [e2 _ ->] := prim_redex_inv E2.
      subst kn1 kn2; move: hop1; rw hop2 => - [?]; subst op1.
      by rw !length_map (prim_op_eval_arity _ _ _ hev1) (prim_op_eval_arity _ _ _ hev2).
    + subst t2'; have [e1 _ _] := prim_redex_inv E1; subst kn1.
      by case: (arr_step_not_op kn _ _ _ ltac:(by rw hop1) h2).
    + subst t1'; have [e2 _ _] := prim_redex_inv E2; subst kn2.
      by case: (arr_step_not_op kn _ _ _ ltac:(by rw hop2) h1).
    + by subst t1' t2'; exact: arr_step_arity h1 h2.
  - (* determinism *)
    by move=> Σ t u u' /=; exact: prim_step_det.
  - (* substitution *)
    move=> Σ σ t u /= [] kn op; last by move=> h; apply: prim_step_arr; exact: arr_step_inst.
    move=> xs r hop hev.
    rw prim_res_term_inst inst_mkApps map_map /=.
    have -> : map (fun x => inst σ (tInt x)) xs = map (fun i => tInt i) xs.
    { by apply: map_ext => i. }
    exact: prim_step_intro hop hev.
  - (* universe instantiation *)
    move=> Σ ui t u /= [] kn op; last by move=> h; apply: prim_step_arr; exact: arr_step_subst_instance.
    move=> xs r hop hev.
    rw prim_res_term_subst_instance subst_instance_mkApps map_map /=.
    have -> : map (fun x => subst_instance ui (tInt x)) xs = map (fun i => tInt i) xs.
    { by apply: map_ext => i. }
    exact: prim_step_intro hop hev.
  - (* environment extension: the rules do not look at it *)
    by [].
  - (* free variables: the results of the integer rules are closed *)
    move=> Σ P t u /= [] kn op; last exact: arr_step_on_free_vars.
    by move=> xs r _ _ _; exact: prim_res_term_closed.
  - (* MetaRocq steps inside the arguments of a redex: none for the
       integer rules, their arguments are literals *)
    move=> Σ Γ kn ui args args' u HT hΓ hargs /= h hr.
    move E: (mkApps _ args) h => t h; case: h E => [kn' op xs r hop hev|t0 u0 h] E.
    + have [_ _ eargs] := prim_redex_inv E; subst args.
      exact: (False_rect _ (OnOne2_red1_lits _ _ _ _ hr)).
    + subst t0; have [u' [h1 h2]] := arr_step_red1 _ _ _ _ _ _ _ HT hΓ hargs h hr.
      by exists u'; split => //; exact: prim_step_arr.
  - (* parallel rule steps inside the arguments of a redex: none for the
       integer rules, their arguments are literals *)
    move=> Σ kn ui args args' u HT /= h hp.
    move E: (mkApps _ args) h => t h; case: h E => [kn' op xs r hop hev|t0 u0 h] E.
    + have [-> -> eargs] := prim_redex_inv E; subst args.
      rw (All2_prew_lits _ _ _ hp).
      exists (prim_res_term r); split; first exact: prim_step_intro hop hev.
      exact: prew_refl.
    + subst t0; have [u' [h1 h2]] := arr_step_prew _ _ _ _ _ _ HT h hp.
      by exists u'; split => //; exact: prim_step_arr.
  - (* no existential variable: the results of the integer rules are
       literals or constant constructors *)
    move=> Σ t u /= [] kn op; last exact: arr_step_noevar.
    by move=> xs r _ _ _; case: r => [i|[]|[]|[]|[]].
  - (* equality up to universes *)
    exact: prim_rules_eq_term.
  - (* erasure of the existential variables: there are none in the
       integer rules *)
    move=> Σ t u [] kn op; last by move=> h; apply: prim_step_arr; exact: arr_step_erase.
    move=> xs r hop hev.
    rw (erase_evars_noevar _ (prim_step_noevar_l _ _ _ _ hop hev)).
    rw (erase_evars_noevar _ (prim_step_noevar_r _ _ _ _ hop hev)).
    exact: prim_step_intro hop hev.
Qed.

(** No rule on arrays rewrites a primitive type: its symbol is declared
    with the type of an operation ([ptw_arr_op]). *)
Lemma arr_type_no_rule (Σ : global_env) {wfΣ : wf Σ} (HT : prim_table_wf Σ) cst cdecl tag ui
    args u :
  declared_constant Σ cst cdecl -> primitive_invariants tag cdecl ->
  arr_step (mkApps (tConst cst ui) args) u -> False.
Proof.
  move=> hd hinv /arr_step_head_inv [op hop].
  have [kint [cb [_ [hd' [_ [_ [hty]]]]]]] := ptw_arr_op _ HT _ _ hop.
  have ecb := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hd'); subst cb.
  move/arr_op_type_upto: hty.
  by case: tag hinv => [] [-> _ _]; case: op {hop}.
Qed.

(** No rule rewrites a primitive type, at any instance and arguments: its
    symbol is declared with the type of a primitive type
    ([primitive_invariants]: a sort, or a sort to a sort), the operations
    with integer types ([ptw_op]). *)
Lemma prim_type_no_rule (Σ : global_env) {wfΣ : wf Σ} (HT : prim_table_wf Σ) cst cdecl tag ui
    args u :
  declared_constant Σ cst cdecl -> primitive_invariants tag cdecl ->
  @rew_step prim_rules Σ (mkApps (tConst cst ui) args) u -> False.
Proof.
  move=> hd hinv h; move E: (mkApps _ args) h => t h.
  case: h E => [kn op xs r hop _|t0 u0 h] E; last first.
  { by subst t0; exact: (arr_type_no_rule Σ HT _ _ _ _ _ _ hd hinv h). }
  have [ekn _ _] := prim_redex_inv E; subst kn.
  have [kint [cb [_ [hd' [_ [_ hty]]]]]] := ptw_op _ HT _ _ hop.
  have ecb := PCUICGlobalEnv.declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
    (declared_constant_to_gen (wfΣ := wfΣ) hd'); subst cb.
  by case: tag hinv => [] [hty' _ _]; move: hty; rw hty' /prim_op_type; clear hop; case: op.
Qed.
End Prim.

#[export] Existing Instance prim_rules_ok.
