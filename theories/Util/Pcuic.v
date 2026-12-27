(** * Generic lemmas on PCUIC terms

    Facts on MetaRocq's PCUIC syntax that MetaRocq does not provide:
    lifting, renaming and instantiation ([inst], [up], [⇑]), the shapes of
    [mkApps], closed terms ([closedn]), scoping ([is_open_term],
    [on_free_vars]), reduction, size, and the context [sprop_ctx] of [n] assumptions of type [SProp]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus
  PCUICOnFreeVars PCUICInduction PCUICPosition PCUICSize PCUICReduction PCUICTyping
  PCUICInstConv PCUICRenameConv PCUICOnFreeVarsConv PCUICClosed PCUICCases.
From VMC.Util Require Import Lists.
Import ListNotations.
Local Open Scope sigma_scope.

(** ** Lifting, renaming and instantiation *)

Lemma lift1_inst_shift t : lift0 1 t = inst ↑ t.
Proof. by rw lift0_inst; apply: inst_ext => i. Qed.

Lemma liftn_inst n σ t : lift0 n (inst σ t) = inst (⇑^n σ) (lift0 n t).
Proof.
rw !lift0_inst !inst_assoc; apply: inst_ext => i.
by rw (shiftn_Upn n σ i).
Qed.

Lemma lift1_inst σ t : lift0 1 (inst σ t) = inst (⇑ σ) (lift0 1 t).
Proof. by rw liftn_inst; apply: inst_ext; apply: Upn_1. Qed.

Lemma inst_lift1_cons σ a x : inst (a ⋅ σ) (lift0 1 x) = inst σ x.
Proof. by rw lift1_inst_shift inst_assoc. Qed.

Lemma app_cons_inst σ A t As :
  mkApps (inst σ t) (A :: As) = mkApps (inst (A ⋅ σ) (tApp (lift0 1 t) (tRel 0))) As.
Proof. by rw /= inst_lift1_cons. Qed.

Lemma app_up_inst σ t :
  inst (⇑ σ) (tApp (lift0 1 t) (tRel 0)) = tApp (lift0 1 (inst σ t)) (tRel 0).
Proof. by rw /= lift1_inst. Qed.

Lemma Upn_lt n σ i : i < n -> (⇑^n σ) i = tRel i.
Proof. by move=> H; rw -(@up_Upn n σ i) /up; case: Nat.leb_spec => //; lia. Qed.

Lemma up_lt k σ i : i < k -> up k σ i = tRel i.
Proof. by rw /up => h; case: (Nat.leb_spec k i) => //; lia. Qed.

Lemma Upn_shiftk j k i : (⇑^j (↑^k)) i = tRel (if j <=? i then k + i else i).
Proof.
rw -(@up_Upn j (↑^k) i) /up; case: Nat.leb_spec => H //=.
cbn; f_equal; lia.
Qed.

Lemma inst_up n σ t : inst (up n σ) t = inst (⇑^n σ) t.
Proof. exact: (inst_ext _ _ up_Upn t). Qed.

Lemma inst_Upn0 σ t : inst (⇑^0 σ) t = inst σ t.
Proof. exact: (inst_ext _ _ (Upn_0 σ) t). Qed.

Lemma inst_Upn1 σ t : inst (⇑^1 σ) t = inst (⇑ σ) t.
Proof. exact: (inst_ext _ _ (Upn_1 σ) t). Qed.

Lemma inst_Upn_Upn m n σ t : inst (⇑^m (⇑^n σ)) t = inst (⇑^(m + n) σ) t.
Proof. exact: (inst_ext _ _ (fun i => esym (Upn_Upn m n σ i)) t). Qed.

Lemma inst_up_lift0 k σ t : inst (up k σ) (lift0 k t) = lift0 k (inst σ t).
Proof. by rw !lift0_rename !rename_inst; sigma. Qed.

Lemma inst_up1_lift0 σ t : inst (up 1 σ) (lift0 1 t) = lift0 1 (inst σ t).
Proof. by rw !lift0_rename !rename_inst; sigma. Qed.

Lemma subst10_inst_up σ a b : subst10 a (inst (up 1 σ) b) = inst (a ⋅ σ) b.
Proof.
have -> : inst (up 1 σ) b = inst (⇑ σ) b.
  by apply: inst_ext => i; rw (up_Upn i) (Upn_1 σ i).
rw /subst1 subst_inst inst_assoc; apply: inst_ext => -[|i].
  by rw /subst_compose /= ?Upn_0 /=; sigma.
by rw /subst_compose /= ?Upn_0 /=; sigma; rw /subst_compose inst_assoc; sigma.
Qed.

Lemma rename_cancel f g t : (forall i, g (f i) = i) -> rename g (rename f t) = t.
Proof.
move=> h; rw rename_compose (rename_ext (g ∘ f) ren_id) //; exact: rename_ren_id.
Qed.

Lemma rename_img f g t : (forall i, g (f i) = i) ->
  rename (f ∘ g) (rename f t) = rename f t.
Proof. by move=> h; rw PCUICRenameConv.rename_compose; apply: rename_ext => i /=; rw h. Qed.

Lemma rename_shiftn_comp k f g u :
  rename (shiftn k f ∘ shiftn k g) u = rename (shiftn k (f ∘ g)) u.
Proof. exact: rename_ext (shiftn_compose k f g) u. Qed.

Lemma shiftn_cancel k f g : (forall i, g (f i) = i) -> forall i, shiftn k g (shiftn k f i) = i.
Proof.
move=> h i; have := shiftn_compose k g f i; rw /= => ->.
rw (shiftn_ext k (g ∘ f) id) //; exact: shiftn_id.
Qed.

Lemma lift_inj n k x y : lift n k x = lift n k y -> x = y.
Proof.
pose g i := if i <? k then i else i - n.
have h : forall i, g (lift_renaming n k i) = i.
{ move=> i; rw /g /lift_renaming; case: (Nat.leb_spec k i) => h.
  - by case: (Nat.ltb_spec (n + i) k) => h'; lia.
  - by case: (Nat.ltb_spec i k) => h'; lia. }
rw !lift_rename => e.
by rw -(rename_cancel _ _ x h) -(rename_cancel _ _ y h) e.
Qed.

Lemma lift01_inj t u : lift0 1 t = lift0 1 u -> t = u.
Proof.
move=> e; have := f_equal (subst [tRel 0] 0) e.
by rw !(simpl_subst [tRel 0] _ 0 0) // !lift0_p.
Qed.

Lemma subst_it_mkLambda_or_LetIn s k Δ t :
  subst s k (it_mkLambda_or_LetIn Δ t) =
  it_mkLambda_or_LetIn (subst_context s k Δ) (subst s (#|Δ| + k) t).
Proof.
by elim: Δ s k t => [|[na [b|] B] Δ IH] s k t //=; rw subst_context_snoc IH /=.
Qed.

Lemma lift_tCase j ci p c brs :
  lift0 j (tCase ci p c brs) =
  tCase ci (map_predicate_k id (lift j) 0 p) (lift0 j c) (map_branches_k (lift j) id 0 brs).
Proof. by []. Qed.

Lemma lift_subst_pred n σ p :
  map_predicate_k id (lift n) 0 (map_predicate_k id (subst σ) 0 p) =
  map_predicate_k id (subst (map (lift0 n) σ)) 0 (map_predicate_k id (lift n) #|σ| p).
Proof.
case: p => [pars u ctx ret]; rw /map_predicate_k /=; f_equal.
- rw !map_map; apply: map_ext => x; by rw distr_lift_subst Nat.add_0_r.
- rw !Nat.add_0_r; have := distr_lift_subst_rec ret σ n #|ctx| 0.
  by rw !Nat.add_0_r.
Qed.

Lemma lift_subst_brs n σ (brs : list (branch term)) :
  map_branches_k (lift n) id 0 (map_branches_k (subst σ) id 0 brs) =
  map_branches_k (subst (map (lift0 n) σ)) id 0 (map_branches_k (lift n) id #|σ| brs).
Proof.
rw !map_map; apply: map_ext => -[ctx b]; rw /map_branch_k /=; f_equal.
rw !Nat.add_0_r; have := distr_lift_subst_rec b σ n #|ctx| 0.
by rw !Nat.add_0_r.
Qed.

(** The renaming that moves [k] inner variables above [n] outer ones. *)
Definition perm_ren (k n : nat) (i : nat) : nat :=
  if i <? k then n + i else if i <? k + n then i - k else i.

(** Substitution below [k] binders as a substitution at depth 0. *)
Lemma subst_k_perm s k t :
  subst s k t = subst0 (map (lift0 k) s) (rename (perm_ren k #|s|) t).
Proof.
rw subst_inst_aux subst0_inst rename_inst rename_inst_assoc.
apply: inst_ext => i; rw /subst_compose /ren /perm_ren /up /subst_fn /=.
case: (Nat.ltb_spec i k) => Hik.
- have -> : (k <=? i) = false by apply/Nat.leb_spec0; lia.
  rw subst_consn_ge; first by rw length_map; lia.
  by rw length_map /ids; f_equal; lia.
- have -> : (k <=? i) = true by apply/Nat.leb_spec0; lia.
  case: (Nat.ltb_spec i (k + #|s|)) => Hin.
  + rw subst_consn_lt; first by rw length_map; lia.
    rw /subst_fn nth_error_map.
    have [x Hx] : exists x, nth_error s (i - k) = Some x.
    { by case E: nth_error => [x|]; [exists x|move/nth_error_None: E; lia]. }
    by rw Hx /= lift0_rename.
  + rw subst_consn_ge; first by rw length_map; lia.
    have -> : nth_error s (i - k) = None by apply/nth_error_None; lia.
    by rw length_map /ids /=; f_equal; lia.
Qed.

Lemma inst_case_context_cons pars u d ctx :
  inst_case_context pars u (d :: ctx) =
  inst_case_context pars u ctx ,, subst_decl (List.rev pars) #|ctx| (subst_instance u d).
Proof. by rw /inst_case_context subst_context_snoc; len; rw Nat.add_0_r. Qed.

(** ** Closed terms *)

Lemma test_branches_nth p k brs c br :
  test_branches_k p closedn k brs -> nth_error brs c = Some br ->
  closedn (#|bcontext br| + k) (bbody br).
Proof.
elim: brs c => [|br0 brs IH] [|c] //= /andP [/andP [_ H0] Hr]; first by case=> <-.
exact: IH.
Qed.

Lemma closedn_fix_nth k mfix i j d : closedn k (tFix mfix i) -> nth_error mfix j = Some d ->
  closedn (#|mfix| + k) (dbody d).
Proof.
move=> /= /forallb_forall H Hn; by have /andP [_] := H _ (nth_error_In _ _ Hn).
Qed.

Lemma closedn_cofix_nth k mfix i j d : closedn k (tCoFix mfix i) -> nth_error mfix j = Some d ->
  closedn (#|mfix| + k) (dbody d).
Proof.
move=> /= /forallb_forall H Hn; by have /andP [_] := H _ (nth_error_In _ _ Hn).
Qed.

(** ** Lifting closed instantiated terms *)

Section LiftClosed.
Context (n k : nat) (u : Instance.t).

Lemma lift_subst_closedn j σ x :
  closedn (#|σ| + j) x -> lift n (j + k) (subst σ j x) = subst (map (lift n k) σ) j x.
Proof.
move=> Hx; rw distr_lift_subst_rec lift_closed //.
by apply: (closed_upwards _ Hx); lia.
Qed.

Lemma lift_subst_inst_closedn j σ x :
  closedn (#|σ| + j) x ->
  lift n (j + k) (subst σ j (subst_instance u x)) = subst (map (lift n k) σ) j (subst_instance u x).
Proof. by move=> Hx; apply: lift_subst_closedn; rw closedn_subst_instance. Qed.

Lemma map_lift_inst_closedn K K' l :
  forallb (closedn K) l -> K <= K' -> map (lift n K') (map (subst_instance u) l) = map (subst_instance u) l.
Proof.
move=> Hl HK; elim: l Hl => //= x l IH /andP [Hx Hl]; rw IH // lift_closed //.
by rw closedn_subst_instance; apply: (closed_upwards _ Hx); lia.
Qed.

Lemma lift_pred_inst_closedn K K' (p : predicate term) :
  test_predicate_k (fun _ => true) closedn K p -> K <= K' ->
  map_predicate_k id (lift n) K'
    (map_predicate (subst_instance u) (subst_instance u) (subst_instance u) id p) =
  map_predicate (subst_instance u) (subst_instance u) (subst_instance u) id p.
Proof.
case: p => pars pu ctx ret; rw /test_predicate_k /map_predicate_k /map_predicate /=.
move=> /andP [/andP [Hpars _] Hret] HK; f_equal; first exact: map_lift_inst_closedn Hpars HK.
by rw lift_closed // closedn_subst_instance; apply: (closed_upwards _ Hret); lia.
Qed.

Lemma lift_brs_inst_closedn K K' (p : predicate term) (brs : list (branch term)) :
  test_branches_k p closedn K brs -> K <= K' ->
  map_branches_k (lift n) id K' (map (map_branch (subst_instance u) id) brs) =
  map (map_branch (subst_instance u) id) brs.
Proof.
move=> Hb HK; elim: brs Hb => //= -[ctx b] brs IH /andP [/andP [_ Hc] Hbs].
rw /map_branch_k /map_branch /= IH // lift_closed //.
by rw closedn_subst_instance; apply: (closed_upwards _ Hc); rw /=; lia.
Qed.

End LiftClosed.

(** ** Shapes of applications *)

Lemma mkApps_tApp_shape f a l : ∑ g b, mkApps (tApp f a) l = tApp g b.
Proof.
elim: l f a => [|x l ih] f a /=; first by exists f, a.
exact: ih.
Qed.

Lemma mkApps_tConst_inj kn ui args kn' ui' args' :
  mkApps (tConst kn ui) args = mkApps (tConst kn' ui') args' ->
  [/\ kn = kn', ui = ui' & args = args'].
Proof. by move=> h; have [[-> ->] ->] := mkApps_eq_inj h erefl erefl. Qed.

Lemma mkApps_const_head kn ui l t :
  t = mkApps (tConst kn ui) l -> (decompose_app t).1 = tConst kn ui.
Proof. by move=> ->; rw decompose_app_mkApps. Qed.

Lemma mkApps_fix_tConst mfix idx args kn ui : mkApps (tFix mfix idx) args = tConst kn ui -> False.
Proof. case: (nil_or_snoc args) => [->|[l [a ->]]] //; by rw mkApps_app. Qed.

Lemma mkApps_fix_const mfix idx args kn ui l :
  mkApps (tFix mfix idx) args = mkApps (tConst kn ui) l -> False.
Proof. by move/mkApps_const_head; rw decompose_app_mkApps. Qed.

Lemma mkApps_cofix_const mfix idx args kn ui l :
  mkApps (tCoFix mfix idx) args = mkApps (tConst kn ui) l -> False.
Proof. by move/mkApps_const_head; rw decompose_app_mkApps. Qed.

Lemma mkApps_tInd_not_prod i u args na A B : mkApps (tInd i u) args <> tProd na A B.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

Lemma mkApps_tInd_not_sort i u args s : mkApps (tInd i u) args <> tSort s.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

Lemma mkApps_tInd_not_tConst i u args kn ui args' :
  mkApps (tInd i u) args <> mkApps (tConst kn ui) args'.
Proof. by move=> /mkApps_eq_inj /(_ isT isT) [e _]. Qed.

Lemma tApp_mkApps_tConst f a kn ui args :
  tApp f a = mkApps (tConst kn ui) args ->
  ∑ args0, (args = args0 ++ [a]) × (f = mkApps (tConst kn ui) args0).
Proof.
elim/(@rev_ind term): args => // x l _; rw mkApps_app /= => -[-> ->].
by exists l.
Qed.

Lemma mkApps_tConst_prefix f l kn ui args :
  mkApps f l = mkApps (tConst kn ui) args -> ∑ l0, f = mkApps (tConst kn ui) l0.
Proof.
elim/(@rev_ind term): l f args => [|a l ih] f args /=; first by move=> ->; exists args.
rw mkApps_app /=.
elim/(@rev_ind term): args => [|a' args' _] //=; rw mkApps_app /= => -[e _].
exact: ih e.
Qed.

Lemma mkApps_snoc_decompose f args a kn ui args0 :
  ~~ isApp f -> tApp (mkApps f args) a = mkApps (tConst kn ui) args0 ->
  (f = tConst kn ui) * (args ++ [a] = args0).
Proof.
move=> hf E.
have E' : mkApps f (args ++ [a]) = mkApps (tConst kn ui) args0 by rw mkApps_app.
by have := f_equal decompose_app E'; rw !decompose_app_mkApps // => -[-> ->].
Qed.

Lemma lift_mkApps_tConst_inv n k t kn ui l :
  lift n k t = mkApps (tConst kn ui) l -> ∑ l', t = mkApps (tConst kn ui) l'.
Proof.
elim/(@rev_ind term): l t => [|a l ih] t /=.
- by case: t => //= kn' ui' [-> ->]; exists [].
- rw mkApps_app /=; case: t => //= f a' [/ih [l' ->] _].
  by exists (l' ++ [a']); rw mkApps_app.
Qed.

Lemma lift_mkApps_tConst_inv_args n k t kn ui l : lift n k t = mkApps (tConst kn ui) l ->
  ∑ l', (t = mkApps (tConst kn ui) l') × (l = map (lift n k) l').
Proof.
elim/(@rev_ind term): l t => [|a l ih] t /=.
- by case: t => //= ? ? [-> ->]; exists [].
- rw mkApps_app /=; case: t => //= f a0 [/ih [l' [-> ->]] <-].
  by exists (l' ++ [a0]); rw mkApps_app map_app.
Qed.

Lemma isConstruct_app_mkApps_construct i k u l : isConstruct_app (mkApps (tConstruct i k u) l).
Proof. by rw /isConstruct_app decompose_app_mkApps. Qed.

(** ** Scoping *)

Lemma is_open_term_closedn (Γ : context) t : is_open_term Γ t = closedn #|Γ| t.
Proof. by rw closedP_on_free_vars; apply: on_free_vars_ext => i; rw closedP_shiftnP. Qed.

Lemma closedn_open (Γ : context) (t : term) : is_open_term Γ t -> closedn #|Γ| t.
Proof. by rw is_open_term_closedn. Qed.

Lemma is_open_term_length {Γ Γ' : context} {t} :
  #|Γ| = #|Γ'| -> is_open_term Γ t -> is_open_term Γ' t.
Proof. by move=> e; rw e. Qed.

Lemma ofv_shift n t : on_free_vars (shiftnP n xpredT) t = on_free_vars xpredT t.
Proof. exact: on_free_vars_ext (shiftnP_xpredT n). Qed.

Lemma on_free_vars_lift01 P t : on_free_vars (shiftnP 1 P) (lift0 1 t) -> on_free_vars P t.
Proof.
rw lift_rename on_free_vars_rename; apply: on_free_vars_impl => i /=.
by rw /shiftnP /lift_renaming /= Nat.sub_succ Nat.sub_0_r.
Qed.

Lemma is_open_term_lift1 (Γ : context) (d : context_decl) t :
  is_open_term Γ t -> is_open_term (Γ ,, d) (lift0 1 t).
Proof. rw !is_open_term_closedn /= => h; rw -Nat.add_1_r; exact: closedn_lift. Qed.

Lemma is_open_term_app (Γ Δ : context) (t : term) :
  is_open_term (Γ ,,, Δ) t = on_free_vars (shiftnP #|Δ| (shiftnP #|Γ| xpred0)) t.
Proof. by rw length_app; apply: on_free_vars_ext => i; rw shiftnP_add. Qed.

Lemma is_open_term_snoc_shiftnP (Γ : context) (d : context_decl) (t : term) :
  is_open_term (Γ ,, d) t = on_free_vars (shiftnP 1 (shiftnP #|Γ| xpred0)) t.
Proof. exact: is_open_term_app Γ [d] t. Qed.

Lemma open_app_ctx (Γ Δ : context) x :
  on_free_vars (shiftnP #|Δ| (shiftnP #|Γ| xpred0)) x -> is_open_term (Γ ,,, Δ) x.
Proof. by rw is_open_term_app. Qed.

Lemma closed_vass (Γ : context) na A :
  is_closed_context Γ -> is_open_term Γ A -> is_closed_context (Γ ,, vass na A).
Proof. by move=> h hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= hA. Qed.

Lemma closed_vdef (Γ : context) na d A :
  is_closed_context Γ -> is_open_term Γ d -> is_open_term Γ A ->
  is_closed_context (Γ ,, vdef na d A).
Proof.
by move=> h hd hA; rw on_free_vars_ctx_snoc h /on_free_vars_decl /test_decl /= hd hA.
Qed.

Lemma open_prod Γ na A B : is_open_term Γ A -> is_open_term (Γ ,, vass na A) B ->
  is_open_term Γ (tProd na A B).
Proof. by move=> hA hB; rw /= hA /= -(is_open_term_snoc_shiftnP Γ (vass na A)). Qed.

Lemma open_letin Γ na b B A : is_open_term Γ b -> is_open_term Γ B ->
  is_open_term (Γ ,, vdef na b B) A -> is_open_term Γ (tLetIn na b B A).
Proof. by move=> hb hB hA; rw /= hb hB /= -(is_open_term_snoc_shiftnP Γ (vdef na b B)). Qed.

Lemma open_prod_inv (Γ : context) na A B :
  is_open_term Γ (tProd na A B) -> is_open_term Γ A × is_open_term (Γ ,, vass na A) B.
Proof. by rw /= shiftnP_add => /andP[h1 h2]; split. Qed.

Lemma open_mkApps_inv (Γ : context) f args :
  is_open_term Γ (mkApps f args) -> forallb (is_open_term Γ) args.
Proof. by rw on_free_vars_mkApps => /andP[]. Qed.

Lemma open_ext n m P t :
  on_free_vars (shiftnP n (shiftnP m P)) t = on_free_vars (shiftnP (n + m) P) t.
Proof. exact: on_free_vars_ext (shiftnP_add _ _ _). Qed.

(** As [on_free_vars_subst] of MetaRocq's BDStrengthening. *)
Lemma ofv_subst_k p k s t :
  forallb (on_free_vars p) s -> on_free_vars (shiftnP (k + #|s|) p) t ->
  on_free_vars (shiftnP k p) (subst s k t).
Proof.
move=> Hs Ht; rw -(on_free_vars_ext _ _ _ (substP_shiftnP_gen k #|s| p)).
exact: on_free_vars_subst_gen.
Qed.

(** Scoping of the parts of a match. *)
Lemma open_case_parts (Γ : context) ci p c brs :
  is_open_term Γ (tCase ci p c brs) ->
  [/\ forallb (is_open_term Γ) (pparams p),
      on_free_vars_ctx (closedP #|pparams p| xpredT) (pcontext p),
      on_free_vars (shiftnP #|pcontext p| (shiftnP #|Γ| xpred0)) (preturn p) &
      is_open_term Γ c].
Proof.
case: p => pars u ctx ret /= /and5P [Hp Hr Hx Hc _]; split => //.
by rw -test_context_k_closed_on_free_vars_ctx.
Qed.

(** ** Reduction, size, environments *)

Lemma All2_red_refl (Σ : global_env) Γ l : All2 (red Σ Γ) l l.
Proof. by elim: l => [|t l IH]; constructor => //; apply: refl_red. Qed.

Lemma size_pos t : 0 < size t.
Proof. by case: t => *; rw /=; lia. Qed.

Lemma size_fill_hole t se : size t < size (fill_hole t se).
Proof.
case: se => /=; try lia.
1,2: move=> [[m1 [na bo ra|na ty ra]] m2] _ /=;
  by rw /mfixpoint_size list_size_app /= /def_size /=; lia.
- move=> _ [p1 p2 u ctx ret|pars u ctx] c brs; rw /predicate_size /= ?list_size_app /=; lia.
- move=> _ p c [[b1 [bc]] b2]; rw list_size_app /= /branch_size /=; lia.
- by move=> *; cbn; lia.
- by move=> *; cbn; lia.
- by move=> *; cbn; rw list_size_app /=; lia.
Qed.

Lemma lookup_constructor_inductive (Σ : global_env) ind c mib oib cdecl :
  lookup_constructor Σ ind c = Some (mib, oib, cdecl) ->
  lookup_inductive Σ ind = Some (mib, oib) /\ nth_error (ind_ctors oib) c = Some cdecl.
Proof.
rw /lookup_constructor /lookup_constructor_gen /lookup_inductive.
case: (lookup_inductive_gen _ ind) => [[mib' oib']|] //.
case E: nth_error => [cd|] // [? ? ?]; subst; by rw E.
Qed.

Lemma nth_map_arity ctors c cdecl :
  nth_error ctors c = Some cdecl -> nth c (map cstr_arity ctors) 0 = cstr_arity cdecl.
Proof. by move=> H; apply: nth_error_nth; rw nth_error_map H. Qed.

(** ** [n] assumptions of type [SProp] *)

Definition sprop_ctx (n : nat) : context :=
  repeat (vass (mkBindAnn nAnon Relevant) (tSort sProp)) n.

Lemma sprop_ctx_length n : #|sprop_ctx n| = n.
Proof. exact: repeat_length. Qed.

Lemma sprop_ctx_assumptions n : context_assumptions (sprop_ctx n) = n.
Proof. by elim: n => //= n ->. Qed.

Lemma sprop_ctx_assumption_context n : assumption_context (sprop_ctx n).
Proof. by elim: n => [|n IH] /=; constructor. Qed.

Lemma sprop_ctx_closed Γ n : is_closed_context Γ -> is_closed_context (Γ ,,, sprop_ctx n).
Proof.
move=> HΓ; elim: n => [|n IH] //=.
by rw on_free_vars_ctx_snoc IH.
Qed.
