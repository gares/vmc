(** * Generic lemmas on universe instances of PCUIC terms

    Facts on MetaRocq's [subst_instance] that MetaRocq does not provide.
    Kept apart from Pcuic.v: they need MetaRocq's
    [PCUICUnivSubstitutionConv], whose global instances and hints make
    proofs of Spec/, which imports Pcuic.v, exceed their time limit. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICSigmaCalculus
  PCUICInduction PCUICReduction PCUICUnivSubst PCUICUnivSubstitutionConv PCUICInstConv
  PCUICCases PCUICEquality PCUICTyping.
From MetaRocq.PCUIC Require PCUICConversion.
From VMC.Util Require Import Lists.
Import ListNotations.
Local Open Scope sigma_scope.

(** ** Universe instances of terms

    [subst_instance] commutes with [inst]; every term (and context) has
    finitely many universe variables, below some [M], on which the
    identity instance [idinst M] acts trivially. *)

Definition idinst (n : nat) : Instance.t :=
  map (fun i => Universe.of_level (Level.lvar i)) (seq 0 n).

Lemma subst_instance_inst w σ t :
  subst_instance w (inst σ t) = inst (fun n => subst_instance w (σ n)) (subst_instance w t).
Proof.
have Hu : forall k (s s' : nat -> term), (forall n, subst_instance_constr_aux w (s n) = s' n) ->
    forall n, subst_instance_constr_aux w (up k s n) = up k s' n.
  move=> k s s' Hs n; rw !(up_Upn n) /Upn /subst_consn /subst_compose.
  case: (Nat.ltb_spec n k) => Hn; first by rw !nth_error_idsn_Some.
  rw !nth_error_idsn_None // idsn_length -!lift0_inst -Hs; exact: subst_instance_lift.
suff H : forall t (σ σ' : nat -> term), (forall n, subst_instance_constr w (σ n) = σ' n) ->
    subst_instance_constr w (inst σ t) = inst σ' (subst_instance_constr w t) by exact: H.
clear t σ; move=> t; rw /subst_instance_constr /=.
induction t using term_forall_list_ind => σ σ' Hs /=; try solve [f_equal; eauto].
- f_equal; rw !map_map; solve_all.
- case: X => Hpar [_ Hret]; f_equal; last first.
  + rw !map_map; apply: All_map_eq; apply: (All_impl X0) => b [_ Hb].
    case: b Hb => ctx bb /= Hb; cbv [map_branch inst_branch map_branch_shift]; simpl.
    by f_equal; apply: Hb; exact: Hu.
  + exact: IHt.
  + case: p Hpar Hret => ? ? ? ? /= Hpar Hret.
    cbv [map_predicate inst_predicate map_predicate_shift]; simpl; f_equal.
    * rw !map_map; solve_all.
    * by apply: Hret; exact: Hu.
- f_equal; rw length_map !map_map; apply: All_map_eq; apply: (All_impl X) => d [Hty Hbd].
  by rw /map_def /=; f_equal; [exact: Hty|apply: Hbd; exact: Hu].
- f_equal; rw length_map !map_map; apply: All_map_eq; apply: (All_impl X) => d [Hty Hbd].
  by rw /map_def /=; f_equal; [exact: Hty|apply: Hbd; exact: Hu].
- case: p X => [? []] /= X //.
  move=> HX; cbn; do 3 f_equal.
  case: X HX => ? ? ? ? /= HX; rw /mapu_array_model /map_array_model /=.
  move: HX; rw /tPrimProp /= => -[Hd [Ht Hv]]; f_equal; eauto; rw !map_map; solve_all.
Qed.

(** The universe variables of [t] are below [M]. *)
Definition ufix {A} `{UnivSubst A} (M : nat) (t : A) : Prop :=
  forall M', M <= M' -> subst_instance (idinst M') t = t.

Lemma ufix_le {A} `{UnivSubst A} M M' (t : A) : M <= M' -> ufix M t -> ufix M' t.
Proof. by move=> HM H0 M'' HM'; apply: H0; lia. Qed.

Lemma ufix_universe (x : Universe.t) : exists M, ufix M x.
Proof.
pose P M (e : LevelExpr.t) := match e.1 with Level.lvar n => n < M | _ => True end.
have Hs : forall M e, P M e -> subst_instance_level_expr (idinst M) e = Universe.make e.
  move=> M [[|s|n] k] /= HP; rw /subst_instance_level_expr /= ?plus_of_level //.
  by rw /idinst nth_error_map_seq //= plus_of_level.
have [M HM] : exists M, forall e, LevelExprSet.In e x -> P M e.
{ suff H : forall l : list LevelExpr.t, exists M, forall e, In e l -> P M e.
    have [M HM] := H (LevelExprSet.elements x); exists M.
    by move=> e /LevelExprSet.elements_spec1 /SetoidList.InA_alt [e' [<- He]]; exact: HM.
  elim=> [|e l [M HM]]; first by exists 0.
  exists (M + match e.1 with Level.lvar n => S n | _ => 0 end) => e' /= [<-|He']; rw /P.
  + by case: e.1 => //= n; lia.
  + by move: (HM _ He'); rw /P; case: e'.1 => //= n; lia. }
exists M => M' HM'; apply/Universe.equal_exprsets => e; rw In_subst_instance; split.
- move=> [x' [Hx' He]]; rw Hs in He; first by move: (HM _ Hx'); rw /P; case: x'.1 => //= n; lia.
  by move/LevelExprSet.singleton_spec: He => ->.
- move=> He; exists e; split => //; rw Hs; first by move: (HM _ He); rw /P; case: e.1 => //= n; lia.
  exact/LevelExprSet.singleton_spec.
Qed.

Lemma ufix_instance (u : Instance.t) : exists M, ufix M u.
Proof.
elim: u => [|x u [M HM]]; first by exists 0.
have [Mx Hx] := ufix_universe x.
exists (M + Mx) => M' HM'.
rw /subst_instance /subst_instance_instance /= in HM *.
have E1 : subst_instance_universe (idinst M') x = x by apply: Hx; lia.
have E2 : map (subst_instance_universe (idinst M')) u = u by apply: HM; lia.
by rw E1 E2.
Qed.

Lemma ufix_term (t : term) : exists M, ufix M t.
Proof.
have HL : forall l : list term, All (fun t => exists M, ufix M t) l ->
    exists M, forall M', M <= M' -> map (subst_instance_constr_aux (idinst M')) l = l.
  move=> l; elim=> [|x l' [Mx Hx] _ [M HM]]; first by exists 0.
  exists (Mx + M) => M' HM' /=; f_equal; [apply: Hx|apply: HM]; lia.
have HF : forall m : mfixpoint term,
    All (fun d => (exists M, ufix M (dtype d)) × (exists M, ufix M (dbody d))) m ->
    exists M, forall M', M <= M' -> map (map_def (subst_instance_constr_aux (idinst M'))
                                              (subst_instance_constr_aux (idinst M'))) m = m.
  move=> m; elim=> [|d m' [[M1 H1] [M2 H2]] _ [M HM]]; first by exists 0.
  exists (M1 + M2 + M) => M' H /=.
  have -> : map (map_def (subst_instance_constr_aux (idinst M'))
                   (subst_instance_constr_aux (idinst M'))) m' = m' by apply: HM; lia.
  have E1 : subst_instance_constr_aux (idinst M') (dtype d) = dtype d by apply: H1; lia.
  have E2 : subst_instance_constr_aux (idinst M') (dbody d) = dbody d by apply: H2; lia.
  by case: d {H1 H2} E1 E2 => ? ? ? ? /= E1 E2; rw /map_def /= E1 E2.
rw /ufix /subst_instance /=.
induction t using term_forall_list_ind.
1-2: by exists 0.
- have [M HM] := HL _ X; exists M => M' H /=; by rw HM.
- case: s => [||u]; try by exists 0.
  have [M HM] := ufix_universe u; exists M => M' H /=; by rw /subst_instance_sort HM.
- case: IHt1 => [M1 H1]; case: IHt2 => [M2 H2]; exists (M1 + M2) => M' H /=.
  by rw H1 ?H2 //; lia.
- case: IHt1 => [M1 H1]; case: IHt2 => [M2 H2]; exists (M1 + M2) => M' H /=.
  by rw H1 ?H2 //; lia.
- case: IHt1 => [M1 H1]; case: IHt2 => [M2 H2]; case: IHt3 => [M3 H3].
  by exists (M1 + M2 + M3) => M' H /=; rw H1 ?H2 ?H3 //; lia.
- case: IHt1 => [M1 H1]; case: IHt2 => [M2 H2]; exists (M1 + M2) => M' H /=.
  by rw H1 ?H2 //; lia.
- have [M HM] := ufix_instance u; exists M => M' H /=; by rw [subst_instance_instance _ _]HM.
- have [M HM] := ufix_instance u; exists M => M' H /=; by rw [subst_instance_instance _ _]HM.
- have [M HM] := ufix_instance u; exists M => M' H /=; by rw [subst_instance_instance _ _]HM.
- case: X => Hpar [_ Hret]; case: Hret => [Mr Hr]; case: IHt => [Mc Hc].
  have [Mp Hp] := HL _ Hpar; have [Mu Hu] := ufix_instance (puinst p).
  have [Mb Hb] : exists M, forall M', M <= M' ->
      map (map_branch (subst_instance_constr_aux (idinst M')) id) l = l.
  { elim: X0 => [|b l' [_ [Mb Hb]] _ [M HM]]; first by exists 0.
    exists (Mb + M) => M' H /=.
    have -> : map (map_branch (subst_instance_constr_aux (idinst M')) id) l' = l'.
      by apply: HM; lia.
    have E : subst_instance_constr (idinst M') (bbody b) = bbody b by apply: Hb; lia.
    case: b {Hb} E => ? ? /= E; rw /map_branch /=; congr (_ :: _); congr mk_branch; exact: E. }
  exists (Mr + Mc + Mp + Mu + Mb) => M' H /=.
  have E1 : subst_instance_constr_aux (idinst M') t = t by apply: Hc; lia.
  have E2 : map (map_branch (subst_instance_constr_aux (idinst M')) id) l = l by apply: Hb; lia.
  have E3 : subst_instance_constr_aux (idinst M') (preturn p) = preturn p by apply: Hr; lia.
  have E4 : map (subst_instance_constr_aux (idinst M')) (pparams p) = pparams p.
    by apply: Hp; lia.
  have E5 : subst_instance_instance (idinst M') (puinst p) = puinst p by apply: Hu; lia.
  rw /subst_instance_constr E1 E2; case: p {Hpar Hr Hp Hu} E3 E4 E5 => /= ? ? ? ? E3 E4 E5.
  by rw /map_predicate /= E3 E4 E5.
- case: IHt => [M HM]; exists M => M' H /=; congr tProj; exact: HM.
- have [M HM] := HF _ X; exists M => M' H /=; rw /subst_instance_constr HM //.
- have [M HM] := HF _ X; exists M => M' H /=; rw /subst_instance_constr HM //.
- case: p X => [? []] /= X; try by exists 0.
  case: X => au aty adf av /= [[Md Hd] [[Mt Ht] Hv]].
  have [Mv HMv] := HL _ Hv; have [Mu HMu] := ufix_universe au.
  exists (Md + Mt + Mv + Mu) => M' H; cbn.
  have E1 : subst_instance_constr_aux (idinst M') aty = aty by apply: Hd; lia.
  have E2 : subst_instance_constr_aux (idinst M') adf = adf by apply: Ht; lia.
  have E3 : map (subst_instance_constr_aux (idinst M')) av = av by apply: HMv; lia.
  have E4 : subst_instance_universe (idinst M') au = au by apply: HMu; lia.
  by rw /mapu_array_model /subst_instance_constr /= E1 E2 E3 E4.
Qed.

Lemma ufix_context (Γ : context) : exists M, ufix M Γ.
Proof.
elim: Γ => [|[na [b|] ty] Γ [M HM]]; first by exists 0.
- have [M1 H1] := ufix_term b; have [M2 H2] := ufix_term ty.
  exists (M + M1 + M2) => M' H; rw /subst_instance /= /map_decl /=.
  rw (H1 M') ?(H2 M'); try lia; congr (_ :: _); apply: HM; lia.
- have [M2 H2] := ufix_term ty.
  exists (M + M2) => M' H; rw /subst_instance /= /map_decl /=.
  rw (H2 M'); try lia; congr (_ :: _); apply: HM; lia.
Qed.

(** [inst σ t] only reads [σ] below some [N] (the free variables of [t];
    not [closedn]: [inst] does not touch the contexts of a [tCase]). *)
Definition inst_bound (N : nat) (t : term) : Prop :=
  forall σ σ', (forall n, n < N -> σ n = σ' n) -> inst σ t = inst σ' t.

Local Ltac agree Hs Hup := move=> ? ?; first [apply: Hs; lia | eapply Hup; [exact: Hs|lia]].

Lemma inst_bound_exists t : exists N, inst_bound N t.
Proof.
have Hup : forall N k (σ σ' : nat -> term), (forall n, n < N -> σ n = σ' n) ->
    forall n, n < N -> up k σ n = up k σ' n.
  move=> N k s s' Hs n Hn; rw !(up_Upn n) /Upn /subst_consn /subst_compose.
  case: (Nat.ltb_spec n k) => Hk; first by rw !nth_error_idsn_Some.
  by rw !nth_error_idsn_None // idsn_length Hs //; lia.
have HL : forall l : list term, All (fun t => exists N, inst_bound N t) l ->
    exists N, forall σ σ', (forall n, n < N -> σ n = σ' n) -> map (inst σ) l = map (inst σ') l.
  move=> l; elim=> [|x l' [Nx Hx] _ [N HN]]; first by exists 0.
  exists (Nx + N) => s s' Hs /=; f_equal; [apply: Hx|apply: HN]; agree Hs Hup.
have HF : forall m : mfixpoint term,
    All (fun d => (exists N, inst_bound N (dtype d)) × (exists N, inst_bound N (dbody d))) m ->
    exists N, forall σ σ', (forall n, n < N -> σ n = σ' n) -> forall k,
      map (map_def (inst σ) (inst (up k σ))) m = map (map_def (inst σ') (inst (up k σ'))) m.
  move=> m; elim=> [|d m' [[N1 H1] [N2 H2]] _ [N HN]]; first by exists 0.
  exists (N1 + N2 + N) => s s' Hs k /=.
  rw (HN s s'); first by agree Hs Hup.
  by rw /map_def (H1 s s') ?(H2 (up k s) (up k s')) //; agree Hs Hup.
induction t using term_forall_list_ind.
- by exists (S n) => s s' Hs /=; apply: Hs.
- by exists 0.
- have [N HN] := HL _ X; exists N => s s' Hs /=; by rw (HN s s').
- by exists 0.
- case: IHt1 => [N1 H1]; case: IHt2 => [N2 H2]; exists (N1 + N2) => s s' Hs /=.
  by rw (H1 s s') ?(H2 (up 1 s) (up 1 s')) //; agree Hs Hup.
- case: IHt1 => [N1 H1]; case: IHt2 => [N2 H2]; exists (N1 + N2) => s s' Hs /=.
  by rw (H1 s s') ?(H2 (up 1 s) (up 1 s')) //; agree Hs Hup.
- case: IHt1 => [N1 H1]; case: IHt2 => [N2 H2]; case: IHt3 => [N3 H3].
  exists (N1 + N2 + N3) => s s' Hs /=.
  by rw (H1 s s') ?(H2 s s') ?(H3 (up 1 s) (up 1 s')) //; agree Hs Hup.
- case: IHt1 => [N1 H1]; case: IHt2 => [N2 H2]; exists (N1 + N2) => s s' Hs /=.
  by rw (H1 s s') ?(H2 s s') //; agree Hs Hup.
- by exists 0.
- by exists 0.
- by exists 0.
- case: X => Hpar [_ [Nr Hr]]; case: IHt => [Nc Hc].
  have [Np Hp] := HL _ Hpar.
  have [Nb Hb] : exists N, forall σ σ', (forall n, n < N -> σ n = σ' n) ->
      map (inst_branch σ) l = map (inst_branch σ') l.
  { elim: X0 => [|b l' [_ [Nb Hb]] _ [N HN]]; first by exists 0.
    exists (Nb + N) => s s' Hs /=; rw (HN s s'); first by agree Hs Hup.
    case: b Hb => ctx bb /= Hb; cbv [inst_branch map_branch_shift]; simpl.
    by rw (Hb (up #|ctx| s) (up #|ctx| s')) //; agree Hs Hup. }
  exists (Nr + Nc + Np + Nb) => s s' Hs /=.
  rw (Hc s s') ?(Hb s s'); try by agree Hs Hup.
  case: p {Hpar} Hr Hp => /= pars pu pctx pret Hr Hp.
  cbv [inst_predicate map_predicate_shift]; simpl.
  by rw (Hp s s') ?(Hr (up #|pctx| s) (up #|pctx| s')) //; agree Hs Hup.
- case: IHt => [N HN]; exists N => s1 s2 Hs /=; by rw (HN s1 s2).
- have [N HN] := HF _ X; exists N => s s' Hs /=; by rw (HN s s').
- have [N HN] := HF _ X; exists N => s s' Hs /=; by rw (HN s s').
- case: p X => [? []] /= X; try by exists 0.
  case: X => au aty adf av /= [[Nd Hd] [[Nt Ht] Hv]].
  have [Nv HNv] := HL _ Hv.
  exists (Nd + Nt + Nv) => s s' Hs; cbn.
  by rw /map_array_model /= (Hd s s') ?(Ht s s') ?(HNv s s') //; agree Hs Hup.
Qed.

Lemma subst_instance_lvar w i :
  subst_instance_universe w (Universe.of_level (Level.lvar i)) =
  match nth_error w i with Some x => x | None => Universe.zero end.
Proof.
rw /subst_instance_universe /Universe.of_level Universe.concat_map_singleton.
rw /subst_instance_level_expr /=.
apply/Universe.equal_exprsets => e; rw spec_plus.
by split => [[x' [H ->]]|H]; [case: x' H|exists e; case: e H].
Qed.

Lemma red_subst_instance_gen Σ Γ w t u :
  red Σ Γ t u -> red Σ (subst_instance w Γ) (subst_instance w t) (subst_instance w u).
Proof.
elim=> [x y H|x|x y z _ H1 _ H2]; first by apply: red1_red; apply: red1_subst_instance.
- exact: refl_red.
- exact: red_trans H1 H2.
Qed.

(** The identity instance of a universe context, instantiated by an
    instance of its size, is that instance. *)
Lemma subst_instance_abstract u univs : #|u| = #|abstract_instance univs| ->
  subst_instance u (Instance.of_level_instance (abstract_instance univs)) = u.
Proof.
case: univs => [|[names cs]] /=; first by case: u.
rw /UContext.instance /= mapi_length => H.
rw /subst_instance /subst_instance_instance /Instance.of_level_instance map_map map_mapi mapi_unfold.
apply: PCUICUnivSubstitutionConv.unfold_eq; split => // i h.
have -> : subst_instance_universe u (Universe.of_level (Level.lvar i)) =
          subst_instance_level_expr u (LevelExpr.make (Level.lvar i)).
  exact: PCUICUnivSubstitutionConv.subst_instance_universe_make'.
rw PCUICUnivSubstitutionConv.subst_instance_level_expr_make /= PCUICUnivSubstitutionConv.plus_0.
by case: nth_error_spec => //; lia.
Qed.

Lemma length_abstract_instance_poly univs : 0 < #|abstract_instance univs| ->
  exists names cstrs, univs = Polymorphic_ctx (names, cstrs) /\ #|abstract_instance univs| = #|names|.
Proof.
case: univs => [|[names cs]] /=; first by move=> /= H; lia.
by move=> _; exists names, cs; rw /UContext.instance /= mapi_length.
Qed.

(** ** Terms at two instances equal in the constraints

    The same term instantiated by two instances related by
    [cmp_universe_instance], up to universes. *)

Section EqUniv.
Context {cf : checker_flags} (Σ : global_env_ext).

Local Abbreviation eq_univ := (eq_term_upto_univ Σ (compare_universe Σ) (compare_sort Σ) Conv).

Lemma eq_subst_instance_k s k T u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_univ (subst s k T@[u1]) (subst s k T@[u2]).
Proof.
move=> Hu; apply: eq_term_upto_univ_substs => //.
- exact: eq_term_upto_univ_subst_instance.
- by apply: All2_refl => ?; reflexivity.
Qed.

Lemma eq_type_of_constructor_univ mdecl cdecl c u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_univ (type_of_constructor mdecl cdecl c u1) (type_of_constructor mdecl cdecl c u2).
Proof.
move=> Hu; apply: eq_term_upto_univ_substs.
- exact: eq_term_upto_univ_subst_instance.
- exact: PCUICConversion.eq_term_inds.
Qed.

Lemma eq_expand_lets_k_univ Δ k t1 t2 u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 -> eq_univ t1 t2 ->
  eq_univ (expand_lets_k Δ@[u1] k t1) (expand_lets_k Δ@[u2] k t2).
Proof.
move=> Hu Ht; rw /expand_lets_k -!subst_instance_extended_subst
  !context_assumptions_subst_instance !subst_instance_length.
apply: eq_term_upto_univ_substs => //.
- exact: eq_term_upto_univ_lift.
- apply: All2_map; apply: All2_refl => x.
  exact: eq_term_upto_univ_subst_instance.
Qed.

(** The type of a branch. *)
Lemma eq_branch_type_univ ind mdecl idecl pars u1 u2 bctx ptm i cdecl :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  eq_univ (case_branch_type_gen ind mdecl idecl pars u1 bctx ptm i cdecl).2
    (case_branch_type_gen ind mdecl idecl pars u2 bctx ptm i cdecl).2.
Proof.
move=> Hu; rw /case_branch_type_gen /=.
apply: eq_term_upto_univ_mkApps; first reflexivity.
apply: All2_app.
- rw !map_map; apply: All2_map; apply: All2_refl => x /=.
  apply: eq_term_upto_univ_substs => //; last by apply: All2_refl => ?; reflexivity.
  apply: eq_expand_lets_k_univ => //.
  apply: eq_term_upto_univ_substs => //; last exact: PCUICConversion.eq_term_inds.
  exact: eq_term_upto_univ_subst_instance.
- constructor => //; apply: eq_term_upto_univ_mkApps.
  + by constructor; apply: cmp_instance_opt_variance.
  + by apply: All2_refl => ?; reflexivity.
Qed.

End EqUniv.
