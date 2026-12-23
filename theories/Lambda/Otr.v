(** * L1: the code of a term, up to reduction

    [otr Σ t l] ("[l] is code for [t]") relates a PCUIC term to a lambda
    term: [l] computes what [t] computes, up to substitutive reduction of
    [t] ([sred]: reduction that holds under every substitution). It covers
    the translation [lambda_of_term] (Translate.v, [lot_otr]) and is
    preserved by the passes the VM compiler runs after it (Optimize.v,
    OptimizeCorrect.v), which beta-reduce, introduce [Llet] and pre-build
    constant blocks ([Lval]). [eval_sound] (Denote.v) holds for every
    [otr]-related pair, so it holds for the code the VM runs.

    The rules mirror the translation, generalised where the passes need it:
    - an abstraction [Llam ids b] is code for a function [t] of at least
      [#|ids|] arguments ([lam_like]: abstractions and constructors still
      waiting for arguments, up to reduction) such that [t] applied to
      [#|ids|] fresh variables has code [b] ([o_lam]): this covers
      abstractions (merged or not, after beta-reductions inside) and
      eta-expanded constructors, partially applied or not, and nothing
      else (in particular not the eta-expansion of a variable);
    - [Llet na d b] is code for a term [t] with a distinguished subterm
      [a] when [d] is code for [a] and [b] is code for what is left of [t]
      when [a] is replaced by a fresh variable ([o_let]): [t] is a local
      definition [tLetIn _ a _ _], possibly applied (the translation, and
      the optimiser pushing arguments under the [Llet]), or an application
      with [a] among its arguments (the optimiser beta-reducing)
      ([let_split]);
    - [Lval c] is code for any constructor tree whose tags are those of [c]
      ([sval_term]);
    - the codomain [Llam ids b] of [Lprod] is code for the body [B] of the
      product under its binder ([o_prod]: [B] applied to the other
      [#|ids| - 1] fresh variables has code [b], [B] being a function of
      [#|ids| - 1] arguments), not only for an
      abstraction over [B]: the conversion test evaluates the codomain under
      a fresh variable, and needs that evaluation to be one of [B] (Conv.v);
    - [Lfix i defs] is code for a block of fixpoints [tFix mfix i] whose
      functions have the recursive arguments of [defs] and whose types and
      bodies have the code of [defs] ([o_fix]); a body is code under the
      recursive variables of the block;
    - [Lproj p lc] is code for [tProj p c] when [lc] is code for [c]
      ([o_proj]);
    - [Lcofix i defs] is code for a block of cofixpoints [tCoFix mfix i]
      ([o_cofix]) whose types have the types of [defs] as code, and whose
      bodies, eta-expanded along the products of their types as the
      translation does ([Translate.eta_expand_syn]), have the bodies of
      [defs] as code: the code of a body abstracts, over as many binders
      as the type has products, code for the body applied to the
      variables of these binders ([cofix_body_code]; evaluation forces a
      cofixpoint applied to that many arguments, Eval.v);
    - [Lind ind u] and [Lconst kn u] are code for [tInd ind u] and
      [tConst kn u] ([o_ind], [o_const]), the level instance [u] read as
      a PCUIC instance ([Instance.of_level_instance]); what a constant stands
      for is in the table [ccode Σ] of the compiled bodies of [Σ]
      (Ctable.v), which evaluation reads (Eval.v); aliases are code for
      the constant they name by delta reduction ([o_red]);
    - genlambda's erasure of the unused arguments of a constant (the
      dummy [Lint 0], Translate.v): an application of a constant whose
      compiled body ([ccode Σ]) has a mask may have the dummy at an erased
      position, which is code for no term ([o_mask], [margs]); the body
      never reads it (Denote.v, [eval_sound_wt]);
    - an integer literal [tInt i] has code [Luint i] ([o_uint]), and an
      application of a constant [kn] of the table of primitive operations
      ([PrimRed.prim_table], [pt_op kn = Some op]) to exactly
      [prim_arity op] arguments has code [Lprim kn op las] when [las] is
      code for the arguments ([o_prim]); a partial application is a
      function ([ll_prim]: [lam_like] up to the arity), whose
      eta-expansion [Translate.expand_prim] is code by [o_lam], and extra
      arguments are an application ([o_app]);
    - binder names and binder types are irrelevant. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICInduction PCUICUnivSubst
  PCUICUnivSubstitutionConv PCUICInstConv.
From VMC.Spec Require Import PrimOps PrimRed ConvEta.
From VMC.Lambda Require Import Syntax Translate Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.
Local Open Scope sigma_scope.

(** ** Instantiation of fresh variables *)

Lemma Upn_ids n : ⇑^n ids =1 ids.
Proof.
move=> i; rw -(@up_Upn n ids i) /up; case: Nat.leb_spec => H //=.
by rw /ids; f_equal; lia.
Qed.

Lemma inst_Upn_ids n t : inst (⇑^n ids) t = t.
Proof. by rw (inst_ext _ _ (Upn_ids n)) subst_ids. Qed.

Lemma Upn_shift j i : (⇑^j ↑) i = tRel (if j <=? i then S i else i).
Proof.
rw -(@up_Upn j ↑ i) /up; case: Nat.leb_spec => H //=.
cbn; f_equal; lia.
Qed.

Lemma mkApps_lift_inst n σ t :
  mkApps (lift0 n (inst σ t)) (rels n) = inst (⇑^n σ) (mkApps (lift0 n t) (rels n)).
Proof. by rw inst_mkApps inst_rels liftn_inst. Qed.

Lemma inst_lift0_consn l σ t : inst (List.rev l ⋅n σ) (lift0 #|l| t) = inst σ t.
Proof.
rw PCUICInstConv.lift0_inst inst_assoc; apply: inst_ext.
by apply: subst_consn_shiftn; rw List.length_rev.
Qed.

(** Instantiating the [#|l|] first of [#|l| + j] fresh variables by [l]. *)
Lemma inst_saturate j l σ t :
  inst (⇑^j (List.rev l ⋅n σ)) (mkApps (lift0 (#|l| + j) t) (rels (#|l| + j))) =
  mkApps (lift0 j (inst σ t)) (map (lift0 j) l ++ rels j).
Proof.
rw inst_mkApps rels_add map_app map_map inst_rels.
rw (Nat.add_comm #|l| j) -(simpl_lift t #|l| 0 j 0); try lia.
rw -liftn_inst inst_lift0_consn; congr mkApps; congr app.
have -> : map (lift0 j) l = map (lift0 j) (map (inst (List.rev l ⋅n σ)) (rels #|l|)).
  by rw inst_rels_consn.
rw map_map; apply: map_ext => x.
by rw -liftn_inst.
Qed.

Lemma inst_saturate0 l σ t :
  inst (List.rev l ⋅n σ) (mkApps (lift0 #|l| t) (rels #|l|)) = mkApps (inst σ t) l.
Proof.
have := inst_saturate 0 l σ t; rw Nat.add_0_r lift0_id map_lift0 app_nil_r => <-.
by apply: inst_ext => i; rw (Upn_0 _ i).
Qed.

(** ** Universe instances of terms

    Generic facts on PCUIC's [subst_instance], to be moved to
    Util/Pcuic.v: it commutes with [inst]; every term (and context) has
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

Lemma subst_instance_rels u k : map (subst_instance u) (rels k) = rels k.
Proof. by elim: k => //= k ->. Qed.

Lemma red_subst_instance_gen Σ Γ w t u :
  red Σ Γ t u -> red Σ (subst_instance w Γ) (subst_instance w t) (subst_instance w u).
Proof.
elim=> [x y H|x|x y z _ H1 _ H2]; first by apply: red1_red; apply: red1_subst_instance.
- exact: refl_red.
- exact: red_trans H1 H2.
Qed.

(** ** Substitutive reduction *)

Section Sred.
Context (Σ : global_env).

Definition sred (t u : term) : Prop :=
  forall Γ τ, ∥ Σ ;;; Γ |- inst τ t ⇝* inst τ u ∥.

Lemma sred_refl t : sred t t.
Proof. by move=> Γ τ; constructor; apply: refl_red. Qed.

Lemma sred_trans t u v : sred t u -> sred u v -> sred t v.
Proof.
move=> H1 H2 Γ τ; have [r1] := H1 Γ τ; have [r2] := H2 Γ τ.
by constructor; apply: red_trans r1 r2.
Qed.

Lemma sred_inst σ t u : sred t u -> sred (inst σ t) (inst σ u).
Proof. by move=> H Γ τ; rw !inst_assoc; apply: H. Qed.

Lemma sred_lift n k t u : sred t u -> sred (lift n k t) (lift n k u).
Proof. by rw !lift_rename !rename_inst; apply: sred_inst. Qed.

Lemma sred_subst s k t u : sred t u -> sred (subst s k t) (subst s k u).
Proof. by rw !subst_inst; apply: sred_inst. Qed.

Lemma sred_red Γ σ t u : sred t u -> ∥ Σ ;;; Γ |- subst σ 0 t ⇝* subst σ 0 u ∥.
Proof. by rw !subst0_inst; apply. Qed.

Lemma sred_mkApps_f h h' args : sred h h' -> sred (mkApps h args) (mkApps h' args).
Proof.
move=> H Γ τ; rw !inst_mkApps; have [r] := H Γ τ.
by constructor; apply: red_mkApps_f.
Qed.

Lemma sred_mkApps h h' args args' :
  sred h h' -> Forall2 sred args args' -> sred (mkApps h args) (mkApps h' args').
Proof.
move=> H Ha Γ τ; rw !inst_mkApps; have [r] := H Γ τ.
have [ra] : ∥ All2 (red Σ Γ) (map (inst τ) args) (map (inst τ) args') ∥.
  elim: Ha => [|a a' l l' Haa _ [IH]]; first by constructor; constructor.
  by have [r'] := Haa Γ τ; constructor; constructor.
by constructor; apply: red_mkApps.
Qed.

Lemma Forall2_sred_refl l : Forall2 sred l l.
Proof. by elim: l => // a l IH; constructor => //; apply: sred_refl. Qed.

Lemma inst_subst10 τ a B : inst τ (subst10 a B) = subst10 (inst τ a) (inst (up 1 τ) B).
Proof.
rw /subst1 !subst_inst; sigma; apply: inst_ext => -[|i] /=; sigma.
all: cbv [subst_compose Up subst_cons shift]; simpl; sigma; try reflexivity.
Qed.

Lemma sred_beta na A B a : sred (tApp (tLambda na A B) a) (subst10 a B).
Proof. by move=> Γ τ /=; constructor; apply: red1_red; rw inst_subst10; exact: red_beta. Qed.

Lemma sred_zeta na a A B : sred (tLetIn na a A B) (subst10 a B).
Proof. by move=> Γ τ /=; constructor; apply: red1_red; rw inst_subst10; exact: red_zeta. Qed.

(** Substitutive reduction is stable under universe instances. *)
Lemma sred_subst_instance u t t1 : sred t t1 -> sred (subst_instance u t) (subst_instance u t1).
Proof.
move=> H Γ τ.
have [K1 HK1] := ufix_term t; have [K2 HK2] := ufix_term t1.
set K := K1 + K2.
have [N1 HN1] := inst_bound_exists t@[u]; have [N2 HN2] := inst_bound_exists t1@[u].
set N := N1 + N2.
(* the universe variables of [Γ] and of the terms of [τ] that matter *)
have [M [HMΓ HMτ]] : exists M, ufix M Γ /\ forall n, n < N -> ufix M (τ n).
{ have [MΓ HΓ] := ufix_context Γ.
  have HG : forall n, exists M, ufix (A := context) M Γ /\
      forall j, j < n -> ufix (A := term) M (τ j).
    elim=> [|n [M [HM1 HM2]]]; first by exists MΓ; split => // j; lia.
    have [Mn Hn] := ufix_term (τ n).
    exists (M + Mn); split; first by apply: ufix_le HM1; lia.
    move=> j Hj; case: (Nat.eq_dec j n) => [->|Hjn]; first by apply: ufix_le Hn; lia.
    by apply: ufix_le (HM2 j _); lia.
  exact: HG. }
(* [s] moves the variables of [Γ] and [τ] above [K], [w] is [u] below [K]
   and moves them back *)
set pu := subst_instance u (idinst K).
set w : Instance.t := pu ++ idinst M.
set s : Instance.t := map (fun j => Universe.of_level (Level.lvar (K + j))) (seq 0 M).
have Hpu : #|pu| = K.
  by rw /pu /subst_instance /= /subst_instance_instance length_map /idinst length_map length_seq.
have Ew : subst_instance w (idinst K) = pu.
{ have Epu : pu = map (fun i => subst_instance_universe u (Universe.of_level (Level.lvar i)))
                    (seq 0 K).
    by rw /pu /subst_instance /= /subst_instance_instance /idinst map_map.
  rw [in RHS]Epu /subst_instance /= /subst_instance_instance /idinst map_map.
  apply: map_ext_in => i /in_seq Hi.
  rw !subst_instance_lvar /w nth_error_app1 ?Hpu; first lia.
  rw Epu nth_error_map_seq; first lia.
  by rw subst_instance_lvar. }
have Es : subst_instance w s = idinst M.
{ rw /s /subst_instance /= /subst_instance_instance /idinst !map_map.
  apply: map_ext_in => j /in_seq Hj.
  rw subst_instance_lvar /w nth_error_app2 ?Hpu; first lia.
  rw (_ : K + j - K = j); first lia.
  by rw /idinst nth_error_map_seq; first lia. }
have Et : forall x : term, ufix K x -> subst_instance w x = subst_instance u x.
  by move=> x Hx; rw -(Hx K) // !subst_instance_two Ew.
have [r] := H (subst_instance s Γ) (fun n => subst_instance s (τ n)).
have := red_subst_instance_gen _ _ w _ _ r.
rw subst_instance_two_context Es HMΓ // !subst_instance_inst.
rw !Et; try by [apply: ufix_le HK1; rw /K; lia | apply: ufix_le HK2; rw /K; lia].
have Eτ : forall n, n < N -> subst_instance w (subst_instance s (τ n)) = τ n.
  by move=> n Hn; rw subst_instance_two Es (HMτ n Hn).
rw (HN1 _ τ) ?(HN2 _ τ) => [||Hr]; try by move=> n Hn; apply: Eτ; rw /N; lia.
by constructor.
Qed.

End Sred.

(** ** The relation *)

(** The application of [h] to [pre], an argument and [post], with the
    argument replaced by the variable [tRel 0]. *)
Definition letbody (h : term) (pre post : list term) : term :=
  mkApps (lift0 1 h) (map (lift0 1) pre ++ tRel 0 :: map (lift0 1) post).

(** [let_split t a u]: evaluating [t] may start by evaluating its subterm
    [a], bound to a fresh variable in the rest [u]; [t] reduces to [u]
    with [a] for this variable ([OtrInst.let_split_sred]) and [a] is well
    typed when [t] is ([Denote.let_split_wt]: this is why the rule is not
    stated for any [t] that reduces to an instance of [u], where [a] may
    have disappeared). *)
Inductive let_split : term -> term -> term -> Prop :=
| sp_arg h pre a post : let_split (mkApps h (pre ++ a :: post)) a (letbody h pre post)
| sp_letin na a A b args :
    let_split (mkApps (tLetIn na a A b) args) a (mkApps b (map (lift0 1) args)).

Lemma let_split_subst_instance w t a u :
  let_split t a u -> let_split (subst_instance w t) (subst_instance w a) (subst_instance w u).
Proof.
case=> {t a u} [h pre a post|na a A b args].
- rw /letbody !subst_instance_mkApps !map_app /= !map_map subst_instance_lift.
  have E : forall l, map (fun x => subst_instance w (lift0 1 x)) l =
                    map (lift0 1) (map (subst_instance w) l).
    by move=> l; rw map_map; apply: map_ext => x; rw subst_instance_lift.
  rw !E; exact: sp_arg.
- rw !subst_instance_mkApps map_map /=.
  have -> : map (fun x => subst_instance w (lift0 1 x)) args =
            map (lift0 1) (map (subst_instance w) args).
    by rw map_map; apply: map_ext => x; rw subst_instance_lift.
  exact: sp_letin.
Qed.

Section Otr.
Context `{PT : prim_table} (Σ : global_env).

(** [sval_term t c]: [t] is a tree of constructors (with arbitrary
    parameters) whose tags are those of the structured constant [c]. *)
Inductive sval_term : term -> sconst -> Prop :=
| sv_int ind c u pars mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag -> #|pars| = ind_npars mib -> cstr_arity cdecl = 0 ->
    sval_term (mkApps (tConstruct ind c u) pars) (SCint tag)
| sv_block ind c u pars args cs mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag -> #|pars| = ind_npars mib ->
    #|args| = cstr_arity cdecl -> 0 < #|args| -> Forall2 sval_term args cs ->
    sval_term (mkApps (tConstruct ind c u) (pars ++ args)) (SCblock tag cs)
| sv_uint i : sval_term (tInt i) (SCuint i).

(** [lam_like n t]: [t] is a function of at least [n] arguments, up to
    substitutive reduction: [n] abstractions, possibly ending (or
    replaced, from some point on) by a constructor still waiting for at
    least the remaining arguments; a function of [n] arguments whose
    application to [n] fresh variables is a function of [m] arguments is
    a function of [n + m] arguments ([ll_app]: the optimiser merges the
    binders of an abstraction with those of its body, [mkLlam], when the
    body only reduces to an abstraction). This is what evaluating the code of a
    well-typed term produces as a closure of arity [n]: an abstraction
    (with merged binders, possibly after beta-reductions by the
    optimiser) or an eta-expanded constructor, partially applied or not.
    It is what makes a closure denote a term of product type
    ([VmEta.clos_prod]): without it, the closure of
    [Lapp (Lrel (S n)) [Lrel 0]] (the eta-expansion of a variable) would
    be code for the variable [tRel n] itself, of any type. *)
Inductive lam_like : nat -> term -> Prop :=
| ll_zero t : lam_like 0 t
| ll_red n t t1 : sred Σ t t1 -> lam_like n t1 -> lam_like n t
| ll_lam n na A b : lam_like n b -> lam_like (S n) (tLambda na A b)
| ll_ctor n ind c u args mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag -> n + #|args| <= ind_npars mib + cstr_arity cdecl ->
    lam_like n (mkApps (tConstruct ind c u) args)
| ll_app n m t :
    lam_like n t -> lam_like m (mkApps (lift0 n t) (rels n)) -> lam_like (n + m) t
(** a primitive operation still waiting for arguments *)
| ll_prim n kn op args :
    pt_op kn = Some op -> n + #|args| <= prim_arity op ->
    lam_like n (mkApps (tConst kn []) args).

(** [cofix_body_code R d l]: [l] abstracts, over the products of the type
    of the cofixpoint [d], code ([R]) for the body of [d] applied to the
    variables of these products. *)
Definition cofix_body_code (R : term -> lambda -> Prop) (d : def term) (l : lambda) : Prop :=
  exists ns x, l = mkLlam ns x /\ #|ns| = prod_arity (dtype d) /\
    R (mkApps (lift0 #|ns| (dbody d)) (rels #|ns|)) x.

Inductive otr : term -> lambda -> Prop :=
| o_red t t1 l : sred Σ t t1 -> otr t1 l -> otr t l
| o_rel n : otr (tRel n) (Lrel n)
| o_lam t ids b :
    0 < #|ids| -> lam_like #|ids| t -> otr (mkApps (lift0 #|ids| t) (rels #|ids|)) b ->
    otr t (Llam ids b)
| o_app h args lf las :
    args <> [] -> otr h lf -> Forall2 otr args las -> otr (mkApps h args) (Lapp lf las)
| o_int ind c u pars mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag -> #|pars| = ind_npars mib -> cstr_arity cdecl = 0 ->
    otr (mkApps (tConstruct ind c u) pars) (Lint tag)
| o_block ind c u pars args mib oib cdecl tag las :
    ctor_info Σ ind c mib oib cdecl tag -> #|pars| = ind_npars mib ->
    #|args| = cstr_arity cdecl -> 0 < #|args| -> Forall2 otr args las ->
    otr (mkApps (tConstruct ind c u) (pars ++ args)) (Lmakeblock tag las)
| o_val t c : sval_term t c -> otr t (Lval c)
| o_case ci p c brs lc mib oib lt ns lbs cs bs :
    otr c lc -> lookup_inductive Σ (ci_ind ci) = Some (mib, oib) -> ci_npar ci = ind_npars mib ->
    is_assumption_context (pcontext p) -> otr (preturn p) lt -> #|ns| = #|pcontext p| ->
    Forall2 (fun br lb => otr (bbody br) lb) brs lbs ->
    lambda_of_branches (ind_ctors oib) brs (map Some lbs) = Some (cs, bs) ->
    otr (tCase ci p c brs) (Lcase ci (mkLlam ns lt) lc (mk_lam_branches cs bs))
| o_sort s : otr (tSort s) (Lsort s)
| o_ind ind u : otr (tInd ind (Instance.of_level_instance u)) (Lind ind u)
| o_prod na A B ld ids b :
    otr A ld -> 0 < #|ids| -> lam_like (#|ids| - 1) B ->
    otr (mkApps (lift0 (#|ids| - 1) B) (rels (#|ids| - 1))) b ->
    otr (tProd na A B) (Lprod ld (Llam ids b))
| o_let t a u na d b :
    let_split t a u -> otr a d -> otr u b -> otr t (Llet na d b)
| o_fix mfix i defs :
    Forall2 (fun d ld => rarg d = lf_rarg ld /\ otr (dtype d) (lf_type ld) /\
                         otr (dbody d) (lf_body ld)) mfix defs ->
    otr (tFix mfix i) (Lfix i defs)
| o_proj p c lc :
    otr c lc -> otr (tProj p c) (Lproj p lc)
(** The body of a cofixpoint is translated after its eta-expansion along
    the products of its type ([Translate.eta_expand_syn]): its code is the
    abstraction, over as many binders as the type has products, of code
    for the body applied to these variables ([cofix_body_code]; the body
    itself may have fewer abstractions). *)
| o_cofix mfix i defs :
    Forall2 (fun d ld => otr (dtype d) ld.1 /\ cofix_body_code otr d ld.2 /\ cofix_rarg_ok d)
      mfix defs ->
    otr (tCoFix mfix i) (Lcofix i defs)
| o_const kn u : otr (tConst kn (Instance.of_level_instance u)) (Lconst kn u)
(** genlambda's erasure of unused parameters ([Translate.mask_args]): an
    application of a constant [kn] (an alias of [kn'], [o_red]) whose
    compiled body has the mask [m] ([ccode Σ], Ctable.v); an argument at a
    position the mask erases may be the dummy [Lint 0] instead of code for
    the argument ([margs]). *)
| o_mask kn kn' u m lb args las :
    sred Σ (tConst kn (Instance.of_level_instance u)) (tConst kn' (Instance.of_level_instance u)) -> ccode Σ kn' = Some (BCdefined m lb) ->
    args <> [] -> #|args| = #|las| ->
    (forall i a l, nth_error args i = Some a -> nth_error las i = Some l ->
       otr a l \/ (mask_keep m i = false /\ l = Lint 0)) ->
    otr (mkApps (tConst kn (Instance.of_level_instance u)) args) (Lapp (Lconst kn' u) las)
| o_uint i : otr (tInt i) (Luint i)
(** a primitive operation applied to as many arguments as its arity *)
| o_prim kn op args las :
    pt_op kn = Some op -> #|args| = prim_arity op ->
    Forall2 otr args las ->
    otr (mkApps (tConst kn []) args) (Lprim kn op las).

(** The arguments of a masked application: code for the argument, or the
    dummy at an erased position. *)
Definition margs (m : list bool) (args : list term) (las : list lambda) : Prop :=
  #|args| = #|las| /\
  forall i a l, nth_error args i = Some a -> nth_error las i = Some l ->
    otr a l \/ (mask_keep m i = false /\ l = Lint 0).

(** The functions of a block of fixpoints have the code [defs]. *)
Definition otr_defs (mfix : mfixpoint term) (defs : list lfixdef) : Prop :=
  Forall2 (fun d ld => rarg d = lf_rarg ld /\ otr (dtype d) (lf_type ld) /\
                       otr (dbody d) (lf_body ld)) mfix defs.

(** ** Inversion, by the shape of the code *)

Lemma otr_Lrel_inv t n : otr t (Lrel n) -> sred Σ t (tRel n).
Proof.
move=> H; remember (Lrel n) as l eqn:E; induction H; try discriminate.
- exact: sred_trans H (IHotr E).
- by case: E => ->; apply: sred_refl.
Qed.

Lemma otr_Llam_inv t ids b : otr t (Llam ids b) ->
  0 < #|ids| /\ otr (mkApps (lift0 #|ids| t) (rels #|ids|)) b.
Proof.
move=> H; remember (Llam ids b) as l eqn:E; induction H; try discriminate.
- have [Hn H'] := IHotr E; split => //.
  by apply: o_red H'; apply: sred_mkApps_f; apply: sred_lift.
- by case: E => <- <-.
Qed.

Lemma otr_Llam_like t ids b : otr t (Llam ids b) -> lam_like #|ids| t.
Proof.
move=> H; remember (Llam ids b) as l eqn:E; induction H; try discriminate.
- exact: ll_red H (IHotr E).
- by case: E => <- _.
Qed.

(** The body of an abstraction, or the term itself ([decompose_Llam]). *)
Lemma otr_decompose_inv t l ids b : otr t l -> decompose_Llam l = (ids, b) ->
  otr (mkApps (lift0 #|ids| t) (rels #|ids|)) b.
Proof.
case: l => /=; try by move=> *; match goal with E : (_, _) = (_, _) |- _ => case: E => <- <- end;
  rw lift0_id.
move=> ids' b' /otr_Llam_inv [_ H] [<- <-]; exact: H.
Qed.

Lemma otr_decompose_like t l ids b : otr t l -> decompose_Llam l = (ids, b) ->
  lam_like #|ids| t.
Proof.
case: l => /=; try by move=> *; match goal with E : (_, _) = (_, _) |- _ => case: E => <- _ end;
  exact: ll_zero.
by move=> ids' b' /otr_Llam_like H [<- _].
Qed.

Lemma otr_Lapp_inv_gen t f ls : otr t (Lapp f ls) ->
  (exists h args, sred Σ t (mkApps h args) /\ args <> [] /\ otr h f /\ Forall2 otr args ls) \/
  (exists kn kn' u m lb args, sred Σ t (mkApps (tConst kn (Instance.of_level_instance u)) args) /\ f = Lconst kn' u /\
     sred Σ (tConst kn (Instance.of_level_instance u)) (tConst kn' (Instance.of_level_instance u)) /\ ccode Σ kn' = Some (BCdefined m lb) /\
     args <> [] /\ margs m args ls).
Proof.
move=> H; remember (Lapp f ls) as l eqn:E; induction H; try discriminate.
- case: (IHotr E) => [[h [args [Hr Hrest]]]|[kn [kn' [u [m [lb [args [Hr Hrest]]]]]]]].
  + by left; exists h, args; split => //; apply: sred_trans H Hr.
  + by right; exists kn, kn', u, m, lb, args; split => //; apply: sred_trans H Hr.
- case: E => <- <-; left; exists h, args; split => //; exact: sred_refl.
- case: E => <- <-; right; exists kn, kn', u, m, lb, args; split; first exact: sred_refl.
  by do 4 (split => //).
Qed.

(** A masked application with no dummy argument is an application. *)
Lemma margs_Forall2 m args las :
  margs m args las -> (forall i l, nth_error las i = Some l -> mask_keep m i = false -> l <> Lint 0) ->
  Forall2 otr args las.
Proof.
move=> [Hlen H] Hnd; apply: Forall2_of_nth Hlen _ => i a l Ha Hl.
by case: (H i a l Ha Hl) => // -[Hm El]; case: (Hnd i l Hl Hm).
Qed.

(** Without masks ([m = []]), an application. *)
Lemma margs_nil args las : margs [] args las -> Forall2 otr args las.
Proof.
move=> H; apply: margs_Forall2 H _ => i l _.
by have -> : mask_keep [] i = true by case: i.
Qed.

Lemma otr_Lapp_inv_nomask t f ls :
  otr t (Lapp f ls) ->
  (forall kn' u m lb, f = Lconst kn' u -> ccode Σ kn' = Some (BCdefined m lb) -> m = []) ->
  exists h args, sred Σ t (mkApps h args) /\ args <> [] /\ otr h f /\ Forall2 otr args ls.
Proof.
move=> /otr_Lapp_inv_gen [//|[kn [kn' [u [m [lb [args [Hr [Ef [Hs [Ec [Hne Hm]]]]]]]]]]]] Hnm.
have Em := Hnm _ _ _ _ Ef Ec; subst m f.
exists (tConst kn (Instance.of_level_instance u)), args; split => //; split => //; split; first exact: o_red Hs (o_const _ _).
exact: margs_nil.
Qed.

Lemma otr_Lconst_inv t kn u : otr t (Lconst kn u) -> sred Σ t (tConst kn (Instance.of_level_instance u)).
Proof.
move=> H; remember (Lconst kn u) as l eqn:E; induction H; try discriminate.
- exact: sred_trans H (IHotr E).
- by case: E => -> ->; apply: sred_refl.
Qed.

Lemma otr_Lint_inv t tag : otr t (Lint tag) ->
  exists ind c u pars mib oib cdecl, sred Σ t (mkApps (tConstruct ind c u) pars) /\
    ctor_info Σ ind c mib oib cdecl tag /\ #|pars| = ind_npars mib /\ cstr_arity cdecl = 0.
Proof.
move=> H; remember (Lint tag) as l eqn:E; induction H; try discriminate.
- have [ind [c [u [pars [mib [oib [cdecl [Hr Hrest]]]]]]]] := IHotr E.
  by exists ind, c, u, pars, mib, oib, cdecl; split => //; apply: sred_trans H Hr.
- case: E => <-; exists ind, c, u, pars, mib, oib, cdecl; split => //; exact: sred_refl.
Qed.

Lemma otr_Lmakeblock_inv t tag ls : otr t (Lmakeblock tag ls) ->
  exists ind c u pars args mib oib cdecl,
    sred Σ t (mkApps (tConstruct ind c u) (pars ++ args)) /\
    ctor_info Σ ind c mib oib cdecl tag /\ #|pars| = ind_npars mib /\
    #|args| = cstr_arity cdecl /\ 0 < #|args| /\ Forall2 otr args ls.
Proof.
move=> H; remember (Lmakeblock tag ls) as l eqn:E; induction H; try discriminate.
- have [ind [c [u [pars [args [mib [oib [cdecl [Hr Hrest]]]]]]]]] := IHotr E.
  by exists ind, c, u, pars, args, mib, oib, cdecl; split => //; apply: sred_trans H Hr.
- case: E => <- <-; exists ind, c, u, pars, args, mib, oib, cdecl.
  by split => //; exact: sred_refl.
Qed.

Lemma otr_Lval_inv t c : otr t (Lval c) -> exists t1, sred Σ t t1 /\ sval_term t1 c.
Proof.
move=> H; remember (Lval c) as l eqn:E; induction H; try discriminate.
- have [t2 [Hr Hs]] := IHotr E; exists t2; split => //; exact: sred_trans H Hr.
- by case: E => <-; exists t; split => //; exact: sred_refl.
Qed.

Lemma otr_Luint_inv t i : otr t (Luint i) -> sred Σ t (tInt i).
Proof.
move=> H; remember (Luint i) as l eqn:E; induction H; try discriminate.
- exact: sred_trans H (IHotr E).
- by case: E => ->; apply: sred_refl.
Qed.

Lemma otr_Lprim_inv t kn op ls : otr t (Lprim kn op ls) ->
  exists args, sred Σ t (mkApps (tConst kn []) args) /\ pt_op kn = Some op /\
    #|args| = prim_arity op /\ Forall2 otr args ls.
Proof.
move=> H; remember (Lprim kn op ls) as l eqn:E; induction H; try discriminate.
- have [args [Hr Hrest]] := IHotr E.
  by exists args; split => //; apply: sred_trans H Hr.
- case: E => ? ? ?; subst; exists args; by split => //; exact: sred_refl.
Qed.

Lemma otr_Lcase_inv t ci pt lc lbrs : otr t (Lcase ci pt lc lbrs) ->
  exists p c brs mib oib lt ns lbs cs bs,
    sred Σ t (tCase ci p c brs) /\ otr c lc /\
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) /\ ci_npar ci = ind_npars mib /\
    is_assumption_context (pcontext p) /\ otr (preturn p) lt /\ #|ns| = #|pcontext p| /\
    pt = mkLlam ns lt /\ Forall2 (fun br lb => otr (bbody br) lb) brs lbs /\
    lambda_of_branches (ind_ctors oib) brs (map Some lbs) = Some (cs, bs) /\
    lbrs = mk_lam_branches cs bs.
Proof.
move=> H; remember (Lcase ci pt lc lbrs) as l eqn:E; induction H; try discriminate.
- have [p [c [brs [mib [oib [lt [ns [lbs [cs [bs [Hr Hrest]]]]]]]]]]] := IHotr E.
  exists p, c, brs, mib, oib, lt, ns, lbs, cs, bs; split => //; exact: sred_trans H Hr.
- case: E => <- <- <- <-; exists p, c, brs, mib, oib, lt, ns, lbs, cs, bs.
  by split => //; exact: sred_refl.
Qed.

Lemma otr_Lsort_inv t s : otr t (Lsort s) -> sred Σ t (tSort s).
Proof.
move=> H; remember (Lsort s) as l eqn:E; induction H; try discriminate.
- exact: sred_trans H (IHotr E).
- by case: E => ->; apply: sred_refl.
Qed.

Lemma otr_Lind_inv t ind u : otr t (Lind ind u) -> sred Σ t (tInd ind (Instance.of_level_instance u)).
Proof.
move=> H; remember (Lind ind u) as l eqn:E; induction H; try discriminate.
- exact: sred_trans H (IHotr E).
- by case: E => -> ->; apply: sred_refl.
Qed.

Lemma otr_Lprod_inv_body t ld lc : otr t (Lprod ld lc) ->
  exists na A B ids b, sred Σ t (tProd na A B) /\ otr A ld /\ lc = Llam ids b /\
    0 < #|ids| /\ lam_like (#|ids| - 1) B /\
    otr (mkApps (lift0 (#|ids| - 1) B) (rels (#|ids| - 1))) b.
Proof.
move=> H; remember (Lprod ld lc) as l eqn:E; induction H; try discriminate.
- have [na [A [B [ids [b [Hr Hrest]]]]]] := IHotr E.
  by exists na, A, B, ids, b; split => //; apply: sred_trans H Hr.
- case: E => <- <-; exists na, A, B, ids, b; split => //; exact: sred_refl.
Qed.

Lemma otr_Llet_inv t na d b : otr t (Llet na d b) ->
  exists t1 a u, sred Σ t t1 /\ let_split t1 a u /\ otr a d /\ otr u b.
Proof.
move=> H; remember (Llet na d b) as l eqn:E; induction H; try discriminate.
- have [t2 [a [u [Hr Hrest]]]] := IHotr E.
  by exists t2, a, u; split => //; apply: sred_trans H Hr.
- by case: E => _ <- <-; exists t, a, u; split => //; exact: sred_refl.
Qed.

(** The code of a local definition. *)
Lemma otr_letin na na' a A t d b :
  otr a d -> otr t b -> otr (tLetIn na a A t) (Llet na' d b).
Proof. by move=> Ha Ht; exact: o_let (sp_letin na a A t []) Ha Ht. Qed.

Lemma otr_Lfix_inv t i defs : otr t (Lfix i defs) ->
  exists mfix, sred Σ t (tFix mfix i) /\ otr_defs mfix defs.
Proof.
move=> H; remember (Lfix i defs) as l eqn:E; induction H; try discriminate.
- have [mfix [Hr Hd]] := IHotr E; exists mfix; split => //; exact: sred_trans H Hr.
- by case: E => <- <-; exists mfix; split => //; exact: sred_refl.
Qed.

(** The cofixpoints of a block have the code [defs] (the code of a body
    is that of its eta-expansion, [cofix_body_code]), and the [rarg]
    MetaRocq's quoting gives them ([Translate.cofix_rarg_ok]: PCUIC's
    conversion compares the [rarg] of cofixpoints, which the VM does not
    have). *)
Definition otr_cofix_defs (mfix : mfixpoint term) (defs : list (lambda * lambda)) : Prop :=
  Forall2 (fun d ld => otr (dtype d) ld.1 /\ cofix_body_code otr d ld.2 /\ cofix_rarg_ok d)
    mfix defs.

Lemma otr_Lcofix_inv t i defs : otr t (Lcofix i defs) ->
  exists mfix, sred Σ t (tCoFix mfix i) /\ otr_cofix_defs mfix defs.
Proof.
move=> H; remember (Lcofix i defs) as l eqn:E; induction H; try discriminate.
- have [mfix [Hr Hd]] := IHotr E; exists mfix; split => //; exact: sred_trans H Hr.
- by case: E => <- <-; exists mfix; split => //; exact: sred_refl.
Qed.

Lemma otr_Lproj_inv t p lc : otr t (Lproj p lc) ->
  exists c, sred Σ t (tProj p c) /\ otr c lc.
Proof.
move=> H; remember (Lproj p lc) as l eqn:E; induction H; try discriminate.
- have [c [Hr Hc]] := IHotr E; exists c; split => //; exact: sred_trans H Hr.
- by case: E => <- <-; exists c; split => //; exact: sred_refl.
Qed.

(** ** Abstractions *)

Lemma mkApps_lift_rels_add t k n :
  k <= n ->
  mkApps (lift0 (n - k) (mkApps (lift0 k t) (rels k))) (rels (n - k)) =
  mkApps (lift0 n t) (rels n).
Proof.
move=> Hk; rw lift_mkApps -mkApps_app (simpl_lift t k 0 (n - k) 0); try lia.
have -> : rels n = map (lift0 (n - k)) (rels k) ++ rels (n - k) by rw -rels_add; f_equal; lia.
by have -> : n - k + k = n by lia.
Qed.

Lemma subst10_lift_rel n t : subst10 (tRel n) (lift (S n) 1 t) = lift0 n t.
Proof.
rw /subst1 subst_inst lift_rename rename_inst; sigma; apply: inst_ext => -[|i] //=.
all: cbv [subst_compose Up subst_cons shift shiftk ids]; simpl.
all: rw ?Nat.add_0_r ?Nat.add_succ_r; try reflexivity.
Qed.

Lemma sred_lam_rels na A t n :
  sred Σ (mkApps (lift0 (S n) (tLambda na A t)) (rels (S n))) (mkApps (lift0 n t) (rels n)).
Proof.
have -> : mkApps (lift0 (S n) (tLambda na A t)) (rels (S n)) =
  mkApps (tApp (tLambda na (lift0 (S n) A) (lift (S n) 1 t)) (tRel n)) (rels n) by [].
rw -(subst10_lift_rel n t); apply: sred_mkApps_f; exact: sred_beta.
Qed.

(** The expansion applied to (at least) the variables of its
    abstractions reduces to the term applied to them. *)
Lemma sred_eta_prod T : forall t j, prod_arity T <= j ->
  sred Σ (mkApps (lift0 j (eta_prod T t)) (rels j)) (mkApps (lift0 j t) (rels j)).
Proof.
elim: T; try (by move=> *; rw eta_prod_0 //; exact: sred_refl).
move=> na A _ B IHB t j Hj; rw /= in Hj; case: j Hj => [|j] Hj; first lia.
rw eta_prod_S; apply: sred_trans (sred_lam_rels _ _ _ _) _.
have := IHB (tApp (lift0 1 t) (tRel 0)) j ltac:(lia).
rw /= (simpl_lift t 1 0 j 0); try lia.
by rw Nat.add_0_r (_ : j + 1 = S j); first lia.
Qed.

Lemma lam_like_eta_prod T : forall t, lam_like (prod_arity T) (eta_prod T t).
Proof.
elim: T; try (by move=> *; exact: ll_zero).
by move=> na A _ B IHB t; rw eta_prod_S /=; apply: ll_lam.
Qed.

(** ** Functions of [n] arguments *)

(** The general form: a function of [n] arguments, instantiated and
    applied to [k] arguments, is a function of [n - k]. *)
Lemma lam_like_inst_mkApps n t : lam_like n t ->
  forall σ args, lam_like (n - #|args|) (mkApps (inst σ t) args).
Proof.
elim=> {n t} [t|n t t1 Hs _ IH|n na A b _ IH|n ind c u args0 mib oib cdecl tag Hi Hn
              |n m t _ IH1 _ IH2|n kn op args0 Hop Hn] σ args.
- exact: ll_zero.
- exact: ll_red (sred_mkApps_f _ _ _ _ (sred_inst _ σ _ _ Hs)) (IH σ args).
- have Eu : inst (up 1 σ) b = inst (⇑ σ) b.
    by apply: inst_ext => i; rw (up_Upn i) (Upn_1 σ i).
  case: args => [|a args] /=.
    by rw ?Nat.sub_0_r Eu; apply: ll_lam; have := IH (⇑ σ) []; rw /= ?Nat.sub_0_r.
  apply: ll_red (sred_mkApps_f _ _ _ args (sred_beta _ _ _ _ _)) _.
  by rw subst10_inst_up; exact: IH.
- rw inst_mkApps -mkApps_app /=; case: (Nat.leb_spec #|args| n) => H.
  + by apply: ll_ctor Hi _; rw length_app length_map; lia.
  + have -> : n - #|args| = 0 by lia. exact: ll_zero.
- case: (Nat.leb_spec #|args| n) => H.
  + have -> : n + m - #|args| = (n - #|args|) + m by lia.
    apply: ll_app; first exact: IH1.
    set k := n - #|args|; have En : n = #|args| + k by rw /k; lia.
    have := IH2 (⇑^k (List.rev args ⋅n σ)) [].
    rw /= Nat.sub_0_r En inst_saturate.
    by rw lift_mkApps -mkApps_app.
  + have [a1 [a2 [E Ha1]]] : exists a1 a2, args = a1 ++ a2 /\ #|a1| = n.
      by exists (firstn n args), (skipn n args); rw firstn_skipn firstn_length_le //; lia.
    subst args n; have := IH2 (List.rev a1 ⋅n σ) a2.
    rw inst_saturate0 -mkApps_app length_app.
    by rw (_ : #|a1| + m - (#|a1| + #|a2|) = m - #|a2|) //; lia.
- rw inst_mkApps -mkApps_app /=; case: (Nat.leb_spec #|args| n) => H.
  + by apply: ll_prim Hop _; rw length_app length_map; lia.
  + have -> : n - #|args| = 0 by lia. exact: ll_zero.
Qed.

Lemma lam_like_inst σ n t : lam_like n t -> lam_like n (inst σ t).
Proof. by move=> H; have := lam_like_inst_mkApps _ _ H σ []; rw /= Nat.sub_0_r. Qed.

Lemma lam_like_lift n k j t : lam_like n t -> lam_like n (lift j k t).
Proof. by rw lift_rename rename_inst; apply: lam_like_inst. Qed.

Lemma lam_like_subst s k n t : lam_like n t -> lam_like n (subst s k t).
Proof. by rw subst_inst; apply: lam_like_inst. Qed.

Lemma lam_like_subst_instance u n t : lam_like n t -> lam_like n (subst_instance u t).
Proof.
elim=> {n t} [t|n t t1 Hs _ IH|n na A b _ IH|n ind c u' args mib oib cdecl tag Hi Hn
              |n m t _ IH1 _ IH2|n kn op args Hop Hn].
- exact: ll_zero.
- exact: ll_red (sred_subst_instance _ _ _ _ Hs) IH.
- exact: ll_lam IH.
- by rw subst_instance_mkApps; apply: ll_ctor Hi _; rw length_map.
- apply: ll_app IH1 _; move: IH2; by rw subst_instance_mkApps subst_instance_lift subst_instance_rels.
- by rw subst_instance_mkApps; apply: ll_prim Hop _; rw length_map.
Qed.

Lemma lam_like_mkApps n t args : lam_like n t -> lam_like (n - #|args|) (mkApps t args).
Proof. by move=> H; have := lam_like_inst_mkApps _ _ H ids args; rw subst_ids. Qed.

Lemma lam_like_app n t a : lam_like n t -> lam_like (n - 1) (tApp t a).
Proof. by move=> H; exact: (lam_like_mkApps _ _ [a] H). Qed.

Lemma lam_like_le m n t : m <= n -> lam_like n t -> lam_like m t.
Proof.
move=> Hm H; elim: H m Hm => {n t} [t|n t t1 Hs _ IH|n na A b _ IH|n ind c u args mib oib cdecl tag Hi Hn
                                   |n m' t H1 IH1 H2 IH2|n kn op args Hop Hn] m Hm.
- have -> : m = 0 by lia. exact: ll_zero.
- exact: ll_red Hs (IH _ Hm).
- case: m Hm => [|m] Hm; first exact: ll_zero.
  by apply: ll_lam; apply: IH; lia.
- by apply: ll_ctor Hi _; lia.
- case: (Nat.leb_spec m n) => H; first exact: IH1.
  have -> : m = n + (m - n) by lia.
  by apply: ll_app H1 _; apply: IH2; lia.
- by apply: ll_prim Hop _; lia.
Qed.

(** Applied to [k] fresh variables, a function of [n] arguments is a
    function of [n - k]. *)
Lemma lam_like_rels n k t : lam_like n t -> lam_like (n - k) (mkApps (lift0 k t) (rels k)).
Proof.
move=> H; have := lam_like_mkApps _ _ (rels k) (lam_like_lift _ 0 k _ H).
by rw length_rels.
Qed.

(** The shape of a function of at least one argument: an abstraction or a
    constructor missing arguments, up to reduction. *)
Lemma lam_like_shape n t : lam_like (S n) t ->
  (exists na A b, sred Σ t (tLambda na A b)) \/
  (exists ind c u args mib oib cdecl tag, sred Σ t (mkApps (tConstruct ind c u) args) /\
     ctor_info Σ ind c mib oib cdecl tag /\ #|args| < ind_npars mib + cstr_arity cdecl) \/
  (exists kn op args, sred Σ t (mkApps (tConst kn []) args) /\
     pt_op kn = Some op /\ #|args| < prim_arity op).
Proof.
move=> H; remember (S n) as m eqn:E; elim: H n E => {m t}
  [t|m t t1 Hs _ IH|m na A b _ _|m ind c u args mib oib cdecl tag Hi Hm|k m t _ IH1 _ IH2
  |m kn op args Hop Hm] n E //.
- case: (IH n E) => [[na [A [b Hr]]]|[[ind [c [u [args [mib [oib [cdecl [tag [Hr Hrest]]]]]]]]]
                     |[kn [op [args [Hr Hrest]]]]]].
  + by left; exists na, A, b; exact: sred_trans Hs Hr.
  + by right; left; exists ind, c, u, args, mib, oib, cdecl, tag; split => //; exact: sred_trans Hs Hr.
  + by right; right; exists kn, op, args; split => //; exact: sred_trans Hs Hr.
- by left; exists na, A, b; exact: sred_refl.
- right; left; exists ind, c, u, args, mib, oib, cdecl, tag; split; first exact: sred_refl.
  by split => //; lia.
- case: k E IH1 IH2 => [|k] E IH1 IH2; last exact: IH1 k erefl.
  by have := IH2 n E; rw /= lift0_id.
- right; right; exists kn, op, args; split; first exact: sred_refl.
  by split => //; lia.
Qed.

(** An abstraction over a term with code [Llam ids b] has code
    [Llam (na' :: ids) b]; over a term with code [b], code [Llam [na'] b]. *)
Lemma otr_lam_cons na na' A t ids b :
  otr t (Llam ids b) -> otr (tLambda na A t) (Llam (na' :: ids) b).
Proof.
move=> Ht; have [Hn H] := otr_Llam_inv _ _ _ Ht; apply: o_lam => /=; first lia.
- by apply: ll_lam; apply: otr_Llam_like Ht.
- exact: o_red (sred_lam_rels _ _ _ _) H.
Qed.

Lemma otr_lam_one na na' A t b : otr t b -> otr (tLambda na A t) (Llam [na'] b).
Proof.
move=> H; apply: o_lam => //=; first by apply: ll_lam; apply: ll_zero.
apply: o_red (sred_lam_rels _ _ _ 0) _.
by rw /= lift0_id.
Qed.

(** The codomain of a product, as an abstraction. *)
Lemma otr_Lprod_inv t ld lc : otr t (Lprod ld lc) ->
  exists na A B ids b, sred Σ t (tProd na A B) /\ otr A ld /\ lc = Llam ids b /\
    otr (tLambda na A B) (Llam ids b).
Proof.
move/otr_Lprod_inv_body => [na [A [B [ids [b [Hr [HA [Ec [Hn [HB Hb]]]]]]]]]].
exists na, A, B, ids, b; do 3 split => //.
have E : #|ids| = S (#|ids| - 1) by lia.
apply: o_lam Hn _ _; rw E; first exact: ll_lam.
exact: o_red (sred_lam_rels na A B (#|ids| - 1)) Hb.
Qed.

End Otr.

(** ** Pre-built values *)

Section Sval.
Context `{PT : prim_table} (Σ : global_env).

Lemma sval_term_subst t c σ k : sval_term Σ t c -> sval_term Σ (subst σ k t) c.
Proof.
elim/sconst_ind_all: c t => [tag|tag cs IH|i] t H; inversion H; subst.
- rw subst_mkApps /=; apply: sv_int; eauto; by rw length_map.
- rw subst_mkApps map_app /=; apply: sv_block; eauto; rw ?length_map //.
  match goal with H : Forall2 _ _ _ |- _ => elim: H IH => [|a c0 l l' Ha _ IHl] IH end.
  + constructor.
  + by case/Forall_cons_iff: IH => IHa IH; constructor; [apply: IHa|apply: IHl].
- exact: sv_uint.
Qed.

End Sval.
