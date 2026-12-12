(** * L1: denotation of values as PCUIC terms, and soundness of evaluation

    [denote Σ v t] ("[v] denotes [t]", written [v ≈ t] in PLAN.md) relates a
    value of the accumulator semantics to a PCUIC term:
    - a closure denotes the source term it was built from with its
      environment substituted: a λ-abstraction, or a constructor still
      waiting for parameters or arguments (whose code is the
      eta-expansion built by [expand_constructor]);
    - a block (or an integer) denotes a constructor of any inductive type
      with that tag, applied to its arguments, with arbitrary parameters
      reinserted (which inductive type is fixed by typing, not by the
      value, as in the VM);
    - a product block [Vblock 0 [vd; vc]] denotes [tProd na A B] when [vd]
      denotes [A] and the closure [vc] denotes an abstraction
      [tLambda na A' B] (the domain [A'] of the abstraction is not
      evaluated, the domain [A] of the product is);
    - an accumulator [Vaccu a args] denotes a neutral term: the term its
      atom denotes, applied to the terms its arguments denote. The atom
      [Arel n] denotes [tRel n], [Asort s] denotes [tSort s], [Aind ind]
      denotes [tInd ind []]; the switch atom [Aswitch acc ci ρ pt brs]
      denotes the match stuck on the term [acc] denotes, whose return
      predicate is translated to [pt] and whose branches are translated to
      [brs], substituted by the terms [ρ] denotes.

    This is a proof device, not the VM readback ([vnorm.ml]). It is a
    relation, so that closures never need to be decompiled.

    Main result: [eval_sound]. Let [Σ] be well formed ([wf Σ]). If
    [lambda_of_term Σ t = Some l], [eval ρ l v], the environment [ρ]
    denotes the substitution [σ] pointwise and [subst σ 0 t] is well typed
    in [Γ], then [subst σ 0 t] reduces (PCUIC [red], in [Γ]) to a term
    that [v] denotes. The typing hypothesis is on the substituted term
    only, not on [σ]: it is what the induction needs (the subterms and
    the reducts of a well-typed term are well typed: inversion and subject
    reduction), and it is what the main theorem provides (there [σ] is
    empty or a renaming of the variables of [Γ]). Typing is what makes the
    VM's dispatch on the tag alone sound: in a well-typed match the
    scrutinee's constructor belongs to the matched inductive type
    ([welltyped_case_ctor]). [eval] and [denote] are in [Prop] and [red]
    is in [Type], so the reduction is squashed ([∥ _ ∥]).
 *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICInversion
  PCUICSR PCUICInductiveInversion.
From VMC.Lambda Require Import Syntax Translate Eval.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** [rels n] = [[tRel (n-1); ...; tRel 0]]. *)
Fixpoint rels (n : nat) : list term :=
  match n with
  | 0 => []
  | S n => tRel n :: rels n
  end.

Section Denotation.
Context (Σ : global_env).
Local Abbreviation lot := (lambda_of_term Σ).

(** [clos_src t n b]: a closure of arity [n] and code [b] can be built from
    the source term [t]: either [t] translates to [Llam ids b] with [n]
    binders, or [t] is a constructor applied to all its parameters and to
    [r] (> 0) but not all of its arguments, which are variables bound by the
    closure environment (this closure is created by the partial
    application of an eta-expanded constructor), or [t] is an abstraction
    [tLambda na A B] with [B] translated to [b] (the codomain of a
    product, which genlambda abstracts without merging binders). *)
Inductive clos_src : term -> nat -> lambda -> Prop :=
| cs_lot t ids b :
    lot t = Some (Llam ids b) -> clos_src t #|ids| b
| cs_ctor ind c u pars r m mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> 0 < r -> 0 < m -> r + m = cstr_arity cdecl ->
    clos_src (mkApps (tConstruct ind c u) (pars ++ rels r)) m
      (expand_body tag (cstr_arity cdecl))
| cs_prod na A B b :
    lot B = Some b -> clos_src (tLambda na A B) 1 b.

Inductive denote : value -> term -> Prop :=
| den_clos ρ σ t n b :
    Forall2 denote ρ σ -> clos_src t n b ->
    denote (Vclos ρ n b) (subst σ 0 t)
| den_int ind c u pars mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> cstr_arity cdecl = 0 ->
    denote (Vint tag) (mkApps (tConstruct ind c u) pars)
| den_block ind c u pars vs ts mib oib cdecl tag :
    ctor_info Σ ind c mib oib cdecl tag ->
    #|pars| = ind_npars mib -> cstr_arity cdecl = #|vs| -> 0 < #|vs| ->
    Forall2 denote vs ts ->
    denote (Vblock tag vs) (mkApps (tConstruct ind c u) (pars ++ ts))
| den_prod vd A vc na A' B :
    denote vd A -> denote vc (tLambda na A' B) ->
    denote (Vblock 0 [vd; vc]) (tProd na A B)
| den_accu a args h ts :
    denote_atom a h -> Forall2 denote args ts ->
    denote (Vaccu a args) (mkApps h ts)

(** [denote_atom a h]: the atom [a] denotes the neutral term [h]. *)
with denote_atom : atom -> term -> Prop :=
| da_rel n : denote_atom (Arel n) (tRel n)
| da_switch acc t ci ρ σ p pt brs mib oib cs bs :
    denote acc t ->
    Forall2 denote ρ σ ->
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
    ci_npar ci = ind_npars mib ->
    lambda_of_pred p (lot (preturn p)) = Some pt ->
    lambda_of_branches (ind_ctors oib) brs (map (fun br => lot (bbody br)) brs) = Some (cs, bs) ->
    denote_atom (Aswitch acc ci ρ pt (mk_lam_branches cs bs))
      (tCase ci (map_predicate_k id (subst σ) 0 p) t (map_branches_k (subst σ) id 0 brs))
| da_sort s : denote_atom (Asort s) (tSort s)
| da_ind ind : denote_atom (Aind ind) (tInd ind []).

End Denotation.

(** ** Substitution lemmas *)

Lemma length_rels n : #|rels n| = n.
Proof. by elim: n => //= n ->. Qed.

Lemma rels_add p q : rels (p + q) = map (lift0 q) (rels p) ++ rels q.
Proof. by elim: p => //= p ->; rw Nat.add_comm. Qed.

Lemma subst_rels ts σ : map (subst (List.rev ts ++ σ) 0) (rels #|ts|) = ts.
Proof.
  elim: ts σ => //= t ts IH σ.
  rw -app_assoc IH /= Nat.sub_0_r nth_error_app2; first by rw List.length_rev.
  rw List.length_rev Nat.sub_diag /=.
  by rw lift0_p.
Qed.

Lemma subst_lift_app ts σ x :
  subst (List.rev ts ++ σ) 0 (lift0 #|ts| x) = subst σ 0 x.
Proof.
  rw subst_app_simpl /= List.length_rev -(commut_lift_subst_rec x σ #|ts| 0 0) //.
  by rw (simpl_subst_k (List.rev ts) _ 0 #|ts|) // List.length_rev.
Qed.

Lemma subst_saturate ind c u args0 ts σ :
  subst (List.rev ts ++ σ) 0
    (mkApps (tConstruct ind c u) (map (lift0 #|ts|) args0 ++ rels #|ts|)) =
  mkApps (subst σ 0 (mkApps (tConstruct ind c u) args0)) ts.
Proof.
  rw !subst_mkApps map_app map_map subst_rels mkApps_app /=.
  by congr (mkApps (mkApps _ _) _); apply: map_ext => x; rw subst_lift_app.
Qed.

(** ** Computing translations *)

Section Lot.
Context (Σ : global_env).
Local Abbreviation lot := (lambda_of_term Σ).

Lemma map_lot_rels n : map lot (rels n) = map Some (Lrels n).
Proof. by elim: n => //= n ->. Qed.

Lemma opt_list_map_Some {A} (l : list A) : opt_list (map Some l) = Some l.
Proof. by elim: l => //= a l ->. Qed.

Lemma lot_ctor_full ind c u mib oib cdecl tag args :
  ctor_info Σ ind c mib oib cdecl tag ->
  #|args| = ind_npars mib + cstr_arity cdecl ->
  skipn (ind_npars mib) args = rels (cstr_arity cdecl) ->
  lot (mkApps (tConstruct ind c u) args) = Some (expand_body tag (cstr_arity cdecl)).
Proof.
  move=> [E ->] Hlen Hskip.
  rw lot_mkApps_construct /lambda_of_construct E length_map Hlen.
  case: Nat.ltb_spec => Hlt.
  - rw -map_skipn Hskip map_lot_rels opt_list_map_Some /makeblock length_Lrels !Nat.ltb_irrefl Nat.eqb_refl /=.
    by case: (cstr_arity cdecl) Hlt => [|a] /=; first lia.
  - have -> : cstr_arity cdecl = 0 by lia.
    by rw /makeblock Nat.add_0_r Nat.sub_diag.
Qed.

Lemma lot_ctor_params ind c u mib oib cdecl tag args :
  ctor_info Σ ind c mib oib cdecl tag ->
  #|args| <= ind_npars mib -> 0 < ind_npars mib - #|args| + cstr_arity cdecl ->
  lot (mkApps (tConstruct ind c u) args) =
  Some (Llam (repeat anonR (ind_npars mib - #|args| + cstr_arity cdecl))
          (expand_body tag (cstr_arity cdecl))).
Proof.
  move=> [E ->] Hlen Hpos.
  rw lot_mkApps_construct /lambda_of_construct E length_map.
  case: Nat.ltb_spec => Hlt; first lia.
  rw /makeblock /=.
  have -> : (0 <? ind_npars mib - #|args|) || (0 <? cstr_arity cdecl) = true.
    by case: (Nat.ltb_spec 0 (ind_npars mib - #|args|)) => //= H; apply/Nat.ltb_spec0; lia.
  by rw /= expand_constructor_eq.
Qed.

Lemma lot_Llam_nonempty t ids b : lot t = Some (Llam ids b) -> 0 < #|ids|.
Proof.
  move/lot_specP => H; inversion H; subst => //=; try lia.
  by rw repeat_length.
Qed.


(** ** Inversion of the translation, by result *)

Lemma lot_Llam_inv t ids b : lot t = Some (Llam ids b) ->
  (exists na A t1 ids', t = tLambda na A t1 /\ ids = na :: ids' /\ lot t1 = Some (Llam ids' b)) \/
  (exists na A t1, t = tLambda na A t1 /\ ids = [na] /\ lot t1 = Some b) \/
  (exists ind c u pars mib oib cdecl tag,
     t = mkApps (tConstruct ind c u) pars /\ ctor_info Σ ind c mib oib cdecl tag /\
     #|pars| <= ind_npars mib /\ 0 < ind_npars mib - #|pars| + cstr_arity cdecl /\
     ids = repeat anonR (ind_npars mib - #|pars| + cstr_arity cdecl) /\
     b = expand_body tag (cstr_arity cdecl)).
Proof.
  move/lot_specP => H; inversion H; subst.
  - by left; do 4 eexists.
  - by right; left; do 3 eexists.
  - by right; right; exists ind, c, u, pars, mib, oib, cdecl, tag.
Qed.

Lemma lot_Lrel_inv t n : lot t = Some (Lrel n) -> t = tRel n.
Proof. by move/lot_specP => H; inversion H. Qed.

Lemma lot_Lapp_inv t f ls : lot t = Some (Lapp f ls) ->
  exists h args, t = mkApps h args /\ lot h = Some f /\
    Forall2 (fun a l => lot a = Some l) args ls.
Proof.
  move/lot_specP => H; inversion H; subst; first by exists h, args.
  exists (mkApps (tConstruct ind c u) pars), args; split; first by rw mkApps_app.
  split => //; rw (lot_ctor_params ind c u mib oib cdecl tag pars H2) ?H3 ?Nat.sub_diag //; lia.
Qed.

Lemma lot_Lint_inv t tag : lot t = Some (Lint tag) ->
  exists ind c u pars mib oib cdecl, t = mkApps (tConstruct ind c u) pars /\
    ctor_info Σ ind c mib oib cdecl tag /\ #|pars| = ind_npars mib /\ cstr_arity cdecl = 0.
Proof. by move/lot_specP => H; inversion H; subst; do 7 eexists; eauto. Qed.

Lemma lot_Lmakeblock_inv t tag ls : lot t = Some (Lmakeblock tag ls) ->
  exists ind c u pars args mib oib cdecl, t = mkApps (tConstruct ind c u) (pars ++ args) /\
    ctor_info Σ ind c mib oib cdecl tag /\ #|pars| = ind_npars mib /\
    #|args| = cstr_arity cdecl /\ 0 < #|args| /\ Forall2 (fun a l => lot a = Some l) args ls.
Proof. by move/lot_specP => H; inversion H; subst; exists ind, c, u, pars, args, mib, oib, cdecl. Qed.

Lemma lot_Lcase_inv t ci pt lc lbrs : lot t = Some (Lcase ci pt lc lbrs) ->
  exists p c brs mib oib cs bs, t = tCase ci p c brs /\ lot c = Some lc /\
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) /\ ci_npar ci = ind_npars mib /\
    lambda_of_pred p (lot (preturn p)) = Some pt /\
    lambda_of_branches (ind_ctors oib) brs (map (fun br => lot (bbody br)) brs) = Some (cs, bs) /\
    lbrs = mk_lam_branches cs bs.
Proof. by move/lot_specP => H; inversion H; subst; exists p, c, brs, mib, oib, cs, bs. Qed.

Lemma lot_Lsort_inv t s : lot t = Some (Lsort s) -> t = tSort s.
Proof. by move/lot_specP => H; inversion H. Qed.

Lemma lot_Lind_inv t ind : lot t = Some (Lind ind) -> t = tInd ind [].
Proof. by move/lot_specP => H; inversion H. Qed.

Lemma lot_Lprod_inv t ld lc : lot t = Some (Lprod ld lc) ->
  exists na A B lb, t = tProd na A B /\ lot A = Some ld /\ lot B = Some lb /\ lc = Llam [na] lb.
Proof. by move/lot_specP => H; inversion H; subst; exists na, A, B, lc0. Qed.

End Lot.

(** ** Applying closures *)

Section Spine.
Context (Σ : global_env) (Γ : context).
Local Abbreviation lot := (lambda_of_term Σ).

Lemma beta_step σ na A t1 x ts :
  Σ ;;; Γ |- mkApps (subst σ 0 (tLambda na A t1)) (x :: ts) ⇝* mkApps (subst (x :: σ) 0 t1) ts.
Proof.
  apply: red1_red; apply: (red1_mkApps_f (tApp (subst σ 0 (tLambda na A t1)) x)) => /=.
  have -> : subst (x :: σ) 0 t1 = (subst σ 1 t1) {0 := x}.
    by rw (subst_app_simpl [x] σ 0).
  exact: red_beta.
Qed.

Lemma skipn_ctor_args (npars k a : nat) (pars : list term) :
  #|pars| <= npars -> npars - #|pars| = k ->
  skipn npars (map (lift0 (k + a)) pars ++ rels (k + a)) = rels a.
Proof.
  move=> Hle Hk.
  rw skipn_app length_map (_ : skipn npars _ = []) /=.
    by apply/length_zero_iff_nil; rw length_skipn length_map; lia.
  by rw Hk rels_add skipn_all_app_eq // length_map length_rels.
Qed.

(** Saturating a closure: applied to as many arguments as its arity, a
    closure built from [t] runs its code [b], which translates a term [b0]
    that [t] applied to the arguments reduces to. *)
Lemma clos_src_saturate t n b σ ts :
  clos_src Σ t n b -> #|ts| = n -> 0 < n ->
  exists b0, lot b0 = Some b /\
    ∥ Σ ;;; Γ |- mkApps (subst σ 0 t) ts ⇝* subst (List.rev ts ++ σ) 0 b0 ∥.
Proof.
  elim: ts t n b σ => [|x ts IH] t n b σ Hcs Hlen Hpos; first by simpl in Hlen; lia.
  case: Hcs Hlen Hpos.
  - move=> {}t ids {}b E Hlen _.
    move: Hlen; case: (lot_Llam_inv _ _ _ _ E) => [|[]].
    + move=> [na [A [t1 [ids' [-> [-> E1]]]]]] Hlen.
      have Hpos' := lot_Llam_nonempty _ _ _ _ E1.
      have [b0 [Hb0 [Hred]]] := IH t1 #|ids'| b (x :: σ) (cs_lot _ _ _ _ E1) ltac:(simpl in Hlen; lia) Hpos'.
      exists b0; split => //; constructor.
      rw /= -app_assoc /=; apply: red_trans (beta_step _ _ _ _ _ _) Hred.
    + move=> [na [A [t1 [-> [-> E1]]]]] Hlen.
      case: ts Hlen IH => //= _ _.
      by exists t1; split => //; constructor; exact: (beta_step _ _ _ _ _ []).
    + move=> [ind [c [u [pars [mib [oib [cdecl [tag [-> [Hi [Hle [Hk [-> ->]]]]]]]]]]]]] Hlen.
      rw repeat_length in Hlen.
      exists (mkApps (tConstruct ind c u) (map (lift0 #|x :: ts|) pars ++ rels #|x :: ts|)).
      split.
      * apply: lot_ctor_full; eauto.
        -- rw length_app length_map length_rels; lia.
        -- rw Hlen; exact: (skipn_ctor_args _ (ind_npars mib - #|pars|)).
      * by rw subst_saturate; constructor; apply: refl_red.
  - move=> ind c u pars r m mib oib cdecl tag Hi Hp Hr Hm Ha Hlen _.
    exists (mkApps (tConstruct ind c u) (map (lift0 #|x :: ts|) (pars ++ rels r) ++ rels #|x :: ts|)).
    split.
    + apply: lot_ctor_full; eauto.
      * rw length_app length_map length_app length_rels length_rels; lia.
      * rw map_app -app_assoc Hlen -rels_add skipn_app length_map Hp.
        rw (_ : skipn _ (map _ pars) = []) /=.
          by apply/length_zero_iff_nil; rw length_skipn length_map; lia.
        by rw Nat.sub_diag skipn_0 Ha.
    + by rw subst_saturate; constructor; apply: refl_red.
  - move=> na A B {}b E Hlen _.
    case: ts Hlen IH => //= _ _.
    by exists B; split => //; constructor; exact: (beta_step _ _ _ _ _ []).
Qed.

(** Partial application: a closure built from [t] applied to fewer arguments
    than its arity is a closure built from a term that [t] applied to the
    arguments reduces to. *)
Lemma clos_src_partial t n b σ ts :
  clos_src Σ t n b -> 0 < #|ts| < n ->
  exists t1, clos_src Σ t1 (n - #|ts|) b /\
    ∥ Σ ;;; Γ |- mkApps (subst σ 0 t) ts ⇝* subst (List.rev ts ++ σ) 0 t1 ∥.
Proof.
  elim: ts t n b σ => [|x ts IH] t n b σ Hcs Hlen; first by simpl in Hlen; lia.
  case: Hcs Hlen.
  - move=> {}t ids {}b E.
    case: (lot_Llam_inv _ _ _ _ E) => [|[]].
    + move=> [na [A [t1 [ids' [-> [-> E1]]]]]] Hlen.
      case: ts IH Hlen => [|y ts] IH Hlen.
      * exists t1; split.
          by rw (_ : #|na :: ids'| - #|[x]| = #|ids'|) /=; [lia | exact: cs_lot].
        by constructor; exact: (beta_step _ _ _ _ _ []).
      * have [t2 [Hcs2 [Hred]]] := IH t1 #|ids'| b (x :: σ) (cs_lot _ _ _ _ E1) ltac:(simpl in Hlen |- *; lia).
        exists t2; split.
          by rw (_ : #|na :: ids'| - #|x :: y :: ts| = #|ids'| - #|y :: ts|).
        constructor; rw (_ : List.rev (x :: y :: ts) ++ σ = List.rev (y :: ts) ++ x :: σ).
          by rw /= -!app_assoc.
        exact: red_trans (beta_step _ _ _ _ _ _) Hred.
    + by move=> [na [A [t1 [-> [-> E1]]]]] /= Hlen; lia.
    + move=> [ind [c [u [pars [mib [oib [cdecl [tag [-> [Hi [Hle [Hk [-> ->]]]]]]]]]]]]] Hlen.
      rw repeat_length in Hlen *.
      set k := #|x :: ts|.
      have Hred : ∥ Σ ;;; Γ |- mkApps (subst σ 0 (mkApps (tConstruct ind c u) pars)) (x :: ts)
                    ⇝* subst (List.rev (x :: ts) ++ σ) 0
                         (mkApps (tConstruct ind c u) (map (lift0 k) pars ++ rels k)) ∥.
        by rw subst_saturate; constructor; apply: refl_red.
      case: (Nat.leb_spec (#|pars| + k) (ind_npars mib)) => Hpk.
      * exists (mkApps (tConstruct ind c u) (map (lift0 k) pars ++ rels k)); split => //.
        have E2 := lot_ctor_params _ ind c u _ _ _ _ (map (lift0 k) pars ++ rels k) Hi.
        rw length_app length_map length_rels in E2.
        have {}E2 := E2 Hpk ltac:(lia).
        have := cs_lot _ _ _ _ E2; rw repeat_length.
        by rw (_ : ind_npars mib - (#|pars| + k) + cstr_arity cdecl
                   = ind_npars mib - #|pars| + cstr_arity cdecl - k); first lia.
      * set r := #|pars| + k - ind_npars mib.
        have Hrels : rels k = map (lift0 r) (rels (k - r)) ++ rels r.
          by rw -rels_add; congr rels; lia.
        exists (mkApps (tConstruct ind c u) ((map (lift0 k) pars ++ map (lift0 r) (rels (k - r))) ++ rels r)).
        split; last by rw -app_assoc -Hrels.
        apply: cs_ctor; eauto.
        -- by rw length_app !length_map length_rels; lia.
        -- lia.
        -- lia.
        -- lia.
  - move=> ind c u pars r m mib oib cdecl tag Hi Hp Hr Hm Ha Hlen.
    set k := #|x :: ts|.
    exists (mkApps (tConstruct ind c u) (map (lift0 k) pars ++ rels (r + k))); split.
    + apply: cs_ctor; eauto; rw ?length_map //; lia.
    + rw rels_add app_assoc -map_app (subst_saturate _ _ _ _ (x :: ts)).
      by constructor; apply: refl_red.
  - by move=> na A B {}b E /= Hlen; lia.
Qed.

End Spine.

(** ** Iota reduction on a substituted match *)

Lemma is_assumption_context_inst s k u (Γ : context) :
  is_assumption_context Γ -> assumption_context (subst_context s k (subst_instance u Γ)).
Proof.
  elim: Γ => [|d Γ IH] /=; first by constructor.
  move/andP => [Hd HΓ].
  rw [subst_instance _ _]/= subst_context_snoc.
  case: d Hd => na [b|] ty //= _.
  by constructor; apply: IH.
Qed.

Lemma context_assumptions_is_assumption (Γ : context) :
  is_assumption_context Γ -> context_assumptions Γ = #|Γ|.
Proof.
  elim: Γ => [|d Γ IH] //=; move/andP => [Hd HΓ].
  by case: (decl_body d) Hd => //= _; rw IH.
Qed.

Section Iota.
Context (Σ : global_env) (Γ : context).

Lemma iota_subst ci p c u brs br pars ts σ :
  nth_error brs c = Some br ->
  is_assumption_context (bcontext br) -> #|bcontext br| = #|ts| ->
  #|pars| = ci_npar ci ->
  Σ ;;; Γ |- tCase ci p (mkApps (tConstruct (ci_ind ci) c u) (pars ++ ts))
               (map_branches_k (subst σ) id 0 brs)
          ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
Proof.
  move=> Hnth Hass Hlen Hpars.
  have := red_iota Σ Γ ci c u (pars ++ ts) p (map_branches_k (subst σ) id 0 brs)
            (map_branch_k (subst σ) id 0 br).
  rw nth_error_map Hnth /= => /(_ erefl).
  rw length_app context_assumptions_is_assumption // Hlen Hpars => /(_ erefl).
  rw /iota_red skipn_all_app_eq // expand_lets_assumption_context.
    exact: is_assumption_context_inst.
  by rw /= Nat.add_0_r (subst_app_simpl' _ _ _ _ #|bcontext br|) // List.length_rev Hlen.
Qed.

End Iota.

(** ** Typing facts used by soundness *)

Section Typing.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).

(** Subject reduction ([PCUICSR.subject_reduction]), for [welltyped]. *)
Lemma welltyped_red t u :
  welltyped Σ Γ t -> ∥ Σ ;;; Γ |- t ⇝* u ∥ -> welltyped Σ Γ u.
Proof.
  move=> [T HT] [Hr]; exact: iswelltyped (subject_reduction _ _ _ _ _ wfΣ HT Hr).
Qed.

Lemma welltyped_mkApps_inv h args :
  welltyped Σ Γ (mkApps h args) -> welltyped Σ Γ h /\ Forall (welltyped Σ Γ) args.
Proof.
  induction args as [|a args IH] using rev_ind; first by split.
  rw mkApps_app /= => -[T /(inversion_App _ wfΣ) [na [A [B [Hf [Ha _]]]]]].
  have [Hh Hargs] := IH (iswelltyped Hf).
  split => //; apply/List.Forall_app; split => //; constructor => //; exact: iswelltyped Ha.
Qed.

(** The scrutinee of a well-typed match is well-typed
    ([PCUICInversion.inversion_Case]). *)
Lemma welltyped_case_scrut ci p c brs :
  welltyped Σ Γ (tCase ci p c brs) -> welltyped Σ Γ c.
Proof.
  move=> [T /(inversion_Case _ wfΣ) [mdecl [idecl [isdecl [indices [d _]]]]]].
  by case: d => *; eexists; eassumption.
Qed.

(** A constructor matched by a well-typed match belongs to the matched
    inductive type: the scrutinee has type [mkApps (tInd (ci_ind ci) _) _]
    ([inversion_Case]), and the type of a constructor application can only
    be convertible to an application of its own inductive type
    ([PCUICInductiveInversion.Construct_Ind_ind_eq']). This replaces the
    ghost inductive of the first L1 model. *)
Lemma welltyped_case_ctor ci p ind c u args brs :
  welltyped Σ Γ (tCase ci p (mkApps (tConstruct ind c u) args) brs) -> ind = ci_ind ci.
Proof.
  move=> [T /(inversion_Case _ wfΣ) [mdecl [idecl [isdecl [indices [d _]]]]]].
  case: d => *.
  match goal with H : _ ;;; _ |- mkApps (tConstruct _ _ _) _ : mkApps (tInd _ _) _ |- _ =>
    have [mdecl' [idecl' [cdecl' [_ [[[[[Heq _] _] _] _] _]]]]] := Construct_Ind_ind_eq' wfΣ H end.
  exact: Heq.
Qed.

(** The domain of a well-typed product is well-typed
    ([PCUICInversion.inversion_Prod]). *)
Lemma welltyped_prod_dom na A B :
  welltyped Σ Γ (tProd na A B) -> welltyped Σ Γ A.
Proof.
  move=> [T /(inversion_Prod _ wfΣ) [s1 [s2 [HA _]]]].
  exact: iswelltyped (unlift_TypUniv HA).
Qed.

End Typing.

(** ** Soundness of evaluation *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Local Abbreviation lot := (lambda_of_term Σ).
Local Abbreviation denote := (denote Σ).
Local Abbreviation wt := (welltyped Σ Γ).

Lemma Forall2_red_All2 ts ts' :
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) ts ts' -> ∥ All2 (red Σ Γ) ts ts' ∥.
Proof.
  elim=> [|x y l l' [Hxy] _ [IH]]; constructor; by constructor.
Qed.

Lemma All2_red_refl ts : All2 (red Σ Γ) ts ts.
Proof. by elim: ts => [|t ts IH]; constructor => //; apply: refl_red. Qed.

Lemma ctor_info_inductive ind c mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag ->
  lookup_inductive Σ ind = Some (mib, oib) /\ nth_error (ind_ctors oib) c = Some cdecl /\
  tag = ctor_tag (map cstr_arity (ind_ctors oib)) c.
Proof. by move=> [/lookup_constructor_inductive [-> ->] ->]. Qed.

(** The key lemma, for well-typed terms: evaluation of a translated term is
    sound with respect to PCUIC reduction, up to denotation. *)
Lemma eval_sound_wt ρ l v :
  eval ρ l v ->
  forall t σ, lot t = Some l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof.
  move: ρ l v.
  apply: (eval_mut
    (fun ρ l v _ => forall t σ, lot t = Some l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
       exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t')
    (fun ρ ls vs _ => forall ts σ, Forall2 (fun t l => lot t = Some l) ts ls ->
       Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
       exists ts', Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
                   Forall2 denote vs ts')
    (fun f vs v _ => forall t ts, denote f t -> Forall2 denote vs ts -> wt (mkApps t ts) ->
       exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝* t' ∥ /\ denote v t')).
  - (* Lrel *)
    move=> {}ρ n {}v Hn t σ /lot_Lrel_inv -> Hρ _.
    have [t' [Ht' Hd]] := Forall2_nth_error_Some _ _ Hρ Hn.
    exists t'; split => //; constructor.
    by rw /= Nat.sub_0_r Ht' lift0_p; apply: refl_red.
  - (* Llam *)
    move=> {}ρ ids b t σ E Hρ _; exists (subst σ 0 t); split.
      by constructor; apply: refl_red.
    exact: den_clos Hρ (cs_lot _ _ _ _ E).
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs _ IHf _ IHapp t σ /lot_Lapp_inv [h [targs [-> [Eh Eargs]]]] Hρ Hwt.
    have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
      by apply: welltyped_mkApps_inv; rw -subst_mkApps.
    have [ts' [Hargs Hvs]] := IHargs _ _ Eargs Hρ Hwargs.
    have [tf [[Hf] Hdf]] := IHf _ _ Eh Hρ Hwh.
    have [Hargs'] := Forall2_red_All2 _ _ Hargs.
    have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝* mkApps tf ts'.
      by rw subst_mkApps; apply: red_mkApps.
    have [t' [[Ht'] Hd]] := IHapp _ _ Hdf Hvs (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    by exists t'; split => //; constructor; apply: red_trans Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag t σ /lot_Lint_inv [ind [c [u [pars [mib [oib [cdecl [-> [Hi [Hp Ha]]]]]]]]]] Hρ _.
    exists (subst σ 0 (mkApps (tConstruct ind c u) pars)); split.
      by constructor; apply: refl_red.
    by rw subst_mkApps /=; apply: den_int; eauto; rw length_map.
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs t σ
      /lot_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [-> [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hwt.
    have Hwargs : Forall wt (map (subst σ 0) targs).
      move: Hwt; rw subst_mkApps map_app => /welltyped_mkApps_inv [_ /Forall_app []] //.
    have [ts' [Hargs Hvs]] := IHargs _ _ Eargs Hρ Hwargs.
    have [Hargs'] := Forall2_red_All2 _ _ Hargs.
    exists (mkApps (tConstruct ind c u) (map (subst σ 0) pars ++ ts')); split.
      constructor; rw subst_mkApps map_app /=.
      by apply: red_mkApps; [apply: refl_red | apply: All2_app => //; apply: All2_red_refl].
    have Hlen : cstr_arity cdecl = #|vs|.
      by rw -Ha -(length_map (subst σ 0) targs) (Forall2_length Hargs) (Forall2_length Hvs).
    apply: den_block; eauto; [by rw length_map | lia].
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | |]; subst.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map Hbr => -[Eb].
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | |]; subst;
      last by lia.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    move: Hnth; rw /= Htag Hbs => -[_ ?]; subst lb.
    move: Hlb; rw nth_error_map Hbr => -[Eb].
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    exists (tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs)).
    split; first by constructor; apply: red_case_c Hc.
    apply: (den_accu _ _ [] _ []) => //.
    by apply: da_switch; eauto.
  - (* Lsort *)
    move=> {}ρ s0 t σ /lot_Lsort_inv -> _ _; exists (tSort s0); split.
      by constructor; apply: refl_red.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_sort.
  - (* Lind *)
    move=> {}ρ ind t σ /lot_Lind_inv -> _ _; exists (tInd ind []); split.
      by constructor; apply: refl_red.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_ind.
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc _ IHd Hc _ t σ
      /lot_Lprod_inv [na [A [B [lb [-> [EA [EB Ec]]]]]]] Hρ Hwt; subst codom.
    inversion Hc; subst.
    have [A' [[HA] HdA]] := IHd _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ _ _ _ Hwt).
    exists (tProd na A' (subst σ 1 B)); split.
      by constructor; rw /=; apply: red_prod_l.
    apply: (den_prod _ _ _ _ na (subst σ 0 A)) => //.
    exact: (den_clos _ _ _ (tLambda na A B) 1 lb Hρ (cs_prod _ _ _ _ _ EB)).
  - (* no arguments *)
    move=> {}ρ ts σ Hts _ _; inversion Hts; subst.
    by exists []; split; constructor.
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs _ IHl _ IHls ts σ Hts Hρ Hwts;
      inversion Hts as [| t0 ? ts0 ? Et0 Hts0]; subst.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have [t' [Ht' Hd]] := IHl _ _ Et0 Hρ Hwt0.
    have [ts' [Hts' Hds]] := IHls _ _ Hts0 Hρ Hwts0.
    by exists (t' :: ts'); split; constructor.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen _ IHb t ts Hden Hvs Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts| = #|vs| by rw (Forall2_length Hvs).
    have [b0 [Eb0 [Hred]]] := clos_src_saturate Σ Γ _ _ _ σ0 ts Hcs Hn
      ltac:(by case: (vs) Hne => //= *; lia).
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have [t' [[Ht'] Hd]] := IHb _ _ Eb0 Hρ' (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    by exists t'; split => //; constructor; apply: red_trans Hred Ht'.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt t ts Hden Hvs _.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts| = #|vs| by rw (Forall2_length Hvs).
    have [t1 [Hcs1 [Hred]]] := clos_src_partial Σ Γ _ _ _ σ0 ts Hcs
      ltac:(by rw Hn; split => //; case: (vs) Hne => //= *; lia).
    exists (subst (List.rev ts ++ σ0) 0 t1); split; first by constructor.
    rw -Hn; apply: den_clos => //.
    by apply: Forall2_app => //; apply: Forall2_rev.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 _ IHb _ IHapp t ts Hden Hvs.
    case/Forall2_app_inv_l: Hvs => ts1 [ts2 [Hvs1 [Hvs2 ->]]] Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have [b0 [Eb0 [Hred]]] := clos_src_saturate Σ Γ _ _ _ σ0 ts1 Hcs Hn
      ltac:(by case: (vs1) Hne1 => //= *; lia).
    have Hρ' : Forall2 denote (List.rev vs1 ++ ρ) (List.rev ts1 ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
    have [t1 [[Ht1] Hd1]] := IHb _ _ Eb0 Hρ' (welltyped_red _ wfΣ _ _ _ Hwt1 (sq Hred)).
    have Hred2 := red_mkApps_f _ _ ts2 (red_trans _ _ _ _ _ Hred Ht1).
    have [t' [[Ht'] Hd]] := IHapp _ _ Hd1 Hvs2 (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred2)).
    exists t'; split => //; constructor.
    by apply: red_trans Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne t ts Hden Hvs _.
    inversion Hden as [| | | | ? ? h ts0 Ha Hts]; subst.
    exists (mkApps (mkApps h ts0) ts); split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_accu => //; apply: Forall2_app.
Qed.

(** Soundness of evaluation. The typing hypothesis replaces the ghost
    inductive of the first L1 model: the VM's [SWITCH] dispatches on the
    tag alone, which selects the right branch only on well-typed terms. *)
Theorem eval_sound ρ l v t σ T :
  eval ρ l v -> lot t = Some l -> Forall2 denote ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof. by move=> He Hl Hρ HT; apply: (eval_sound_wt _ _ _ He _ _ Hl Hρ (iswelltyped HT)). Qed.

End Sound.
