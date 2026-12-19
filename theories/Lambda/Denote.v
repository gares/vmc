(** * L1: denotation of values as PCUIC terms, and soundness of evaluation

    [denote Σ v t] ("[v] denotes [t]", also written [v ≈ t]) relates a
    value of the accumulator semantics to a PCUIC term:
    - a closure of arity [n] and code [b] denotes, with its environment
      substituted, a function [t] of at least [n] arguments ([lam_like],
      Otr.v) such that [t] applied to [n] fresh variables has code [b]
      ([otr], Otr.v): a λ-abstraction (with merged binders, possibly after
      beta-reductions done by the optimiser), or a constructor still
      waiting for parameters or arguments (whose code is the
      eta-expansion built by [expand_constructor], possibly with some
      arguments already substituted by [Genlambda.simplify]), up to
      reduction. Hence a well-typed term denoted by a closure has a
      product type ([VmEta.clos_prod]);
    - a block (or an integer) denotes a constructor of any inductive type
      with that tag, applied to its arguments, with arbitrary parameters
      reinserted (which inductive type is fixed by typing, not by the
      value, as in the VM); a pre-built value ([Lval]) evaluates to such a
      block ([sval_denote]);
    - a product block [Vblock 0 [vd; Vclos ρ n b]] denotes [tProd na A B]
      when [vd] denotes [A] and the closure of the codomain is code for [B]
      under its binder: [B] is [subst σ 1 B0] with [ρ] denoting [σ] and
      [B0], a function of [n - 1] arguments, applied to the other [n - 1]
      binders of the closure having code [b] (as [o_prod]); the codomain is given by its body, so that its
      evaluation under a fresh variable is evaluation of [B];
    - an accumulator [Vaccu a args] denotes a neutral term: the term its
      atom denotes, applied to the terms its arguments denote. The atom
      [Arel n] denotes [tRel n], [Asort s] denotes [tSort s], [Aind ind]
      denotes [tInd ind []]; the switch atom [Aswitch acc ci ρ pt brs]
      denotes the match stuck on the term [acc] denotes, for which [pt] is
      code for the return predicate and [brs] code for the branches
      ([otr]), substituted by the terms [ρ] denotes;
    - a fixpoint [Vfix ρ defs i args] denotes the function [i] of a block
      [tFix mfix i] whose functions have the code [defs] ([otr_defs],
      Otr.v), substituted by the terms [ρ] denotes, applied to the terms
      [args] denote; the atom [Afix acc ρ defs i args] of a fixpoint stuck
      on its recursive argument denotes it applied to [args] (as many as
      its recursive argument) and to the term [acc] denotes;
    - a cofixpoint [Vcofix ρ defs i args] denotes the cofixpoint [i] of
      a block [tCoFix mfix i] whose cofixpoints have the code [defs]
      ([otr_cofix_defs], Otr.v), substituted by the terms [ρ] denotes,
      applied to the terms [args] denote; forcing it under a match or a
      projection ([force], Eval.v) is PCUIC's [red_cofix_case] or
      [red_cofix_proj];
    - the atom [Aconst kn] of a constant without compiled body denotes
      [tConst kn []];
    - the atom [Aproj n acc] of a projection stuck on an accumulator
      denotes [tProj p t] for every projection [p] of index [n], [t]
      being denoted by [acc]: as in the VM, the atom records only the
      index; typing fixes the record type.

    This is a proof device, not the VM readback ([vnorm.ml]). It is a
    relation, so that closures never need to be decompiled.

    Main results: [eval_sound_otr] and [eval_sound]. Let [Σ] be well formed
    ([wf Σ]). If [l] is code for [t] ([otr Σ t l]: in particular the
    translation [lambda_of_term Σ t = Some l], [lot_otr], or the code the
    VM runs, [vm_lambda_of_term], OptimizeCorrect.v), [eval ρ l v], the
    environment [ρ] denotes the substitution [σ] pointwise and [subst σ 0 t]
    is well typed in [Γ], then [subst σ 0 t] reduces (PCUIC [red], in [Γ])
    to a term that [v] denotes. The typing hypothesis is on the substituted
    term only, not on [σ]: it is what the induction needs (the subterms and
    the reducts of a well-typed term are well typed: inversion and subject
    reduction), and it is what the main theorem provides (there [σ] is
    empty or a renaming of the variables of [Γ]). Typing is what makes the
    VM's dispatch on the tag alone sound: in a well-typed match the
    scrutinee's constructor belongs to the matched inductive type
    ([welltyped_case_ctor]). [eval] and [denote] are in [Prop] and [red]
    is in [Type], so the reduction is squashed ([∥ _ ∥]). A local
    definition [Llet] is code for a term with a subterm it binds
    ([o_let]): a [tLetIn], or an application whose argument it binds. Its
    evaluation is the reduction of that subterm, followed by the zeta step
    of a [tLetIn] and the evaluation of the rest ([let_split_sound]).
 *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICInversion
  PCUICSR PCUICInductiveInversion PCUICConversion PCUICGlobalEnv PCUICWeakeningEnvTyp.
From VMC.Lambda Require Import Syntax Translate Eval Otr OtrInst Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section Denotation.
Context (Σ : global_env).

(** A closure of arity [n] and code [b] denotes [t] when [t] is a
    function of at least [n] arguments ([lam_like], Otr.v) and [t] applied
    to [n] fresh variables has code [b] (Otr.v): [t] is an abstraction
    (with any number of binders, merged or not, possibly after reductions)
    or a constructor waiting for parameters or arguments (whose code is
    its eta-expansion), up to reduction; not, e.g., a variable (whose
    eta-expansion has code too). *)
Inductive denote : value -> term -> Prop :=
| den_clos ρ σ t n b :
    Forall2 denote ρ σ -> 0 < n -> lam_like Σ n t -> otr Σ (mkApps (lift0 n t) (rels n)) b ->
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
| den_prod vd A ρ σ n b na B0 :
    denote vd A -> Forall2 denote ρ σ -> 0 < n -> lam_like Σ (n - 1) B0 ->
    otr Σ (mkApps (lift0 (n - 1) B0) (rels (n - 1))) b ->
    denote (Vblock 0 [vd; Vclos ρ n b]) (tProd na A (subst σ 1 B0))
| den_accu a args h ts :
    denote_atom a h -> Forall2 denote args ts ->
    denote (Vaccu a args) (mkApps h ts)
| den_fix ρ σ mfix defs i args ts :
    Forall2 denote ρ σ -> otr_defs Σ mfix defs -> Forall2 denote args ts ->
    denote (Vfix ρ defs i args) (mkApps (subst σ 0 (tFix mfix i)) ts)
| den_cofix ρ σ mfix defs i args ts :
    Forall2 denote ρ σ -> otr_cofix_defs Σ mfix defs -> Forall2 denote args ts ->
    denote (Vcofix ρ defs i args) (mkApps (subst σ 0 (tCoFix mfix i)) ts)

(** [denote_atom a h]: the atom [a] denotes the neutral term [h]. The
    switch atom stores the code of the return predicate and of the
    branches, related by [otr] to the predicate and the branches of the
    match (as in [o_case]). *)
with denote_atom : atom -> term -> Prop :=
| da_rel n : denote_atom (Arel n) (tRel n)
| da_switch acc t ci ρ σ p brs mib oib lt ns lbs cs bs :
    denote acc t ->
    Forall2 denote ρ σ ->
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
    ci_npar ci = ind_npars mib ->
    is_assumption_context (pcontext p) -> otr Σ (preturn p) lt -> #|ns| = #|pcontext p| ->
    Forall2 (fun br lb => otr Σ (bbody br) lb) brs lbs ->
    lambda_of_branches (ind_ctors oib) brs (map Some lbs) = Some (cs, bs) ->
    denote_atom (Aswitch acc ci ρ (mkLlam ns lt) (mk_lam_branches cs bs))
      (tCase ci (map_predicate_k id (subst σ) 0 p) t (map_branches_k (subst σ) id 0 brs))
| da_sort s : denote_atom (Asort s) (tSort s)
| da_ind ind : denote_atom (Aind ind) (tInd ind [])
| da_fix acc tacc ρ σ mfix defs i args ts d :
    denote acc tacc -> Forall2 denote ρ σ -> otr_defs Σ mfix defs -> Forall2 denote args ts ->
    nth_error defs i = Some d -> #|args| = lf_rarg d ->
    denote_atom (Afix acc ρ defs i args) (mkApps (subst σ 0 (tFix mfix i)) (ts ++ [tacc]))
| da_proj acc t p :
    denote acc t -> denote_atom (Aproj (proj_arg p) acc) (tProj p t)
| da_const kn : denote_atom (Aconst kn) (tConst kn []).

End Denotation.

(** ** Substitution lemmas *)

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

(** Applying [subst σ 0 t] to [ts] is substituting [t] applied to fresh
    variables. *)
Lemma subst_saturate_gen t ts σ :
  subst (List.rev ts ++ σ) 0 (mkApps (lift0 #|ts| t) (rels #|ts|)) = mkApps (subst σ 0 t) ts.
Proof. by rw subst_mkApps subst_rels subst_lift_app. Qed.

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
Context (Σ : global_env) (CT : ctable).
Local Abbreviation lot := (lambda_of_term Σ CT).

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

Lemma Forall2_otr_rels n : Forall2 (otr Σ) (rels n) (Lrels n).
Proof. by elim: n => //= n IH; constructor => //; apply: o_rel. Qed.

(** The body of an eta-expanded constructor is code for the constructor
    applied to fresh variables. *)
Lemma otr_expand ind c u pars mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag -> #|pars| <= ind_npars mib ->
  otr Σ (mkApps (lift0 (ind_npars mib - #|pars| + cstr_arity cdecl) (mkApps (tConstruct ind c u) pars))
           (rels (ind_npars mib - #|pars| + cstr_arity cdecl)))
    (expand_body tag (cstr_arity cdecl)).
Proof.
move=> Hi Hle; rw lift_mkApps /= -mkApps_app rels_add app_assoc.
have Hp : #|map (lift0 (ind_npars mib - #|pars| + cstr_arity cdecl)) pars ++
            map (lift0 (cstr_arity cdecl)) (rels (ind_npars mib - #|pars|))| = ind_npars mib.
  by rw length_app !length_map length_rels; lia.
move: Hp; case Ea: (cstr_arity cdecl) => [|a] Hp /=.
- rw ?app_nil_r in Hp *; exact: (o_int _ _ _ _ _ _ _ _ _ Hi Hp Ea).
- apply: (o_block _ _ _ _ _ _ _ _ _ _ _ Hi Hp).
  + by rw Ea /= length_rels.
  + by rw /= length_rels; lia.
  + exact: (Forall2_otr_rels (S a)).
Qed.

Lemma branches_Some ctors brs (f : branch term -> option lambda) cs bs :
  lambda_of_branches ctors brs (map f brs) = Some (cs, bs) ->
  exists lbs, map f brs = map Some lbs.
Proof.
elim: ctors brs cs bs => [|cd ctors IH] [|br brs] cs bs //=; first by exists [].
case E: (f br) => [lb|] //; case: ifP => // _.
case E': (lambda_of_branches _ _ _) => [[cs' bs']|] // _.
by have [lbs ->] := IH _ _ _ E'; exists (lb :: lbs).
Qed.

Lemma branches_In ctors brs lbs cs bs :
  lambda_of_branches ctors brs (map Some lbs) = Some (cs, bs) ->
  Forall (fun lb => In lb cs \/ In lb (map snd bs)) lbs.
Proof.
elim: ctors brs lbs cs bs => [|cd ctors IH] [|br brs] [|lb lbs] cs bs //=.
case: ifP => // _; case E: (lambda_of_branches _ _ _) => [[cs' bs']|] //.
have H := IH _ _ _ _ E.
case: (cstr_arity cd =? 0) => -[<- <-]; constructor; rw /=; auto.
all: by elim: H => [|x l Hx _ IHl]; constructor => //=; case: Hx; auto.
Qed.

Lemma Forall2_map_Some {A B} (f : A -> option B) l l' :
  map f l = map Some l' -> Forall2 (fun a b => f a = Some b) l l'.
Proof.
elim: l l' => [|a l IH] [|b l'] //= [E1 E2]; constructor => //; exact: IH.
Qed.

(** [lambda_of_term] gives code for the term it translates: [lot_otr], in
    OptimizeCorrect.v (proved there by induction on the size of the
    term). *)

End Lot.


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

(** The argument of a well-typed projection is well-typed
    ([PCUICInversion.inversion_Proj]). *)
Lemma welltyped_proj_scrut p c :
  welltyped Σ Γ (tProj p c) -> welltyped Σ Γ c.
Proof.
  move=> [T /(inversion_Proj _ wfΣ) [u [mdecl [idecl [cdecl [pdecl [args [_ [Hc _]]]]]]]]].
  exact: iswelltyped Hc.
Qed.

(** A constructor projected by a well-typed projection is the constructor
    of the record type of the projection (its only constructor, by
    [on_declared_projection]), and the projection's number of parameters
    is the record type's. This is what makes the VM's PROJ, which reads a
    field by index without checking the block, sound. *)
Lemma welltyped_proj_ctor p ind c u args mib oib cdecl :
  welltyped Σ Γ (tProj p (mkApps (tConstruct ind c u) args)) ->
  lookup_constructor Σ ind c = Some (mib, oib, cdecl) ->
  ind = proj_ind p /\ c = 0 /\ ind_npars mib = proj_npars p /\ proj_arg p < cstr_arity cdecl.
Proof.
  move=> [T /(inversion_Proj _ wfΣ) [u' [mdecl [idecl [cdecl' [pdecl [args' [Hdp [Hc _]]]]]]]]] Hl.
  have [mdecl1 [idecl1 [cdecl1 [_ [[[[[Heq _] _] _] _] _]]]]] := Construct_Ind_ind_eq' wfΣ Hc.
  subst ind.
  have Hdc : declared_constructor Σ (proj_ind p, c) mib oib cdecl.
    apply: declared_constructor_from_gen.
    exact: (PCUICAst.lookup_constructor_declared_gen (id := (proj_ind p, c)) Hl).
  have [[_ Hctors] [[[_ _] Harg] _]] := on_declared_projection (wfΣ := wfΣ) Hdp.
  have [Hm Hi] := declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) Hdp.1.1)
    (declared_inductive_to_gen (wfΣ := wfΣ) Hdc.1); subst mib oib.
  have [Ec Ecd] : c = 0 /\ cdecl = cdecl'.
    by move: Hdc.2; rw Hctors; clear; case: c => [|[|c]] //= [->].
  subst c cdecl'.
  have [[_ _] [cs [_ onc]]] := on_declared_constructor (wfΣ := wfΣ) Hdc.
  split => //; split => //; split; first exact: Hdp.2.2.
  by rw -(cstr_args_length onc).
Qed.

(** A product has no record type. *)
Lemma welltyped_proj_prod_false p na A B :
  welltyped Σ Γ (tProj p (tProd na A B)) -> False.
Proof.
  move=> [T /(inversion_Proj _ wfΣ) [u [mdecl [idecl [cdecl [pdecl [args [_ [Hc _]]]]]]]]].
  have [s1 [s2 [_ [_ Hs]]]] := inversion_Prod Σ wfΣ Hc.
  exact (invert_cumul_sort_ind (wfΣ := wfΣ) Hs).
Qed.

(** The domain of a well-typed product is well-typed
    ([PCUICInversion.inversion_Prod]). *)
Lemma welltyped_prod_dom na A B :
  welltyped Σ Γ (tProd na A B) -> welltyped Σ Γ A.
Proof.
  move=> [T /(inversion_Prod _ wfΣ) [s1 [s2 [HA _]]]].
  exact: iswelltyped (unlift_TypUniv HA).
Qed.

(** The definition of a well-typed [tLetIn] is well typed
    ([PCUICInversion.inversion_LetIn]). *)
Lemma welltyped_letin_def na a A b :
  welltyped Σ Γ (tLetIn na a A b) -> welltyped Σ Γ a.
Proof.
  move=> [T /(inversion_LetIn _ wfΣ) [B [HA _]]].
  exact: iswelltyped (unlift_TermTyp HA).
Qed.

(** The subterm an [Llet] binds is well typed in a well-typed term. *)
Lemma let_split_wt σ t a u :
  let_split t a u -> welltyped Σ Γ (subst σ 0 t) -> welltyped Σ Γ (subst σ 0 a).
Proof.
  case=> {t a u} [h pre a post|na a A b args]; rw subst_mkApps => /welltyped_mkApps_inv [].
  - by move=> _; rw map_app /= => /Forall_app [_ /Forall_cons_iff []].
  - by move=> /= /welltyped_letin_def.
Qed.

(** The evaluation of an [Llet], on the term: the bound subterm reduces
    to [a'] (its value), which replaces the variable in the rest; nothing
    is typed under a local definition. *)
Lemma let_split_sound σ t a u a' :
  let_split t a u -> welltyped Σ Γ (subst σ 0 t) -> Σ ;;; Γ |- subst σ 0 a ⇝* a' ->
  ∥ Σ ;;; Γ |- subst σ 0 t ⇝* subst (a' :: σ) 0 u ∥ /\ welltyped Σ Γ (subst (a' :: σ) 0 u).
Proof.
  move=> Hsp Hwt Ha.
  have Hl x : subst (a' :: σ) 0 (lift0 1 x) = subst σ 0 x by apply: (subst_lift_app [a']).
  have Hls l : map (subst (a' :: σ) 0) (map (lift0 1) l) = map (subst σ 0) l.
    by rw map_map; apply: map_ext.
  have Hrefl ts : All2 (red Σ Γ) ts ts.
    by elim: ts => [|t0 ts IH]; constructor => //; apply: refl_red.
  suff Hr : ∥ Σ ;;; Γ |- subst σ 0 t ⇝* subst (a' :: σ) 0 u ∥.
    by split => //; exact: welltyped_red Hwt Hr.
  case: Hsp Ha {Hwt} => {t a u} [h pre a post|na a A b args] Ha; constructor.
  - rw /letbody !subst_mkApps !map_app /= Hl lift0_p !Hls.
    apply: red_mkApps; first exact: refl_red.
    by apply: All2_app; [exact: Hrefl | constructor; [exact: Ha | exact: Hrefl]].
  - rw !subst_mkApps Hls; apply: red_mkApps; last exact: Hrefl.
    rw /=.
    apply: (red_trans _ _ _ (tLetIn na a' (subst σ 0 A) (subst σ 1 b))).
      by apply: red_letin => //; exact: refl_red.
    have -> : subst (a' :: σ) 0 b = subst10 a' (subst σ 1 b) by exact: (subst_app_simpl [a'] σ 0 b).
    by apply: red1_red; exact: red_zeta.
Qed.

End Typing.

(** ** Pre-built values denote constructor trees *)

Lemma sval_denote (Σ : global_env) t c : sval_term Σ t c -> denote Σ (value_of_sconst c) t.
Proof.
elim/sconst_ind_all: c t => [tag|tag cs IH] t H; inversion H; subst.
- by rw /=; apply: den_int; eauto.
- match goal with H : Forall2 _ _ cs |- _ => have Hl := Forall2_length H end.
  rw /=; apply: den_block; eauto; rw ?length_map; try lia.
  match goal with H : Forall2 _ _ cs |- _ => elim: H IH => [|a c0 l l' Ha _ IHl] IH end.
  + constructor.
  + by case/Forall_cons_iff: IH => IHa IH; constructor; [apply: IHa|apply: IHl].
Qed.

(** ** Fixpoints *)

(** The first [n] elements of related lists are related. *)
Lemma Forall2_firstn {A B} (R : A -> B -> Prop) n l l' :
  Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof.
move=> H; elim: H n => [|x y l1 l2 Hxy _ IH] [|n] /=; constructor => //; exact: IH.
Qed.

Lemma isConstruct_app_ctor ind c u l : isConstruct_app (mkApps (tConstruct ind c u) l).
Proof. by rw /isConstruct_app decompose_app_mkApps. Qed.

(** The term a constructor value denotes is a constructor application. *)
Lemma denote_isConstruct_app Σ v t : denote Σ v t -> is_ctor_value v -> isConstruct_app t.
Proof. by case=> //= *; apply: isConstruct_app_ctor. Qed.

(** The functions of a block of fixpoints denote the functions of the
    substituted block. *)
Lemma fix_vals_denote Σ ρ σ mfix defs n :
  Forall2 (denote Σ) ρ σ -> otr_defs Σ mfix defs ->
  Forall2 (denote Σ) (fix_vals ρ defs n)
    (fix_subst_aux (tFix (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix)) n).
Proof.
move=> Hρ Hd; elim: n => [|n IH] /=; constructor => //.
exact: (den_fix _ _ _ _ _ n [] [] Hρ Hd (Forall2_nil _)).
Qed.

(** The environment of the bodies of a block of fixpoints denotes the
    substitution PCUIC's [unfold_fix] applies to them. *)
Lemma fix_env_denote Σ ρ σ mfix defs :
  Forall2 (denote Σ) ρ σ -> otr_defs Σ mfix defs ->
  Forall2 (denote Σ) (fix_env ρ defs)
    (fix_subst (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix) ++ σ).
Proof.
move=> Hρ Hd; rw /fix_env /fix_subst length_map -(Forall2_length Hd).
by apply: Forall2_app => //; apply: fix_vals_denote.
Qed.

(** The cofixpoints of a block denote the cofixpoints of the substituted
    block. *)
Lemma cofix_vals_denote Σ ρ σ mfix defs n :
  Forall2 (denote Σ) ρ σ -> otr_cofix_defs Σ mfix defs ->
  Forall2 (denote Σ) (cofix_vals ρ defs n)
    (cofix_subst_aux (tCoFix (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix)) n).
Proof.
move=> Hρ Hd; elim: n => [|n IH] /=; constructor => //.
exact: (den_cofix _ _ _ _ _ n [] [] Hρ Hd (Forall2_nil _)).
Qed.

(** The environment of the bodies of a block of cofixpoints denotes the
    substitution PCUIC's [unfold_cofix] applies to them. *)
Lemma cofix_env_denote Σ ρ σ mfix defs :
  Forall2 (denote Σ) ρ σ -> otr_cofix_defs Σ mfix defs ->
  Forall2 (denote Σ) (cofix_env ρ defs)
    (cofix_subst (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix) ++ σ).
Proof.
move=> Hρ Hd; rw /cofix_env /cofix_subst length_map -(Forall2_length Hd).
by apply: Forall2_app => //; apply: cofix_vals_denote.
Qed.

(** ** Soundness of evaluation *)

(** The compiled bodies of the table [ccode Σ] (Ctable.v) are code for
    the bodies of their constants, which are invariant under the empty
    universe instance ([ccode_soundness], OptimizeCorrect.v, for
    well-formed [Σ] whose constants have no unused parameter). *)
Definition ccode_sound (Σ : global_env) : Prop :=
  forall kn m lb, ccode Σ kn = Some (BCdefined m lb) ->
    exists decl b, declared_constant Σ kn decl /\ cst_body decl = Some b /\
      subst_instance [] b = b /\ otr Σ b lb.

(** ** Erased parameters (genlambda's masks)

    The translation of an application of a constant whose compiled body
    does not use some of its parameters puts the dummy [Lint 0] at their
    positions ([Translate.mask_args], [o_mask]). The dummy evaluates to
    [Vint 0], which the body never reads: its parameter does not occur in
    the code of the body ([body_mask]). [vdead f i]: the argument [i] of
    the closure [f] is such an unused parameter. [dargs D vs ts]: the
    arguments [vs] denote the terms [ts], except at the positions [D],
    where they are the dummy.

    The dummy is given a denotation by a term [d] that [Vint 0] denotes (a
    constant constructor of tag 0 of an inductive type of [Σ],
    [masks_ok]), and the body, run on the dummy, is code for the body
    instantiated by the real argument at the unused position, which does
    not occur in its code ([otr_inst_occ], [junk_sub]): its environment
    denotes the arguments with [d] in place of the erased ones, and the
    instance of the body by that environment is the body applied to the
    real arguments ([junk_subst]). *)
Section Junk.
Context (Σ : global_env).
Local Open Scope sigma_scope.
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).

Definition vdead (f : value) (i : nat) : bool :=
  match f with
  | Vclos _ n b => (i <? n) && ~~ occurs (n - 1 - i) b
  | _ => false
  end.

Definition dargs (D : nat -> bool) (vs : list value) (ts : list term) : Prop :=
  #|vs| = #|ts| /\
  forall i v t, nth_error vs i = Some v -> nth_error ts i = Some t ->
    if D i then v = Vint 0 else denote v t.

Lemma dargs_Forall2 vs ts : Forall2 denote vs ts -> dargs (fun _ => false) vs ts.
Proof.
move=> H; split; first exact: Forall2_length H.
by move=> i v t Hv Ht; exact: Forall2_nth2 H Hv Ht.
Qed.

Lemma dargs_nodead D vs ts : dargs D vs ts -> (forall i, i < #|vs| -> D i = false) ->
  Forall2 denote vs ts.
Proof.
move=> [Hlen H] HD; apply: Forall2_of_nth Hlen _ => i v t Hv Ht.
have := H i v t Hv Ht; rw HD //; exact: nth_error_Some_length Hv.
Qed.

Lemma dargs_app D vs1 vs2 ts :
  dargs D (vs1 ++ vs2) ts ->
  exists ts1 ts2, ts = ts1 ++ ts2 /\ dargs D vs1 ts1 /\ dargs (fun i => D (#|vs1| + i)) vs2 ts2.
Proof.
move=> [Hlen H].
have [ts1 [ts2 [Ets Hl1]]] : exists ts1 ts2, ts = ts1 ++ ts2 /\ #|ts1| = #|vs1|.
  exists (firstn #|vs1| ts), (skipn #|vs1| ts); split; first by rw firstn_skipn.
  rw length_firstn; move: Hlen; rw length_app; lia.
subst ts; exists ts1, ts2; split => //.
move: Hlen; rw !length_app => Hlen.
split; split.
- by [].
- move=> i v t Hv Ht; apply: H.
  + by rw nth_error_app1 //; exact: nth_error_Some_length Hv.
  + by rw nth_error_app1 // Hl1; exact: nth_error_Some_length Hv.
- lia.
- move=> i v t Hv Ht; apply: H.
  + have E : #|vs1| + i - #|vs1| = i by lia.
    by rw nth_error_app2; [lia|rw E].
  + have E : #|vs1| + i - #|ts1| = i by lia.
    by rw nth_error_app2; [lia|rw E].
Qed.

(** The real arguments, with [d] at the erased positions. *)
Definition dsubst (D : nat -> bool) (d : term) (ts : list term) : list term :=
  mapi (fun i t => if D i then d else t) ts.

Lemma length_dsubst D d ts : #|dsubst D d ts| = #|ts|.
Proof. by rw /dsubst mapi_length. Qed.

Lemma nth_error_dsubst D d ts i :
  nth_error (dsubst D d ts) i = option_map (fun t => if D i then d else t) (nth_error ts i).
Proof. by rw /dsubst nth_error_mapi. Qed.

Lemma dargs_denote D d vs ts :
  dargs D vs ts -> (forall i, D i -> denote (Vint 0) d) -> Forall2 denote vs (dsubst D d ts).
Proof.
move=> [Hlen H] Hd; apply: Forall2_of_nth; first by rw length_dsubst.
move=> i v t Hv; rw nth_error_dsubst.
case Et: (nth_error ts i) => [t0|] //= [<-].
have := H i v t0 Hv Et; case ED: (D i) => /= H1; last exact: H1.
by rw H1; exact: Hd i ED.
Qed.

(** The instance of the [k] fresh variables of a body: the variable of an
    erased argument by the real argument (lifted over the [w] variables
    the environment substitutes), the others unchanged. *)
Definition junk_sub (D : nat -> bool) (k : nat) (ts : list term) (w : nat) (j : nat) : term :=
  if (j <? k) && D (k - 1 - j) then lift0 w (nth (k - 1 - j) ts (tRel 0)) else tRel j.

Lemma nth_of_error {A} (l : list A) n x d : nth_error l n = Some x -> nth n l d = x.
Proof. by elim: l n => [|a l IH] [|n] //=; [case|exact: IH]. Qed.

Lemma inst_lift0_consn_ids l u : inst (l ⋅n ids) (lift0 #|l| u) = u.
Proof.
rw lift0_inst inst_assoc (inst_ext _ ids) ?subst_ids //.
exact: subst_consn_shiftn.
Qed.

Lemma junk_subst D d k σ0 ts X :
  #|ts| = k ->
  subst (List.rev (dsubst D d ts) ++ σ0) 0 (inst (junk_sub D k ts (k + #|σ0|)) X) =
  subst (List.rev ts ++ σ0) 0 X.
Proof.
move=> Hk; rw !subst_inst.
rw (inst_ext _ _ (Upn_0 ((List.rev ts ++ σ0) ⋅n ids))).
rw (inst_ext _ _ (Upn_0 ((List.rev (dsubst D d ts) ++ σ0) ⋅n ids))) inst_assoc.
apply: inst_ext => j; rw /subst_compose /junk_sub.
have Hl : #|List.rev (dsubst D d ts) ++ σ0| = k + #|σ0|.
  by rw length_app List.length_rev length_dsubst Hk.
case: (Nat.ltb_spec j k) => Hj /=.
- have Hn : nth_error (List.rev ts) j = nth_error ts (k - 1 - j).
    by rw List.nth_error_rev Hk; case: Nat.ltb_spec => H; [f_equal; lia|lia].
  have Hnd : nth_error (List.rev (dsubst D d ts)) j = nth_error (dsubst D d ts) (k - 1 - j).
    by rw List.nth_error_rev length_dsubst Hk; case: Nat.ltb_spec => H; [f_equal; lia|lia].
  have [t Et] : exists t, nth_error ts (k - 1 - j) = Some t.
    by case E: (nth_error ts (k - 1 - j)) => [t|]; [exists t|move/nth_error_None: E; lia].
  case ED: (D (k - 1 - j)) => /=.
  + rw -Hl inst_lift0_consn_ids (nth_of_error _ _ _ _ Et) /subst_consn.
    by rw nth_error_app1 ?List.length_rev ?Hk // Hn Et.
  + rw /subst_consn !nth_error_app1 ?List.length_rev ?length_dsubst ?Hk //.
    by rw Hnd Hn nth_error_dsubst Et /= ED.
- rw /subst_consn !nth_error_app2 ?List.length_rev ?length_dsubst ?Hk; try lia.
  by rw !length_app !List.length_rev length_dsubst.
Qed.

(** The identity on the variables that are not erased. *)
Lemma junk_sub_idp D k ts w :
  idp (fun j => ~~ ((j <? k) && D (k - 1 - j))) (junk_sub D k ts w).
Proof.
move=> m i; rw /shiftP => -[Hi|Hi]; first by rw Upn_lt.
rw -(@up_Upn m _ i) /up; case: Nat.leb_spec => // Hm.
rw /junk_sub; move: Hi; case: andP => // _ _ /=.
by rw /ren; f_equal; lia.
Qed.

(** Applying a closure to exactly as many arguments as its arity, some of
    them dummies at unused positions: its body runs in an environment that
    denotes the arguments, [d] in place of the dummies, and the body is
    code for a term whose instance by that environment is the closure's
    term applied to the real arguments. *)
Lemma clos_exact_junk ρ σ0 t0 n b vs ts D d :
  Forall2 denote ρ σ0 -> otr (mkApps (lift0 n t0) (rels n)) b ->
  #|vs| = n -> dargs D vs ts -> (forall i, D i -> vdead (Vclos ρ n b) i) ->
  (forall i, D i -> denote (Vint 0) d) ->
  exists σ' M, Forall2 denote (List.rev vs ++ ρ) σ' /\ otr M b /\
    subst σ' 0 M = mkApps (subst σ0 0 t0) ts.
Proof.
move=> Hρ Hb Hn Hd HD Hdd.
have Hts : #|ts| = n by move: (Hd) => [Hlen _]; lia.
exists (List.rev (dsubst D d ts) ++ σ0),
  (inst (junk_sub D n ts (n + #|σ0|)) (mkApps (lift0 n t0) (rels n))).
split; first by apply: Forall2_app => //; apply: Forall2_rev; exact: dargs_denote Hd Hdd.
split.
- apply: otr_inst_occ (junk_sub_idp D n ts (n + #|σ0|)) _ Hb => j Hj.
  apply/negP => /andP [/Nat.ltb_spec0 Hjn HDj].
  move: (HD _ HDj) => /= /andP [_].
  by rw (_ : n - 1 - (n - 1 - j) = j) ?Hj //; lia.
- by rw junk_subst // -Hts subst_saturate_gen.
Qed.

(** Applying a closure to fewer arguments than its arity, some of them
    dummies at unused positions: the partial closure denotes the closure's
    term applied to the real arguments. *)
Lemma clos_partial_junk ρ σ0 t0 n b vs ts D d :
  Forall2 denote ρ σ0 -> lam_like Σ n t0 -> otr (mkApps (lift0 n t0) (rels n)) b ->
  #|vs| < n -> dargs D vs ts -> (forall i, D i -> vdead (Vclos ρ n b) i) ->
  (forall i, D i -> denote (Vint 0) d) ->
  denote (Vclos (List.rev vs ++ ρ) (n - #|vs|) b) (mkApps (subst σ0 0 t0) ts).
Proof.
move=> Hρ Hl Hb Hlt Hd HD Hdd.
set k := #|vs|.
have Hts : #|ts| = k by move: (Hd) => [Hlen _]; rw /k; lia.
set Y := mkApps (lift0 k t0) (rels k).
set σX := junk_sub D k ts (k + #|σ0|).
have <- : subst (List.rev (dsubst D d ts) ++ σ0) 0 (inst σX Y) = mkApps (subst σ0 0 t0) ts.
  by rw /σX /Y junk_subst // -Hts subst_saturate_gen.
apply: den_clos; first by apply: Forall2_app => //; apply: Forall2_rev; exact: dargs_denote Hd Hdd.
- lia.
- apply: lam_like_inst; exact: lam_like_rels.
- rw mkApps_lift_inst /Y mkApps_lift_rels; first lia.
  apply: otr_inst_occ (idp_up _ _ _ (junk_sub_idp D k ts (k + #|σ0|))) _ Hb => j Hj.
  rw /shiftP; case: (Nat.ltb_spec j (n - k)) => Hjk; [by left|right].
  apply/negP => /andP [/Nat.ltb_spec0 Hjn HDj].
  move: (HD _ HDj) => /= /andP [_].
  by rw (_ : n - 1 - (k - 1 - (j - (n - k))) = j) ?Hj //; lia.
Qed.

(** The value of a constant applied with dummies: a closure, whose
    unused parameters are the erased positions of its mask. *)
Lemma mask_vdead ρ kn m lb vf i :
  eval (ccode Σ) ρ (Lconst kn) vf -> ccode Σ kn = Some (BCdefined m lb) ->
  mask_keep m i = false -> vdead vf i.
Proof.
move=> He Ec; have Em := ccode_mask _ _ _ _ Ec; subst m.
move=> /body_mask_dead [ids [b [Elb [Hi Ho]]]]; subst lb.
inversion He; subst; last by congruence.
match goal with H : ccode Σ kn = Some (BCdefined _ _) |- _ => rw Ec in H; case: H => _ ? ; subst end.
match goal with H : eval _ [] (Llam _ _) _ |- _ => inversion H; subst end.
by rw /= Ho andbT; apply/Nat.ltb_spec0.
Qed.

End Junk.

(** The hypothesis on the environment for genlambda's erasure of unused
    parameters: either no compiled body has a mask, or [Σ] has a constant
    constructor of tag 0, whose terms [Vint 0] (the dummy) denotes. *)
Definition masks_ok (Σ : global_env) : Prop :=
  (forall k m lb, ccode Σ k = Some (BCdefined m lb) -> m = []) \/ exists d, denote Σ (Vint 0) d.

(** A constant constructor of tag 0 (e.g. [true], [O], [I] of the
    prelude) is a denotation of the dummy. *)
Lemma masks_ok_ctor Σ ind c mib oib cdecl :
  ctor_info Σ ind c mib oib cdecl 0 -> cstr_arity cdecl = 0 -> masks_ok Σ.
Proof.
move=> Hi Ha; right; exists (mkApps (tConstruct ind c []) (repeat (tRel 0) (ind_npars mib))).
by apply: den_int Hi _ Ha; rw repeat_length.
Qed.

Lemma masks_ok_dummy Σ m kn lb (D : nat -> bool) :
  masks_ok Σ -> ccode Σ kn = Some (BCdefined m lb) -> (forall i, D i -> mask_keep m i = false) ->
  exists d, forall i, D i -> denote Σ (Vint 0) d.
Proof.
move=> [Hnm|[d Hd]] Ec HD; last by exists d.
have Em := Hnm _ _ _ Ec; subst m.
by exists (tRel 0) => i /HD; case: i.
Qed.

(** Code for every argument is a masked application with no mask. *)
Lemma margs_of_Forall2 Σ m args las : Forall2 (otr Σ) args las -> margs Σ m args las.
Proof.
move=> H; split; first exact: Forall2_length H.
by move=> i a l Ha Hl; left; exact: Forall2_nth2 H Ha Hl.
Qed.

Lemma mask_keep_nil i : mask_keep [] i = true.
Proof. by case: i. Qed.

(** The code of an application: an application, or a masked application
    of a constant. *)
Lemma lapp_mask Σ t f args : otr Σ t (Lapp f args) ->
  exists h targs m, sred Σ t (mkApps h targs) /\ targs <> [] /\ otr Σ h f /\ margs Σ m targs args /\
    (m = [] \/ exists kn' lb, f = Lconst kn' /\ ccode Σ kn' = Some (BCdefined m lb)).
Proof.
case/otr_Lapp_inv_gen => [[h [targs [Hs [Hne [Eh Eargs]]]]]|
  [kn [kn' [m [lb [targs [Hs [Ef [Hk [Ec [Hne Hm]]]]]]]]]]].
- exists h, targs, []; do 4 (split => //); first exact: margs_of_Forall2.
  by left.
- subst f; exists (tConst kn []), targs, m; split => //; split => //.
  split; first exact: (o_red _ _ _ _ Hk (o_const _ _)).
  by split => //; right; exists kn', lb.
Qed.

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ).
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped Σ Γ).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation force := (force (ccode Σ)).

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

(** A substitutive reduction step of the source keeps it well typed. *)
Lemma sred_wt σ t t1 :
  sred Σ t t1 -> wt (subst σ 0 t) ->
  wt (subst σ 0 t1) /\ ∥ Σ ;;; Γ |- subst σ 0 t ⇝* subst σ 0 t1 ∥.
Proof.
move=> Hs Hwt; have Hr := sred_red Σ Γ σ _ _ Hs.
by split => //; apply: welltyped_red Hr.
Qed.

Lemma red_sq_trans a b c :
  ∥ Σ ;;; Γ |- a ⇝* b ∥ -> ∥ Σ ;;; Γ |- b ⇝* c ∥ -> ∥ Σ ;;; Γ |- a ⇝* c ∥.
Proof. by move=> [H1] [H2]; constructor; apply: red_trans H1 H2. Qed.

Lemma nth_error_Forall2_l {A B} (R : A -> B -> Prop) l l' n a :
  Forall2 R l l' -> nth_error l n = Some a -> exists b, nth_error l' n = Some b /\ R a b.
Proof.
move=> H; elim: H n => [|x y l1 l2 Hxy _ IH] [|n] //=.
- by move=> [<-]; exists y.
- exact: IH.
Qed.

(** Unfolding a fixpoint applied to a constructor in its recursive
    argument ([red_fix]): the term it denotes reduces to the body of the
    function, substituted by the terms the environment [fix_env ρ defs] of
    the block denotes, applied to the arguments. *)
Lemma fix_unfold_red ρ defs i args vs d ids b vr t ts :
  denote (Vfix ρ defs i args) t -> Forall2 denote vs ts ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  exists σ' t0 ts',
    ∥ Σ ;;; Γ |- mkApps t ts ⇝* mkApps (subst σ' 0 t0) ts' ∥ /\
    Forall2 denote (fix_env ρ defs) σ' /\ lam_like Σ #|ids| t0 /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote (args ++ vs) ts'.
Proof.
move=> Hden Hvs Hd Hbody Hnth Hctor.
inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs|]; subst.
have [dd [Hdd [Hrarg [_ Hbd]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have Hb := otr_decompose_inv _ _ _ _ _ Hbd Hbody.
have Hall := Forall2_app Hargs Hvs.
have [tr [Htr Hdr]] := Forall2_nth_error_Some _ _ Hall Hnth.
have Hcons : is_constructor (rarg dd) (ts0 ++ ts).
  by rw /is_constructor Hrarg Htr; apply: denote_isConstruct_app Hdr Hctor.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix.
have Hunf : unfold_fix mfix' i = Some (rarg dd, subst (fix_subst mfix' ++ σ0) 0 (dbody dd)).
  rw /unfold_fix nth_error_map Hdd /= subst_app_simpl fix_subst_length length_map /=.
  by rw Nat.add_0_r.
exists (fix_subst mfix' ++ σ0), (dbody dd), (ts0 ++ ts); split.
  by rw -mkApps_app; constructor; apply: red1_red; apply: red_fix Hunf Hcons.
split; first exact: fix_env_denote.
by split => //; apply: otr_decompose_like Hbd Hbody.
Qed.

(** Unfolding a cofixpoint ([unfold_cofix], the redex of [red_cofix_case]
    and [red_cofix_proj]): the term it denotes is the cofixpoint of a block
    applied to the terms its arguments denote, and it unfolds to the body
    of the cofixpoint, substituted by the terms the environment
    [cofix_env ρ defs] of the block denotes. *)
Lemma cofix_unfold ρ defs i args ty bd ids b t :
  denote (Vcofix ρ defs i args) t ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  exists mfix' narg σ' t0 ts',
    t = mkApps (tCoFix mfix' i) ts' /\
    unfold_cofix mfix' i = Some (narg, subst σ' 0 t0) /\
    Forall2 denote (cofix_env ρ defs) σ' /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote args ts'.
Proof.
move=> Hden Hd Hbody.
inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
have [dd [Hdd [_ [Hbd _]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have [_ Hb] := cofix_body_code_decompose _ _ _ _ Hbd Hbody.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix.
exists mfix', (rarg dd), (cofix_subst mfix' ++ σ0), (dbody dd), ts0; split => //.
split.
  rw /unfold_cofix nth_error_map Hdd /= subst_app_simpl cofix_subst_length length_map /=.
  by rw Nat.add_0_r.
by split; first exact: cofix_env_denote.
Qed.

(** The key lemma, for well-typed terms: evaluation of code for a term is
    sound with respect to PCUIC reduction, up to denotation. *)
Lemma eval_sound_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
     exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ m, margs Σ m ts ls ->
     Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote f t -> dargs Σ D vs ts ->
     (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint 0) d) -> wt (mkApps t ts) ->
     exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝* t' ∥ /\ denote v t') /\
  (** forcing, under a match or a projection ([red_cofix_case],
      [red_cofix_proj]) *)
  (forall v w, force v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝* tProj p t' ∥ /\ denote w t')).
Proof.
  apply: eval_apply_mut.
  - (* Lrel *)
    move=> {}ρ n {}v Hn t σ /otr_Lrel_inv Hs Hρ Hwt.
    have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    have [t' [Ht' Hd]] := Forall2_nth_error_Some _ _ Hρ Hn.
    exists t'; split => //; apply: red_sq_trans Hr _; constructor.
    by rw /= Nat.sub_0_r Ht' lift0_p; apply: refl_red.
  - (* Llam *)
    move=> {}ρ ids b t σ Ht Hρ _; have [Hn E] := otr_Llam_inv _ _ _ _ Ht.
    exists (subst σ 0 t); split; first by constructor; apply: refl_red.
    exact: den_clos Hρ Hn (otr_Llam_like _ _ _ _ Ht) E.
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs Hfv IHf _ IHapp t σ Ht Hρ Hwt0.
    have [h [targs [m [Hs [Eh [Eargs HDm]]]]]] :
      exists h targs m, sred Σ t (mkApps h targs) /\ otr h f /\ margs Σ m targs args /\
        exists d, forall D, (forall i, D i -> mask_keep m i = false) ->
          (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote (Vint 0) d).
    { case/otr_Lapp_inv_gen: Ht => [[h [targs [Hs [_ [Eh Eargs]]]]]|
        [kn [kn' [m [lb [targs [Hs [Ef [Hk [Ec [_ Hm]]]]]]]]]]].
      + exists h, targs, []; do 3 (split; first by [|exact: margs_of_Forall2]).
        by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
      + subst f; exists (tConst kn []), targs, m; split => //; split; first exact: (o_red _ _ _ _ Hk (o_const _ _)).
        split => //.
        case: Hmk => [Hnm|[d Hd]].
        * have Em := Hnm _ _ _ Ec; subst m.
          by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
        * exists d => D HD; split => i Hi; last exact: Hd.
          exact: mask_vdead Hfv Ec (HD i Hi). }
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
      by apply: welltyped_mkApps_inv; rw -subst_mkApps.
    have [ts' [D [Hargs [Hvs HD]]]] := IHargs _ _ _ Eargs Hρ Hwargs.
    have [tf [[Hf] Hdf]] := IHf _ _ Eh Hρ Hwh.
    have [Hargs'] := Forall2_red_All2 _ _ Hargs.
    have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝* mkApps tf ts'.
      by rw subst_mkApps; apply: red_mkApps.
    have [d HDd] := HDm.
    have [HD1 HD2] := HDd D HD.
    have [t' [[Ht'] Hd]] := IHapp _ _ _ _ Hdf Hvs HD1 HD2 (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    exists t'; split => //; apply: red_sq_trans Hr0 _.
    by constructor; apply: red_trans Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag t σ /otr_Lint_inv [ind [c [u [pars [mib [oib [cdecl [Hs [Hi [Hp Ha]]]]]]]]]] Hρ Hwt.
    have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    exists (subst σ 0 (mkApps (tConstruct ind c u) pars)); split => //.
    by rw subst_mkApps /=; apply: den_int; eauto; rw length_map.
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs t σ
      /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have Hwargs : Forall wt (map (subst σ 0) targs).
      move: Hwt; rw subst_mkApps map_app => /welltyped_mkApps_inv [_ /Forall_app []] //.
    have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hwargs.
    have Hvs : Forall2 denote vs ts'.
      by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
    have [Hargs'] := Forall2_red_All2 _ _ Hargs.
    exists (mkApps (tConstruct ind c u) (map (subst σ 0) pars ++ ts')); split.
      apply: red_sq_trans Hr0 _.
      constructor; rw subst_mkApps map_app /=.
      by apply: red_mkApps; [apply: refl_red | apply: All2_app => //; apply: All2_red_refl].
    have Hlen : cstr_arity cdecl = #|vs|.
      by rw -Ha -(length_map (subst σ 0) targs) (Forall2_length Hargs) (Forall2_length Hvs).
    apply: den_block; eauto; [by rw length_map | lia].
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | ]; subst.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; apply: red_sq_trans Hr0 _; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | ]; subst;
      last by lia.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    move: Hnth; rw /= Htag Hbs => -[_ ?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; apply: red_sq_trans Hr0 _; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs pt.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc [[Hc] Hdc]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    exists (tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs)).
    split; first by apply: red_sq_trans Hr0 _; constructor; apply: red_case_c Hc.
    apply: (den_accu _ _ [] _ []) => //.
    by apply: da_switch; eauto.
  - (* Lsort *)
    move=> {}ρ s0 t σ /otr_Lsort_inv Hs _ Hwt; exists (tSort s0); split.
      by have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_sort.
  - (* Lind *)
    move=> {}ρ ind t σ /otr_Lind_inv Hs _ Hwt; exists (tInd ind []); split.
      by have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_ind.
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc _ IHd Hc _ t σ
      /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec [Hn [HB Hb]]]]]]]]]] Hρ Hwt0; subst codom.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    inversion Hc; subst.
    have [A' [[HA] HdA]] := IHd _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ _ _ _ Hwt).
    exists (tProd na A' (subst σ 1 B)); split.
      by apply: red_sq_trans Hr0 _; constructor; rw /=; apply: red_prod_l.
    exact: den_prod HdA Hρ Hn HB Hb.
  - (* Llet: the definition is evaluated, then the body *)
    move=> {}ρ na d b vd {}v _ IHd _ IHb t σ
      /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have Hwa : wt (subst σ 0 a) := let_split_wt Σ wfΣ Γ _ _ _ _ Hsp Hwt.
    have [a' [[Ha'] Hda]] := IHd _ _ Ea Hρ Hwa.
    have [[Hred] Hwb] := let_split_sound Σ wfΣ Γ _ _ _ _ _ Hsp Hwt Ha'.
    have [t' [[Ht'] Hd]] := IHb _ _ Eb (Forall2_cons _ _ Hda Hρ) Hwb.
    exists t'; split => //; apply: red_sq_trans Hr0 _.
    by constructor; apply: red_trans Hred Ht'.
  - (* Lval *)
    move=> {}ρ c t σ /otr_Lval_inv [t1 [Hs Hsv]] _ Hwt.
    have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    exists (subst σ 0 t1); split => //.
    exact: sval_denote (sval_term_subst _ _ _ _ _ Hsv).
  - (* Lfix *)
    move=> {}ρ init defs t σ /otr_Lfix_inv [mfix [Hs Hd]] Hρ Hwt.
    have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    exists (subst σ 0 (tFix mfix init)); split => //.
    exact: (den_fix _ _ _ _ _ _ [] [] Hρ Hd (Forall2_nil _)).
  - (* Lproj on a block: the field of the constructor *)
    move=> {}ρ p c tag vs {}v _ IHc Hnth t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc [[Hc] Hdc]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tProj p tc0) ⇝* tProj p tc by apply: red_proj_c.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                     | vd A ρ' σ' n b na B0 | | | ]; subst.
    + have [Hind [Hc0 [Hnp _]]] := welltyped_proj_ctor _ wfΣ _ _ _ _ _ _ _ _ _ Hwc Hi.1; subst.
      have [targ [Htarg Hd]] := Forall2_nth_error_Some _ _ Hvs Hnth.
      exists targ; split => //.
      apply: red_sq_trans Hr0 _; constructor; apply: red_trans Hred _.
      apply: red1_red; apply: red_proj.
      rw nth_error_app2; first lia.
      by have -> : proj_npars p + proj_arg p - #|pars| = proj_arg p by lia.
    + by case: (welltyped_proj_prod_false _ wfΣ _ _ _ _ _ Hwc).
  - (* Lproj on an accumulator: the projection atom *)
    move=> {}ρ p c a args _ IHc t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc [[Hc] Hdc]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt).
    exists (tProj p tc); split.
      by apply: red_sq_trans Hr0 _; constructor; apply: red_proj_c.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_proj.
  - (* Lcofix *)
    move=> {}ρ init defs t σ /otr_Lcofix_inv [mfix [Hs Hd]] Hρ Hwt.
    have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    exists (subst σ 0 (tCoFix mfix init)); split => //.
    exact: (den_cofix _ _ _ _ _ _ [] [] Hρ Hd (Forall2_nil _)).
  - (* Lcase on a cofixpoint forced to a constant constructor *)
    move=> {}ρ ci pt sc brs ρc defs i args tag b {}v _ IHsc _ IHf Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc0 [[Hc0] Hdc0]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc0.
    have [tc [[Hfc] Hdc]] := (IHf _ Hdc0).1 _ _ _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred0)).
    have [Hred] := red_sq_trans _ _ _ (sq Hred0) (sq Hfc).
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | ]; subst.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; apply: red_sq_trans Hr0 _; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a cofixpoint forced to a block *)
    move=> {}ρ ci pt sc brs ρc defs i args tag vs ids b {}v _ IHsc _ IHf Htag0 Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc0 [[Hc0] Hdc0]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc0.
    have [tc [[Hfc] Hdc]] := (IHf _ Hdc0).1 _ _ _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred0)).
    have [Hred] := red_sq_trans _ _ _ (sq Hred0) (sq Hfc).
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | ]; subst;
      last by lia.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    move: Hnth; rw /= Htag Hbs => -[_ ?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [t' [[Ht'] Hd]] := IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    exists t'; split => //; apply: red_sq_trans Hr0 _; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a cofixpoint forced to an accumulator *)
    move=> {}ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs pt.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc0 [[Hc0] Hdc0]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc0.
    have [tc [[Hfc] Hdc]] := (IHf _ Hdc0).1 _ _ _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred0)).
    have [Hred] := red_sq_trans _ _ _ (sq Hred0) (sq Hfc).
    exists (tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs)).
    split; first by apply: red_sq_trans Hr0 _; constructor.
    apply: (den_accu _ _ [] _ []) => //.
    by apply: da_switch; eauto.
  - (* Lproj on a cofixpoint forced to a block *)
    move=> {}ρ p c ρc defs i args tag vs {}v _ IHc _ IHf Hnth t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc1 [[Hc1] Hdc1]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt).
    have Hred1 : Σ ;;; Γ |- subst σ 0 (tProj p tc0) ⇝* tProj p tc1 by apply: red_proj_c.
    have [tc [[Hfc] Hdc]] := (IHf _ Hdc1).2 _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred1)).
    have [Hred] := red_sq_trans _ _ _ (sq Hred1) (sq Hfc).
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                     | vd A ρ' σ' n b na B0 | | | ]; subst.
    + have [Hind [Hc0 [Hnp _]]] := welltyped_proj_ctor _ wfΣ _ _ _ _ _ _ _ _ _ Hwc Hi.1; subst.
      have [targ [Htarg Hd]] := Forall2_nth_error_Some _ _ Hvs Hnth.
      exists targ; split => //.
      apply: red_sq_trans Hr0 _; constructor; apply: red_trans Hred _.
      apply: red1_red; apply: red_proj.
      rw nth_error_app2; first lia.
      by have -> : proj_npars p + proj_arg p - #|pars| = proj_arg p by lia.
    + by case: (welltyped_proj_prod_false _ wfΣ _ _ _ _ _ Hwc).
  - (* Lproj on a cofixpoint forced to an accumulator *)
    move=> {}ρ p c ρc defs i args a aargs _ IHc _ IHf t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [tc1 [[Hc1] Hdc1]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt).
    have Hred1 : Σ ;;; Γ |- subst σ 0 (tProj p tc0) ⇝* tProj p tc1 by apply: red_proj_c.
    have [tc [[Hfc] Hdc]] := (IHf _ Hdc1).2 _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred1)).
    have [Hred] := red_sq_trans _ _ _ (sq Hred1) (sq Hfc).
    exists (tProj p tc); split.
      by apply: red_sq_trans Hr0 _; constructor.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_proj.
  - (* Lconst, defined: delta, then the evaluation of the body *)
    move=> {}ρ kn mask b {}v Hkn _ IHb t σ /otr_Lconst_inv Hs _ Hwt0.
    have [Hwt Hr0] := sred_wt _ _ _ Hs Hwt0.
    have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc _ _ _ Hkn.
    have Hδ : Σ ;;; Γ |- tConst kn [] ⇝* body.
      have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body) by exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
      by apply: red1_red; move: Hd; rw Hu.
    have Hwb : wt (subst [] 0 body).
      by rw subst_empty; apply: welltyped_red _ wfΣ _ _ _ Hwt (sq Hδ).
    have [t' [[Ht'] Hd]] := IHb _ _ Hb (Forall2_nil _) Hwb.
    exists t'; split => //; apply: red_sq_trans Hr0 _; constructor.
    by apply: red_trans Hδ _; rw subst_empty in Ht'.
  - (* Lconst, without compiled body: the constant atom *)
    move=> {}ρ kn _ t σ /otr_Lconst_inv Hs _ Hwt; exists (tConst kn []); split.
      by have [_ Hr] := sred_wt _ _ _ Hs Hwt.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_const.
  - (* no arguments *)
    move=> {}ρ ts σ m [Hlen _] _ _; case: ts Hlen => // _.
    exists [], (fun _ => false); split; first by constructor.
    by split; first exact: dargs_Forall2.
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs He0 IHl _ IHls ts σ m [Hlen Hm] Hρ Hwts.
    case: ts Hlen Hm Hwts => [//|t0 ts0] [Hlen] Hm Hwts.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have Hm0 := Hm 0 t0 l0 erefl erefl.
    have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
    have Hmt : margs Σ (tl m) ts0 ls.
      by split => // i a l Ha Hl; rw Etl; exact: Hm (S i) a l Ha Hl.
    have [ts' [D [Hts' [[Hlen' Hds] HD]]]] := IHls ts0 σ (tl m) Hmt Hρ Hwts0.
    case: Hm0 => [Et0|[Hk0 El0]].
    + have [t' [Ht' Hd]] := IHl _ _ Et0 Hρ Hwt0.
      exists (t' :: ts'), (fun i => if i is S j then D j else false).
      split; first by constructor.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      by move=> [|i] v t /=; [move=> [<-] [<-]|exact: Hds].
    + subst l0; exists (subst σ 0 t0 :: ts'), (fun i => if i is S j then D j else true).
      split; first by constructor => //; constructor; apply: refl_red.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      move=> [|i] v t /=; last exact: Hds.
      by move=> [<-] _; inversion He0.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen _ IHb t ts D d Hden Hvs HD Hd Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | ]; subst.
    have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk _ _ _ _ _ _ _ _ _ d Hρ Hb erefl Hvs HD Hd.
    rw -EM in Hwt *.
    exact: IHb _ _ HM Hρ' Hwt.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt t ts D d Hden Hvs HD Hd _.
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | ]; subst.
    exists (mkApps (subst σ0 0 t0) ts); split; first by constructor; apply: refl_red.
    exact: clos_partial_junk Hρ Hl Hb Hlt Hvs HD Hd.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 _ IHb _ IHapp t ts D d Hden Hvs HD Hd.
    have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt.
    have Hvs2 : Forall2 denote vs2 ts2.
      apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|vs1| + i)) => //.
      by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; lia.
    have HD1 : forall i, D i -> vdead (Vclos ρ n b) i by [].
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | ]; subst.
    have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk _ _ _ _ _ _ _ _ _ d Hρ Hb erefl Hvs1 HD1 Hd.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
    rw -EM in Hwt1.
    have [t1 [[Ht1] Hd1]] := IHb _ _ HM Hρ' Hwt1.
    rw EM in Ht1.
    have Hred2 := red_mkApps_f _ _ ts2 Ht1.
    have [t' [[Ht'] Hd']] := IHapp _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred2)).
    exists t'; split => //; constructor.
    by apply: red_trans Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne t ts D d Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => i _; case ED: (D i) => //; move: (HD _ ED).
    inversion Hden as [| | | | ? ? h ts0 Ha Hts | | ]; subst.
    exists (mkApps (mkApps h ts0) ts); split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_accu => //; apply: Forall2_app.
  - (* partial application of a fixpoint *)
    move=> {}ρ defs i args vs d Hne Hd Hle t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | ]; subst.
    exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) ts0) ts).
    split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_fix => //; apply: Forall2_app.
  - (* a fixpoint stuck on an accumulator *)
    move=> {}ρ defs i args vs d a aargs Hne Hd Hnth t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | ]; subst.
    have Hall := Forall2_app Hargs Hvs.
    have [tacc [Htacc Hdacc]] := Forall2_nth_error_Some _ _ Hall Hnth.
    exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) (firstn (lf_rarg d) (ts0 ++ ts) ++ [tacc]))
              (skipn (S (lf_rarg d)) (ts0 ++ ts))).
    split.
      rw -!mkApps_app -app_assoc /= (firstn_skipn_middle _ _ Htacc).
      by constructor; apply: refl_red.
    apply: den_accu; last exact: Forall2_skipn.
    apply: da_fix Hdacc Hρ Hdefs (Forall2_firstn _ _ _ _ Hall) Hd _.
    by apply: firstn_length_le; have := nth_error_Some_length Hnth; lia.
  - (* unfolding of a fixpoint, with exactly as many arguments as its body *)
    move=> {}ρ defs i args vs d ids b vr {}v Hne Hd Hbody Hnth Hctor Hlen _ IHb t ts D d0 Hden
      /dargs_nodead Hvs HD _ Hwt.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : Forall2 denote (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw -subst_saturate_gen Hn' in Hwt'.
    have [t' [Ht' Hd']] := IHb _ _ Hb Hρ' Hwt'.
    exists t'; split => //; apply: red_sq_trans Hr _.
    by rw -subst_saturate_gen Hn'.
  - (* unfolding of a fixpoint, with fewer arguments than its body *)
    move=> {}ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt t ts D d0 Hden
      /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hn' : #|ts'| = #|args ++ vs| by rw (Forall2_length Hall).
    exists (mkApps (subst σ' 0 t0) ts'); split => //.
    rw -subst_saturate_gen -Hn'; apply: den_clos.
    + by apply: Forall2_app => //; apply: Forall2_rev.
    + lia.
    + exact: lam_like_rels.
    + by rw mkApps_lift_rels //; lia.
  - (* unfolding of a fixpoint, with more arguments than its body *)
    move=> {}ρ defs i args vs vs1 vs2 d ids b vr v1 {}v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
      _ IHb _ IHapp t ts D d0 Hden /dargs_nodead Hvs HD _ Hwt.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
    move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : Forall2 denote (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw mkApps_app in Hwt'.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt'.
    rw -subst_saturate_gen Hn' Hlen1 in Hwt1.
    have [t1 [[Ht1] Hd1]] := IHb _ _ Hb Hρ' Hwt1.
    rw -Hlen1 -Hn' subst_saturate_gen in Ht1.
    have Hred2 := red_mkApps_f _ _ ts2 Ht1.
    have [t' [[Ht'] Hd']] := IHapp _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (welltyped_red _ wfΣ _ _ _ Hwt' (sq Hred2)).
    exists t'; split => //; apply: red_sq_trans Hr _; rw mkApps_app; constructor.
    exact: red_trans Hred2 Ht'.
  - (* application of a cofixpoint: accumulation *)
    move=> {}ρ defs i args vs ty0 bd0 ids0 b0 Hne _ _ _ t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
    exists (mkApps (mkApps (subst σ0 0 (tCoFix mfix i)) ts0) ts).
    split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_cofix => //; apply: Forall2_app.
  - (* forcing a value that is not a cofixpoint *)
    move=> v _ t Hd; split => [ci p brs _|p _]; exists t; split => //;
      by constructor; apply: refl_red.
  - (* forcing a cofixpoint: [red_cofix_case] or [red_cofix_proj], the
       evaluation of the body, then the forcing of its value *)
    move=> {}ρ defs i args ty bd ids b {}v w Hd Hbody Hlen _ IHb _ IHf t Hden.
    have [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hb Hall]]]]]]]]] :=
      cofix_unfold _ _ _ _ _ _ _ _ _ Hden Hd Hbody; subst t.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : Forall2 denote (List.rev args ++ cofix_env ρ defs) (List.rev ts' ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    have E : subst (List.rev ts' ++ σ') 0 (mkApps (lift0 #|ids| t0) (rels #|ids|)) =
             mkApps (subst σ' 0 t0) ts' by rw -Hn' subst_saturate_gen.
    split => [ci p brs Hwt|p Hwt].
    + have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                     tCase ci p (mkApps (subst σ' 0 t0) ts') brs by exact: red_cofix_case Hunf.
      have Hwt1 := welltyped_red _ wfΣ _ _ _ Hwt (sq (red1_red _ _ _ _ Hstep)).
      have Hws := welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt1.
      rw -E in Hws.
      have [t1 [[Ht1] Hd1]] := IHb _ _ Hb Hρ' Hws.
      rw E in Ht1.
      have Hred2 : Σ ;;; Γ |- tCase ci p (mkApps (subst σ' 0 t0) ts') brs ⇝* tCase ci p t1 brs.
        exact: red_case_c Ht1.
      have [t' [[Ht'] Hd']] := (IHf _ Hd1).1 _ _ _ (welltyped_red _ wfΣ _ _ _ Hwt1 (sq Hred2)).
      exists t'; split => //; constructor.
      by apply: red_trans (red1_red _ _ _ _ Hstep) _; apply: red_trans Hred2 Ht'.
    + have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                     tProj p (mkApps (subst σ' 0 t0) ts') by exact: red_cofix_proj Hunf.
      have Hwt1 := welltyped_red _ wfΣ _ _ _ Hwt (sq (red1_red _ _ _ _ Hstep)).
      have Hws := welltyped_proj_scrut _ wfΣ _ _ _ Hwt1.
      rw -E in Hws.
      have [t1 [[Ht1] Hd1]] := IHb _ _ Hb Hρ' Hws.
      rw E in Ht1.
      have Hred2 : Σ ;;; Γ |- tProj p (mkApps (subst σ' 0 t0) ts') ⇝* tProj p t1.
        exact: red_proj_c Ht1.
      have [t' [[Ht'] Hd']] := (IHf _ Hd1).2 _ (welltyped_red _ wfΣ _ _ _ Hwt1 (sq Hred2)).
      exists t'; split => //; constructor.
      by apply: red_trans (red1_red _ _ _ _ Hstep) _; apply: red_trans Hred2 Ht'.
Qed.

Lemma eval_sound_wt ρ l v :
  eval ρ l v ->
  forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof. exact: eval_sound_all.1. Qed.

(** Soundness of evaluation, for any code of a term: in particular for the
    code the VM runs ([vm_lambda_of_term], OptimizeCorrect.v). The typing
    hypothesis replaces the ghost inductive of the first L1 model: the VM's
    [SWITCH] dispatches on the tag alone, which selects the right branch
    only on well-typed terms. *)
Theorem eval_sound_otr ρ l v t σ T :
  eval ρ l v -> otr t l -> Forall2 denote ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof. by move=> He Hl Hρ HT; apply: (eval_sound_wt _ _ _ He _ _ Hl Hρ (iswelltyped HT)). Qed.

End Sound.
