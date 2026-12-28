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
    is well typed in [Γ], then [subst σ 0 t] reduces (PCUIC [red]
    extended with the rules of the primitive operations, [redp] of
    Spec/PrimRed.v, in [Γ]) to a term that [v] denotes. The extension is
    needed because evaluation computes the primitive operations
    ([eval_prim]); it assumes the table of primitive operations well formed
    in [Σ] ([prim_table_wf]: the results are typed, the booleans and
    comparisons are the registered inductive types). An immediate [Vint i]
    denotes the literal [tInt i] ([den_uint]) and the constant constructors
    of tag [int_tag i] ([den_int]), as in the VM, where both are the same
    immediate; typing tells them apart (an argument of a primitive
    operation has the type [int], [denote_prim_args]). The typing hypothesis is on the substituted
    term only, not on [σ]: it is what the induction needs (the subterms and
    the reducts of a well-typed term are well typed: inversion and subject
    reduction), and it is what the main theorem provides (there [σ] is
    empty or a renaming of the variables of [Γ]). Typing is what makes the
    VM's dispatch on the tag alone sound: in a well-typed match the
    scrutinee's constructor belongs to the matched inductive type
    ([welltyped_case_ctor]). [eval] and [denote] are in [Prop] and [redp]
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
From VMC.Lambda Require Import Syntax Translate Eval Otr OtrInst Ctable Canonical.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
From MetaRocq.PCUIC Require Import PCUICPosition PCUICUnivSubst PCUICClosed PCUICOnFreeVars.
From MetaRocq.PCUIC Require PCUICClosedTyp.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import ArrOps PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From VMC.Spec Require RewTypingInv.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From VMC.Util Require Arith.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** The term at the position of the instance slot of an environment, in
    a substitution that goes past it ([isubst]): a term that no well-typed
    term contains (an existential variable), so that code for a
    well-typed term never reads the slot. *)
Definition ipoison : term := tEvar 0 [].

(** [isubst σ1 σ]: the substitution of an environment that ends with an
    instance, whose other values denote [σ1]: [σ1] itself, or [σ1] followed
    by [ipoison] at the instance slot and by any terms. These terms stand
    for the parameters of a universe-polymorphic body that its code does
    not read (the arguments genlambda erases): they are substituted
    after the instance, which does not apply to them. *)
Definition isubst (σ1 σ : list term) : Prop :=
  σ = σ1 \/ exists σ2, σ = σ1 ++ ipoison :: σ2.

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
    denote (Vint (tag_int tag)) (mkApps (tConstruct ind c u) pars)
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
(** an immediate denotes the literal of its integer *)
| den_uint i : denote (Vint i) (tInt i)
(** Values created in the body of a universe-polymorphic constant: their
    environment ends with the instance [u] (Eval.v, [cur_inst]), and they
    denote the term of their code instantiated by [u]. The term is closed
    by [σ], the substitution of the environment ([isubst]). *)
| den_clos_inst ρ u σ1 σ t n b :
    Forall2 denote ρ σ1 -> isubst σ1 σ -> 0 < n -> lam_like Σ n t ->
    otr Σ (mkApps (lift0 n t) (rels n)) b -> closedn #|σ| t ->
    denote (Vclos (ρ ++ [Vuinst u]) n b) (subst σ 0 (subst_instance (Instance.of_level_instance u) t))
| den_prod_inst vd A ρ u σ1 σ n b na B0 :
    denote vd A -> Forall2 denote ρ σ1 -> isubst σ1 σ -> 0 < n -> lam_like Σ (n - 1) B0 ->
    otr Σ (mkApps (lift0 (n - 1) B0) (rels (n - 1))) b -> closedn (S #|σ|) B0 ->
    denote (Vblock 0 [vd; Vclos (ρ ++ [Vuinst u]) n b])
      (tProd na A (subst σ 1 (subst_instance (Instance.of_level_instance u) B0)))
| den_fix_inst ρ u σ1 σ mfix defs i args ts :
    Forall2 denote ρ σ1 -> isubst σ1 σ -> otr_defs Σ mfix defs -> Forall2 denote args ts ->
    closedn #|σ| (tFix mfix i) ->
    denote (Vfix (ρ ++ [Vuinst u]) defs i args)
      (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i))) ts)
| den_cofix_inst ρ u σ1 σ mfix defs i args ts :
    Forall2 denote ρ σ1 -> isubst σ1 σ -> otr_cofix_defs Σ mfix defs -> Forall2 denote args ts ->
    closedn #|σ| (tCoFix mfix i) ->
    denote (Vcofix (ρ ++ [Vuinst u]) defs i args)
      (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tCoFix mfix i))) ts)
(** The atoms applied to an instance ([Vmvalues.whd_accu] substitutes it
    in the sort; the instance is the argument 0 of an inductive type or a
    constant). *)
| den_sort_inst s u args ts :
    Forall2 denote args ts ->
    denote (Vaccu (Asort s) (Vuinst u :: args))
      (mkApps (tSort (subst_instance (Instance.of_level_instance u) s)) ts)
| den_ind_inst ind u args ts :
    Forall2 denote args ts ->
    denote (Vaccu (Aind ind) (Vuinst u :: args)) (mkApps (tInd ind (Instance.of_level_instance u)) ts)
| den_const_inst kn u args ts :
    Forall2 denote args ts ->
    denote (Vaccu (Aconst kn) (Vuinst u :: args)) (mkApps (tConst kn (Instance.of_level_instance u)) ts)
(** an array denotes a literal of the terms its elements and default
    denote, at any universe and type (the VM keeps neither), of length
    at most [max_length] (the VM builds no longer array) *)
| den_arr es d ts td u ty :
    #|ts| <= max_length_nat -> Forall2 denote es ts -> denote d td ->
    denote (Varr es d) (arr_lit u ty td ts)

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
| da_const kn : denote_atom (Aconst kn) (tConst kn [])
| da_switch_inst acc t ci ρ u σ1 σ p brs mib oib lt ns lbs cs bs :
    denote acc t ->
    Forall2 denote ρ σ1 -> isubst σ1 σ ->
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
    ci_npar ci = ind_npars mib ->
    is_assumption_context (pcontext p) -> otr Σ (preturn p) lt -> #|ns| = #|pcontext p| ->
    Forall2 (fun br lb => otr Σ (bbody br) lb) brs lbs ->
    lambda_of_branches (ind_ctors oib) brs (map Some lbs) = Some (cs, bs) ->
    test_predicate_k (fun _ => true) closedn #|σ| p -> test_branches_k p closedn #|σ| brs ->
    denote_atom (Aswitch acc ci (ρ ++ [Vuinst u]) (mkLlam ns lt) (mk_lam_branches cs bs))
      (tCase ci (map_predicate_k id (subst σ) 0
                   (map_predicate (subst_instance (Instance.of_level_instance u))
                      (subst_instance (Instance.of_level_instance u))
                      (subst_instance (Instance.of_level_instance u)) id p)) t
         (map_branches_k (subst σ) id 0
            (map (map_branch (subst_instance (Instance.of_level_instance u)) id) brs)))
| da_fix_inst acc tacc ρ u σ1 σ mfix defs i args ts d :
    denote acc tacc -> Forall2 denote ρ σ1 -> isubst σ1 σ -> otr_defs Σ mfix defs -> Forall2 denote args ts ->
    nth_error defs i = Some d -> #|args| = lf_rarg d -> closedn #|σ| (tFix mfix i) ->
    denote_atom (Afix acc (ρ ++ [Vuinst u]) defs i args)
      (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i))) (ts ++ [tacc])).

End Denotation.

(** An instance denotes no term: an environment that denotes a
    substitution has no current instance. *)
Lemma denote_cur_inst Σ ρ σ : Forall2 (denote Σ) ρ σ -> cur_inst ρ = None.
Proof.
elim=> //= x y l l' Hxy _ IH.
by case: x Hxy => //= u Hd; inversion Hd.
Qed.

(** An environment and the substitution it denotes, with its current
    instance [ι] ([cur_inst]): with an instance, the environment ends
    with it and the rest denotes the substitution, possibly extended past
    the instance slot ([isubst]). *)
Definition inst_env Σ (ρ : env) (σ : list term) (ι : option (list Level.t)) : Prop :=
  match ι with
  | None => Forall2 (denote Σ) ρ σ
  | Some u => exists ρ' σ1, ρ = ρ' ++ [Vuinst u] /\ Forall2 (denote Σ) ρ' σ1 /\ isubst σ1 σ
  end.

(** The term of code run in the current instance [ι]: instantiated. *)
Definition inst_term (ι : option (list Level.t)) (t : term) : term :=
  match ι with
  | None => t
  | Some u => subst_instance (Instance.of_level_instance u) t
  end.

Lemma inst_env_cur Σ ρ σ ι : inst_env Σ ρ σ ι -> cur_inst ρ = ι.
Proof.
case: ι => [u [ρ' [σ1 [-> _]]]|]; first exact: cur_inst_snoc.
exact: denote_cur_inst.
Qed.

(** ** Substitution lemmas *)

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

Lemma opt_list_map_Some {A} (l : list A) : map_option_out (map Some l) = Some l.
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

(** ** Typing facts used by soundness

    The terms are typed in PCUIC extended with the rules of the
    primitive operations ([RewTyping.typing_x] for [RewPrim.prim_rules]):
    MetaRocq's typing is not preserved by [⇝p] (PrimRed.v). The
    metatheory used is [RewMeta.rew_meta] ([MB], through the lemmas of
    RewMetaProved.v) and [RewMeta.rew_sr] ([SR]). *)

Section Typing.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules} (HPT : prim_table_wf Σ).

(** Subject reduction ([RewMeta.rew_sr], as [PCUICSR.subject_reduction]),
    for [welltyped_x] and MetaRocq's reduction. *)
Lemma welltyped_red t u :
  welltyped_x Σ Γ t -> ∥ Σ ;;; Γ |- t ⇝* u ∥ -> welltyped_x Σ Γ u.
Proof.
  move=> [T HT] [Hr]; exists T; exact: (rsr_subject_reduction SR Σ wfΣ Γ t u T HPT HT (red_redx _ _ _ _ Hr)).
Qed.

Lemma welltyped_mkApps_inv h args :
  welltyped_x Σ Γ (mkApps h args) -> welltyped_x Σ Γ h /\ Forall (welltyped_x Σ Γ) args.
Proof.
  induction args as [|a args IH] using rev_ind; first by split.
  rw mkApps_app /= => -[T /(rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [na [A [B [Hf Ha _]]]]].
  have [Hh Hargs] := IH (iswelltyped_x Hf).
  split => //; apply/List.Forall_app; split => //; constructor => //; exact: iswelltyped_x Ha.
Qed.

(** The scrutinee of a well-typed match is well-typed
    ([RewMetaProved.rmb_inversion_Case]). *)
Lemma welltyped_case_scrut ci p c brs :
  welltyped_x Σ Γ (tCase ci p c brs) -> welltyped_x Σ Γ c.
Proof.
  move=> [T /(rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT) [mdecl [idecl [isdecl [indices [d _]]]]]].
  by case: d => *; eexists; eassumption.
Qed.

(** A constructor matched by a well-typed match belongs to the matched
    inductive type: the scrutinee has type [mkApps (tInd (ci_ind ci) _) _]
    ([rmb_inversion_Case]), and the type of a constructor application can
    only be convertible to an application of its own inductive type
    ([RewMetaProved.rmb_Construct_Ind_ind_eq], as
    [PCUICInductiveInversion.Construct_Ind_ind_eq']). This replaces the
    ghost inductive of the first L1 model. *)
Lemma welltyped_case_ctor ci p ind c u args brs :
  welltyped_x Σ Γ (tCase ci p (mkApps (tConstruct ind c u) args) brs) -> ind = ci_ind ci.
Proof.
  move=> [T /(rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT) [mdecl [idecl [isdecl [indices [d _]]]]]].
  case: d => *.
  match goal with H : _ ;;; _ |-x mkApps (tConstruct _ _ _) _ : mkApps (tInd _ _) _ |- _ =>
    exact: (rmb_Construct_Ind_ind_eq MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT H) end.
Qed.

(** An integer literal does not have an applied inductive type: its type
    is the primitive type [int], an axiom ([rmb_prim_type_ind]; no rule
    rewrites its symbol: [RewPrim.prim_type_no_rule]). *)
Lemma int_not_ind i ind u args :
  Σ ;;; Γ |-x tInt i : mkApps (tInd ind u) args -> False.
Proof.
  move=> Ha.
  have [prim_ty [cdecl [_ _ Hdecl Hinv _ Hcum]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT Ha.
  apply: (rmb_prim_type_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT Hdecl Hinv _ Hcum).
  (* no rule rewrites the symbol of a primitive type *)
  by move=> ui args' u'; apply: (prim_type_no_rule Σ (wfΣ := wfΣ) HPT _ _ _ _ _ _ Hdecl Hinv).
Qed.

(** The scrutinee of a well-typed match is not an integer literal. *)
Lemma welltyped_case_not_int ci p i brs :
  welltyped_x Σ Γ (tCase ci p (tInt i) brs) -> False.
Proof.
  move=> [T /(rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT) [mdecl [idecl [isdecl [indices [d _]]]]]].
  case: d => *.
  match goal with H : _ ;;; _ |-x tPrim _ : mkApps (tInd _ _) _ |- _ =>
    exact: (int_not_ind _ _ _ _ H) end.
Qed.

(** The argument of a well-typed projection is not an integer literal. *)
Lemma welltyped_proj_not_int p i :
  welltyped_x Σ Γ (tProj p (tInt i)) -> False.
Proof.
  move=> [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Hc _ _]]]]]]]].
  exact: (int_not_ind _ _ _ _ Hc).
Qed.

(** The argument of a well-typed projection is well-typed
    ([RewMetaProved.rmb_inversion_Proj]). *)
Lemma welltyped_proj_scrut p c :
  welltyped_x Σ Γ (tProj p c) -> welltyped_x Σ Γ c.
Proof.
  move=> [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Hc _ _]]]]]]]].
  exact: iswelltyped_x Hc.
Qed.

(** A constructor projected by a well-typed projection is the constructor
    of the record type of the projection (its only constructor, by
    [on_declared_projection]), and the projection's number of parameters
    is the record type's. This is what makes the VM's PROJ, which reads a
    field by index without checking the block, sound. *)
Lemma welltyped_proj_ctor p ind c u args mib oib cdecl :
  welltyped_x Σ Γ (tProj p (mkApps (tConstruct ind c u) args)) ->
  lookup_constructor Σ ind c = Some (mib, oib, cdecl) ->
  ind = proj_ind p /\ c = 0 /\ ind_npars mib = proj_npars p /\ proj_arg p < cstr_arity cdecl.
Proof.
  move=> [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u' [mdecl [idecl [cdecl' [pdecl [args' [Hdp Hc _ _]]]]]]]] Hl.
  have Heq := rmb_Construct_Ind_ind_eq MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT Hc.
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
  welltyped_x Σ Γ (tProj p (tProd na A B)) -> False.
Proof.
  move=> [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Hc _ _]]]]]]]].
  have [s1 [s2 [_ _ Hs]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hc.
  exact: (rmb_sort_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hs).
Qed.

(** The domain of a well-typed product is well-typed
    ([RewMetaProved.rmb_inversion_Prod]). *)
Lemma welltyped_prod_dom na A B :
  welltyped_x Σ Γ (tProd na A B) -> welltyped_x Σ Γ A.
Proof.
  move=> [T /(rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT) [s1 [s2 [HA _ _]]]].
  exact: iswelltyped_x (unlift_TypUniv HA).
Qed.

(** The definition of a well-typed [tLetIn] is well typed
    ([RewTypingInv.inversion_LetIn_x]). *)
Lemma welltyped_letin_def na a A b :
  welltyped_x Σ Γ (tLetIn na a A b) -> welltyped_x Σ Γ a.
Proof.
  move=> [T h].
  have [B [HA _]] := RewTypingInv.inversion_LetIn_x Σ
    (fun Γ t T h => rmb_typing_closed MB Σ (wfΣ := wfΣ) Γ t T HPT h)
    (fun Γ pb t u x s => rmb_cumul_ws_typed MB Σ (wfΣ := wfΣ) Γ pb t u x s HPT)
    (fun Γ pb t u v x hx => rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) Γ pb t u v x HPT hx) h.
  exact: iswelltyped_x (unlift_TermTyp HA).
Qed.

(** The subterm an [Llet] binds is well typed in a well-typed term. *)
Lemma let_split_wt σ t a u :
  let_split t a u -> welltyped_x Σ Γ (subst σ 0 t) -> welltyped_x Σ Γ (subst σ 0 a).
Proof.
  case=> {t a u} [h pre a post|na a A b args]; rw subst_mkApps => /welltyped_mkApps_inv [].
  - by move=> _; rw map_app /= => /Forall_app [_ /Forall_cons_iff []].
  - by move=> /= /welltyped_letin_def.
Qed.

End Typing.

(** ** Pre-built values denote constructor trees *)

Lemma sval_denote (Σ : global_env) t c : sval_term Σ t c -> denote Σ (value_of_sconst c) t.
Proof.
elim/sconst_ind_all: c t => [tag|tag cs IH|i] t H; inversion H; subst; last exact: den_uint.
- by rw /=; apply: den_int; eauto.
- match goal with H : Forall2 _ _ cs |- _ => have Hl := Forall2_length H end.
  rw /=; apply: den_block; eauto; rw ?length_map; try lia.
  match goal with H : Forall2 _ _ cs |- _ => elim: H IH => [|a c0 l l' Ha _ IHl] IH end.
  + constructor.
  + by case/Forall_cons_iff: IH => IHa IH; constructor; [apply: IHa|apply: IHl].
Qed.

(** ** Fixpoints *)

(** The term a constructor value denotes is a constructor application,
    or an integer literal (an immediate also denotes its literal). *)
Lemma denote_ctor_term Σ v t :
  denote Σ v t -> is_ctor_value v -> isConstruct_app t \/ exists n, t = tInt n.
Proof. by case=> //= *; [left; apply: isConstruct_app_mkApps_construct..|right; eexists]. Qed.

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
    the bodies of their constants ([ccode_soundness], CtableSound.v): a
    monomorphic body is invariant under the empty universe instance; a
    universe-polymorphic one is compiled with its [nu] universe variables
    ([BCdefined_poly]). *)
Definition ccode_sound (Σ : global_env) : Prop :=
  (forall kn m lb, ccode Σ kn = Some (BCdefined m lb) ->
    exists decl b, declared_constant Σ kn decl /\ cst_body decl = Some b /\
      subst_instance [] b = b /\ otr Σ b lb) /\
  (forall kn nu m lb, ccode Σ kn = Some (BCdefined_poly nu m lb) ->
    exists decl b names cstrs, declared_constant Σ kn decl /\ cst_body decl = Some b /\
      cst_universes decl = Polymorphic_ctx (names, cstrs) /\ #|names| = nu /\ otr Σ b lb).

(** ** Erased parameters (genlambda's masks)

    The translation of an application of a constant whose compiled body
    does not use some of its parameters puts the dummy [Lint 0] at their
    positions ([Translate.mask_args], [o_mask]). The dummy evaluates to
    [Vint (tag_int 0)], which the body never reads: its parameter does not occur in
    the code of the body ([body_mask]). [vdead f i]: the argument [i] of
    the closure [f] is such an unused parameter. [dargs D vs ts]: the
    arguments [vs] denote the terms [ts], except at the positions [D],
    where they are the dummy.

    The dummy is given a denotation by a term [d] that [Vint (tag_int 0)] denotes (a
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
  | Vclos ρ n b => (i <? n) && ~~ occurs (n - 1 - i) b
  | _ => false
  end.

Definition dargs (D : nat -> bool) (vs : list value) (ts : list term) : Prop :=
  #|vs| = #|ts| /\
  forall i v t, nth_error vs i = Some v -> nth_error ts i = Some t ->
    if D i then v = Vint (tag_int 0) else denote v t.

Lemma dargs_Forall2 vs ts : Forall2 denote vs ts -> dargs (fun _ => false) vs ts.
Proof.
move=> H; split; first exact: Forall2_length H.
by move=> i v t Hv Ht; exact: Forall2_nth_error H Hv Ht.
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
  dargs D vs ts -> (forall i, D i -> denote (Vint (tag_int 0)) d) -> Forall2 denote vs (dsubst D d ts).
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

Lemma inst_lift0_consn_ids l u : inst (l ⋅n ids) (lift0 #|l| u) = u.
Proof.
rw PCUICInstConv.lift0_inst inst_assoc (inst_ext _ ids) ?subst_ids //.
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
  + rw -Hl inst_lift0_consn_ids (nth_error_nth _ _ _ Et) /subst_consn.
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
  (forall i, D i -> denote (Vint (tag_int 0)) d) ->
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
  (forall i, D i -> denote (Vint (tag_int 0)) d) ->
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
- rw mkApps_lift_inst /Y mkApps_lift_rels_add; first lia.
  apply: otr_inst_occ (idp_up _ _ _ (junk_sub_idp D k ts (k + #|σ0|))) _ Hb => j Hj.
  rw /shiftP; case: (Nat.ltb_spec j (n - k)) => Hjk; [by left|right].
  apply/negP => /andP [/Nat.ltb_spec0 Hjn HDj].
  move: (HD _ HDj) => /= /andP [_].
  by rw (_ : n - 1 - (k - 1 - (j - (n - k))) = j) ?Hj //; lia.
Qed.

(** The value of a constant applied with dummies: a closure, whose
    unused parameters are the erased positions of its mask. *)
Lemma mask_vdead ρ kn u m lb vf i :
  eval (ccode Σ) ρ (Lconst kn u) vf -> masked_code (ccode Σ) kn m lb ->
  mask_keep m i = false -> vdead vf i.
Proof.
move=> He Ec; have Em := masked_code_mask _ _ _ _ Ec; subst m.
move=> /body_mask_dead [ids [b [Elb [Hi Ho]]]]; subst lb.
case: Ec => [Ec|[nu Ec]]; inversion He; subst; try congruence.
- match goal with H : ccode Σ kn = Some (BCdefined _ _) |- _ => rw Ec in H; case: H => _ ? ; subst end.
  match goal with H : eval _ [] (Llam _ _) _ |- _ => inversion H; subst end.
  by rw /= Ho andbT; apply/Nat.ltb_spec0.
- match goal with H : ccode Σ kn = Some (BCdefined_poly _ _ _) |- _ => rw Ec in H; case: H => _ _ ? ; subst end.
  match goal with H : eval _ [] (mkLlam _ _) _ |- _ => inversion H; subst end.
  match goal with H : apply _ _ [_] _ |- _ => inversion H; subst end; rw /= in Hi.
  + match goal with H : #|[_]| = S _ |- _ => move: H => /= [?]; lia end.
  + rw /= Nat.sub_0_r Ho andbT; exact/Nat.ltb_spec0.
  + match goal with H : _ ++ _ = [_] |- _ => move: H end.
    move=> /(f_equal (@length _)); rw length_app /=.
    destruct vs2; [congruence|move=> /=; lia].
Qed.

End Junk.

(** The hypothesis on the environment for genlambda's erasure of unused
    parameters: either no compiled body has a mask, or [Σ] has a constant
    constructor of tag 0, whose terms [Vint (tag_int 0)] (the dummy) denotes. *)
Definition masks_ok (Σ : global_env) : Prop :=
  (forall k m lb, masked_code (ccode Σ) k m lb -> m = []) \/ exists d, denote Σ (Vint (tag_int 0)) d.

(** The inductive types of [Σ] have fewer than [2 ^ 62] constructors, so
    that the tags of their constructors ([ctor_tag], at most the number of
    constructors) are below [2 ^ 62]: the immediate of a constant
    constructor ([Val_int tag]) is then its tag, and a match reads back
    the tag of a constructor from its immediate ([int_tag (tag_int tag) =
    tag], [ctor_info_int_tag]), as the VM does with 63-bit integers.
    This holds of every environment that Rocq builds: the constructors of
    an inductive body are stored in an OCaml array, whose length is below
    [2 ^ 54] on 64-bit machines; and the compiler is stricter still (a
    match with [2 ^ 24] constant constructors or more does not compile,
    vmemitcodes.ml:525). It is an explicit assumption, not a restriction.
    A class, so that the sections and lemmas assuming it pass it on
    implicitly. *)
Definition ctors_bounded (Σ : global_env) : Prop :=
  forall ind mib oib, lookup_inductive Σ ind = Some (mib, oib) ->
    (Z.of_nat #|ind_ctors oib| < 2 ^ 62)%Z.
Existing Class ctors_bounded.

(** The tag of a constructor is at most the number of constructors. *)
Lemma count_const_le ars : count_const ars <= #|ars|.
Proof. by elim: ars => [|a ars IH] //=; case: (a =? 0) => /=; lia. Qed.

Lemma count_block_le ars : count_block ars <= #|ars|.
Proof. by elim: ars => [|a ars IH] //=; case: (a =? 0) => /=; lia. Qed.

Lemma ctor_tag_le ars c : ctor_tag ars c <= #|ars|.
Proof.
rw /ctor_tag; case: Nat.eqb_spec => Hn.
- by have := count_const_le (firstn c ars); rw length_firstn; lia.
- have Hc : c < #|ars|.
    by case: (Nat.lt_ge_cases c #|ars|) => // Hge; case: Hn; rw nth_overflow.
  by have := count_block_le (firstn c ars); rw length_firstn; lia.
Qed.

(** The tags of the constructors of an inductive type of [Σ] are below
    [2 ^ 62]. *)
Lemma ctor_tag_bounded {Σ : global_env} {CB : ctors_bounded Σ} ind mib oib c :
  lookup_inductive Σ ind = Some (mib, oib) ->
  (Z.of_nat (ctor_tag (cstr_arities oib) c) < 2 ^ 62)%Z.
Proof.
move=> /CB H; have := ctor_tag_le (cstr_arities oib) c.
rw /cstr_arities length_map; lia.
Qed.

Lemma ctor_info_bounded {Σ : global_env} {CB : ctors_bounded Σ} ind c mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag -> (Z.of_nat tag < 2 ^ 62)%Z.
Proof.
move=> [/lookup_constructor_inductive [E _] ->]; exact: ctor_tag_bounded E.
Qed.

(** A constant constructor of tag 0 (e.g. [true], [O], [I] of the
    prelude) is a denotation of the dummy. *)
Lemma masks_ok_ctor Σ ind c mib oib cdecl :
  ctor_info Σ ind c mib oib cdecl 0 -> cstr_arity cdecl = 0 -> masks_ok Σ.
Proof.
move=> Hi Ha; right; exists (mkApps (tConstruct ind c []) (repeat (tRel 0) (ind_npars mib))).
by apply: den_int Hi _ Ha; rw repeat_length.
Qed.

Lemma masks_ok_dummy Σ m kn lb (D : nat -> bool) :
  masks_ok Σ -> masked_code (ccode Σ) kn m lb -> (forall i, D i -> mask_keep m i = false) ->
  exists d, forall i, D i -> denote Σ (Vint (tag_int 0)) d.
Proof.
move=> [Hnm|[d Hd]] Ec HD; last by exists d.
have Em := Hnm _ _ _ Ec; subst m.
by exists (tRel 0) => i /HD; case: i.
Qed.

(** Code for every argument is a masked application with no mask. *)
Lemma margs_of_Forall2 Σ m args las : Forall2 (otr Σ) args las -> margs Σ m args las.
Proof.
move=> H; split; first exact: Forall2_length H.
by move=> i a l Ha Hl; left; exact: Forall2_nth_error H Ha Hl.
Qed.

(** The code of an application: an application, or a masked application
    of a constant. *)
Lemma lapp_mask Σ t f args : otr Σ t (Lapp f args) ->
  exists h targs m, sred Σ t (mkApps h targs) /\ targs <> [] /\ otr Σ h f /\ margs Σ m targs args /\
    (m = [] \/ exists kn' uc lb, f = Lconst kn' uc /\ masked_code (ccode Σ) kn' m lb).
Proof.
case/otr_Lapp_inv_gen => [[h [targs [Hs [Hne [Eh Eargs]]]]]|
  [kn [kn' [uc [m [lb [targs [Hs [Ef [Hk [Ec [Hne Hm]]]]]]]]]]]].
- exists h, targs, []; do 4 (split => //); first exact: margs_of_Forall2.
  by left.
- subst f; exists (tConst kn (Instance.of_level_instance uc)), targs, m; split => //; split => //.
  split; first exact: (o_red _ _ _ _ Hk (o_const _ _ _)).
  by split => //; right; exists kn', uc, lb.
Qed.

(** ** Terms run in an instance *)

Section InstTerm.

Lemma inst_term_mkApps ι h args :
  inst_term ι (mkApps h args) = mkApps (inst_term ι h) (map (inst_term ι) args).
Proof. by case: ι => [u|] /=; [exact: subst_instance_mkApps|rw map_id]. Qed.

Lemma inst_term_lift ι n k t : inst_term ι (lift n k t) = lift n k (inst_term ι t).
Proof. by case: ι => [u|] //=; rw subst_instance_lift. Qed.

Lemma inst_term_subst ι s k t :
  inst_term ι (subst s k t) = subst (map (inst_term ι) s) k (inst_term ι t).
Proof. by case: ι => [u|] /=; [exact: subst_instance_subst|rw map_id]. Qed.

Lemma inst_term_rels ι n : map (inst_term ι) (rels n) = rels n.
Proof. by case: ι => [u|] /=; [exact: map_subst_instance_rels|rw map_id]. Qed.

Lemma inst_term_closedn ι k t : closedn k (inst_term ι t) = closedn k t.
Proof. by case: ι => [u|] //=; rw closedn_subst_instance. Qed.

Lemma sred_inst_term Σ ι t t1 : sred Σ t t1 -> sred Σ (inst_term ι t) (inst_term ι t1).
Proof. by case: ι => [u|] //; exact: sred_subst_instance. Qed.

Lemma lam_like_inst_term Σ ι n t : lam_like Σ n t -> lam_like Σ n (inst_term ι t).
Proof. by case: ι => [u|] //; exact: lam_like_subst_instance. Qed.

Lemma let_split_inst_term ι t a u :
  let_split t a u -> let_split (inst_term ι t) (inst_term ι a) (inst_term ι u).
Proof. by case: ι => [w|] //; exact: let_split_subst_instance. Qed.

Lemma sval_term_inst_term Σ ι t c : sval_term Σ t c -> sval_term Σ (inst_term ι t) c.
Proof.
case: ι => [w|] //=.
elim/sconst_ind_all: c t => [tag|tag cs IH|i] t H; inversion H; subst.
- rw subst_instance_mkApps /=; apply: sv_int; eauto; by rw length_map.
- rw subst_instance_mkApps map_app /=; apply: sv_block; eauto; rw ?length_map //.
  match goal with H : Forall2 _ _ _ |- _ => elim: H IH => [|a c0 l l' Ha _ IHl] IH end.
  + constructor.
  + by case/Forall_cons_iff: IH => IHa IH; constructor; [apply: IHa|apply: IHl].
- exact: sv_uint.
Qed.

(** The predicate and the branches of a match run in an instance. *)
Definition inst_pred (ι : option (list Level.t)) (p : predicate term) : predicate term :=
  match ι with
  | None => p
  | Some u => map_predicate (subst_instance (Instance.of_level_instance u))
                (subst_instance (Instance.of_level_instance u))
                (subst_instance (Instance.of_level_instance u)) id p
  end.

Definition inst_brs (ι : option (list Level.t)) (brs : list (branch term)) : list (branch term) :=
  match ι with
  | None => brs
  | Some u => map (map_branch (subst_instance (Instance.of_level_instance u)) id) brs
  end.

Lemma inst_term_case ι ci p c brs :
  inst_term ι (tCase ci p c brs) = tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι brs).
Proof. by case: ι. Qed.

Lemma inst_brs_nth ι brs c br : nth_error brs c = Some br ->
  exists br', nth_error (inst_brs ι brs) c = Some br' /\ bcontext br' = bcontext br /\
    bbody br' = inst_term ι (bbody br).
Proof.
case: ι => [u|] /= H; last by exists br.
by exists (map_branch (subst_instance (Instance.of_level_instance u)) id br); rw nth_error_map H.
Qed.

Lemma inst_pred_pparams ι p : #|pparams (inst_pred ι p)| = #|pparams p|.
Proof. by case: ι => //= u; rw length_map. Qed.

Lemma inst_pred_pcontext ι p : pcontext (inst_pred ι p) = pcontext p.
Proof. by case: ι. Qed.

Lemma inst_pred_preturn ι p : preturn (inst_pred ι p) = inst_term ι (preturn p).
Proof. by case: ι. Qed.

Lemma inst_pred_None p : inst_pred None p = p.
Proof. by []. Qed.

Lemma inst_brs_None brs : inst_brs None brs = brs.
Proof. by []. Qed.

Lemma inst_brs_nth_inv ι brs c br' : nth_error (inst_brs ι brs) c = Some br' ->
  exists br, nth_error brs c = Some br /\ bcontext br' = bcontext br /\
    bbody br' = inst_term ι (bbody br).
Proof.
case: ι => [u|] /=; last by move=> ->; exists br'.
by rw nth_error_map; case: (nth_error brs c) => [br|] //= [<-]; exists br.
Qed.

Lemma inst_term_rel ι n : inst_term ι (tRel n) = tRel n.
Proof. by case: ι. Qed.

Lemma inst_term_proj ι p c : inst_term ι (tProj p c) = tProj p (inst_term ι c).
Proof. by case: ι. Qed.

Lemma inst_term_prod ι na A B :
  inst_term ι (tProd na A B) = tProd na (inst_term ι A) (inst_term ι B).
Proof. by case: ι. Qed.

Lemma inst_term_construct ι ind c u : exists u', inst_term ι (tConstruct ind c u) = tConstruct ind c u'.
Proof. by case: ι => [w|]; eexists. Qed.

Lemma inst_term_const0 ι kn : inst_term ι (tConst kn []) = tConst kn [].
Proof. by case: ι. Qed.

Lemma inst_term_ind0 ι ind : inst_term ι (tInd ind []) = tInd ind [].
Proof. by case: ι. Qed.

Lemma inst_term_int ι i : inst_term ι (tInt i) = tInt i.
Proof. by case: ι. Qed.

Lemma inst_term_const ι kn u u' : inst_eval ι u = Some u' ->
  inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn (Instance.of_level_instance u').
Proof. case: ι => [w|] /=; last by case=> <-. by move=> /inst_eval_subst ->. Qed.

Lemma inst_term_ind ι ind u u' : inst_eval ι u = Some u' ->
  inst_term ι (tInd ind (Instance.of_level_instance u)) = tInd ind (Instance.of_level_instance u').
Proof. case: ι => [w|] /=; last by case=> <-. by move=> /inst_eval_subst ->. Qed.

(** Universe instances do not change the shape of a type, and commute
    with the expansion along it. *)
Lemma prod_arity_inst_term ι T : prod_arity (inst_term ι T) = prod_arity T.
Proof. by case: ι => //= u; elim: T => //= *; congr S. Qed.

Lemma prod_ind_inst_term ι T : prod_ind (inst_term ι T) = prod_ind T.
Proof.
  case: ι => //= u.
  have Hia x : is_ind_app (subst_instance (Instance.of_level_instance u) x) = is_ind_app x.
    by elim: x => //= f IHf.
  by elim: T => //= *; rw ?Hia.
Qed.

Lemma inst_term_prod_lams ι T X : inst_term ι (prod_lams T X) = prod_lams (inst_term ι T) (inst_term ι X).
Proof. by case: ι => //= u; elim: T X => //= na A _ B IH X; rw -IH. Qed.

Lemma inst_term_eta_prod ι T t : inst_term ι (eta_prod T t) = eta_prod (inst_term ι T) (inst_term ι t).
Proof.
  rw /eta_prod prod_arity_inst_term; case: (prod_arity T) => [|d] //.
  by rw inst_term_prod_lams inst_term_mkApps inst_term_rels inst_term_lift.
Qed.

Lemma map_subst_inst σ ι ts :
  map (subst σ 0 ∘ inst_term ι) ts = map (subst σ 0) (map (inst_term ι) ts).
Proof. by rw map_map. Qed.

End InstTerm.

(** ** Environments with an instance *)

Lemma isubst_refl σ : isubst σ σ.
Proof. by left. Qed.

Lemma isubst_app ts σ1 σ : isubst σ1 σ -> isubst (ts ++ σ1) (ts ++ σ).
Proof. by case=> [->|[σ2 ->]]; [left|right; exists σ2; rw app_assoc]. Qed.

Lemma isubst_map f σ1 σ : f ipoison = ipoison -> isubst σ1 σ -> isubst (map f σ1) (map f σ).
Proof. by move=> Hf [->|[σ2 ->]]; [left|right; exists (map f σ2); rw map_app /= Hf]. Qed.

Lemma isubst_length σ1 σ : isubst σ1 σ -> #|σ1| <= #|σ|.
Proof. by case=> [->|[σ2 ->]] //; rw length_app /=; lia. Qed.

Lemma isubst_nth σ1 σ n : isubst σ1 σ -> n < #|σ1| -> nth_error σ n = nth_error σ1 n.
Proof. by case=> [->|[σ2 ->]] // Hn; rw nth_error_app1. Qed.

Lemma isubst_slot σ1 σ t : isubst σ1 σ -> nth_error σ #|σ1| = Some t -> t = ipoison.
Proof.
case=> [->|[σ2 ->]]; first by rw (proj2 (nth_error_None _ _)).
by rw nth_error_app2 // Nat.sub_diag => -[<-].
Qed.

Lemma inst_env_app Σ vs ts ρ σ ι :
  Forall2 (denote Σ) vs ts -> inst_env Σ ρ σ ι -> inst_env Σ (vs ++ ρ) (ts ++ σ) ι.
Proof.
case: ι => [u|] /= Hv; last exact: Forall2_app.
move=> [ρ' [σ1 [-> [Hρ Hs]]]]; exists (vs ++ ρ'), (ts ++ σ1); rw app_assoc.
by split => //; split; [exact: Forall2_app|exact: isubst_app].
Qed.

Lemma inst_env_nil Σ u : inst_env Σ [Vuinst u] [] (Some u).
Proof. by exists [], []; split => //; split; [constructor|left]. Qed.

Lemma inst_env_length Σ ρ σ ι : inst_env Σ ρ σ ι -> ι = None -> #|ρ| = #|σ|.
Proof. by case: ι => // Hρ _; exact: Forall2_length Hρ. Qed.

(** A value of the environment denotes the term of the substitution at
    its position, except at the instance slot, where the substitution has
    [ipoison]. *)
Lemma inst_env_nth_gen Σ ρ σ ι n v : inst_env Σ ρ σ ι -> (ι = None \/ n < #|σ|) ->
  nth_error ρ n = Some v -> exists t, nth_error σ n = Some t /\ (t = ipoison \/ denote Σ v t).
Proof.
case: ι => [u|] /=; last first.
  move=> Hρ _ Hn; have [t [Ht Hd]] := Forall2_nth_error_Some _ _ Hρ Hn.
  by exists t; split => //; right.
move=> [ρ' [σ1 [-> [Hρ Hs]]]] [//|Hn] Hv.
have [t Et] : exists t, nth_error σ n = Some t.
  by case E: (nth_error σ n) => [t|]; [exists t|move/nth_error_None: E; lia].
exists t; split => //.
have Hl := Forall2_length Hρ.
case: (Nat.ltb_spec n #|ρ'|) => Hn'.
- right; move: Hv; rw nth_error_app1 // => Hv.
  have [t' [Et' Hd]] := Forall2_nth_error_Some _ _ Hρ Hv.
  by move: Et; rw (isubst_nth _ _ _ Hs) -?Hl // Et' => -[<-].
- left; have En : n = #|σ1|.
    by move: Hv => /nth_error_Some_length; rw length_app /=; lia.
  by subst n; exact: isubst_slot Hs Et.
Qed.

Lemma den_clos_gen Σ ρ σ ι t n b :
  inst_env Σ ρ σ ι -> 0 < n -> lam_like Σ n t -> otr Σ (mkApps (lift0 n t) (rels n)) b ->
  (ι = None \/ closedn #|σ| t) -> denote Σ (Vclos ρ n b) (subst σ 0 (inst_term ι t)).
Proof.
case: ι => [u|] /=; last by move=> *; apply: den_clos.
by move=> [ρ' [σ1 [-> [Hρ Hs]]]] Hn Hl Hb [//|Hc]; apply: den_clos_inst Hρ Hs _ _ _ _.
Qed.

Lemma den_prod_gen Σ vd A ρ σ ι n b na B0 :
  denote Σ vd A -> inst_env Σ ρ σ ι -> 0 < n -> lam_like Σ (n - 1) B0 ->
  otr Σ (mkApps (lift0 (n - 1) B0) (rels (n - 1))) b -> (ι = None \/ closedn (S #|σ|) B0) ->
  denote Σ (Vblock 0 [vd; Vclos ρ n b]) (tProd na A (subst σ 1 (inst_term ι B0))).
Proof.
case: ι => [u|] /=; last by move=> *; apply: den_prod.
by move=> Hd [ρ' [σ1 [-> [Hρ Hs]]]] Hn Hl Hb [//|Hc]; apply: den_prod_inst Hd Hρ Hs _ _ _ _.
Qed.

Lemma den_fix_gen Σ ρ σ ι mfix defs i args ts :
  inst_env Σ ρ σ ι -> otr_defs Σ mfix defs -> Forall2 (denote Σ) args ts ->
  (ι = None \/ closedn #|σ| (tFix mfix i)) ->
  denote Σ (Vfix ρ defs i args) (mkApps (subst σ 0 (inst_term ι (tFix mfix i))) ts).
Proof.
case: ι => [u|] /=; last by move=> *; apply: den_fix.
by move=> [ρ' [σ1 [-> [Hρ Hs]]]] Hd Ha [//|Hc]; apply: den_fix_inst Hρ Hs _ _ _.
Qed.

Lemma den_cofix_gen Σ ρ σ ι mfix defs i args ts :
  inst_env Σ ρ σ ι -> otr_cofix_defs Σ mfix defs -> Forall2 (denote Σ) args ts ->
  (ι = None \/ closedn #|σ| (tCoFix mfix i)) ->
  denote Σ (Vcofix ρ defs i args) (mkApps (subst σ 0 (inst_term ι (tCoFix mfix i))) ts).
Proof.
case: ι => [u|] /=; last by move=> *; apply: den_cofix.
by move=> [ρ' [σ1 [-> [Hρ Hs]]]] Hd Ha [//|Hc]; apply: den_cofix_inst Hρ Hs _ _ _.
Qed.

Lemma da_switch_gen Σ acc t ci ρ σ ι p brs mib oib lt ns lbs cs bs :
  denote Σ acc t -> inst_env Σ ρ σ ι ->
  lookup_inductive Σ (ci_ind ci) = Some (mib, oib) -> ci_npar ci = ind_npars mib ->
  is_assumption_context (pcontext p) -> otr Σ (preturn p) lt -> #|ns| = #|pcontext p| ->
  Forall2 (fun br lb => otr Σ (bbody br) lb) brs lbs ->
  lambda_of_branches (ind_ctors oib) brs (map Some lbs) = Some (cs, bs) ->
  (ι = None \/ test_predicate_k (fun _ => true) closedn #|σ| p && test_branches_k p closedn #|σ| brs) ->
  denote_atom Σ (Aswitch acc ci ρ (mkLlam ns lt) (mk_lam_branches cs bs))
    (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) t
       (map_branches_k (subst σ) id 0 (inst_brs ι brs))).
Proof.
case: ι => [u|] /=; last by move=> *; apply: da_switch; eauto.
move=> Hd [ρ' [σ1 [-> [Hρ Hs]]]] Hi Hn Ha Hlt Hns Hb Hlb [//|/andP [Hcp Hcb]].
by apply: da_switch_inst; eassumption.
Qed.
Lemma da_fix_gen Σ acc tacc ρ σ ι mfix defs i args ts d :
  denote Σ acc tacc -> inst_env Σ ρ σ ι -> otr_defs Σ mfix defs -> Forall2 (denote Σ) args ts ->
  nth_error defs i = Some d -> #|args| = lf_rarg d -> (ι = None \/ closedn #|σ| (tFix mfix i)) ->
  denote_atom Σ (Afix acc ρ defs i args) (mkApps (subst σ 0 (inst_term ι (tFix mfix i))) (ts ++ [tacc])).
Proof.
case: ι => [u|] /=; last by move=> *; eapply da_fix; eassumption.
by move=> Hd [ρ' [σ1 [-> [Hρ Hs]]]] Hdefs Ha Hn Hl [//|Hc]; eapply da_fix_inst; eassumption.
Qed.

Lemma mkLlam1_cases b :
  (exists ids b', b = Llam ids b' /\ mkLlam [anonR] b = Llam (anonR :: ids) b') \/
  mkLlam [anonR] b = Llam [anonR] b.
Proof. by case: b => /=; try (by right); move=> ids b'; left; exists ids, b'. Qed.


(** The fixpoints of a block run in an instance. *)
Definition inst_mfix (ι : option (list Level.t)) (mfix : mfixpoint term) : mfixpoint term :=
  match ι with
  | None => mfix
  | Some u => map (map_def (subst_instance (Instance.of_level_instance u))
                     (subst_instance (Instance.of_level_instance u))) mfix
  end.

Lemma inst_term_fix ι mfix i : inst_term ι (tFix mfix i) = tFix (inst_mfix ι mfix) i.
Proof. by case: ι. Qed.

Lemma inst_term_cofix ι mfix i : inst_term ι (tCoFix mfix i) = tCoFix (inst_mfix ι mfix) i.
Proof. by case: ι. Qed.

Lemma length_inst_mfix ι mfix : #|inst_mfix ι mfix| = #|mfix|.
Proof. by case: ι => //= u; rw length_map. Qed.

Lemma nth_error_inst_mfix_map ι mfix i d : nth_error mfix i = Some d ->
  nth_error (inst_mfix ι mfix) i = Some (map_def (inst_term ι) (inst_term ι) d).
Proof. by case: ι => [u|] /= H; [rw nth_error_map H | rw H; case: d {H}]. Qed.

Lemma nth_error_inst_mfix ι mfix i d : nth_error mfix i = Some d ->
  exists d', nth_error (inst_mfix ι mfix) i = Some d' /\ rarg d' = rarg d /\
    dtype d' = inst_term ι (dtype d) /\ dbody d' = inst_term ι (dbody d).
Proof. by move=> H; eexists; split; first exact: nth_error_inst_mfix_map H. Qed.

Lemma nth_error_inst_mfix_inv ι mfix j d' : nth_error (inst_mfix ι mfix) j = Some d' ->
  exists d, nth_error mfix j = Some d /\
    d' = {| dname := dname d; dtype := inst_term ι (dtype d); dbody := inst_term ι (dbody d);
            rarg := rarg d |}.
Proof.
  case: ι => [u|] /=.
  - rw nth_error_map; case: (nth_error mfix j) => [d|] //= [<-].
    by exists d.
  - by move=> ->; exists d'; case: d'.
Qed.

Section InstInv.
Context (Σ : global_env).
Local Abbreviation denote := (denote Σ).

Lemma denote_clos_inv ρ n b t : denote (Vclos ρ n b) t ->
  exists ι σ0 t0, inst_env Σ ρ σ0 ι /\ 0 < n /\ lam_like Σ n t0 /\
    otr Σ (mkApps (lift0 n t0) (rels n)) b /\ (ι = None \/ closedn #|σ0| t0) /\
    t = subst σ0 0 (inst_term ι t0).
Proof.
move=> H; inversion H; subst; first by exists None, σ, t0; do !split => //; left.
by exists (Some u), σ, t0; do !split => //; [exists ρ0, σ1|right].
Qed.

Lemma denote_fix_inv ρ defs i args t : denote (Vfix ρ defs i args) t ->
  exists ι σ0 mfix ts0, inst_env Σ ρ σ0 ι /\ otr_defs Σ mfix defs /\ Forall2 denote args ts0 /\
    (ι = None \/ closedn #|σ0| (tFix mfix i)) /\
    t = mkApps (subst σ0 0 (inst_term ι (tFix mfix i))) ts0.
Proof.
move=> H; inversion H; subst; first by exists None, σ, mfix, ts; do !split => //; left.
by exists (Some u), σ, mfix, ts; do !split => //; [exists ρ0, σ1|right].
Qed.

Lemma denote_cofix_inv ρ defs i args t : denote (Vcofix ρ defs i args) t ->
  exists ι σ0 mfix ts0, inst_env Σ ρ σ0 ι /\ otr_cofix_defs Σ mfix defs /\ Forall2 denote args ts0 /\
    (ι = None \/ closedn #|σ0| (tCoFix mfix i)) /\
    t = mkApps (subst σ0 0 (inst_term ι (tCoFix mfix i))) ts0.
Proof.
move=> H; inversion H; subst; first by exists None, σ, mfix, ts; do !split => //; left.
by exists (Some u), σ, mfix, ts; do !split => //; [exists ρ0, σ1|right].
Qed.

Lemma fix_env_denote_gen ρ σ ι mfix defs :
  inst_env Σ ρ σ ι -> otr_defs Σ mfix defs -> (ι = None \/ closedn #|σ| (tFix mfix 0)) ->
  inst_env Σ (fix_env ρ defs)
    (fix_subst (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) (inst_mfix ι mfix)) ++ σ) ι.
Proof.
move=> Hρ Hd Hc; rw /fix_env /fix_subst length_map length_inst_mfix -(Forall2_length Hd).
apply: inst_env_app (Hρ).
set M := map _ _; have : forall n, Forall2 denote (fix_vals ρ defs n) (fix_subst_aux (tFix M) n).
  elim=> [|n IH] /=; constructor => //.
  have := den_fix_gen Σ ρ σ ι mfix defs n [] [] Hρ Hd (Forall2_nil _) Hc.
  by rw inst_term_fix /= /M length_inst_mfix.
by apply.
Qed.

Lemma cofix_env_denote_gen ρ σ ι mfix defs :
  inst_env Σ ρ σ ι -> otr_cofix_defs Σ mfix defs -> (ι = None \/ closedn #|σ| (tCoFix mfix 0)) ->
  inst_env Σ (cofix_env ρ defs)
    (cofix_subst (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) (inst_mfix ι mfix)) ++ σ) ι.
Proof.
move=> Hρ Hd Hc; rw /cofix_env /cofix_subst length_map length_inst_mfix -(Forall2_length Hd).
apply: inst_env_app (Hρ).
set M := map _ _; have : forall n, Forall2 denote (cofix_vals ρ defs n) (cofix_subst_aux (tCoFix M) n).
  elim=> [|n IH] /=; constructor => //.
  have := den_cofix_gen Σ ρ σ ι mfix defs n [] [] Hρ Hd (Forall2_nil _) Hc.
  by rw inst_term_cofix /= /M length_inst_mfix.
by apply.
Qed.

End InstInv.

Lemma subst_saturate_inst ι t ts σ :
  subst (List.rev ts ++ σ) 0 (inst_term ι (mkApps (lift0 #|ts| t) (rels #|ts|))) =
  mkApps (subst σ 0 (inst_term ι t)) ts.
Proof. by rw inst_term_mkApps inst_term_lift inst_term_rels subst_saturate_gen. Qed.

(** ** Erased parameters in an instance

    In an instance, the real argument at an erased position cannot be put
    in the term of the code, as [junk_sub] does: the instance would apply
    to it. The variable of the erased parameter is renamed past the
    instance slot ([junk_ren]), where the substitution of the environment
    has the real arguments ([isubst]). *)
Section JunkInst.
Context (Σ : global_env).
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).

Definition junk_ren (D : nat -> bool) (k N : nat) (j : nat) : nat :=
  if (j <? k) && D (k - 1 - j) then N + j else j.

Lemma junk_ren_subst D d k σe ts X :
  #|ts| = k -> closedn (k + #|σe|) X ->
  subst (List.rev (dsubst D d ts) ++ σe ++ List.rev ts) 0 (rename (junk_ren D k (k + #|σe|)) X) =
  subst (List.rev ts ++ σe) 0 X.
Proof.
move=> Hk Hc; rw !subst_inst rename_inst inst_assoc.
apply: PCUICInstConv.inst_ext_closed Hc => j Hj.
rw /subst_compose /ren /junk_ren !Upn_0 /subst_consn /=.
have Hl : #|List.rev (dsubst D d ts)| = k by rw List.length_rev length_dsubst.
case: (Nat.ltb_spec j k) => Hjk /=.
- have Hn : nth_error (List.rev ts) j = nth_error ts (k - 1 - j).
    by rw List.nth_error_rev Hk; case: Nat.ltb_spec => H; [f_equal; lia|lia].
  have Hnd : nth_error (List.rev (dsubst D d ts)) j = nth_error (dsubst D d ts) (k - 1 - j).
    by rw List.nth_error_rev length_dsubst Hk; case: Nat.ltb_spec => H; [f_equal; lia|lia].
  have [t Et] : exists t, nth_error ts (k - 1 - j) = Some t.
    by case E: (nth_error ts (k - 1 - j)) => [t|]; [exists t|move/nth_error_None: E; lia].
  rw (nth_error_app1 (List.rev ts)) ?List.length_rev ?Hk // Hn Et.
  case ED: (D (k - 1 - j)) => /=.
  + rw nth_error_app2 Hl; first lia.
    rw nth_error_app2; first lia.
    by rw (_ : k + #|σe| + j - k - #|σe| = j); [lia|rw Hn Et].
  + by rw nth_error_app1 ?Hl // Hnd nth_error_dsubst Et /= ED.
- rw nth_error_app2 Hl // nth_error_app1; first lia.
  rw (nth_error_app2 (List.rev ts)) List.length_rev Hk //.
  by case E: (nth_error σe (j - k)) => [t|] //; move/nth_error_None: E; lia.
Qed.


Lemma junk_ren_idp D k N :
  idp (fun j => ~~ ((j <? k) && D (k - 1 - j))) (ren (junk_ren D k N)).
Proof.
move=> m i; rw /shiftP => -[Hi|Hi]; first by rw Upn_lt.
rw -(@up_Upn m _ i) /up; case: Nat.leb_spec => // Hm.
rw /ren /junk_ren; move: Hi; case: andP => // _ _ /=.
by rw /ren; f_equal; lia.
Qed.


Lemma junk_ren_closedn D k m X : closedn (k + m) X ->
  closedn (k + m + k) (rename (junk_ren D k (k + m)) X).
Proof.
rw !on_free_vars_closedn PCUICOnFreeVarsConv.on_free_vars_rename => H.
apply: on_free_vars_impl H => j; rw /shiftnP /= /junk_ren !orbF => /Nat.ltb_spec0 Hj.
apply/Nat.ltb_spec0; case: Nat.ltb_spec => /= H; [case: (D _)|]; lia.
Qed.


Lemma isubst_extend σ1 σ t : isubst σ1 σ -> closedn #|σ| t ->
  exists σ2, #|σ| <= #|σ1 ++ ipoison :: σ2| /\ subst σ 0 t = subst (σ1 ++ ipoison :: σ2) 0 t.
Proof.
case=> [->|[σ2 ->]] Hc; last by exists σ2.
exists []; rw length_app /=; split; first lia.
by rw subst_app_simpl /= (subst_closedn _ _ _ Hc).
Qed.


Lemma clos_exact_junk_gen ρ σ0 ι t0 n b vs ts D d :
  inst_env Σ ρ σ0 ι -> (ι = None \/ closedn #|σ0| t0) -> otr (mkApps (lift0 n t0) (rels n)) b ->
  #|vs| = n -> dargs Σ D vs ts -> (forall i, D i -> vdead (Vclos ρ n b) i) ->
  (forall i, D i -> denote (Vint (tag_int 0)) d) ->
  exists σ' M, inst_env Σ (List.rev vs ++ ρ) σ' ι /\ otr M b /\ (ι = None \/ closedn #|σ'| M) /\
    subst σ' 0 (inst_term ι M) = mkApps (subst σ0 0 (inst_term ι t0)) ts.
Proof.
move=> Hρ Hc Hb Hn Hd HD Hdd.
case: ι Hρ Hc => [u|] Hρ Hc; last first.
  have [σ' [M [H1 [H2 H3]]]] := clos_exact_junk Σ _ _ _ _ _ _ _ _ d Hρ Hb Hn Hd HD Hdd.
  by exists σ', M; do 3 (split => //); left.
case: Hc => [//|Hc].
move: Hρ => [ρ' [σ1 [-> [Hρ Hs]]]].
have Hts : #|ts| = n by move: (Hd) => [Hlen _]; lia.
set U := Instance.of_level_instance u.
have Hci : closedn #|σ0| (subst_instance U t0) by rw closedn_subst_instance.
have [σ2 [Hle Eσ]] := isubst_extend _ _ _ Hs Hci.
set σe := σ1 ++ ipoison :: σ2 in Hle Eσ.
set Y := mkApps (lift0 n t0) (rels n).
have HcY : closedn (n + #|σe|) Y by apply: closedn_lift_rels; exact: closed_upwards Hc Hle.
exists (List.rev (dsubst D d ts) ++ σe ++ List.rev ts), (rename (junk_ren D n (n + #|σe|)) Y).
split.
  exists (List.rev vs ++ ρ'), (List.rev (dsubst D d ts) ++ σ1); split; first by rw app_assoc.
  split; first by apply: Forall2_app => //; apply: Forall2_rev; exact: dargs_denote Hd Hdd.
  by right; exists (σ2 ++ List.rev ts); rw /σe -!app_assoc.
split.
  rw rename_inst; apply: otr_inst_occ (junk_ren_idp D n _) _ Hb => j Hj.
  apply/negP => /andP [/Nat.ltb_spec0 Hjn HDj].
  move: (HD _ HDj) => /= /andP [_].
  by rw (_ : n - 1 - (n - 1 - j) = j) ?Hj //; lia.
split.
  right; have -> : #|List.rev (dsubst D d ts) ++ σe ++ List.rev ts| = n + #|σe| + n.
    by rw !(length_app _ (_ ++ _)) length_app !List.length_rev length_dsubst Hts; lia.
  exact: junk_ren_closedn D n #|σe| Y HcY.
have HcY' : closedn (n + #|σe|) (subst_instance U Y) by rw closedn_subst_instance.
have := junk_ren_subst D d n σe ts _ Hts HcY'.
rw PCUICRenameConv.rename_subst_instance => /= ->.
rw /Y -Hts.
have := subst_saturate_inst (Some u) t0 ts σe; rw /= => ->.
by rw Eσ.
Qed.


Lemma clos_partial_junk_gen ρ σ0 ι t0 n b vs ts D d :
  inst_env Σ ρ σ0 ι -> (ι = None \/ closedn #|σ0| t0) -> lam_like Σ n t0 ->
  otr (mkApps (lift0 n t0) (rels n)) b ->
  #|vs| < n -> dargs Σ D vs ts -> (forall i, D i -> vdead (Vclos ρ n b) i) ->
  (forall i, D i -> denote (Vint (tag_int 0)) d) ->
  denote (Vclos (List.rev vs ++ ρ) (n - #|vs|) b) (mkApps (subst σ0 0 (inst_term ι t0)) ts).
Proof.
move=> Hρ Hc Hl Hb Hlt Hd HD Hdd.
case: ι Hρ Hc => [u|] Hρ Hc; last exact: clos_partial_junk Hρ Hl Hb Hlt Hd HD Hdd.
case: Hc => [//|Hc].
move: Hρ => [ρ' [σ1 [-> [Hρ Hs]]]].
set k := #|vs|.
have Hts : #|ts| = k by move: (Hd) => [Hlen _]; rw /k; lia.
set U := Instance.of_level_instance u.
have Hci : closedn #|σ0| (subst_instance U t0) by rw closedn_subst_instance.
have [σ2 [Hle Eσ]] := isubst_extend _ _ _ Hs Hci.
set σe := σ1 ++ ipoison :: σ2 in Hle Eσ.
set Y := mkApps (lift0 k t0) (rels k).
have HcY : closedn (k + #|σe|) Y by apply: closedn_lift_rels; exact: closed_upwards Hc Hle.
have HcY' : closedn (k + #|σe|) (subst_instance U Y) by rw closedn_subst_instance.
have E := junk_ren_subst D d k σe ts _ Hts HcY'.
rw PCUICRenameConv.rename_subst_instance /Y -Hts in E.
have := subst_saturate_inst (Some u) t0 ts σe; rw /= => E'.
rw /= Eσ -E' -E Hts app_assoc rename_inst.
apply: (den_clos_inst _ _ _ (List.rev (dsubst D d ts) ++ σ1)).
- by apply: Forall2_app Hρ; apply: Forall2_rev; exact: dargs_denote Hd Hdd.
- by right; exists (σ2 ++ List.rev ts); rw /σe -!app_assoc.
- lia.
- apply: lam_like_inst; exact: lam_like_rels.
- rw mkApps_lift_inst mkApps_lift_rels_add; first lia.
  apply: otr_inst_occ (idp_up _ _ _ (junk_ren_idp D k (k + #|σe|))) _ Hb => j Hj.
  rw /shiftP; case: (Nat.ltb_spec j (n - k)) => Hjk; [by left|right].
  apply/negP => /andP [/Nat.ltb_spec0 Hjn HDj].
  move: (HD _ HDj) => /= /andP [_].
  by rw (_ : n - 1 - (k - 1 - (j - (n - k))) = j) ?Hj //; lia.
- have -> : #|List.rev (dsubst D d ts) ++ σe ++ List.rev ts| = k + #|σe| + k.
    by rw !(length_app _ (_ ++ _)) length_app !List.length_rev length_dsubst Hts; lia.
  rw -rename_inst; exact: junk_ren_closedn D k #|σe| _ HcY.
Qed.


End JunkInst.

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ).
(** The table of primitive operations is the one of [Σ]: its booleans and
    comparisons, the results of the operations, are inductive types of
    [Σ] (Spec/PrimRed.v). *)
Context (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** The constructors of [Σ] have tags below [2 ^ 62] ([ctors_bounded]). *)
Context {CB : ctors_bounded Σ}.
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped_x Σ Γ).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation force := (force (ccode Σ)).

Lemma Forall2_red_All2 ts ts' :
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) ts ts' -> ∥ All2 (red Σ Γ) ts ts' ∥.
Proof.
  elim=> [|x y l l' [Hxy] _ [IH]]; constructor; by constructor.
Qed.

Lemma ctor_info_inductive ind c mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag ->
  lookup_inductive Σ ind = Some (mib, oib) /\ nth_error (ind_ctors oib) c = Some cdecl /\
  tag = ctor_tag (map cstr_arity (ind_ctors oib)) c.
Proof. by move=> [/lookup_constructor_inductive [-> ->] ->]. Qed.

(** The tag of a constructor is the one a match reads from its immediate
    ([int_tag]): tags are below [2 ^ 63], for an inductive type with
    fewer than [2 ^ 62] constructors ([ctors_bounded]). *)
Lemma ctor_tag_int_tag ars c :
  (Z.of_nat #|ars| < 2 ^ 62)%Z -> int_tag (tag_int (ctor_tag ars c)) = ctor_tag ars c.
Proof using.
move=> h; apply: int_tag_tag_int; apply: Util.Arith.lt_2_62_wB.
by have := ctor_tag_le ars c; lia.
Qed.

Lemma ctor_info_int_tag ind c mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag -> int_tag (tag_int tag) = tag.
Proof using CB.
by move=> /ctor_info_bounded h; apply: int_tag_tag_int; apply: Util.Arith.lt_2_62_wB.
Qed.

(** A substitutive reduction step of the source keeps it well typed. *)
Lemma sred_wt σ t t1 :
  sred Σ t t1 -> wt (subst σ 0 t) ->
  wt (subst σ 0 t1) /\ ∥ Σ ;;; Γ |- subst σ 0 t ⇝* subst σ 0 t1 ∥.
Proof.
move=> Hs Hwt; have Hr := sred_red Σ Γ σ _ _ Hs.
by split => //; apply: (welltyped_red _ wfΣ _ HPT _ _ _ Hr).
Qed.

Lemma red_sq_trans a b c :
  ∥ Σ ;;; Γ |- a ⇝* b ∥ -> ∥ Σ ;;; Γ |- b ⇝* c ∥ -> ∥ Σ ;;; Γ |- a ⇝* c ∥.
Proof. by move=> [H1] [H2]; constructor; apply: red_trans H1 H2. Qed.

(** Unfolding a fixpoint applied to a constructor in its recursive
    argument ([red_fix]): the term it denotes reduces to the body of the
    function, substituted by the terms the environment [fix_env ρ defs] of
    the block denotes, applied to the arguments. *)
(** The recursive argument of a well-typed fixpoint application is not
    an integer literal: it has an inductive type, and [int] is not one
    ([rmb_prim_type_ind]). *)
Lemma fix_rarg_not_int mfix idx d ts n :
  wt (mkApps (tFix mfix idx) ts) -> nth_error mfix idx = Some d ->
  nth_error ts (rarg d) <> Some (tInt n).
Proof using wfΣ HPT MB SR.
move=> [T Ht] Hd Ea.
have [ind [u [iargs [Hty _]]]] :=
  fix_rarg_ind Σ wfΣ (MB := MB) HPT Γ _ _ _ _ _ _ Hd Ea Ht.
exact: (int_not_ind _ wfΣ _ HPT _ _ _ _ Hty).
Qed.

Lemma fix_unfold_red ρ defs i args vs d ids b vr t ts :
  cur_inst ρ = None -> denote (Vfix ρ defs i args) t -> Forall2 denote vs ts -> wt (mkApps t ts) ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  exists σ' t0 ts',
    ∥ Σ ;;; Γ |- mkApps t ts ⇝* mkApps (subst σ' 0 t0) ts' ∥ /\
    Forall2 denote (fix_env ρ defs) σ' /\ lam_like Σ #|ids| t0 /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote (args ++ vs) ts'.
Proof.
move=> Hni Hden Hvs Hwt Hd Hbody Hnth Hctor.
inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs| | | | | | | | | |]; subst;
  last by rw cur_inst_snoc in Hni.
have [dd [Hdd [Hrarg [_ Hbd]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have Hb := otr_decompose_inv _ _ _ _ _ Hbd Hbody.
have Hall := Forall2_app Hargs Hvs.
have [tr [Htr Hdr]] := Forall2_nth_error_Some _ _ Hall Hnth.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix.
have Hcons : is_constructor (rarg dd) (ts0 ++ ts).
  rw /is_constructor Hrarg Htr.
  case: (denote_ctor_term _ _ _ Hdr Hctor) => // -[n En]; subst tr.
  have Hwf' : wt (mkApps (tFix mfix' i) (ts0 ++ ts)) by rw mkApps_app.
  have Hnd : nth_error mfix' i = Some (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd).
    by rw /mfix' nth_error_map Hdd.
  by have := fix_rarg_not_int _ _ _ _ n Hwf' Hnd; rw /= Hrarg Htr.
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
  cur_inst ρ = None -> denote (Vcofix ρ defs i args) t ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  exists mfix' narg σ' t0 ts',
    t = mkApps (tCoFix mfix' i) ts' /\
    unfold_cofix mfix' i = Some (narg, subst σ' 0 t0) /\
    Forall2 denote (cofix_env ρ defs) σ' /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote args ts'.
Proof.
move=> Hni Hden Hd Hbody.
inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs| | | | | | | | |]; subst;
  last by rw cur_inst_snoc in Hni.
have [dd [Hdd [_ [Hbd _]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have [_ Hb] := cofix_body_code_decompose _ _ _ _ Hbd Hbody.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix.
exists mfix', (rarg dd), (cofix_subst mfix' ++ σ0), (dbody dd), ts0; split => //.
split.
  rw /unfold_cofix nth_error_map Hdd /= subst_app_simpl cofix_subst_length length_map /=.
  by rw Nat.add_0_r.
by split; first exact: cofix_env_denote.
Qed.

(** ** Extended reduction, squashed

    The facts of Spec/PrimRed.v about [⇝p*], in the squashed form the
    soundness statement uses. *)

Local Abbreviation sq_redp := (sq_redp Σ Γ).
Local Abbreviation sq_red1p := (sq_red1p Σ Γ).
Local Abbreviation sq_redp_refl := (sq_redp_refl Σ Γ).
Local Abbreviation redp_sq_trans := (redp_sq_trans Σ Γ).
Local Abbreviation redp_fill := (redp_fill Σ Γ).
Local Abbreviation redp_case_c_sq := (redp_case_c_sq Σ Γ).
Local Abbreviation redp_proj_c_sq := (redp_proj_c_sq Σ Γ).
Local Abbreviation redp_prod_l := (redp_prod_l Σ Γ).
Local Abbreviation redp_mkApps_sq := (redp_mkApps_sq Σ Γ).
Local Abbreviation Forall2_sq_redp_refl := (Forall2_sq_redp_refl Σ Γ).
Local Abbreviation redp_mkApps_f_sq := (redp_mkApps_f_sq Σ Γ).

(** Subject reduction for [⇝p*] ([RewMeta.welltyped_x_redp]). *)
Lemma wt_redp_sq {t u} : wt t -> ∥ Σ ;;; Γ |- t ⇝p* u ∥ -> wt u.
Proof. by move=> H Hr; exact: (welltyped_x_redp Σ HPT Γ t u H Hr). Qed.

Lemma sred_wtp σ t t1 :
  sred Σ t t1 -> wt (subst σ 0 t) ->
  wt (subst σ 0 t1) /\ ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* subst σ 0 t1 ∥.
Proof. by move=> Hs Hwt; have [H1 H2] := sred_wt _ _ _ Hs Hwt; split => //; apply: sq_redp. Qed.

(** The evaluation of an [Llet], on the term: the bound subterm reduces
    to [a'] (its value), which replaces the variable in the rest; nothing
    is typed under a local definition. *)
Lemma let_split_sound σ t a u a' :
  let_split t a u -> wt (subst σ 0 t) -> ∥ Σ ;;; Γ |- subst σ 0 a ⇝p* a' ∥ ->
  ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* subst (a' :: σ) 0 u ∥ /\ wt (subst (a' :: σ) 0 u).
Proof using wfΣ HPT SR.
  move=> Hsp Hwt Ha.
  have Hl x : subst (a' :: σ) 0 (lift0 1 x) = subst σ 0 x by apply: (subst_lift_app [a']).
  have Hls l : map (subst (a' :: σ) 0) (map (lift0 1) l) = map (subst σ 0) l.
    by rw map_map; apply: map_ext.
  suff Hr : ∥ @redp PT Σ Γ (subst σ 0 t) (subst (a' :: σ) 0 u) ∥.
    by split => //; exact: wt_redp_sq Hwt Hr.
  case: Hsp Ha {Hwt} => {t a u} [h pre a post|na a A b args] Ha.
  - rw /letbody !subst_mkApps !map_app /= Hl lift0_p !Hls.
    apply: redp_mkApps_sq; first exact: sq_redp_refl.
    apply: Forall2_app; first exact: Forall2_sq_redp_refl.
    by constructor; [exact: Ha | exact: Forall2_sq_redp_refl].
  - rw !subst_mkApps Hls; apply: redp_mkApps_f_sq; rw /=.
    apply: redp_sq_trans (redp_fill (LetIn_bd na (subst σ 0 A) (subst σ 1 b)) _ _ erefl Ha) _.
    have -> : subst (a' :: σ) 0 b = subst10 a' (subst σ 1 b) by exact: (subst_app_simpl [a'] σ 0 b).
    by apply: sq_red1p; exact: red_zeta.
Qed.

(** A substitutive reduction step of the source, run in an instance. *)
Lemma sred_inst_wt σ ι t t1 :
  sred Σ t t1 -> (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  (ι = None \/ closedn #|σ| t1) /\ wt (subst σ 0 (inst_term ι t1)) /\
  ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* subst σ 0 (inst_term ι t1) ∥.
Proof.
move=> Hs Hc Hw; have [H1 H2] := sred_wtp σ _ _ (sred_inst_term _ ι _ _ Hs) Hw.
split => //; case: Hc => [->|Hc]; [by left|right; exact: sred_closedn _ wfΣ _ _ _ Hs Hc].
Qed.

Lemma wt_ipoison : ~ wt ipoison.
Proof. by case=> T /(typing_x_noevar_term Σ). Qed.

(** The value of a variable read by code for a well-typed term: not the
    instance slot. *)
Lemma inst_env_nth_wt ρ σ ι t n v :
  inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) -> sred Σ t (tRel n) ->
  wt (subst σ 0 (inst_term ι t)) -> nth_error ρ n = Some v ->
  exists t', nth_error σ n = Some t' /\ denote v t'.
Proof.
move=> Hρ Hc Hs Hwt Hn.
have [Hc1 [Hw _]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
have Hlt : ι = None \/ n < #|σ| by case: Hc1 => [->|/= /Nat.ltb_spec0]; [left|right].
have [t' [Ht' [Ep|Hd]]] := inst_env_nth_gen _ _ _ _ _ _ Hρ Hlt Hn; last by exists t'.
subst t'; move: Hw; rw inst_term_rel /= Nat.sub_0_r Ht' lift0_p.
by move/wt_ipoison.
Qed.

(** [fix_unfold_red], in any instance. *)
Lemma fix_unfold_red_gen ρ defs i args vs d ids b vr t ts :
  denote (Vfix ρ defs i args) t -> Forall2 denote vs ts -> wt (mkApps t ts) ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  exists ι σ' t0 ts',
    ∥ Σ ;;; Γ |- mkApps t ts ⇝* mkApps (subst σ' 0 (inst_term ι t0)) ts' ∥ /\
    inst_env Σ (fix_env ρ defs) σ' ι /\ (ι = None \/ closedn #|σ'| t0) /\
    lam_like Σ #|ids| t0 /\ otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\
    Forall2 denote (args ++ vs) ts'.
Proof.
move=> Hden Hvs Hwt Hd Hbody Hnth Hctor.
have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [Hc ?]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hden; subst t.
have [dd [Hdd [Hrarg [_ Hbd]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have [dd' [Hdd' [Hr' [_ Hb']]]] := nth_error_inst_mfix ι _ _ _ Hdd.
have Hb := otr_decompose_inv _ _ _ _ _ Hbd Hbody.
have Hall := Forall2_app Hargs Hvs.
have [tr [Htr Hdr]] := Forall2_nth_error_Some _ _ Hall Hnth.
rw inst_term_fix in Hwt *.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|inst_mfix ι mfix| + 0))) (inst_mfix ι mfix).
have Hcons : is_constructor (rarg dd') (ts0 ++ ts).
  rw /is_constructor Hr' Hrarg Htr.
  case: (denote_ctor_term _ _ _ Hdr Hctor) => // -[n En]; subst tr.
  have Hwf' : wt (mkApps (tFix mfix' i) (ts0 ++ ts)) by rw mkApps_app.
  have Hnd : nth_error mfix' i = Some (map_def (subst σ0 0) (subst σ0 (#|inst_mfix ι mfix| + 0)) dd').
    by rw /mfix' nth_error_map Hdd'.
  by have := fix_rarg_not_int _ _ _ _ n Hwf' Hnd; rw /= Hr' Hrarg Htr.
have Hunf : unfold_fix mfix' i = Some (rarg dd', subst (fix_subst mfix' ++ σ0) 0 (dbody dd')).
  rw /unfold_fix nth_error_map Hdd' /= subst_app_simpl fix_subst_length length_map /=.
  by rw Nat.add_0_r.
exists ι, (fix_subst mfix' ++ σ0), (dbody dd), (ts0 ++ ts); split.
  by rw -mkApps_app -Hb'; constructor; apply: red1_red; apply: red_fix Hunf Hcons.
split.
  rw /mfix' length_inst_mfix; apply: fix_env_denote_gen Hρ Hdefs _.
  by case: Hc => [->|Hc]; [left|right].
split.
  case: Hc => [->|Hc]; [by left|right].
  rw length_app fix_subst_length /mfix' length_map length_inst_mfix.
  exact: closedn_fix_nth Hc Hdd.
by split => //; apply: otr_decompose_like Hbd Hbody.
Qed.

(** [cofix_unfold], in any instance. *)
Lemma cofix_unfold_gen ρ defs i args ty bd ids b t :
  denote (Vcofix ρ defs i args) t ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  exists ι mfix' narg σ' t0 ts',
    t = mkApps (tCoFix mfix' i) ts' /\
    unfold_cofix mfix' i = Some (narg, subst σ' 0 (inst_term ι t0)) /\
    inst_env Σ (cofix_env ρ defs) σ' ι /\ (ι = None \/ closedn #|σ'| t0) /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote args ts'.
Proof.
move=> Hden Hd Hbody.
have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [Hc ?]]]]]]]] := denote_cofix_inv _ _ _ _ _ _ Hden; subst t.
have [dd [Hdd [_ [Hbd _]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have [dd' [Hdd' [_ [_ Hb']]]] := nth_error_inst_mfix ι _ _ _ Hdd.
have [_ Hb] := cofix_body_code_decompose _ _ _ _ Hbd Hbody.
rw inst_term_cofix.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|inst_mfix ι mfix| + 0))) (inst_mfix ι mfix).
exists ι, mfix', (rarg dd'), (cofix_subst mfix' ++ σ0), (dbody dd), ts0; split => //.
split.
  rw /unfold_cofix nth_error_map Hdd' /= subst_app_simpl cofix_subst_length length_map /= -Hb'.
  by rw Nat.add_0_r.
split.
  rw /mfix' length_inst_mfix; apply: cofix_env_denote_gen Hρ Hdefs _.
  by case: Hc => [->|Hc]; [left|right].
split; last by split.
case: Hc => [->|Hc]; [by left|right].
rw length_app cofix_subst_length /mfix' length_map length_inst_mfix.
exact: closedn_cofix_nth Hc Hdd.
Qed.

(** ** Results of primitive operations *)

(** A term whose type is convertible to [int] is not an application of
    a constant constructor: such an application has an applied inductive
    type ([Canonical.ctor_full_type_ind]), and [int], an axiom, is not
    convertible to one ([rmb_prim_type_ind], [RewPrim.prim_type_no_rule]). *)
Lemma int_typed_not_ctor ind c u pars mib oib cdecl tag A kint :
  ctor_info Σ ind c mib oib cdecl tag -> #|pars| = ind_npars mib -> cstr_arity cdecl = 0 ->
  pt_has_op \/ pt_has_arr_op -> primitive_constant Σ primInt = Some kint ->
  Σ ;;; Γ |-x mkApps (tConstruct ind c u) pars : A ->
  ws_cumul_pb_x Conv Σ Γ (tConst kint []) A -> False.
Proof.
move=> Hi Hpars Har Hop Hk Ht Hc.
have Hl : #|pars| = ind_npars mib + cstr_arity cdecl by rw Hpars Har Nat.add_0_r.
have [u' [iargs [Hr]]] := ctor_full_type_ind Σ wfΣ (MB := MB) HPT Γ _ _ _ _ _ _ _ _ _ Hi Hl Ht.
have hΓ := typing_x_closed_context (MB := MB) Σ (wfΣ := wfΣ) HPT Γ _ _ Ht.
have hA := typing_x_open_type (MB := MB) Σ (wfΣ := wfΣ) HPT Γ _ _ Ht.
have Hc' := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) Γ Conv _ _ _ _ HPT Ht Hc
  (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) Γ Conv _ _ HPT hΓ hA Hr).
have [cb [Hd Hinv]] : exists cb, declared_constant Σ kint cb /\ primitive_invariants primInt cb.
  by case: Hop => Hop; [exact: ptw_int _ HPT kint Hop Hk | exact: (ptw_arr_int _ HPT kint Hop Hk).2].
apply: (rmb_prim_type_ind MB Σ (wfΣ := wfΣ) Γ Conv kint cb (primInt; primIntModel (tag_int 0))
  _ _ _ HPT Hd Hinv); last by rw ?prim_type_equation_1; exact: Hc'.
(* no rule rewrites the symbol of a primitive type *)
by move=> ui args'' u''; apply: (prim_type_no_rule Σ (wfΣ := wfΣ) HPT _ _ _ _ _ _ Hd Hinv).
Qed.

(** An immediate denoting a reduct of a term of type [int] denotes its
    literal. *)
Lemma denote_int_arg a t x A kint :
  pt_has_op \/ pt_has_arr_op -> primitive_constant Σ primInt = Some kint ->
  Σ ;;; Γ |-x a : A -> ws_cumul_pb_x Conv Σ Γ (tConst kint []) A ->
  ∥ Σ ;;; Γ |- a ⇝p* t ∥ -> denote (Vint x) t -> t = tInt x.
Proof.
move=> Hop Hk Ha Hc [Hr] Hd.
have Ht := redp_typing_x (SR := SR) Σ (wfΣ := wfΣ) HPT Γ _ _ _ Hr Ha.
inversion Hd; subst => //.
by case: (int_typed_not_ctor _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption)
  ltac:(eassumption) Hop Hk Ht Hc).
Qed.

Lemma typing_spine_x_cons_inv ty a l T :
  typing_spine_x Σ Γ ty (a :: l) T ->
  ∑ na A B, [× ws_cumul_pb_x Cumul Σ Γ ty (tProd na A B), Σ ;;; Γ |-x a : A &
    typing_spine_x Σ Γ (B {0 := a}) l T].
Proof. by move=> h; inversion h; do 3 eexists; split; eassumption. Qed.

(** The first argument of a spine on [tProd na I B] has a type
    convertible to [I] ([rmb_Prod_Prod_inv]). *)
Lemma typing_spine_x_prod_arg na I B a l T :
  typing_spine_x Σ Γ (tProd na I B) (a :: l) T ->
  ∑ A, (Σ ;;; Γ |-x a : A) × ws_cumul_pb_x Conv Σ Γ I A.
Proof.
move=> /typing_spine_x_cons_inv [na' [A [B' [Hc Ha _]]]].
have [_ HIA _] := rmb_Prod_Prod_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT Hc.
by exists A.
Qed.

(** The arguments on a spine of products on [int] denote their literals
    ([denote_int_arg], one argument after the other). *)
Lemma prim_spine_args na kint Rk targs ts xs T :
  pt_has_op -> primitive_constant Σ primInt = Some kint -> closedn 0 Rk ->
  typing_spine_x Σ Γ (Nat.iter #|targs| (tProd na (tConst kint [])) Rk) targs T ->
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) targs ts ->
  Forall2 denote (map Vint xs) ts -> ts = map (fun i => tInt i) xs.
Proof.
move=> Hop Hk hRk.
have hcl n : closedn 0 (Nat.iter n (tProd na (tConst kint [])) Rk).
{ elim: n => //= n ih. apply: closed_upwards ih _; lia. }
elim: targs ts xs T => [|a targs IH] ts xs T /= Hsp Hr Hd.
{ inversion Hr; subst. by case: xs Hd => // ? ? H; inversion H. }
inversion Hr as [|? ta ? ts1 Ha Hr1]; subst.
case: xs Hd => [|x xs] /= Hd; inversion Hd as [|? ? ? ? Hx Hd1]; subst.
have [A [HaA HIA]] := typing_spine_x_prod_arg _ _ _ _ _ _ Hsp.
have Ea := denote_int_arg _ _ _ _ _ (or_introl Hop) Hk HaA HIA Ha Hx.
have [sub Hsp1] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ [vass na (tConst kint [])]
  (Nat.iter #|targs| (tProd na (tConst kint [])) Rk) [a] targs T HPT erefl Hsp.
move: Hsp1; rw PCUICClosed.subst_closedn; first by apply: closed_upwards (hcl _) _; lia.
move=> Hsp1. by rw Ea (IH _ _ _ Hsp1 Hr1 Hd1).
Qed.

(** Arguments of a primitive operation that are immediates denote
    their literals: an immediate also denotes the constant constructors
    of its tag, but the arguments of the operation have the type [int]
    (the type of the constant, [ptw_op], read along the typing spine of
    the application), the reduct of a term of type [int] keeps it
    (subject reduction), and an application of a constant constructor
    does not have it ([int_typed_not_ctor]). The number of arguments is
    the arity of the operation, as in the code ([otr_Lprim_inv]). *)
Lemma denote_prim_args kn op targs ts xs :
  pt_op kn = Some op -> #|targs| = PrimOps.prim_arity op ->
  welltyped_x Σ Γ (mkApps (tConst kn []) targs) ->
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) targs ts ->
  Forall2 denote (map Vint xs) ts -> ts = map (fun i => tInt i) xs.
Proof.
move=> Hop Hlen [T Ht] Hr Hd.
have [kint [cb [Hk [Hdecl [_ [_ Hty]]]]]] := ptw_op _ HPT _ _ Hop.
have [A0 [Hc Hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [cb' [Hwf Hd' Hcons Hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc.
have E := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
  (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
have HcT : Σ ;;; Γ |-x tConst kn [] : (cst_type cb)@[[]] :=
  @typeg_Const _ cumulx Σ Γ kn [] cb Hwf Hd' Hcons.
have Hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT HcT) Hcum.
set Rk := prim_kind_type kint (PrimOps.prim_res_kind_of op) in Hsp'.
have hRk : closedn 0 Rk by rw /Rk; case: (PrimOps.prim_res_kind_of op).
set na := {| binder_name := nAnon; binder_relevance := rel_of_Type |}.
(* the type of the constant: [prim_arity op] products on [int] *)
have Eop : (cst_type cb)@[[]] = Nat.iter (PrimOps.prim_arity op) (tProd na (tConst kint [])) Rk.
{ by rw Hty /prim_op_type /tImpl /Rk; case: (op). }
rw Eop -Hlen in Hsp'.
exact: prim_spine_args _ _ _ _ _ _ _ (ex_intro _ kn (ex_intro _ op Hop)) Hk hRk Hsp' Hr Hd.
Qed.

Lemma count_const_zeros c l :
  Forall (fun a => a = 0) l -> c <= #|l| -> count_const (firstn c l) = c.
Proof.
move=> H; elim: H c => [|a l' -> _ IH] [|c] //= Hc; first lia.
by rw IH //; lia.
Qed.

(** A constructor of an inductive type registered for the results of
    the primitive operations ([PrimRed.registered_ind]): all its
    constructors are constant, so the constructor of index [c] has the
    tag [c], as the C code assumes (rocq_values.h:34-41). *)
Lemma registered_ctor_info ind names c :
  registered_ind Σ ind names -> c < #|names| ->
  exists mib oib cdecl, ctor_info Σ ind c mib oib cdecl c /\
    ind_npars mib = 0 /\ cstr_arity cdecl = 0.
Proof.
move=> [mib [oib [Hdecl [Hnp [_ [_ [_ [Hnames Hall]]]]]]]] Hc.
have Hlen : c < #|ind_ctors oib| by rw -Hnames length_map in Hc.
have Har : forall i cd, nth_error (ind_ctors oib) i = Some cd -> cstr_arity cd = 0.
  move=> i cd Hi.
  have Hdc : declared_constructor Σ (ind, i) mib oib cd by split.
  have [[_ _] [cs [_ onc]]] := on_declared_constructor (wfΣ := wfΣ) Hdc.
  rw -(cstr_args_length onc).
  have [Ha _] := proj1 (Forall_forall _ _) Hall cd (nth_error_In _ _ Hi).
  by rw Ha.
have [cdecl Ecd] : exists cdecl, nth_error (ind_ctors oib) c = Some cdecl.
  by case E: nth_error => [cd|]; [exists cd|move/nth_error_None: E; lia].
have Hdc : declared_constructor Σ (ind, c) mib oib cdecl by split.
exists mib, oib, cdecl; split; last by split => //; exact: Har _ _ Ecd.
split; first exact: (declared_constructor_lookup_gen (declared_constructor_to_gen (wfΣ := wfΣ) Hdc)).
have Hz : Forall (fun a => a = 0) (cstr_arities oib).
  apply/Forall_forall => a /in_map_iff [cd [<- Hin]].
  have [i Hi] := In_nth_error _ _ Hin; exact: Har _ _ Hi.
rw /ctor_tag.
have -> : nth c (cstr_arities oib) 0 = 0 by apply: nth_zeros.
by rw /= count_const_zeros // /cstr_arities length_map; lia.
Qed.

(** The value of the result of a primitive operation denotes the term
    of the result ([PrimRed.prim_res_term]). A carry or a pair needs its
    registered inductive ([ptw_carry], [ptw_pair]): the result is one of
    an operation of the table, which has the kind [k] ([pt_has_kind]). *)
Lemma prim_res_denote r k :
  pt_has_kind k -> PrimOps.prim_res_has_kind r k ->
  denote (value_of_prim_res r) (prim_res_term r).
Proof.
move=> Hhas Hrk.
have H : forall ind names c, registered_ind Σ ind names -> c < #|names| ->
    denote (Vint (tag_int c)) (tConstruct ind c []).
  move=> ind names c Hr Hlt; have [mib [oib [cdecl [Hi [Hnp Ha]]]]] := registered_ctor_info _ _ _ Hr Hlt.
  by apply: (den_int _ ind c [] [] mib oib cdecl c Hi) => //; rw Hnp.
(* the tag of a constructor and its arity, from the declaration *)
have Har : forall ind mib oib i cd, declared_inductive Σ ind mib oib ->
    nth_error (ind_ctors oib) i = Some cd ->
    ctor_info Σ ind i mib oib cd (ctor_tag (cstr_arities oib) i) /\
    cstr_arity cd = context_assumptions (cstr_args cd).
  move=> ind mib oib i cd Hdi Hi.
  have Hdc : declared_constructor Σ (ind, i) mib oib cd by split.
  have [[_ _] [cs [_ onc]]] := on_declared_constructor (wfΣ := wfΣ) Hdc.
  split; last by rw (cstr_args_length onc).
  by split; first exact: (declared_constructor_lookup_gen (declared_constructor_to_gen (wfΣ := wfΣ) Hdc)).
case: r Hrk => [i|[]|[]|[c|c]|[i j]] /= Hrk; first exact: den_uint.
1-2: case: k Hhas Hrk => // Hhas _; by apply: H; [exact: ptw_bool _ HPT Hhas|rw /=; lia].
1-3: case: k Hhas Hrk => // Hhas _; by apply: H; [exact: ptw_cmp _ HPT Hhas|rw /=; lia].
(* a carry or a pair: the block of the constructor ([C0], [C1]: tags 1
   and 2, [pair]: tag 1), the parameters [int] erased *)
all: case: k Hhas Hrk => // Hhas _.
- have [mib [oib [na [u [Hdi [Hnp [_ [_ [_ [Hnames Hall]]]]]]]]]] := ptw_carry _ HPT Hhas.
  case E: (ind_ctors oib) Hnames Hall => [|c0 [|c1 [|? ?]]] // _ Hall.
  inversion Hall as [|? ? [[na0 Ha0] _] Hall1]; subst.
  inversion Hall1 as [|? ? [[na1 Ha1] _] _]; subst.
  have [Hi0 Ha0'] := Har _ _ _ 0 c0 Hdi ltac:(by rw E).
  have [_ Ha1'] := Har _ _ _ 1 c1 Hdi ltac:(by rw E).
  rw Ha0 /= in Ha0'; rw Ha1 /= in Ha1'.
  rw /cstr_arities E /= Ha0' Ha1' /= in Hi0.
  apply: (den_block _ pt_carry 0 [] [tConst pt_int []] [Vint c] [tInt c] mib oib c0 1 Hi0) => //.
  by constructor; [exact: den_uint | constructor].
- have [mib [oib [na [u [Hdi [Hnp [_ [_ [_ [Hnames Hall]]]]]]]]]] := ptw_carry _ HPT Hhas.
  case E: (ind_ctors oib) Hnames Hall => [|c0 [|c1 [|? ?]]] // _ Hall.
  inversion Hall as [|? ? [[na0 Ha0] _] Hall1]; subst.
  inversion Hall1 as [|? ? [[na1 Ha1] _] _]; subst.
  have [_ Ha0'] := Har _ _ _ 0 c0 Hdi ltac:(by rw E).
  have [Hi1 Ha1'] := Har _ _ _ 1 c1 Hdi ltac:(by rw E).
  rw Ha0 /= in Ha0'; rw Ha1 /= in Ha1'.
  rw /cstr_arities E /= Ha0' Ha1' /= in Hi1.
  apply: (den_block _ pt_carry 1 [] [tConst pt_int []] [Vint c] [tInt c] mib oib c1 2 Hi1) => //.
  by constructor; [exact: den_uint | constructor].
- have [mib [oib [naA [naB [uA [uB [Hdi [Hnp [_ [_ [_ [Hnames Hall]]]]]]]]]]]] :=
    ptw_pair _ HPT Hhas.
  case E: (ind_ctors oib) Hnames Hall => [|c0 [|? ?]] // _ Hall.
  inversion Hall as [|? ? [[na0 [nb0 Ha0]] _] _]; subst.
  have [Hi0 Ha0'] := Har _ _ _ 0 c0 Hdi ltac:(by rw E).
  rw Ha0 /= in Ha0'.
  rw /cstr_arities E /= Ha0' /= in Hi0.
  apply: (den_block _ pt_pair 0 [] [tConst pt_int []; tConst pt_int []] [Vint i; Vint j]
    [tInt i; tInt j] mib oib c0 1 Hi0) => //.
  + by rw /=; lia.
  + by constructor; [exact: den_uint | constructor; [exact: den_uint | constructor]].
Qed.

Lemma redp_arr_lit_sq u ty d d' l l' :
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) l l' -> ∥ Σ ;;; Γ |- d ⇝p* d' ∥ ->
  ∥ Σ ;;; Γ |- arr_lit u ty d l ⇝p* arr_lit u ty d' l' ∥.
Proof.
move=> Hl Hd.
have Hv : forall bef, ∥ Σ ;;; Γ |- arr_lit u ty d (bef ++ l) ⇝p* arr_lit u ty d (bef ++ l') ∥.
  elim: Hl => [|x x' l0 l0' Hx _ IH] bef; first exact: sq_redp_refl.
  apply: redp_sq_trans (redp_fill (PrimArray_val u bef l0 d ty) _ _ erefl Hx) _.
  by have := IH (bef ++ [x']); rw -!app_assoc.
apply: redp_sq_trans (Hv []) _.
exact: (redp_fill (PrimArray_def u l' ty) _ _ erefl Hd).
Qed.

Lemma wt_arr_lit u ty d l : wt (arr_lit u ty d l) -> wt d /\ Forall wt l.
Proof.
move=> [T HT]; have [_ [_ [_ _ _ _ Hh _]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT HT.
inversion Hh as [| | |a _ _ hdef hval]; subst; split; first exact: iswelltyped_x hdef.
move: hval => /= hval.
by elim: hval => // x l0 Hx _ IH; constructor => //; exact: iswelltyped_x Hx.
Qed.

Lemma inst_term_arr_lit ι u ty d l : exists u',
  inst_term ι (arr_lit u ty d l) = arr_lit u' (inst_term ι ty) (inst_term ι d) (map (inst_term ι) l).
Proof. by case: ι => [w|]; eexists; rw /= ?map_id. Qed.

Lemma subst_arr_lit σ k u ty d l :
  subst σ k (arr_lit u ty d l) = arr_lit u (subst σ k ty) (subst σ k d) (map (subst σ k) l).
Proof. by []. Qed.

Lemma closedn_arr_lit k u ty d l :
  closedn k (arr_lit u ty d l) = forallb (closedn k) l && closedn k d && closedn k ty.
Proof. by []. Qed.

(** The statements of [eval_sound_gen] on an evaluation and on the
    evaluation of a list of arguments, for its new cases. *)
Definition sound_eval ρ l v : Prop :=
  forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
    wt (subst σ 0 (inst_term ι t)) ->
    exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote v t'.

Definition sound_args ρ ls vs : Prop :=
  forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
    (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
    exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0 ∘ inst_term ι) ts) ts' /\
      dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false).

Lemma eval_sound_parray ρ args def vs vd :
  eval_args ρ args vs -> sound_args ρ args vs ->
  eval ρ def vd -> sound_eval ρ def vd ->
  sound_eval ρ (Lparray args def) (Varr vs vd).
Proof.
move=> _ IHargs _ IHd ι t σ /otr_Lparray_inv [u [ty [d [l [Hs [Hlen [Hl Hd]]]]]]] Hρ Hc0 Hwt0.
have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
have [u' Eu] := inst_term_arr_lit ι u ty d l.
move: Hwt Hr0; rw Eu subst_arr_lit => /wt_arr_lit [Hwd Hwl] Hr0.
rw -map_subst_inst in Hwl.
have [Hcd Hcl] : (ι = None \/ closedn #|σ| d) /\ (ι = None \/ forallb (closedn #|σ|) l).
  by case: Hc => [->|]; [split; left|rw closedn_arr_lit => /andP [/andP [? ?] _]; split; right].
have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Hl) Hρ Hcl Hwl.
have Hvs : Forall2 denote vs ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
have [td [Htd Hdd]] := IHd _ _ _ Hd Hρ Hcd Hwd.
rw map_subst_inst in Hargs.
exists (arr_lit u' (subst σ 0 (inst_term ι ty)) td ts'); split.
  by apply: redp_sq_trans Hr0 _; apply: redp_arr_lit_sq.
apply: den_arr Hvs Hdd.
by rw -(Forall2_length Hargs) !length_map.
Qed.

(** The position of the integer argument of an operation on arrays,
    among its real arguments. *)
Definition arr_int_pos (op : arr_op) : option nat :=
  match op with
  | Arraymake => Some 0
  | Arrayget | Arrayset => Some 1
  | _ => None
  end.

Lemma upto_names_prod_r t na A B : PCUICEquality.upto_names' t (tProd na A B) ->
  exists na' A' B', t = tProd na' A' B' /\ ∥ PCUICEquality.upto_names' A' A ∥ /\
    ∥ PCUICEquality.upto_names' B' B ∥.
Proof. by move=> H; inversion H; subst; do 3 eexists; split; [|split; constructor]. Qed.

Lemma upto_names_const0_r t k : PCUICEquality.upto_names' t (tConst k []) -> t = tConst k [].
Proof.
move=> H; inversion H; subst.
match goal with Hu : PCUICEquality.cmp_universe_instance _ _ _ |- _ => by inversion Hu end.
Qed.

Lemma arr_cst_type_int t kint karr op j :
  PCUICEquality.upto_names' t (arr_op_type kint karr op) -> arr_int_pos op = Some j ->
  exists Δ na R, t = it_mkProd_or_LetIn Δ (tProd na (tConst kint []) R) /\
    context_assumptions Δ = S j.
Proof.
move=> H; case: op H => H //= [<-]; move/upto_names_prod_r: H => [na1 [A1 [B1 [-> [_ [H]]]]]].
- move/upto_names_prod_r: H => [na2 [A2 [B2 [-> [[/upto_names_const0_r ->] _]]]]].
  by exists [vass na1 A1], na2, B2.
- move/upto_names_prod_r: H => [na2 [A2 [B2 [-> [_ [H]]]]]].
  move/upto_names_prod_r: H => [na3 [A3 [B3 [-> [[/upto_names_const0_r ->] _]]]]].
  by exists [vass na2 A2; vass na1 A1], na3, B3.
- move/upto_names_prod_r: H => [na2 [A2 [B2 [-> [_ [H]]]]]].
  move/upto_names_prod_r: H => [na3 [A3 [B3 [-> [[/upto_names_const0_r ->] _]]]]].
  by exists [vass na2 A2; vass na1 A1], na3, B3.
Qed.

(** An operation on arrays is applied at an instance of one universe
    ([ptw_arr_op]: the context [array_uctx]). *)
Lemma camlprim_inst kn op ui targs :
  pt_arr_op kn = Some op -> welltyped_x Σ Γ (mkApps (tConst kn ui) targs) -> exists u0, ui = [u0].
Proof.
move=> Hop [T Ht].
have [kint [cb [_ [Hdecl [_ [Hu _]]]]]] := ptw_arr_op _ HPT _ _ Hop.
have [A0 [Hc _]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [cb' [_ Hd' Hcons _]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc.
have E := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
  (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
have := consistent_instance_length Hcons; rw Hu /=.
by case: ui {Ht Hc Hcons} => [|u0 [|? ?]] //= _; exists u0.
Qed.

Lemma nth_error_skipn_cons {A} n (l : list A) a :
  nth_error l n = Some a -> skipn n l = a :: skipn (S n) l.
Proof. by elim: n l => [|n IH] [|b l] //= => [[->]|/IH]. Qed.

(** The integer argument of an operation on arrays denotes its literal
    ([denote_int_arg], along the type of the operation, [ptw_arr_op]). *)
Lemma camlprim_int_arg kn op ui targs j a t x :
  pt_arr_op kn = Some op -> arr_int_pos op = Some j ->
  welltyped_x Σ Γ (mkApps (tConst kn ui) targs) ->
  nth_error targs (S j) = Some a -> ∥ Σ ;;; Γ |- a ⇝p* t ∥ -> denote (Vint x) t -> t = tInt x.
Proof.
move=> Hop Hj [T Ht] Ha Hr Hd.
have [kint [cb [Hk [Hdecl [_ [_ [Hty]]]]]]] := ptw_arr_op _ HPT _ _ Hop.
have [A0 [Hc Hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [cb' [Hwf Hd' Hcons Hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc.
have E := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
  (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
have HcT : Σ ;;; Γ |-x tConst kn ui : (cst_type cb)@[ui] :=
  @typeg_Const _ cumulx Σ Γ kn ui cb Hwf Hd' Hcons.
have Hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT HcT) Hcum.
have [Δ [na [R [Ecb HΔ]]]] := arr_cst_type_int _ _ _ _ _ Hty Hj.
rw Ecb subst_instance_it_mkProd_or_LetIn -(firstn_skipn (S j) targs)
  (nth_error_skipn_cons _ _ _ Ha) in Hsp'.
have Hlt : S j < #|targs| by apply/nth_error_Some; rw Ha.
have Hn : #|firstn (S j) targs| = context_assumptions (subst_instance ui Δ).
  by rw length_firstn context_assumptions_subst_instance HΔ; lia.
have [sub Hsp2] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ (subst_instance ui Δ) _
  (firstn (S j) targs) _ T HPT Hn Hsp'.
have [A [HaA HIA]] := typing_spine_x_prod_arg _ _ _ _ _ _ Hsp2.
exact: denote_int_arg _ _ _ _ _ (or_intror (ex_intro _ kn (ex_intro _ op Hop))) Hk HaA HIA Hr Hd.
Qed.

Lemma denote_Varr_inv es d t : denote (Varr es d) t ->
  exists u ty td ts, t = arr_lit u ty td ts /\ #|ts| <= max_length_nat /\
    Forall2 denote es ts /\ denote d td.
Proof. by move=> H; inversion H; subst; do 4 eexists. Qed.

Lemma term_arr_lit u ty td ts : #|ts| <= max_length_nat -> term_arr (arr_lit u ty td ts) = Some (ts, td).
Proof. by move=> H; rw /term_arr /=; case: Nat.leb_spec => //; lia. Qed.

Lemma Forall2_nth_def {A B} (R : A -> B -> Prop) n l l' d d' :
  Forall2 R l l' -> R d d' -> R (nth n l d) (nth n l' d').
Proof. by move=> H Hd; elim: H n => [|x y l0 l0' Hxy _ IH] [|n] //=. Qed.

Lemma Forall2_list_set {A B} (R : A -> B -> Prop) n l l' e e' :
  Forall2 R l l' -> R e e' -> Forall2 R (list_set l n e) (list_set l' n e').
Proof.
by move=> H He; elim: H n => [|x y l0 l0' Hxy H0 IH] [|n] //=; constructor.
Qed.

Lemma Forall2_repeat {A B} (R : A -> B -> Prop) n a b :
  R a b -> Forall2 R (repeat a n) (repeat b n).
Proof. by move=> H; elim: n => //= n IH; constructor. Qed.

(** The result of an operation on arrays, computed on values, denotes the
    result of the rule on the terms they denote; the integer argument
    denotes a literal ([camlprim_int_arg]), an array value a literal of
    length at most [max_length] ([den_arr]). *)
Lemma denote_arr_eval op vs ts r u0 A :
  Forall2 denote vs ts ->
  (forall j x t, arr_int_pos op = Some j -> nth_error vs j = Some (Vint x) ->
     nth_error ts j = Some t -> t = tInt x) ->
  arr_eval val_int val_arr op vs = Some r ->
  exists r', arr_eval term_int term_arr op ts = Some r' /\
    denote (value_of_arr_res r) (arr_res_term u0 A r').
Proof.
move=> Hd Hi; case: Hd Hi => [|v1 t1 vs1 ts1 H1 Hd] Hi; first by case: op Hi.
case: Hd Hi => [|v2 t2 vs2 ts2 H2 Hd] Hi.
- case: op Hi => _ //=; case: v1 H1 => //= es d
    /denote_Varr_inv [u [ty [td [tl [-> [Hlen [Hes Hdd]]]]]]] [<-];
    rw term_arr_lit //; eexists; (split; first reflexivity) => /=.
  + exact: Hdd.
  + exact: den_arr Hlen Hes Hdd.
  + by rw /arr_length (Forall2_length Hes); exact: den_uint.
- case: Hd Hi => [|v3 t3 vs3 ts3 H3 Hd] Hi.
  + case: op Hi => Hi //=.
    * case: v1 H1 Hi => //= i H1 Hi [<-]; rw (Hi 0 i t1 erefl erefl erefl) /=.
      eexists; split; first reflexivity.
      exact: den_arr (arr_make_length _ _) (Forall2_repeat _ _ _ _ H2) H2.
    * case: v1 H1 Hi => //= es d /denote_Varr_inv [u [ty [td [tl [-> [Hlen [Hes Hdd]]]]]]] Hi.
      rw (term_arr_lit _ _ _ _ Hlen).
      case: v2 H2 Hi => //= i H2 Hi [<-]; rw (Hi 1 i t2 erefl erefl erefl) /=.
      eexists; split; first reflexivity.
      exact: Forall2_nth_def Hes Hdd.
  + case: Hd Hi => [|v4 t4 vs4 ts4 H4 Hd] Hi; last by case: op Hi.
    case: op Hi => Hi //=.
    case: v1 H1 Hi => //= es d /denote_Varr_inv [u [ty [td [tl [-> [Hlen [Hes Hdd]]]]]]] Hi.
    rw (term_arr_lit _ _ _ _ Hlen).
    case: v2 H2 Hi => //= i H2 Hi [<-]; rw (Hi 1 i t2 erefl erefl erefl) /=.
    eexists; split; first reflexivity.
    apply: den_arr Hdd; first by rw arr_set_length.
    exact: Forall2_list_set Hes H3.
Qed.

Lemma eval_sound_camlprim ρ kn u op p args vs r :
  eval_args ρ args vs -> sound_args ρ args vs ->
  ~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
  arr_eval val_int val_arr op vs = Some r ->
  sound_eval ρ (Lcamlprim kn u op (p :: args)) (value_of_arr_res r).
Proof.
move=> _ IHargs _ Hev ι t σ /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
have [ui Eui] : exists ui, inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui.
  by clear; case: ι => [w|]; eexists.
have Ek : subst σ 0 (tConst kn ui) = tConst kn ui by [].
move: Hwt Hr0; rw inst_term_mkApps Eui subst_mkApps Ek => Hwt Hr0.
have [u0 Eu0] := camlprim_inst _ _ _ _ Hop Hwt; subst ui.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
  by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ /= /andP [_ ?]]; right].
have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs'.
have Hvs : Forall2 denote vs ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
rw map_subst_inst in Hargs.
set A := subst σ 0 (inst_term ι tp).
have Hint : forall j x t', arr_int_pos op = Some j -> nth_error vs j = Some (Vint x) ->
    nth_error ts' j = Some t' -> t' = tInt x.
  move=> j x t' Hj Hx Ht'.
  have [t'' [Ht'' Hdx]] := Forall2_nth_error_Some _ _ Hvs Hx.
  rw Ht' in Ht''; case: Ht'' Hdx => <- Hdx.
  have [a [Ha Hra]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ht' Hargs.
  exact: (camlprim_int_arg kn op [u0] _ j a t' x Hop Hj Hwt Ha Hra Hdx).
have [r' [Hev' Hden]] := denote_arr_eval op vs ts' r u0 A Hvs Hint Hev.
exists (arr_res_term u0 A r'); split => //.
apply: redp_sq_trans Hr0 _.
have Hr1 : ∥ Σ ;;; Γ |- mkApps (tConst kn [u0]) (A :: map (subst σ 0) (map (inst_term ι) targs))
             ⇝p* mkApps (tConst kn [u0]) (A :: ts') ∥.
  by apply: redp_mkApps_sq (sq_redp_refl _) _; constructor => //; exact: sq_redp_refl.
apply: redp_sq_trans Hr1 _.
by constructor; apply: prim_step_redp; apply: prim_step_arr; apply: arr_step_intro Hop Hev'.
Qed.

Lemma eval_sound_camlprim_accu ρ kn u u' op p args vp vs :
  eval ρ p vp -> sound_eval ρ p vp ->
  eval_args ρ args vs -> sound_args ρ args vs ->
  existsb is_closure_val (firstn (arr_ntested op) vs) ->
  u <> [] -> ccode Σ kn = Some BCconstant ->
  inst_eval (cur_inst ρ) u = Some u' ->
  sound_eval ρ (Lcamlprim kn u op (p :: args)) (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs)).
Proof.
move=> _ IHp _ IHargs _ _ _ Hu ι t σ /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
move: Hu; rw (inst_env_cur _ _ _ _ Hρ) => Hu.
move: Hwt Hr0; rw inst_term_mkApps (inst_term_const _ _ _ _ Hu) subst_mkApps => Hwt Hr0.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have [Hcp Hcargs] : (ι = None \/ closedn #|σ| tp) /\ (ι = None \/ forallb (closedn #|σ|) targs).
  by case: Hc => [->|]; [split; left|rw closedn_mkApps => /andP [_ /= /andP [? ?]]; split; right].
have [tp' [Htp Hdp]] := IHp _ _ _ Ep Hρ Hcp Hwp.
have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs'.
have Hvs : Forall2 denote vs ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
rw map_subst_inst in Hargs.
exists (mkApps (tConst kn (Instance.of_level_instance u')) (tp' :: ts')); split.
  apply: redp_sq_trans Hr0 _.
  by apply: redp_mkApps_sq (sq_redp_refl _) _; constructor.
by apply: den_const_inst; constructor.
Qed.

(** The key lemma, in every instance: code run with the current instance
    [ι] (none, the instance of the body of a universe-polymorphic
    constant, or that of a closure created there) evaluates soundly with
    respect to the reduction of the term instantiated by [ι]; in an
    instance, the term is closed by [σ] (its code never reads the
    instance slot). The second part on [apply] is the closure of a
    polymorphic body applied to its instance ([eval_const_inst]). *)
Lemma eval_sound_gen :
  (forall ρ l v, eval ρ l v ->
     forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0 ∘ inst_term ι) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     (forall t ts D d, denote f t -> dargs Σ D vs ts ->
        (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) ->
        wt (mkApps t ts) ->
        exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝p* t' ∥ /\ denote v t') /\
     (forall n b u t, f = Vclos [] n b -> vs = [Vuinst u] -> lam_like Σ (n - 1) t ->
        otr (mkApps (lift0 (n - 1) t) (rels (n - 1))) b -> closedn 0 t ->
        wt (subst_instance (Instance.of_level_instance u) t) ->
        exists t', ∥ Σ ;;; Γ |- subst_instance (Instance.of_level_instance u) t ⇝p* t' ∥ /\
          denote v t')) /\
  (forall v w, force v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote w t')).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
  apply: eval_apply_mut.
  - (* Lrel *)
    move=> {}ρ n {}v Hn ι t σ /otr_Lrel_inv Hs Hρ Hc Hwt.
    have [Hc1 [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    have [t' [Ht' Hd]] := inst_env_nth_wt _ _ _ _ _ _ Hρ Hc Hs Hwt Hn.
    exists t'; split => //; apply: redp_sq_trans Hr _; constructor.
    by rw inst_term_rel /= Nat.sub_0_r Ht' lift0_p; apply: redp_refl.
  - (* Llam *)
    move=> {}ρ ids b ι t σ Ht Hρ Hc _; have [Hn E] := otr_Llam_inv _ _ _ _ Ht.
    exists (subst σ 0 (inst_term ι t)); split; first by exact: sq_redp_refl.
    exact: den_clos_gen Hρ Hn (otr_Llam_like _ _ _ _ Ht) E Hc.
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs Hfv IHf _ IHapp ι t σ Ht Hρ Hc0 Hwt0.
    have [h [targs [m [Hs [Eh [Eargs HDm]]]]]] :
      exists h targs m, sred Σ t (mkApps h targs) /\ otr h f /\ margs Σ m targs args /\
        exists d, forall D, (forall i, D i -> mask_keep m i = false) ->
          (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote (Vint (tag_int 0)) d).
    { case/otr_Lapp_inv_gen: Ht => [[h [targs [Hs [_ [Eh Eargs]]]]]|
        [kn [kn' [uc [m [lb [targs [Hs [Ef [Hk [Ec [_ Hm]]]]]]]]]]]].
      + exists h, targs, []; do 3 (split; first by [|exact: margs_of_Forall2]).
        by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
      + subst f; exists (tConst kn (Instance.of_level_instance uc)), targs, m; split => //; split; first exact: (o_red _ _ _ _ Hk (o_const _ _ _)).
        split => //.
        case: Hmk => [Hnm|[d Hd]].
        * have Em := Hnm _ _ _ Ec; subst m.
          by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
        * exists d => D HD; split => i Hi; last exact: Hd.
          exact: mask_vdead Hfv Ec (HD i Hi). }
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_mkApps subst_mkApps => Hwt Hr0.
    have [Hwh Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have [Hch Hcargs] : (ι = None \/ closedn #|σ| h) /\ (ι = None \/ forallb (closedn #|σ|) targs).
      by case: Hc => [->|]; [split; left|rw closedn_mkApps => /andP [? ?]; split; right].
    rw -map_subst_inst in Hwargs.
    have [ts' [D [Hargs [Hvs HD]]]] := IHargs _ _ _ _ Eargs Hρ Hcargs Hwargs.
    have [tf [Hf Hdf]] := IHf _ _ _ Eh Hρ Hch Hwh.
    rw map_subst_inst in Hargs.
    have Hred : ∥ Σ ;;; Γ |- mkApps (subst σ 0 (inst_term ι h)) (map (subst σ 0) (map (inst_term ι) targs))
                  ⇝p* mkApps tf ts' ∥ by apply: redp_mkApps_sq.
    have [d HDd] := HDm.
    have [HD1 HD2] := HDd D HD.
    have [t' [Ht' Hd]] := IHapp.1 _ _ _ _ Hdf Hvs HD1 HD2 (wt_redp_sq Hwt Hred).
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    exact: redp_sq_trans Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag ι t σ /otr_Lint_inv [ind [c [u [pars [mib [oib [cdecl [Hs [Hi [Hp Ha]]]]]]]]]] Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    move: Hr; rw inst_term_mkApps subst_mkApps; have [u' ->] := inst_term_construct ι ind c u => Hr.
    eexists; split; first exact: Hr.
    by apply: den_int; eauto; rw !length_map.
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs ι t σ
      /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_mkApps subst_mkApps !map_app.
    have [u' ->] := inst_term_construct ι ind c u => Hwt Hr0.
    have Hwargs : Forall wt (map (subst σ 0 ∘ inst_term ι) targs).
      move: Hwt => /(welltyped_mkApps_inv _ wfΣ _ HPT) [_ /Forall_app [_]].
      by rw map_subst_inst.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw closedn_mkApps forallb_app => /andP [_ /andP [_ ?]]; right].
    have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs.
    have Hvs : Forall2 denote vs ts'.
      by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
    have Hlen : cstr_arity cdecl = #|vs|.
      by rw -Ha -(length_map (subst σ 0 ∘ inst_term ι) targs) (Forall2_length Hargs) (Forall2_length Hvs).
    rw map_subst_inst in Hargs.
    exists (mkApps (tConstruct ind c u') (map (subst σ 0) (map (inst_term ι) pars) ++ ts')); split.
      apply: redp_sq_trans Hr0 _.
      apply: redp_mkApps_sq; first exact: sq_redp_refl.
      by apply: Forall2_app => //; apply: Forall2_sq_redp_refl.
    apply: den_block; eauto; [by rw !length_map | lia].
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
      by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
    have [tc [Hc' Hdc]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
                    (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) ∥.
      exact: redp_case_c_sq Hc'.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
      by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    rw (ctor_info_int_tag _ _ _ _ _ _ Hi) in Hnth.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c' u
                    (inst_brs ι tbrs) br' pars [] σ Hbr'.
    rw Hctx' Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    rw Hbb in Hiota.
    have Hcbr : ι = None \/ closedn #|σ| (bbody br).
      case: Hcb => [->|H]; [by left|right].
      by have := test_branches_nth _ _ _ _ _ H Hbr; rw Hctx.
    have [t' [Ht' Hd]] := IHb _ _ _ Eb Hρ Hcbr (wt_redp_sq Hwc (sq_red1p Hiota)).
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    by apply: redp_sq_trans Hred _; apply: redp_sq_trans (sq_red1p Hiota) Ht'.
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
      by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
    have [tc [Hc' Hdc]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
                    (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) ∥.
      exact: redp_case_c_sq Hc'.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
      try by lia.
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    move: Hnth; rw /= Htag Hbs => -[_ ?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
    have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
      by apply: inst_env_app Hρ; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p))
                   (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))
                 ⇝ subst (List.rev ts ++ σ) 0 (inst_term ι (bbody br)).
      rw -Hbb; apply: iota_subst; [exact: Hbr' | by rw Hctx' | | by rw Hnpar].
      by rw Hctx' Hlen Ha (Forall2_length Hvs).
    have Hcbr : ι = None \/ closedn #|List.rev ts ++ σ| (bbody br).
      case: Hcb => [->|H]; [by left|right].
      have := test_branches_nth _ _ _ _ _ H Hbr.
      by rw length_app List.length_rev -(Forall2_length Hvs) -Ha -Hlen.
    have [t' [Ht' Hd]] := IHb _ _ _ Eb Hρ' Hcbr (wt_redp_sq Hwc (sq_red1p Hiota)).
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    by apply: redp_sq_trans Hred _; apply: redp_sq_trans (sq_red1p Hiota) Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs pt.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have Hcsc : ι = None \/ closedn #|σ| c.
      by case: Hc => [->|/= /andP [/andP [_ ?] _]]; [left|right].
    have [tc [Hc' Hdc]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    exists (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
              (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))).
    split; first by apply: redp_sq_trans Hr0 _; apply: redp_case_c_sq Hc'.
    apply: (den_accu _ _ [] _ []) => //.
    apply: da_switch_gen; try eassumption.
    by case: Hc => [->|/= /andP [/andP [? _] ?]]; [left|right; apply/andP].
  - (* Lsort *)
    move=> {}ρ s0 Hcs ι t σ /otr_Lsort_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    exists (tSort s0); split; last by apply: (den_accu _ _ [] _ []) => //; apply: da_sort.
    move: Hr; rw (inst_env_cur _ _ _ _ Hρ) in Hcs.
    clear Hc Hwt; case: ι Hρ Hcs => [u|] _ /= Hcs Hr; last exact: Hr.
    by move: Hr; rw closedu_subst_instance_univ.
  - (* Lsort with the current instance *)
    move=> {}ρ s0 u0 Hi _ ι t σ /otr_Lsort_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    move: Hi; rw (inst_env_cur _ _ _ _ Hρ) => Hi; subst ι.
    exists (tSort (subst_instance (Instance.of_level_instance u0) s0)); split; first exact: Hr.
    exact: (den_sort_inst _ _ _ [] []).
  - (* Lind *)
    move=> {}ρ ind ι t σ /otr_Lind_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    exists (tInd ind []); split; last by apply: (den_accu _ _ [] _ []) => //; apply: da_ind.
    by move: Hr; rw inst_term_ind0 => Hr; exact: Hr.
  - (* Lind with an instance *)
    move=> {}ρ ind u u' _ Hu ι t σ /otr_Lind_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    move: Hu Hr; rw (inst_env_cur _ _ _ _ Hρ) => Hu; rw (inst_term_ind _ _ _ _ Hu) => Hr.
    exists (tInd ind (Instance.of_level_instance u')); split; first exact: Hr.
    exact: (den_ind_inst _ _ _ [] []).
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc _ IHd Hcod _ ι t σ
      /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec [Hn [HB Hb]]]]]]]]]] Hρ Hc0 Hwt0; subst codom.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_prod => Hwt Hr0.
    inversion Hcod; subst.
    have [HcA HcB] : (ι = None \/ closedn #|σ| A) /\ (ι = None \/ closedn (S #|σ|) B).
      by case: Hc => [->|/= /andP [? ?]]; [split; left|split; right].
    have [A' [HA HdA]] := IHd _ _ _ EA Hρ HcA (welltyped_prod_dom _ wfΣ _ HPT _ _ _ Hwt).
    exists (tProd na A' (subst σ 1 (inst_term ι B))); split.
      by apply: redp_sq_trans Hr0 _; rw /=; apply: redp_prod_l.
    exact: den_prod_gen HdA Hρ Hn HB Hb HcB.
  - (* Llet: the definition is evaluated, then the body *)
    move=> {}ρ na d b vd {}v _ IHd _ IHb ι t σ
      /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    have Hsp' := let_split_inst_term ι _ _ _ Hsp.
    have Hwa : wt (subst σ 0 (inst_term ι a)) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp' Hwt.
    have [Hca Hcu] : (ι = None \/ closedn #|σ| a) /\ (ι = None \/ closedn (S #|σ|) u).
      by case: Hc => [->|/(let_split_closedn _ _ _ _ Hsp) [? ?]]; [split; left|split; right].
    have [a' [Ha' Hda]] := IHd _ _ _ Ea Hρ Hca Hwa.
    have [Hred Hwb] := let_split_sound _ _ _ _ _ Hsp' Hwt Ha'.
    have Hρ' : inst_env Σ (vd :: ρ) (a' :: σ) ι.
      exact: (inst_env_app _ [vd] [a'] _ _ _ (Forall2_cons _ _ Hda (Forall2_nil _)) Hρ).
    have [t' [Ht' Hd]] := IHb _ _ _ Eb Hρ' Hcu Hwb.
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    exact: redp_sq_trans Hred Ht'.
  - (* Lval *)
    move=> {}ρ c ι t σ /otr_Lval_inv [t1 [Hs Hsv]] Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    exists (subst σ 0 (inst_term ι t1)); split => //.
    exact: sval_denote (sval_term_subst _ _ _ _ _ (sval_term_inst_term _ _ _ _ Hsv)).
  - (* Lfix *)
    move=> {}ρ init defs ι t σ /otr_Lfix_inv [mfix [Hs Hd]] Hρ Hc0 Hwt.
    have [Hc [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt.
    exists (subst σ 0 (inst_term ι (tFix mfix init))); split => //.
    exact: (den_fix_gen _ _ _ _ _ _ _ [] [] Hρ Hd (Forall2_nil _) Hc).
  - (* Lproj on a block: the field of the constructor *)
    move=> {}ρ p c tag vs {}v _ IHc Hnth ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_proj => Hwt Hr0.
    have [tc [Hc' Hdc]] := IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (tProj p (inst_term ι tc0)) ⇝p* tProj p tc ∥ by apply: redp_proj_c_sq.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                     | vd A ρ' σ' n b na B0 |  |  |  |  |  | vd A ρ' u σ' n b na B0 |  |  |  |  |  |]; subst.
    + have [Hind [Hc1 [Hnp _]]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwc Hi.1; subst.
      have [targ [Htarg Hd]] := Forall2_nth_error_Some _ _ Hvs Hnth.
      exists targ; split => //.
      apply: redp_sq_trans Hr0 _; apply: redp_sq_trans Hred _.
      apply: sq_red1p; apply: red_proj.
      rw nth_error_app2; first lia.
      by have -> : proj_npars p + proj_arg p - #|pars| = proj_arg p by lia.
    + by case: (welltyped_proj_prod_false _ wfΣ _ HPT _ _ _ _ Hwc).
    + by case: (welltyped_proj_prod_false _ wfΣ _ HPT _ _ _ _ Hwc).
  - (* Lproj on an accumulator: the projection atom *)
    move=> {}ρ p c a args _ IHc ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_proj => Hwt Hr0.
    have [tc [Hc' Hdc]] := IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    exists (tProj p tc); split.
      by apply: redp_sq_trans Hr0 _; apply: redp_proj_c_sq.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_proj.
  - (* Lcofix *)
    move=> {}ρ init defs ι t σ /otr_Lcofix_inv [mfix [Hs Hd]] Hρ Hc0 Hwt.
    have [Hc [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt.
    exists (subst σ 0 (inst_term ι (tCoFix mfix init))); split => //.
    exact: (den_cofix_gen _ _ _ _ _ _ _ [] [] Hρ Hd (Forall2_nil _) Hc).
  - (* Lcase on a cofixpoint forced to a constant constructor *)
    move=> {}ρ ci pt sc brs ρc defs i args tag b {}v _ IHsc _ IHf Hnth _ IHb ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
      by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
    have [tc0 [Hc1 Hdc0]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                    (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) ∥.
      exact: redp_case_c_sq Hc1.
    have [tc [Hfc Hdc]] := (IHf _ Hdc0).1 _ _ _ (wt_redp_sq Hwt Hred0).
    have Hred := redp_sq_trans Hred0 Hfc.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
      by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    rw (ctor_info_int_tag _ _ _ _ _ _ Hi) in Hnth.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c' u
                    (inst_brs ι tbrs) br' pars [] σ Hbr'.
    rw Hctx' Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    rw Hbb in Hiota.
    have Hcbr : ι = None \/ closedn #|σ| (bbody br).
      case: Hcb => [->|H]; [by left|right].
      by have := test_branches_nth _ _ _ _ _ H Hbr; rw Hctx.
    have [t' [Ht' Hd]] := IHb _ _ _ Eb Hρ Hcbr (wt_redp_sq Hwc (sq_red1p Hiota)).
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    by apply: redp_sq_trans Hred _; apply: redp_sq_trans (sq_red1p Hiota) Ht'.
  - (* Lcase on a cofixpoint forced to a block *)
    move=> {}ρ ci pt sc brs ρc defs i args tag vs ids b {}v _ IHsc _ IHf Htag0 Hnth _ IHb ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
      by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
    have [tc0 [Hc1 Hdc0]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                    (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) ∥.
      exact: redp_case_c_sq Hc1.
    have [tc [Hfc Hdc]] := (IHf _ Hdc0).1 _ _ _ (wt_redp_sq Hwt Hred0).
    have Hred := redp_sq_trans Hred0 Hfc.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
      try by lia.
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    move: Hnth; rw /= Htag Hbs => -[_ ?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
    have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
      by apply: inst_env_app Hρ; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p))
                   (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))
                 ⇝ subst (List.rev ts ++ σ) 0 (inst_term ι (bbody br)).
      rw -Hbb; apply: iota_subst; [exact: Hbr' | by rw Hctx' | | by rw Hnpar].
      by rw Hctx' Hlen Ha (Forall2_length Hvs).
    have Hcbr : ι = None \/ closedn #|List.rev ts ++ σ| (bbody br).
      case: Hcb => [->|H]; [by left|right].
      have := test_branches_nth _ _ _ _ _ H Hbr.
      by rw length_app List.length_rev -(Forall2_length Hvs) -Ha -Hlen.
    have [t' [Ht' Hd]] := IHb _ _ _ Eb Hρ' Hcbr (wt_redp_sq Hwc (sq_red1p Hiota)).
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    by apply: redp_sq_trans Hred _; apply: redp_sq_trans (sq_red1p Hiota) Ht'.
  - (* Lcase on a cofixpoint forced to an accumulator *)
    move=> {}ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf ι t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
      subst brs pt.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_case => Hwt Hr0.
    have Hcsc : ι = None \/ closedn #|σ| c.
      by case: Hc => [->|/= /andP [/andP [_ ?] _]]; [left|right].
    have [tc0 [Hc1 Hdc0]] := IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                    (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) ∥.
      exact: redp_case_c_sq Hc1.
    have [tc [Hfc Hdc]] := (IHf _ Hdc0).1 _ _ _ (wt_redp_sq Hwt Hred0).
    have Hred := redp_sq_trans Hred0 Hfc.
    exists (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
              (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))).
    split; first by apply: redp_sq_trans Hr0 _.
    apply: (den_accu _ _ [] _ []) => //.
    apply: da_switch_gen; try eassumption.
    by case: Hc => [->|/= /andP [/andP [? _] ?]]; [left|right; apply/andP].
  - (* Lproj on a cofixpoint forced to a block *)
    move=> {}ρ p c ρc defs i args tag vs {}v _ IHc _ IHf Hnth ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_proj => Hwt Hr0.
    have [tc1 [Hc1 Hdc1]] := IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    have Hred1 : ∥ Σ ;;; Γ |- subst σ 0 (tProj p (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: redp_proj_c_sq.
    have [tc [Hfc Hdc]] := (IHf _ Hdc1).2 _ (wt_redp_sq Hwt Hred1).
    have Hred := redp_sq_trans Hred1 Hfc.
    have Hwc := wt_redp_sq Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                     | vd A ρ' σ' n b na B0 |  |  |  |  |  | vd A ρ' u σ' n b na B0 |  |  |  |  |  |]; subst.
    + have [Hind [Hc2 [Hnp _]]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwc Hi.1; subst.
      have [targ [Htarg Hd]] := Forall2_nth_error_Some _ _ Hvs Hnth.
      exists targ; split => //.
      apply: redp_sq_trans Hr0 _; apply: redp_sq_trans Hred _.
      apply: sq_red1p; apply: red_proj.
      rw nth_error_app2; first lia.
      by have -> : proj_npars p + proj_arg p - #|pars| = proj_arg p by lia.
    + by case: (welltyped_proj_prod_false _ wfΣ _ HPT _ _ _ _ Hwc).
    + by case: (welltyped_proj_prod_false _ wfΣ _ HPT _ _ _ _ Hwc).
  - (* Lproj on a cofixpoint forced to an accumulator *)
    move=> {}ρ p c ρc defs i args a aargs _ IHc _ IHf ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_proj => Hwt Hr0.
    have [tc1 [Hc1 Hdc1]] := IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    have Hred1 : ∥ Σ ;;; Γ |- subst σ 0 (tProj p (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: redp_proj_c_sq.
    have [tc [Hfc Hdc]] := (IHf _ Hdc1).2 _ (wt_redp_sq Hwt Hred1).
    have Hred := redp_sq_trans Hred1 Hfc.
    exists (tProj p tc); split.
      by apply: redp_sq_trans Hr0 _.
    by apply: (den_accu _ _ [] _ []) => //; apply: da_proj.
  - (* Lconst, defined: delta, then the evaluation of the body *)
    move=> {}ρ kn mask b {}v Hkn _ IHb ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
    have [_ [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc Hwt0.
    move: Hwt Hr0; rw inst_term_const0 => Hwt Hr0.
    have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc.1 _ _ _ Hkn.
    have Hδ : ∥ Σ ;;; Γ |- tConst kn [] ⇝p* body ∥.
      have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body) by exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
      by apply: sq_red1p; move: Hd; rw Hu.
    have Hwb : wt (subst [] 0 (inst_term None body)).
      by rw subst_empty; apply: wt_redp_sq Hwt Hδ.
    have [t' [Ht' Hd]] := IHb None _ _ Hb (Forall2_nil _) (or_introl erefl) Hwb.
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    by apply: redp_sq_trans Hδ _; rw subst_empty in Ht'.
  - (* Lconst, without compiled body: the constant atom *)
    move=> {}ρ kn _ ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    exists (tConst kn []); split; last by apply: (den_accu _ _ [] _ []) => //; apply: da_const.
    by move: Hr; rw inst_term_const0 => Hr; exact: Hr.
  - (* Lconst, polymorphic: the closure of the body applied to the instance *)
    move=> {}ρ kn u mask b vf u' {}v Hne Hkn Hvf _ Hu Happ IHapp ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
    have [_ [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc Hwt0.
    move: Hu Hwt Hr0; rw (inst_env_cur _ _ _ _ Hρ) => Hu; rw (inst_term_const _ _ _ _ Hu) => Hwt Hr0.
    have [decl [body [names [cstrs [Hdecl [Hbody [_ [_ Hb]]]]]]]] := Hcc.2 _ _ _ _ Hkn.
    have Hδ : ∥ Σ ;;; Γ |- subst σ 0 (tConst kn (Instance.of_level_instance u')) ⇝p*
                 subst_instance (Instance.of_level_instance u') body ∥.
      by apply: sq_red1p; exact: (@red_delta _ _ _ _ _ Hdecl _ Hbody).
    have Hcb : closedn 0 body by exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hdecl Hbody.
    have Hwb := wt_redp_sq Hwt Hδ.
    have [t' [Ht' Hd]] : exists t', ∥ Σ ;;; Γ |- subst_instance (Instance.of_level_instance u') body ⇝p* t' ∥ /\
                           denote v t'.
    { case: (mkLlam1_cases b) Hvf => [[ids [b' [Eb ->]]]|->] Hvf; inversion Hvf; subst.
      + have [Hn E] := otr_Llam_inv _ _ _ _ Hb.
        have Hl := otr_Llam_like _ _ _ _ Hb.
        by apply: (IHapp.2 (S #|ids|) b' u' body) => //; rw /= Nat.sub_0_r.
      + by apply: (IHapp.2 1 b u' body) => //=; [exact: ll_zero | rw lift0_p]. }
    exists t'; split => //; apply: redp_sq_trans Hr0 _.
    exact: redp_sq_trans Hδ Ht'.
  - (* Lconst with an instance, without compiled body *)
    move=> {}ρ kn u u' _ _ Hu ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    move: Hu Hr; rw (inst_env_cur _ _ _ _ Hρ) => Hu; rw (inst_term_const _ _ _ _ Hu) => Hr.
    exists (tConst kn (Instance.of_level_instance u')); split; first exact: Hr.
    exact: (den_const_inst _ _ _ [] []).
  - (* Luint: the literal *)
    move=> {}ρ i ι t σ /otr_Luint_inv Hs Hρ Hc Hwt.
    have [_ [_ Hr]] := sred_inst_wt _ _ _ _ Hs Hc Hwt.
    exists (tInt i); split; last exact: den_uint.
    by move: Hr; rw inst_term_int => Hr; exact: Hr.
  - (* Lprim on primitive integers: the arguments reduce to literals, then
       the rule of the operation ([prim_step]) *)
    move=> {}ρ kn op args xs r _ IHargs Hev ι t σ
      /otr_Lprim_inv [targs [Hs [Hop [Hlen Eargs]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_mkApps inst_term_const0 subst_mkApps => Hwt Hr0.
    have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    rw -map_subst_inst in Hwargs.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ ?]; right].
    have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs.
    have Hvs : Forall2 denote (map Vint xs) ts'.
      by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
    rw map_subst_inst in Hargs.
    have Hlen' : #|map (subst σ 0) (map (inst_term ι) targs)| = PrimOps.prim_arity op by rw !length_map.
    have Ets := denote_prim_args _ _ _ _ _ Hop Hlen' Hwt Hargs Hvs; subst ts'.
    exists (prim_res_term r); split; last first.
      by apply: (prim_res_denote _ (PrimOps.prim_res_kind_of op));
        [exists kn, op | exact: PrimOps.prim_op_eval_kind Hev].
    apply: redp_sq_trans Hr0 _.
    apply: redp_sq_trans (redp_mkApps_sq _ _ _ _ (sq_redp_refl _) Hargs) _.
    by constructor; apply: prim_step_redp; apply: prim_step_intro Hop Hev.
  - (* Lprim, fallback: the accumulator of the constant applied to the
       arguments *)
    move=> {}ρ kn op args vs _ IHargs _ _ ι t σ
      /otr_Lprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt Hr0]] := sred_inst_wt _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt Hr0; rw inst_term_mkApps inst_term_const0 subst_mkApps => Hwt Hr0.
    have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    rw -map_subst_inst in Hwargs.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ ?]; right].
    have [ts' [D [Hargs [Hvs' HD]]]] := IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs.
    have Hvs : Forall2 denote vs ts'.
      by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
    rw map_subst_inst in Hargs.
    exists (mkApps (tConst kn []) ts'); split.
      apply: redp_sq_trans Hr0 _.
      exact: redp_mkApps_sq (sq_redp_refl _) Hargs.
    by apply: den_accu => //; apply: da_const.
  - (* Lparray *)
    exact: eval_sound_parray.
  - (* Lcamlprim *)
    exact: eval_sound_camlprim.
  - (* Lcamlprim, fallback *)
    exact: eval_sound_camlprim_accu.
  - (* no arguments *)
    move=> {}ρ ι ts σ m [Hlen _] _ _ _; case: ts Hlen => // _.
    exists [], (fun _ => false); split; first by constructor.
    by split; first exact: dargs_Forall2.
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs He0 IHl _ IHls ι ts σ m [Hlen Hm] Hρ Hc Hwts.
    case: ts Hlen Hm Hc Hwts => [//|t0 ts0] [Hlen] Hm Hc Hwts.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have [Hc0 Hcs] : (ι = None \/ closedn #|σ| t0) /\ (ι = None \/ forallb (closedn #|σ|) ts0).
      by case: Hc => [->|/= /andP [? ?]]; [split; left|split; right].
    have Hm0 := Hm 0 t0 l0 erefl erefl.
    have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
    have Hmt : margs Σ (tl m) ts0 ls.
      by split => // i a l Ha Hl; rw Etl; exact: Hm (S i) a l Ha Hl.
    have [ts' [D [Hts' [[Hlen' Hds] HD]]]] := IHls _ ts0 σ (tl m) Hmt Hρ Hcs Hwts0.
    case: Hm0 => [Et0|[Hk0 El0]].
    + have [t' [Ht' Hd]] := IHl _ _ _ Et0 Hρ Hc0 Hwt0.
      exists (t' :: ts'), (fun i => if i is S j then D j else false).
      split; first by constructor.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      by move=> [|i] v t /=; [move=> [<-] [<-]|exact: Hds].
    + subst l0; exists (subst σ 0 (inst_term ι t0) :: ts'), (fun i => if i is S j then D j else true).
      split; first by constructor => //; exact: sq_redp_refl.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      move=> [|i] v t /=; last exact: Hds.
      by move=> [<-] _; inversion He0.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen Hev IHb; split; last first.
      move=> n0 b0 u t0 [Eρ En Eb] Evs Hl Hb0 Hc Hw; subst ρ n0 b0 vs.
      move: Hlen => /= Hn; subst n; rw /= lift0_p in Hb0.
      have [t' [Ht' Hd]] := IHb (Some u) t0 [] Hb0 (inst_env_nil Σ u) (or_intror Hc)
        ltac:(by rw subst_empty).
      by exists t'; split => //; rw subst_empty in Ht'.
    move=> t ts D d Hden Hvs HD Hd Hwt; subst n.
    have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
    have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
      clos_exact_junk_gen _ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb erefl Hvs HD Hd.
    rw -EM in Hwt *.
    exact: IHb _ _ _ HM Hρ' HcM Hwt.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt; split; last first.
      move=> n0 b0 u t0 [Eρ En Eb] Evs Hl Hb0 Hc Hw; subst ρ n0 b0 vs; rw /= in Hlt.
      exists (subst_instance (Instance.of_level_instance u) t0); split; first exact: sq_redp_refl.
      have := den_clos_inst Σ [] u [] [] t0 (n - 1) b (Forall2_nil _) (isubst_refl _) ltac:(lia) Hl Hb0 Hc.
      by rw subst_empty => H; exact: H.
    move=> t ts D d Hden Hvs HD Hd Hwt.
    have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
    exists (mkApps (subst σ0 0 (inst_term ι t0)) ts); split; first by exact: sq_redp_refl.
    exact: clos_partial_junk_gen Hρ Hc0 Hl Hb Hlt Hvs HD Hd.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 Hev1 IHb Happ IHapp; split; last first.
      move=> n0 b0 u t0 _ /(f_equal (@length _)); rw length_app /=.
      by case: vs1 vs2 Hne1 Hne2 {Hlen Hev1 IHb Happ IHapp} => [|? ?] [|? ?] //= _ _; lia.
    move=> t ts D d Hden Hvs HD Hd.
    have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt.
    have Hvs2 : Forall2 denote vs2 ts2.
      apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|vs1| + i)) => //.
      by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; lia.
    have HD1 : forall i, D i -> vdead (Vclos ρ n b) i by [].
    have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have [t1 [Ht1 Hd1]] : exists t1,
        ∥ Σ ;;; Γ |- mkApps (subst σ0 0 (inst_term ι t0)) ts1 ⇝p* t1 ∥ /\ denote v1 t1.
    { have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
        clos_exact_junk_gen _ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb Hlen Hvs1 HD1 Hd.
      rw -EM in Hwt1 *.
      exact: IHb _ _ _ HM Hρ' HcM Hwt1. }
    have Hred2 := redp_mkApps_f_sq ts2 Ht1.
    have [t' [Ht' Hd']] := IHapp.1 _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (wt_redp_sq Hwt Hred2).
    exists t'; split => //; exact: redp_sq_trans Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => i _; case ED: (D i) => //; move: (HD _ ED).
    inversion Hden as [| | | | ? ? h ts0 Ha Hts | | | | | | | | ? ? ? ts0 Hts | ? ? ? ts0 Hts
                       | ? ? ? ts0 Hts|]; subst;
      (eexists; split; [exact: sq_redp_refl|]);
      rw -mkApps_app; [apply: den_accu => // | apply: den_sort_inst | apply: den_ind_inst
                       | apply: den_const_inst]; exact: Forall2_app.
  - (* partial application of a fixpoint *)
    move=> {}ρ defs i args vs d Hne Hd Hle; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | ? u σ1 σ0 mfix ? ? ? ts0 Hρ Hs Hdefs Hargs
                       | | | | |]; subst;
      (eexists; split; [exact: sq_redp_refl|]);
      rw -mkApps_app; [apply: den_fix => // | apply: (den_fix_inst _ _ _ σ1) => //]; exact: Forall2_app.
  - (* a fixpoint stuck on an accumulator *)
    move=> {}ρ defs i args vs d a aargs Hne Hd Hnth; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: (Hdv) => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [Hc Et]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hden; subst t.
    have Hall := Forall2_app Hargs Hvs.
    have [tacc [Htacc Hdacc]] := Forall2_nth_error_Some _ _ Hall Hnth.
    exists (mkApps (mkApps (subst σ0 0 (inst_term ι (tFix mfix i))) (firstn (lf_rarg d) (ts0 ++ ts) ++ [tacc]))
              (skipn (S (lf_rarg d)) (ts0 ++ ts))).
    split.
      rw -!mkApps_app -app_assoc /= (firstn_skipn_middle _ _ Htacc).
      by exact: sq_redp_refl.
    apply: den_accu; last exact: Forall2_skipn.
    apply: da_fix_gen Hdacc Hρ Hdefs (Forall2_firstn _ _ _ _ Hall) Hd _ Hc.
    by apply: firstn_length_le; have := nth_error_Some_length Hnth; lia.
  - (* unfolding of a fixpoint, with exactly as many arguments as its body *)
    move=> {}ρ defs i args vs d ids b vr {}v Hne Hd Hbody Hnth Hctor Hlen Hev IHb;
      split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: Hdv => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
      fix_unfold_red_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : inst_env Σ (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
    rw -subst_saturate_inst Hn' in Hwt'.
    have [t' [Ht' Hd']] := IHb _ _ _ Hb Hρ' Hc' Hwt'.
    exists t'; split => //; apply: redp_sq_trans (sq_redp Hr) _.
    by rw -subst_saturate_inst Hn'.
  - (* unfolding of a fixpoint, with fewer arguments than its body *)
    move=> {}ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: Hdv => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
      fix_unfold_red_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
    have Hn' : #|ts'| = #|args ++ vs| by rw (Forall2_length Hall).
    exists (mkApps (subst σ' 0 (inst_term ι t0)) ts'); split; first exact: sq_redp Hr.
    rw -subst_saturate_inst -Hn'; apply: den_clos_gen.
    + by apply: inst_env_app Hσ'; apply: Forall2_rev.
    + lia.
    + exact: lam_like_rels.
    + by rw mkApps_lift_rels_add //; lia.
    + case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev; exact: closedn_lift_rels.
  - (* unfolding of a fixpoint, with more arguments than its body *)
    move=> {}ρ defs i args vs vs1 vs2 d ids b vr v1 {}v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
      Hev1 IHb Happ IHapp; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: Hdv => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
      fix_unfold_red_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : inst_env Σ (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts1 ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right].
      rw length_app List.length_rev Hn' Hlen1; exact: closedn_lift_rels.
    rw mkApps_app in Hwt'.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
    rw -subst_saturate_inst Hn' Hlen1 in Hwt1.
    have [t1 [Ht1 Hd1]] := IHb _ _ _ Hb Hρ' Hc' Hwt1.
    rw -Hlen1 -Hn' subst_saturate_inst in Ht1.
    have Hred2 := redp_mkApps_f_sq ts2 Ht1.
    have [t' [Ht' Hd']] := IHapp.1 _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (wt_redp_sq Hwt' Hred2).
    exists t'; split => //; apply: redp_sq_trans (sq_redp Hr) _; rw mkApps_app.
    exact: redp_sq_trans Hred2 Ht'.
  - (* application of a cofixpoint: accumulation *)
    move=> {}ρ defs i args vs ty0 bd0 ids0 b0 Hne _ _ _; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | ? u σ1 σ0 mfix ? ? ? ts0 Hρ Hs Hdefs Hargs
                       | | | |]; subst;
      (eexists; split; [exact: sq_redp_refl|]);
      rw -mkApps_app; [apply: den_cofix => // | apply: (den_cofix_inst _ _ _ σ1) => //]; exact: Forall2_app.
  - (* forcing a value that is not a cofixpoint *)
    move=> v _ t Hd; split => [ci p brs _|p _]; exists t; split => //;
      by exact: sq_redp_refl.
  - (* forcing a cofixpoint: [red_cofix_case] or [red_cofix_proj], the
       evaluation of the body, then the forcing of its value *)
    move=> {}ρ defs i args ty bd ids b {}v w Hd Hbody Hlen Hev IHb Hf IHf t Hden.
    have [ι [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hc0 [Hb Hall]]]]]]]]]]] :=
      cofix_unfold_gen _ _ _ _ _ _ _ _ _ Hden Hd Hbody; subst t.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : inst_env Σ (List.rev args ++ cofix_env ρ defs) (List.rev ts' ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
    have E : subst (List.rev ts' ++ σ') 0 (inst_term ι (mkApps (lift0 #|ids| t0) (rels #|ids|))) =
             mkApps (subst σ' 0 (inst_term ι t0)) ts' by rw -Hn' subst_saturate_inst.
    split => [ci p brs Hwt|p Hwt].
    + have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                     tCase ci p (mkApps (subst σ' 0 (inst_term ι t0)) ts') brs by exact: red_cofix_case Hunf.
      have Hwt1 := wt_redp_sq Hwt (sq_red1p Hstep).
      pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [t1 [Ht1 Hd1]] := IHb _ _ _ Hb Hρ' Hc' Hws.
      rw E in Ht1.
      have Hred2 : ∥ Σ ;;; Γ |- tCase ci p (mkApps (subst σ' 0 (inst_term ι t0)) ts') brs ⇝p*
                     tCase ci p t1 brs ∥.
        exact: redp_case_c_sq Ht1.
      have [t' [Ht' Hd']] := (IHf _ Hd1).1 _ _ _ (wt_redp_sq Hwt1 Hred2).
      exists t'; split => //.
      by apply: redp_sq_trans (sq_red1p Hstep) _; apply: redp_sq_trans Hred2 Ht'.
    + have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                     tProj p (mkApps (subst σ' 0 (inst_term ι t0)) ts') by exact: red_cofix_proj Hunf.
      have Hwt1 := wt_redp_sq Hwt (sq_red1p Hstep).
      pose proof (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [t1 [Ht1 Hd1]] := IHb _ _ _ Hb Hρ' Hc' Hws.
      rw E in Ht1.
      have Hred2 : ∥ Σ ;;; Γ |- tProj p (mkApps (subst σ' 0 (inst_term ι t0)) ts') ⇝p* tProj p t1 ∥.
        exact: redp_proj_c_sq Ht1.
      have [t' [Ht' Hd']] := (IHf _ Hd1).2 _ (wt_redp_sq Hwt1 Hred2).
      exists t'; split => //.
      by apply: redp_sq_trans (sq_red1p Hstep) _; apply: redp_sq_trans Hred2 Ht'.
Qed.

(** Code run in an instance [ι]: sound with respect to the reduction of
    the term instantiated by [ι] (closed by [σ] in an instance). *)
Lemma eval_sound_inst_all :
  (forall ρ l v, eval ρ l v ->
     forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0 ∘ inst_term ι) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote f t -> dargs Σ D vs ts ->
     (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝p* t' ∥ /\ denote v t') /\
  (forall v w, force v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote w t')).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
have [H1 [H2 [H3 H4]]] := eval_sound_gen.
by do !split => //; move=> f vs v Hf; exact: (H3 _ _ _ Hf).1.
Qed.

(** The key lemma, for well-typed terms: evaluation of code for a term is
    sound with respect to PCUIC reduction, up to denotation. *)
Lemma eval_sound_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
     exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ m, margs Σ m ts ls ->
     Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote f t -> dargs Σ D vs ts ->
     (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝p* t' ∥ /\ denote v t') /\
  (** forcing, under a match or a projection ([red_cofix_case],
      [red_cofix_proj]) *)
  (forall v w, force v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote w t')).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
have [H1 [H2 [H3 H4]]] := eval_sound_inst_all.
split; first by move=> ρ l v He t σ Ht Hρ Hwt; exact: (H1 _ _ _ He None t σ Ht Hρ (or_introl erefl) Hwt).
split; last by [].
by move=> ρ ls vs He ts σ m Hm Hρ Hwt; exact: (H2 _ _ _ He None ts σ m Hm Hρ (or_introl erefl) Hwt).
Qed.

Lemma eval_sound_wt ρ l v :
  eval ρ l v ->
  forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote v t'.
Proof. exact: eval_sound_all.1. Qed.

(** Soundness of evaluation, for any code of a term: in particular for the
    code the VM runs ([vm_lambda_of_term], OptimizeCorrect.v). The typing
    hypothesis replaces the ghost inductive of the first L1 model: the VM's
    [SWITCH] dispatches on the tag alone, which selects the right branch
    only on well-typed terms. *)
Theorem eval_sound_otr ρ l v t σ T :
  eval ρ l v -> otr t l -> Forall2 denote ρ σ ->
  Σ ;;; Γ |-x subst σ 0 t : T ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote v t'.
Proof. by move=> He Hl Hρ HT; apply: (eval_sound_wt _ _ _ He _ _ Hl Hρ (iswelltyped_x HT)). Qed.

End Sound.

End PrimTable.
