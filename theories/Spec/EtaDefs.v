(** * Eta: the definitions of the proof of [RewMeta.eta_inv_x]

    [RewMeta.eta_inv_x] (the inversions of the conversion with eta [=ηx]
    between typed types) follows from a Church–Rosser property of the
    extended reduction plus eta, and from the postponement of eta on typed
    terms. This file gives the objects of that proof; the argument is
    summarised in EtaInvFinal.v, the basic lemmas are in EtaBasic.v.

    ** Domain erasure ([erase_dom])

    Church–Rosser for beta-eta fails on terms with typed binders
    (Nederpelt: [λx:A.(λy:B.b) x] reduces to [λy:B.b] by eta and to
    [λx:A.b] by beta), and so does the one-sided simulation of eta by
    "equality up to domains": [λx:A.(λy:x.y) x] is not an eta-redex (the
    bound [x] occurs in a domain), while its domain-erased form is. The
    proof therefore works on DOMAIN-ERASED terms: [erase_dom t] replaces
    the domain of every [tLambda] by a fixed closed term [eta_dom], in
    every subterm (including the arguments of existential variables)
    except the binder contexts of a [tCase] ([pcontext], [bcontext]),
    which it keeps as they are: the conversion cannot change them (they
    are no stack positions, MetaRocq's [cumul_Case] compares them with
    [eq_context_upto_names], syntactic equality of the types; no
    reduction reads their assumption types), so erasing them would relate
    terms that are not convertible. Their let-bodies reach terms through
    [iota_red] and the variables of a branch; such reducts are erased
    again ([EtaBasic.erase_dom_iota_red]). It
    also forgets the relevance annotations that the conversion ignores
    ([ConvEta.relevance_step]): the binder annotations of [tLambda],
    [tProd], [tLetIn] and of (co)fixpoint functions become [eta_ann], the
    [ci_relevance] of a [tCase] becomes [Relevant] ([erase_ci]). An erased
    term ([erased t]: [erase_dom t = t]) has no variable in a lambda
    domain outside the contexts of its matches, so eta on it (which does
    not reach those contexts) is the eta of the pure lambda calculus. The
    domains of products are not erased: they are the components that
    [eta_heads_x] compares.

    ** The reductions

    - [eta1]: one eta step [λx:A. (lift0 1 t) x ⇝ t], under any
      [PCUICPosition] stack (as [RewRules.rew1]); [etas]: its closure;
      [peta]: parallel eta (Tait–Martin-Löf style, as [RewRules.prew]: a
      congruence on every position a stack reaches, plus [peta_eta]).
    - [eta_rule]: the auxiliary rules of a rule set (condition (4) of the
      left-hand sides, below): if [f p1 … pn ⇝ r] and [pn] is a pattern
      variable, then [f p1 … pn-1 ⇝ λy. r]; stated semantically: [t ⇝
      λy:D. r] whenever [(lift0 1 t) (tRel 0) ⇝ r], for any annotation and
      domain [D], and iterated ([er_eta]: two trailing variables). For the
      integer rules there is none (every argument is a literal). They
      close the critical pair of eta with a rule whose last argument is a
      variable (the arrays' [set A a i v] and [make A n d]):
      [λv. set A a i v] reduces to [set A a i] by eta and to
      [λv. a[i:=v]] by the rule, joined by [set A a i ⇝ λv. a[i:=v]].
      [rew_rules_plus R] is the rule set [R] with them; [red1xp], [redxp]
      its extended reduction.
    - [xe1 Σ Γ]: one step of the erased system: an extended step with the
      auxiliary rules followed by the erasure ([xe1_red]), or an eta step
      ([xe1_eta]); [xes] its closure; [xer1], [xers]: the first kind only.
      An extended step of an erased term erases to zero or one [xe1] step
      (EtaDom.v: [red1xp_erase_proof]).
    - [ejoin Σ Γ t u]: the erasures of [t] and [u] have [xes]-reducts equal
      up to universes ([compare_term Conv]). The proof shows that [=ηx]
      implies [ejoin] (between scoped terms without existential variable)
      and conversely.

    ** The condition on the rules ([rew_rules_eta])

    The user's condition on left-hand sides [f p1 … pn]: (1) each [pk] is
    a pattern variable, an integer or float literal, or an array literal
    whose fields are pattern variables; (2) left-linear; (3) [f] is a
    constant without body ([RewRules.rr_head]) occurring in no pattern;
    (4) if [pn] is a variable, the auxiliary rule [f p1 … pn-1 ⇝ λy. r] is
    used by the proof. Rule sets are relations ([RewRules.rew_rules]), not
    lists of patterns: [rew_rules_eta] states (1)–(4) as follows.
    - [re_pattern]: (1) and (2). A redex is [f] applied to the arguments
      [map2 rpat_fill ps xss] for patterns [ps] ([rpat]: a variable, an
      integer or float literal, or an array literal of a given universe
      and length whose type, default and values are variables), filled by
      the pieces [xss] (one list per argument; distinct pieces are
      distinct variables: linearity); the right-hand side is [subst0
      (concat xss) r] for a term [r] without existential variable; and
      every filling of the same patterns is a redex, with the same [r]
      (the instance of a pattern variable is arbitrary). EtaPattern.v
      derives from it what the proof uses: [re_erase] (no pattern looks
      into a lambda), [re_peta] (parallel eta steps inside the arguments
      of a left-hand side leave a left-hand side, with a parallel eta
      reduct as right-hand side) and [re_peta_inv] (the converse, for
      eta-expansions of the arguments that keep the literals literals);
    - [re_prim_type]: no rule has a primitive type constant at its head
      (part of (3), and what makes primitive types rigid, as in
      [eta_heads_x]);
    - [re_aux_prod]: (4) "the domain is read off [f]'s type": a typed
      partial application that has an auxiliary rule, iterated ones
      included ([er_eta]), has a product type. Stated for [eta_rule], not
      only for one trailing variable: with a rule [f x y z ⇝ c x x y z]
      for [f : A -> Ind], [f a y] is never typed, so the one-variable form
      says nothing of [f a]; yet [f a ⇝ λy z. c a a y z] and two eta steps
      give [c a a], and [match f a with c _ _ => nat -> nat end] would
      reduce to a product in the erased system only;
    - [re_ntrail], [re_ntrail_max], [re_ntrail_cover]: (4) is uniform: the
      rules of a head all end with the same number of pattern variables
      (counting, for a redex, the most general patterns it is an instance
      of). Without it the auxiliary rules of a head have several arities
      and their confluence with the rules is not reducible to that of
      [RewConfluence.redx_confluent] (rules [f 0 y z] and [f x 5 z]: the
      auxiliary redexes [f 0] and [f x 5]).
    Proved for the integer rules in EtaRulesPrim.v.

    ** Safe terms ([safe])

    Eta creates redexes at principal positions: [match (λx. c x) with …]
    reduces by eta to [match c with …], an iota-redex when [c] is a
    constructor; likewise a projection, the recursive argument of a
    fixpoint, and a literal argument of a rule ([λx. 5 x] reduces to [5]).
    So eta postponement is false on untyped terms. In a typed term no
    lambda sits at a principal position, and no literal is applied:
    [safe t] says so of every subterm a stack reaches. Typed terms are
    safe (EtaSafe.v: [typing_x_safe_proof]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From VMC.Spec Require Import RewRules RewTyping.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Domain erasure *)

(** The domain of an erased lambda: closed, without universe, normal. *)
Definition eta_dom : term := tVar "eta_dom"%bs.

(** The binder annotation of an erased lambda. *)
Definition eta_ann : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** The relevance of a match, erased. *)
Definition erase_ci (ci : case_info) : case_info :=
  {| ci_ind := ci.(ci_ind); ci_npar := ci.(ci_npar); ci_relevance := Relevant |}.

(** A (co)fixpoint function with its annotation erased. *)
Definition erase_def (f : term -> term) (d : def term) : def term :=
  {| dname := eta_ann; dtype := f d.(dtype); dbody := f d.(dbody); rarg := d.(rarg) |}.

Fixpoint erase_dom (t : term) : term :=
  match t with
  | tEvar ev l => tEvar ev (map erase_dom l)
  | tProd _ A B => tProd eta_ann (erase_dom A) (erase_dom B)
  | tLambda _ _ b => tLambda eta_ann eta_dom (erase_dom b)
  | tLetIn _ d A b => tLetIn eta_ann (erase_dom d) (erase_dom A) (erase_dom b)
  | tApp f a => tApp (erase_dom f) (erase_dom a)
  | tCase ci p c brs =>
      tCase (erase_ci ci) (map_predicate id erase_dom erase_dom id p)
        (erase_dom c) (map_branches erase_dom id brs)
  | tProj pr c => tProj pr (erase_dom c)
  | tFix mfix idx => tFix (map (erase_def erase_dom) mfix) idx
  | tCoFix mfix idx => tCoFix (map (erase_def erase_dom) mfix) idx
  | tPrim p => tPrim (map_prim erase_dom p)
  | _ => t
  end.

Definition erase_dom_ctx (Γ : context) : context := map_context erase_dom Γ.

(** A domain-erased term. *)
Definition erased (t : term) : Prop := erase_dom t = t.

(** ** Eta *)

(** One eta step, under any stack. *)
Inductive eta1 : term -> term -> Type :=
| eta1_head na A t : eta1 (tLambda na A (tApp (lift0 1 t) (tRel 0))) t
| eta1_ctx (π : stack) t u : eta1 t u -> eta1 (zipc t π) (zipc u π).

Definition etas : term -> term -> Type := clos_refl_trans eta1.

(** Parallel eta: the positions are those of [RewRules.prew] (not under
    [tEvar], nor in the contexts of a [tCase]). *)
Inductive peta : term -> term -> Type :=
| peta_eta na A t t' :
    peta t t' -> peta (tLambda na A (tApp (lift0 1 t) (tRel 0))) t'
| peta_rel n : peta (tRel n) (tRel n)
| peta_var i : peta (tVar i) (tVar i)
| peta_evar ev l : peta (tEvar ev l) (tEvar ev l)
| peta_sort s : peta (tSort s) (tSort s)
| peta_prod na A A' B B' :
    peta A A' -> peta B B' -> peta (tProd na A B) (tProd na A' B')
| peta_lambda na A A' b b' :
    peta A A' -> peta b b' -> peta (tLambda na A b) (tLambda na A' b')
| peta_letin na d d' A A' b b' :
    peta d d' -> peta A A' -> peta b b' -> peta (tLetIn na d A b) (tLetIn na d' A' b')
| peta_app f f' a a' : peta f f' -> peta a a' -> peta (tApp f a) (tApp f' a')
| peta_const kn ui : peta (tConst kn ui) (tConst kn ui)
| peta_inductive i ui : peta (tInd i ui) (tInd i ui)
| peta_construct i k ui : peta (tConstruct i k ui) (tConstruct i k ui)
| peta_case ci p p' c c' brs brs' :
    All2 peta p.(pparams) p'.(pparams) ->
    p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
    peta p.(preturn) p'.(preturn) ->
    peta c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × peta br.(bbody) br'.(bbody))
      brs brs' ->
    peta (tCase ci p c brs) (tCase ci p' c' brs')
| peta_proj p c c' : peta c c' -> peta (tProj p c) (tProj p c')
| peta_fix mfix mfix' idx :
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    peta (tFix mfix idx) (tFix mfix' idx)
| peta_cofix mfix mfix' idx :
    All2 (fun d d' => peta d.(dtype) d'.(dtype) × peta d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    peta (tCoFix mfix idx) (tCoFix mfix' idx)
| peta_prim p p' : onPrims peta eq p p' -> peta (tPrim p) (tPrim p').

(** ** The auxiliary rules and the extended rule set *)

Section Aux.
Context `{R : rew_rules}.

Inductive eta_rule (Σ : global_env) : term -> term -> Type :=
| er_rule na D t r :
    rew_step Σ (tApp (lift0 1 t) (tRel 0)) r -> eta_rule Σ t (tLambda na D r)
| er_eta na D t r :
    eta_rule Σ (tApp (lift0 1 t) (tRel 0)) r -> eta_rule Σ t (tLambda na D r).

End Aux.

(** [R] with its auxiliary rules. A definition, not an instance: the
    lemmas name it ([red1xp], [redxp]). *)
Definition rew_rules_plus (R : rew_rules) : rew_rules :=
  {| rew_step Σ t u := (@rew_step R Σ t u + @eta_rule R Σ t u)%type;
     rew_env := @rew_env R |}.

(** ** Equality up to universes, at full application

    [compare_term] compares the universe instances of an inductive type or
    a constructor with its variance only when it is applied to enough
    arguments ([global_variance]), else for equality; eta changes the
    number of arguments ([λx. C@{u1} x] and [λx. C@{u2} x] are related,
    [C@{u1}] and [C@{u2}] are not). [compare_eta] compares every inductive
    type and constructor as if fully applied: in [eta_variance_env Σ]
    every inductive has an arity without assumption, no parameter, and
    constructors without argument. *)
Definition eta_var_ctor (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := c.(cstr_args); cstr_indices := c.(cstr_indices);
     cstr_type := c.(cstr_type); cstr_arity := 0 |}.

Definition eta_var_ind (i : one_inductive_body) : one_inductive_body :=
  {| ind_name := i.(ind_name); ind_indices := i.(ind_indices); ind_sort := i.(ind_sort);
     ind_type := tSort i.(ind_sort); ind_kelim := i.(ind_kelim);
     ind_ctors := map eta_var_ctor i.(ind_ctors); ind_projs := i.(ind_projs);
     ind_relevance := i.(ind_relevance) |}.

Definition eta_var_mind (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := 0; ind_params := m.(ind_params);
     ind_bodies := map eta_var_ind m.(ind_bodies); ind_universes := m.(ind_universes);
     ind_variance := m.(ind_variance) |}.

Definition eta_var_decl (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl c
  | InductiveDecl m => InductiveDecl (eta_var_mind m)
  end.

Definition eta_variance_env (Σ : global_env) : global_env :=
  {| universes := Σ.(universes); declarations := map (on_snd eta_var_decl) Σ.(declarations);
     retroknowledge := Σ.(retroknowledge) |}.

Definition compare_eta {cf : checker_flags} (Σ : global_env) φ (t u : term) : Type :=
  compare_term (eta_variance_env Σ) φ Conv t u.

Section Red.
Context `{R : rew_rules}.

Definition red1xp (Σ : global_env) (Γ : context) (t u : term) : Type :=
  @red1x (rew_rules_plus R) Σ Γ t u.

Definition redxp (Σ : global_env) (Γ : context) (t u : term) : Type :=
  @redx (rew_rules_plus R) Σ Γ t u.

(** One step of the erased system. *)
Inductive xe1 (Σ : global_env) (Γ : context) : term -> term -> Type :=
| xe1_red t u : red1xp Σ Γ t u -> xe1 Σ Γ t (erase_dom u)
| xe1_eta t u : eta1 t u -> xe1 Σ Γ t u.

Definition xes (Σ : global_env) (Γ : context) : term -> term -> Type :=
  clos_refl_trans (xe1 Σ Γ).

(** Its extended steps alone. *)
Definition xer1 (Σ : global_env) (Γ : context) (t u : term) : Type :=
  ∑ u0, red1xp Σ Γ t u0 × (u = erase_dom u0).

Definition xers (Σ : global_env) (Γ : context) : term -> term -> Type :=
  clos_refl_trans (xer1 Σ Γ).

(** Joinability in the erased system, up to universes, comparing every
    inductive type and constructor as if fully applied ([compare_eta]). *)
Definition ejoin {cf : checker_flags} (Σ : global_env_ext) (Γ : context) (t u : term) : Type :=
  ∑ v w, [× xes Σ Γ (erase_dom t) v, xes Σ Γ (erase_dom u) w &
    compare_eta Σ.1 (global_ext_constraints Σ) v w].

End Red.

(** ** Safe terms *)

Definition is_prim_lit (t : term) : bool :=
  match t with tPrim _ => true | _ => false end.

(** The recursive argument of a fixpoint application, if present, is not
    a lambda. *)
Definition fix_rec_arg_ok (mfix : mfixpoint term) (idx : nat) (args : list term) : bool :=
  match nth_error mfix idx with
  | Some d =>
      match nth_error args d.(rarg) with
      | Some a => ~~ isLambda a
      | None => true
      end
  | None => true
  end.

(** No lambda at the principal position of this node, no applied literal. *)
Definition safe_here (t : term) : bool :=
  match t with
  | tCase _ _ c _ => ~~ isLambda c
  | tProj _ c => ~~ isLambda c
  | tApp (tPrim _) _ => false
  | tApp _ _ =>
      let (h, args) := decompose_app t in
      match h with
      | tFix mfix idx => fix_rec_arg_ok mfix idx args
      | _ => true
      end
  | _ => true
  end.

Definition safe (t : term) : Prop := forall π u, t = zipc u π -> safe_here u.

(** ** The environment: registered primitive types are rigid

    [EtaInv.prim_type_const] heads are compared like inductive types by
    [eta_heads_x]; that is only right if the constants registered for the
    primitive types are axioms ([primitive_invariants]: no body). MetaRocq's
    well-formedness does not say so ([primitive_constant] is a lookup in
    the retroknowledge). A registered constant may be undeclared (MetaRocq
    quotes the registration, not the declarations a term does not use):
    such a constant is neither typable nor unfoldable. *)
Definition prim_consts_wf (Σ : global_env) : Prop :=
  forall tag k cdecl, primitive_constant Σ tag = Some k -> declared_constant Σ k cdecl ->
    primitive_invariants tag cdecl.

(** ** The condition on the rules *)

(** The argument patterns of a left-hand side. *)
Inductive rpat : Type :=
| rp_var
| rp_int (i : PrimInt63.int)
| rp_float (f : PrimFloat.float)
| rp_array (u : Universe.t) (n : nat).

(** The number of pattern variables of a pattern. *)
Definition rpat_arity (p : rpat) : nat :=
  match p with
  | rp_var => 1
  | rp_int _ | rp_float _ => 0
  | rp_array _ n => S (S n)
  end.

(** A pattern filled with the instances of its variables (in the order:
    the array type, the default, the values). *)
Definition rpat_fill (p : rpat) (xs : list term) : term :=
  match p, xs with
  | rp_var, [a] => a
  | rp_int i, _ => tPrim (primInt; primIntModel i)
  | rp_float f, _ => tPrim (primFloat; primFloatModel f)
  | rp_array u _, ty :: d :: vs =>
      tPrim (primArray; primArrayModel
        {| array_universe := u; array_type := ty; array_default := d; array_value := vs |})
  | _, _ => tRel 0
  end.

(** [xss] has one instance list of the right length per pattern (an array
    pattern of length [n] has [n] values). *)
Definition rpat_inst (ps : list rpat) (xss : list (list term)) : Type :=
  All2 (fun p xs => #|xs| = rpat_arity p) ps xss.

(** The number of trailing pattern variables of a list of patterns. *)
Fixpoint rpat_nvars_rev (ps : list rpat) : nat :=
  match ps with rp_var :: ps => S (rpat_nvars_rev ps) | _ => 0 end.

Definition rpat_ntrail (ps : list rpat) : nat := rpat_nvars_rev (List.rev ps).

(** Every instance of the patterns [ps] at the head [kn] is a redex, with
    right-hand side [r]. *)
Definition rpat_rule `{R : rew_rules} (Σ : global_env) kn ui (ps : list rpat) (r : term) : Type :=
  forall xss, rpat_inst ps xss ->
    rew_step Σ (mkApps (tConst kn ui) (map2 rpat_fill ps xss)) (subst0 (concat xss) r).

Record rew_rules_eta `{R : rew_rules} {cf : checker_flags} : Type := {
  (** a redex is an instance of linear patterns, and every instance of
      the same patterns is a redex with the same right-hand side *)
  re_pattern Σ t u : rew_env Σ -> rew_step Σ t u ->
    ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
      u = subst0 (concat xss) r, rpat_inst ps xss, noevar r &
      forall xss', rpat_inst ps xss' ->
        rew_step Σ (mkApps (tConst kn ui) (map2 rpat_fill ps xss')) (subst0 (concat xss') r)];
  (** no rule at a primitive type constant *)
  re_prim_type (Σ : global_env) k cdecl tag ui args u : wf Σ -> rew_env Σ ->
    declared_constant Σ k cdecl -> primitive_invariants tag cdecl ->
    rew_step Σ (mkApps (tConst k ui) args) u -> False;
  (** an auxiliary rule, iterated or not, applies at a partial application
      of product type *)
  re_aux_prod (Σ : global_env_ext) Γ t T u : wf Σ -> rew_env Σ ->
    Σ ;;; Γ |-x t : T -> eta_rule Σ t u ->
    ∑ na D B, Σ ;;; Γ |- T ⇝x* tProd na D B;
  (** uniformity of the auxiliary rules: the rules of a head [kn] end with
      the same number [re_ntrail Σ kn] of pattern variables (at most that
      many, and every redex is an instance of patterns with that many), so
      that the auxiliary rules of [kn] all have [re_ntrail Σ kn] fewer
      arguments than its rules *)
  re_ntrail : global_env -> kername -> nat;
  re_ntrail_max Σ kn ui ps r : rew_env Σ -> rpat_rule Σ kn ui ps r ->
    rpat_ntrail ps <= re_ntrail Σ kn;
  re_ntrail_cover Σ t u : rew_env Σ -> rew_step Σ t u ->
    ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
      u = subst0 (concat xss) r, rpat_inst ps xss, noevar r, rpat_rule Σ kn ui ps r &
      re_ntrail Σ kn <= rpat_ntrail ps] }.

Arguments rew_rules_eta R {cf}.
Existing Class rew_rules_eta.
