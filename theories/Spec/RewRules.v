(** * PCUIC extended with rewrite rules on symbols

    MetaRocq's reduction ([red1]) and conversion ([cumulSpec0]) are closed
    inductive types, without any notion of rewrite rule. Rocq's kernel
    has rules that MetaRocq lacks: those of the primitive operations
    ([kernel/primred.ml]: integers, floats, arrays, strings), which
    TemplateRocq quotes as axioms. This file extends PCUIC with a set of
    REWRITE RULES, given once for all as a parameter, so that each family
    of primitives only provides its rules ([PrimRed.prim_step] for the
    integers: instance [RewPrim.prim_rules]).

    ** Symbols and rules ([rew_rules])

    A symbol is a constant declared without body in [Σ] (an axiom for
    MetaRocq). A rule rewrites a left-hand side, a symbol applied to
    arguments, to a right-hand side: [rew_step Σ lhs rhs]. A rule set is
    the relation [rew_step] (each pair is an instance of a rule) and what
    the rules need of the environment ([rew_env Σ]: for the integers
    [PrimRed.prim_table_wf], the symbols are declared with their types).
    The rule set is a relation, not a finite list of first-order
    patterns: the primitive rules are infinite families indexed by
    literals ([add (tInt n) (tInt m) ⇝ tInt (n + m)] for all [n], [m]),
    and the array rules have arbitrary subterms in both sides
    ([Arrayget]: [get A [| a; b | d |] 0 ⇝ a]). It is a type class, as
    [PrimRed.prim_table], so that the notations below find it.

    The conditions of a rewrite system added to a type theory are the
    record [rew_rules_ok] (syntactic) and [RewTyping.rew_rules_typed]
    (type preservation of each rule):
    - left-hand sides are symbols applied to arguments ([rr_head]), with
      a fixed number of arguments per symbol ([rr_arity]): a left-hand
      side is not a MetaRocq redex (a constant without body is not a
      [red1] head redex), the only [red1] steps from it are inside its
      arguments, and no rule overlaps another at a prefix;
    - the rules do not overlap each other: determinism ([rr_det]);
    - stability under substitution ([rr_inst], which covers lifting,
      renaming and [subst]) and universe instantiation
      ([rr_subst_instance]: the array operations are universe
      polymorphic), and under environment extension ([rr_extends]);
    - the free variables of a right-hand side are among those of its
      left-hand side ([rr_on_free_vars]); sides are NOT assumed closed;
    - steps inside a left-hand side: a MetaRocq step inside the
      arguments ([rr_red1]), or parallel rule steps inside them
      ([rr_prew], with the parallel rule reduction [prew]), leave an
      instance of the same symbol's rules whose right-hand side is a
      reduct of the old one (several steps, or one parallel step:
      [Arraymake] duplicates its default). These are the critical pair
      conditions of an orthogonal system, and what confluence by
      commutation with MetaRocq's reduction needs
      (RewConfluence.v);
    - rule steps create no existential variable ([rr_noevar]), and are
      stable under the replacement of every existential variable by a
      fixed closed term ([rr_erase], [erase_evars]): the passage from the
      declarative to the reduction-based conversion needs it
      (RewMetaCumulWs.v; counterexample at [rew_rules_erase]);
    - compatibility with equality up to universes ([rr_eq_term]).

    ** How Rocq's rules fit

    - Primitives ([Primred.red_prim_aux]): each operation [op] is a
      symbol (a [Primitive] constant); its rule is the family
      [op a1 .. an ⇝ red_prim op a1 .. an] over the arguments of the shape
      the kernel demands (literals for [Kwhnf] arguments, anything for
      the [Kparam] type arguments of the array operations), with [n] the
      arity of [CPrimitives] ([rr_arity]). The kernel reduces [Kwhnf]
      arguments to weak head normal form first: here that is the
      congruence closure. Results are literals, registered constructors
      ([bool], [comparison], [carry], [prod], the float classes), or
      arrays built from the arguments; [get]/[default] return a subterm
      of an argument (under [lift] in the kernel's closures, nothing in
      de Bruijn syntax). The universe instance of the polymorphic array
      symbols is carried to the result ([E.mkArray env u]).
    - Rocq's [Rewrite Rule]s (kernel [Declarations.rewrite_rule]: a
      symbol declared by [Symbol], left-hand side = the symbol applied to
      patterns, possibly with eliminations, holes and universe level
      variables; right-hand side a term over the pattern variables): one
      rule instance per substitution of the pattern variables. With
      left-linear patterns and holes for the variables, [rr_inst],
      [rr_subst_instance], [rr_on_free_vars] hold by construction; a
      symbol with rules applied to fewer arguments than its patterns is
      covered by [rr_arity] only when all its rules have the same number
      of arguments; left-hand sides with eliminations after the symbol
      ([match], projections: [s x .(proj) ⇝ ...]) are not symbol
      applications and are NOT covered by [rr_head]; non-left-linear
      rules (allowed by Rocq up to conversion) and rules that overlap
      (Rocq checks confluence only optionally, with [Rewrite Rules
      Confluence]) do not satisfy [rr_det]/[rr_red1_args]; type
      preservation is checked by Rocq rule by rule, as
      [RewTyping.rew_rules_typed] requires.

    ** The extended relations

    - [red1x], [redx] ([Σ ;;; Γ |- t ⇝x u], [⇝x*]): [red1] plus the rule
      steps, closed under every one-hole context ([PCUICPosition]'s
      stacks), as [PrimRed.red1p]. [rew1], [rews]: the rule steps alone
      under contexts.
    - [cumulSpecx] ([Σ ;;; Γ ⊢ t ≤x[pb] u]): a copy of MetaRocq's
      [cumulSpec0] with one more constructor, [cumulx_rew], for a rule
      step. It has no eta: it is the conversion of the extended typing
      judgment ([RewTyping.typing_x]), for which subject reduction must
      hold, and eta breaks it with cumulativity. Being a copy constructor
      by constructor, MetaRocq's proofs by induction on [cumulSpec0]
      carry over with one more case; [cumulSpec0_cumulSpecx] is the
      inclusion.
    - [ws_cumul_pb_x]: the copy of MetaRocq's well-scoped algorithmic
      cumulativity [ws_cumul_pb] (common reducts up to [compare_term])
      with [red1x] for [red1].
    - [convSpecηx] ([=ηx]), [cumulSpecηx] ([≤ηx]), [pbηx]: the conversion
      with eta of the main theorems, generalising [PrimRed.convSpecηp],
      [cumulSpecηp], [pbηp] (same constructors, [rew_step] for
      [prim_step]; [RewPrim] proves they coincide for the integers).

    ** Confluence

    Proved in RewConfluence.v ([redx_confluent]) from MetaRocq's
    [PCUICConfluence.red_confluence], by Hindley–Rosen: the rules alone
    are confluent (RewParConfl.v: [prew] has the diamond property) and
    commute with MetaRocq's reduction (RewCommute.v: a [red1] step and a
    [prew] step close). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICWellScopedCumulativity PCUICPosition PCUICSigmaCalculus PCUICWeakeningEnv
     PCUICClosedTyp PCUICParallelReduction PCUICConfluence PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import ConvEta CumulEta ConvEtaWeak.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Rule sets *)

Class rew_rules : Type := {
  (** the head rewrite steps *)
  rew_step : global_env -> term -> term -> Type;
  (** what the rules need of the environment (e.g. the primitive
      constants are declared with their types) *)
  rew_env : global_env -> Prop }.

(** ** Extended one-step and multi-step reduction *)

Inductive red1x `{R : rew_rules} (Σ : global_env) (Γ : context) : term -> term -> Type :=
| red1x_red1 t u : red1 Σ Γ t u -> red1x Σ Γ t u
| red1x_rew t u : rew_step Σ t u -> red1x Σ Γ t u
| red1x_ctx (π : stack) t u :
    red1x Σ (Γ ,,, stack_context π) t u -> red1x Σ Γ (zipc t π) (zipc u π).

Definition redx `{R : rew_rules} (Σ : global_env) (Γ : context) : term -> term -> Type :=
  clos_refl_trans (red1x Σ Γ).

Notation " Σ ;;; Γ |- t ⇝x u " := (red1x Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ |- t ⇝x* u " := (redx Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

(** Rule steps alone, under contexts. *)
Inductive rew1 `{R : rew_rules} (Σ : global_env) (Γ : context) : term -> term -> Type :=
| rew1_head t u : rew_step Σ t u -> rew1 Σ Γ t u
| rew1_ctx (π : stack) t u :
    rew1 Σ (Γ ,,, stack_context π) t u -> rew1 Σ Γ (zipc t π) (zipc u π).

Definition rews `{R : rew_rules} (Σ : global_env) (Γ : context) : term -> term -> Type :=
  clos_refl_trans (rew1 Σ Γ).

(** ** Extended specification cumulativity (no eta)

    Constructor by constructor MetaRocq's [cumulSpec0]
    (PCUICCumulativitySpec.v), plus [cumulx_rew]. *)

Reserved Notation " Σ ;;; Γ ⊢ t ≤x[ pb ] u" (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤x[ pb ]  u").

Local Unset Elimination Schemes.
Inductive cumulSpecx `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) Γ
    (pb : conv_pb) : term -> term -> Type :=
| cumulx_Trans : forall t u v,
    is_closed_context Γ -> is_open_term Γ u ->
    Σ ;;; Γ ⊢ t ≤x[pb] u ->
    Σ ;;; Γ ⊢ u ≤x[pb] v ->
    Σ ;;; Γ ⊢ t ≤x[pb] v
| cumulx_Sym : forall t u,
    Σ ;;; Γ ⊢ t ≤x[Conv] u ->
    Σ ;;; Γ ⊢ u ≤x[pb] t
| cumulx_Refl : forall t,
    Σ ;;; Γ ⊢ t ≤x[pb] t
| cumulx_Ind : forall i u u' args args',
    cumul_Ind_univ Σ pb i #|args| u u' ->
    All2 (fun t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) args args' ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤x[pb] mkApps (tInd i u') args'
| cumulx_Construct : forall i k u u' args args',
    cumul_Construct_univ Σ pb i k #|args| u u' ->
    All2 (fun t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) args args' ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤x[pb] mkApps (tConstruct i k u') args'
| cumulx_Sort : forall s s',
    compare_sort Σ pb s s' ->
    Σ ;;; Γ ⊢ tSort s ≤x[pb] tSort s'
| cumulx_Const : forall c u u',
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ≤x[pb] tConst c u'
| cumulx_Evar : forall e args args',
    All2 (fun t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) args args' ->
    Σ ;;; Γ ⊢ tEvar e args ≤x[pb] tEvar e args'
| cumulx_App : forall t t' u u',
    Σ ;;; Γ ⊢ t ≤x[pb] t' ->
    Σ ;;; Γ ⊢ u ≤x[Conv] u' ->
    Σ ;;; Γ ⊢ tApp t u ≤x[pb] tApp t' u'
| cumulx_Lambda : forall na na' ty ty' t t',
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ ty ≤x[Conv] ty' ->
    Σ ;;; Γ ,, vass na ty ⊢ t ≤x[Conv] t' ->
    Σ ;;; Γ ⊢ tLambda na ty t ≤x[pb] tLambda na' ty' t'
| cumulx_Prod : forall na na' a a' b b',
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ a ≤x[Conv] a' ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤x[pb] b' ->
    Σ ;;; Γ ⊢ tProd na a b ≤x[pb] tProd na' a' b'
| cumulx_LetIn : forall na na' t t' ty ty' u u',
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ t ≤x[Conv] t' ->
    Σ ;;; Γ ⊢ ty ≤x[Conv] ty' ->
    Σ ;;; Γ ,, vdef na t ty ⊢ u ≤x[Conv] u' ->
    Σ ;;; Γ ⊢ tLetIn na t ty u ≤x[pb] tLetIn na' t' ty' u'
| cumulx_Case indn : forall p p' c c' brs brs',
    cumul_predicate (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) (compare_universe Σ Conv) Γ p p' ->
    Σ ;;; Γ ⊢ c ≤x[Conv] c' ->
    cumul_branches (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) Γ p brs brs' ->
    Σ ;;; Γ ⊢ tCase indn p c brs ≤x[pb] tCase indn p' c' brs'
| cumulx_Proj : forall p c c',
    Σ ;;; Γ ⊢ c ≤x[Conv] c' ->
    Σ ;;; Γ ⊢ tProj p c ≤x[pb] tProj p c'
| cumulx_Fix : forall mfix mfix' idx,
    cumul_mfixpoint (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ≤x[pb] tFix mfix' idx
| cumulx_CoFix : forall mfix mfix' idx,
    cumul_mfixpoint (fun Γ t u => Σ ;;; Γ ⊢ t ≤x[Conv] u) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤x[pb] tCoFix mfix' idx
| cumulx_Prim p p' :
    onPrims (fun x y => Σ ;;; Γ ⊢ x ≤x[Conv] y) (compare_universe Σ Conv) p p' ->
    Σ ;;; Γ ⊢ tPrim p ≤x[pb] tPrim p'
| cumulx_beta : forall na t b a,
    Σ ;;; Γ ⊢ tApp (tLambda na t b) a ≤x[pb] b {0 := a}
| cumulx_zeta : forall na b t b',
    Σ ;;; Γ ⊢ tLetIn na b t b' ≤x[pb] b' {0 := b}
| cumulx_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    Σ ;;; Γ ⊢ tRel i ≤x[pb] lift0 (S i) body
| cumulx_iota : forall ci c u args p brs br,
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ ⊢ tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
      ≤x[pb] iota_red ci.(ci_npar) p args br
| cumulx_fix : forall mfix idx args narg fn,
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg args = true ->
    Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤x[pb] mkApps fn args
| cumulx_cofix_case : forall ip p mfix idx args narg fn brs,
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs
      ≤x[pb] tCase ip p (mkApps fn args) brs
| cumulx_cofix_proj : forall p mfix idx args narg fn,
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args) ≤x[pb] tProj p (mkApps fn args)
| cumulx_delta : forall c decl body (isdecl : declared_constant Σ c decl) u,
    decl.(cst_body) = Some body ->
    Σ ;;; Γ ⊢ tConst c u ≤x[pb] body@[u]
| cumulx_proj : forall p args u arg,
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤x[pb] arg
(** the extra rule *)
| cumulx_rew : forall t u,
    rew_step Σ t u ->
    Σ ;;; Γ ⊢ t ≤x[pb] u
where " Σ ;;; Γ ⊢ t ≤x[ pb ] u " := (@cumulSpecx _ _ Σ Γ pb t u) : type_scope.
Local Set Elimination Schemes.

(** The relation of the extended typing's cumulativity rule. *)
Definition cumulx `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) Γ :=
  cumulSpecx Σ Γ Cumul.
Definition convx `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) Γ :=
  cumulSpecx Σ Γ Conv.

(** ** Extended well-scoped algorithmic cumulativity

    MetaRocq's [ws_cumul_pb] (PCUICWellScopedCumulativity.v) with
    [red1x] for [red1]: common reducts up to [compare_term]. *)

Inductive ws_cumul_pb_x `{R : rew_rules} {cf : checker_flags} (pb : conv_pb)
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| wsx_compare (t u : term) :
    is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
    compare_term Σ.1 (global_ext_constraints Σ) pb t u -> ws_cumul_pb_x pb Σ Γ t u
| wsx_red_l (t u v : term) :
    is_closed_context Γ ->
    is_open_term Γ t -> is_open_term Γ u -> is_open_term Γ v ->
    red1x Σ Γ t v -> ws_cumul_pb_x pb Σ Γ v u -> ws_cumul_pb_x pb Σ Γ t u
| wsx_red_r (t u v : term) :
    is_closed_context Γ ->
    is_open_term Γ t -> is_open_term Γ u -> is_open_term Γ v ->
    ws_cumul_pb_x pb Σ Γ t v -> red1x Σ Γ u v -> ws_cumul_pb_x pb Σ Γ t u.

(** ** Extended conversion with eta (generalising [PrimRed.convSpecηp]) *)

Inductive convSpecηx `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) : term -> term -> Type :=
| convηx_eta t u :
    Σ ;;; Γ |- t =η u ->
    convSpecηx Σ Γ t u
| convηx_rew t u :
    rew_step Σ t u ->
    convSpecηx Σ Γ t u
| convηx_sym t u :
    convSpecηx Σ Γ t u ->
    convSpecηx Σ Γ u t
| convηx_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    convSpecηx Σ Γ t u ->
    convSpecηx Σ Γ u v ->
    convSpecηx Σ Γ t v
| convηx_ctx (π : stack) t u :
    convSpecηx Σ (Γ ,,, stack_context π) t u ->
    convSpecηx Σ Γ (zipc t π) (zipc u π).

Notation " Σ ;;; Γ |- t =ηx u " := (@convSpecηx _ _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

Inductive cumulSpecηx `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) : term -> term -> Type :=
| cumulηx_conv t u :
    Σ ;;; Γ |- t =ηx u ->
    cumulSpecηx Σ Γ t u
| cumulηx_spec t u :
    Σ ;;; Γ |- t <=s u ->
    cumulSpecηx Σ Γ t u
| cumulηx_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    cumulSpecηx Σ Γ t u ->
    cumulSpecηx Σ Γ u v ->
    cumulSpecηx Σ Γ t v.

Notation " Σ ;;; Γ |- t ≤ηx u " := (@cumulSpecηx _ _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

Definition pbηx `{R : rew_rules} {cf : checker_flags} (pb : conv_pb)
    (Σ : global_env_ext) (Γ : context) (t u : term) : Type :=
  match pb with
  | Conv => Σ ;;; Γ |- t =ηx u
  | Cumul => Σ ;;; Γ |- t ≤ηx u
  end.

(** ** Parallel rule reduction

    [prew Σ t u]: rule steps at any set of disjoint positions, in one go
    (Tait–Martin-Löf style, as MetaRocq's [pred1] for [red1]): congruence
    on every position a [PCUICPosition] stack reaches (so not under
    [tEvar], nor in the contexts of a [tCase]), and a rule step at a
    left-hand side whose arguments are reduced in parallel first
    ([prew_rule]). It is reflexive ([prew_refl]); its reflexive
    transitive closure is [rews] (RewConfluence.v). It is defined here
    because the condition [rr_prew] below mentions it. *)

Inductive prew `{R : rew_rules} (Σ : global_env) : term -> term -> Type :=
| prew_rule kn ui args args' u :
    All2 (prew Σ) args args' ->
    rew_step Σ (mkApps (tConst kn ui) args') u ->
    prew Σ (mkApps (tConst kn ui) args) u
| prew_rel n : prew Σ (tRel n) (tRel n)
| prew_var i : prew Σ (tVar i) (tVar i)
| prew_evar ev l : prew Σ (tEvar ev l) (tEvar ev l)
| prew_sort s : prew Σ (tSort s) (tSort s)
| prew_prod na A A' B B' :
    prew Σ A A' -> prew Σ B B' -> prew Σ (tProd na A B) (tProd na A' B')
| prew_lambda na A A' b b' :
    prew Σ A A' -> prew Σ b b' -> prew Σ (tLambda na A b) (tLambda na A' b')
| prew_letin na d d' A A' b b' :
    prew Σ d d' -> prew Σ A A' -> prew Σ b b' ->
    prew Σ (tLetIn na d A b) (tLetIn na d' A' b')
| prew_app f f' a a' :
    prew Σ f f' -> prew Σ a a' -> prew Σ (tApp f a) (tApp f' a')
| prew_const kn ui : prew Σ (tConst kn ui) (tConst kn ui)
| prew_inductive i ui : prew Σ (tInd i ui) (tInd i ui)
| prew_construct i k ui : prew Σ (tConstruct i k ui) (tConstruct i k ui)
| prew_case ci p p' c c' brs brs' :
    All2 (prew Σ) p.(pparams) p'.(pparams) ->
    p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
    prew Σ p.(preturn) p'.(preturn) ->
    prew Σ c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × prew Σ br.(bbody) br'.(bbody))
      brs brs' ->
    prew Σ (tCase ci p c brs) (tCase ci p' c' brs')
| prew_proj p c c' : prew Σ c c' -> prew Σ (tProj p c) (tProj p c')
| prew_fix mfix mfix' idx :
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    prew Σ (tFix mfix idx) (tFix mfix' idx)
| prew_cofix mfix mfix' idx :
    All2 (fun d d' => prew Σ d.(dtype) d'.(dtype) × prew Σ d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    prew Σ (tCoFix mfix idx) (tCoFix mfix' idx)
| prew_prim p p' : onPrims (prew Σ) eq p p' -> prew Σ (tPrim p) (tPrim p').

(** ** Terms without existential variables

    Confluence holds only on terms without [tEvar] (RewConfluence.v):
    MetaRocq's [red1] reduces inside the arguments of an existential
    variable ([evar_red]) but a [PCUICPosition] stack does not reach
    them, so no rule step happens there, and a beta step that moves a
    rule redex under a [tEvar] breaks confluence
    ([(λx. ?e[x]) c] with [c] a rule redex). MetaRocq's typing has no
    rule for [tEvar]: well-typed terms, contexts and environments have
    none. [noevar] also tests the contexts of [tCase], which [iota_red]
    turns into terms. *)

Fixpoint noevar (t : term) : bool :=
  match t with
  | tEvar _ _ => false
  | tProd _ A B | tLambda _ A B => noevar A && noevar B
  | tLetIn _ d A b => noevar d && noevar A && noevar b
  | tApp f a => noevar f && noevar a
  | tCase _ p c brs =>
      forallb noevar p.(pparams) && test_context noevar p.(pcontext) &&
      noevar p.(preturn) && noevar c &&
      forallb (fun br => test_context noevar br.(bcontext) && noevar br.(bbody)) brs
  | tProj _ c => noevar c
  | tFix mfix _ | tCoFix mfix _ => forallb (test_def noevar noevar) mfix
  | tPrim p =>
      match p.π2 return bool with
      | primArrayModel a =>
          noevar a.(array_type) && noevar a.(array_default) && forallb noevar a.(array_value)
      | _ => true
      end
  | _ => true
  end.

Definition noevar_ctx (Γ : context) : bool := test_context noevar Γ.

(** The bodies of the constants have no existential variable. *)
Definition noevar_env (Σ : global_env) : Prop :=
  forall kn cb b, declared_constant Σ kn cb -> cst_body cb = Some b -> noevar b.

(** The erasure of the existential variables: every [tEvar] (including
    those of the contexts of a [tCase]) is replaced by a fixed closed
    term without existential variable and without universe,
    [evar_hole]. Its properties are in RewMetaCumulWsErase.v. *)
Definition evar_hole : term := tVar "evar"%bs.

Fixpoint erase_evars (t : term) : term :=
  match t with
  | tEvar _ _ => evar_hole
  | tProd na A B => tProd na (erase_evars A) (erase_evars B)
  | tLambda na A b => tLambda na (erase_evars A) (erase_evars b)
  | tLetIn na d A b => tLetIn na (erase_evars d) (erase_evars A) (erase_evars b)
  | tApp f a => tApp (erase_evars f) (erase_evars a)
  | tCase ci p c brs =>
      tCase ci (map_predicate id erase_evars erase_evars (map_context erase_evars) p)
        (erase_evars c) (map_branches erase_evars (map_context erase_evars) brs)
  | tProj pr c => tProj pr (erase_evars c)
  | tFix mfix idx => tFix (map (map_def erase_evars erase_evars) mfix) idx
  | tCoFix mfix idx => tCoFix (map (map_def erase_evars erase_evars) mfix) idx
  | tPrim p => tPrim (map_prim erase_evars p)
  | _ => t
  end.

(** ** Structural conditions on a rule set *)

(** The condition on the rules: a left-hand side equal up to universes
    to a redex is a redex, with a right-hand side equal up to universes
    (left-hand sides are compared at [Conv]: the arguments of an
    application are). Not a consequence of the other conditions: a rule
    [f@{l1} ⇝ c] without the rule [f@{l2} ⇝ c], for two monomorphic
    levels [l1], [l2], satisfies them, and with the constraint
    [l1 = l2] breaks the transitivity of the conversion
    ([RewMetaRed.ws_x_trans]). *)
Definition rew_rules_eq_term `{R : rew_rules} : Type :=
  forall (Σ Σ' : global_env) (cu : conv_pb -> Universe.t -> Universe.t -> Prop)
    (cs : conv_pb -> sort -> sort -> Prop) t t' u,
    RelationClasses.Reflexive (cu Conv) -> RelationClasses.Reflexive (cs Conv) ->
    rew_step Σ t u -> eq_term_upto_univ Σ' cu cs Conv t t' ->
    ∑ u', rew_step Σ t' u' × eq_term_upto_univ Σ' cu cs Conv u u'.

(** The condition on the rules: a rule step is stable under the erasure
    of the existential variables. It holds when the left-hand sides have
    none (RewMetaCumulWs.v, [rew_rules_erase_noevar]), as for the integer
    rules ([RewPrim.prim_rules_ok]), and also for rules with pattern
    variables instantiated by terms with existential variables (the
    erasure acts as on the instance). It is needed by the passage from
    the declarative to the reduction-based extended conversion
    ([RewMetaCumulWs.rmb_cumul_ws_proof]), and is not a consequence of
    the other conditions: they allow a rule set with [h ⇝ k],
    [g ?e[h] ⇝ k1] and [g ?e[k] ⇝ k2] ([h], [k], [g], [k1], [k2]
    symbols without body, [k1], [k2] without rule), for which
    [k1 ≤x g ?e[h] ≤x g ?e[k] ≤x k2] ([cumulx_rew], the congruences of
    [tApp] and [tEvar]) between closed terms without [tEvar], while [k1]
    and [k2] are irreducible and different, so have no common reduct. *)
Definition rew_rules_erase `{R : rew_rules} : Type :=
  forall Σ t u, rew_step Σ t u -> rew_step Σ (erase_evars t) (erase_evars u).

Record rew_rules_ok `{R : rew_rules} : Type := {
  (** a redex is a constant without body applied to arguments *)
  rr_head Σ t u : rew_env Σ -> rew_step Σ t u ->
    exists kn ui args cb, [/\ t = mkApps (tConst kn ui) args,
      declared_constant Σ kn cb & cst_body cb = None];
  (** a head has a fixed number of arguments *)
  rr_arity Σ kn ui ui' args args' u u' :
    rew_step Σ (mkApps (tConst kn ui) args) u ->
    rew_step Σ (mkApps (tConst kn ui') args') u' -> #|args| = #|args'|;
  (** determinism *)
  rr_det Σ t u u' : rew_step Σ t u -> rew_step Σ t u' -> u = u';
  (** substitution (covers lifting, renaming and [subst]) *)
  rr_inst Σ σ t u : rew_step Σ t u -> rew_step Σ (inst σ t) (inst σ u);
  (** universe instantiation *)
  rr_subst_instance Σ ui t u :
    rew_step Σ t u -> rew_step Σ (subst_instance ui t) (subst_instance ui u);
  (** environment extension *)
  rr_extends Σ Σ' t u : extends Σ Σ' -> rew_step Σ t u -> rew_step Σ' t u;
  (** results have no more free variables than redexes *)
  rr_on_free_vars Σ P t u : rew_step Σ t u -> on_free_vars P t -> on_free_vars P u;
  (** commutation with MetaRocq's reduction inside a redex: a [red1]
      step inside the arguments of a left-hand side (the only [red1]
      steps from it: a symbol has no body) leaves a left-hand side,
      whose right-hand side is a reduct of the old one (several steps:
      [Arraymake] duplicates its default). Stated on the arguments, so
      that it does not depend on the uniqueness of declarations. The
      arguments and the context have well-formed case contexts
      ([on_free_vars xpredT]): a right-hand side may put the arguments
      under binders, and [lift] does not commute with the steps in a
      case context that is not closed ([PCUICWeakeningConv.weakening_red1]
      assumes it). *)
  rr_red1 Σ Γ kn ui args args' u : rew_env Σ ->
    on_ctx_free_vars xpredT Γ -> forallb (on_free_vars xpredT) args ->
    rew_step Σ (mkApps (tConst kn ui) args) u -> OnOne2 (red1 Σ Γ) args args' ->
    ∑ u', rew_step Σ (mkApps (tConst kn ui) args') u' × red Σ Γ u u';
  (** parallel rule steps inside the arguments of a redex leave a redex,
      whose right-hand side is a parallel reduct of the old one (the
      critical pairs of an orthogonal system are trivial) *)
  rr_prew Σ kn ui args args' u : rew_env Σ ->
    rew_step Σ (mkApps (tConst kn ui) args) u -> All2 (prew Σ) args args' ->
    ∑ u', rew_step Σ (mkApps (tConst kn ui) args') u' × prew Σ u u';
  (** rule steps create no existential variable *)
  rr_noevar Σ t u : rew_step Σ t u -> noevar t -> noevar u;
  (** compatibility with equality up to universes *)
  rr_eq_term : rew_rules_eq_term;
  (** stability under the erasure of the existential variables *)
  rr_erase : rew_rules_erase }.

Arguments rew_rules_ok R : clear implicits.

(** A class, so that the lemmas that need it find the instance of the
    rule set at hand ([RewPrim.prim_rules_ok]). *)
Existing Class rew_rules_ok.

(** ** Inversions of [eq_term_upto_univ] at type heads *)

Section EqInv.
Context (Σ : global_env) (cu : conv_pb -> Universe.t -> Universe.t -> Prop)
  (cs : conv_pb -> sort -> sort -> Prop).

Lemma eq_napp_prod_l pb napp na A B t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tProd na A B) t ->
  ∑ na' A' B', [× t = tProd na' A' B', eq_binder_annot na na',
    eq_term_upto_univ_napp Σ cu cs Conv 0 A A' & eq_term_upto_univ_napp Σ cu cs pb 0 B B'].
Proof.
move E: (tProd na A B) => t0 h; case: h E => // na0 na' a a' b b' hn ha hb [-> -> ->].
by exists na', a', b'.
Qed.

Lemma eq_napp_prod_r pb napp na A B t :
  eq_term_upto_univ_napp Σ cu cs pb napp t (tProd na A B) ->
  ∑ na' A' B', [× t = tProd na' A' B', eq_binder_annot na' na,
    eq_term_upto_univ_napp Σ cu cs Conv 0 A' A & eq_term_upto_univ_napp Σ cu cs pb 0 B' B].
Proof.
move E: (tProd na A B) => t0 h; case: h E => // na' na0 a a' b b' hn ha hb [-> -> ->].
by exists na', a, b.
Qed.

Lemma eq_napp_sort_l pb napp s t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tSort s) t -> ∑ s', (t = tSort s') × cs pb s s'.
Proof. move E: (tSort s) => t0 h; case: h E => // s0 s' hs [->]; by exists s'. Qed.

Lemma eq_napp_sort_r pb napp s t :
  eq_term_upto_univ_napp Σ cu cs pb napp t (tSort s) -> ∑ s', (t = tSort s') × cs pb s' s.
Proof. move E: (tSort s) => t0 h; case: h E => // s' s0 hs [->]; by exists s'. Qed.

Lemma eq_napp_ind_l pb napp i u t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tInd i u) t ->
  ∑ u', (t = tInd i u') × cmp_global_instance Σ cu pb (IndRef i) napp u u'.
Proof. move E: (tInd i u) => t0 h; case: h E => // i0 u0 u' hu [-> ->]; by exists u'. Qed.

Lemma eq_napp_ind_r pb napp i u t :
  eq_term_upto_univ_napp Σ cu cs pb napp t (tInd i u) ->
  ∑ u', (t = tInd i u') × cmp_global_instance Σ cu pb (IndRef i) napp u' u.
Proof. move E: (tInd i u) => t0 h; case: h E => // i0 u' u0 hu [-> ->]; by exists u'. Qed.

Lemma eq_mkApps_ind_l pb i u args t :
  eq_term_upto_univ Σ cu cs pb (mkApps (tInd i u) args) t ->
  ∑ u' args', [× t = mkApps (tInd i u') args',
    cmp_global_instance Σ cu pb (IndRef i) #|args| u u' &
    All2 (eq_term_upto_univ Σ cu cs Conv) args args'].
Proof.
move/eq_term_upto_univ_mkApps_l_inv => [u0 [l [[h1 h2] ->]]].
have [u' [-> hu]] := eq_napp_ind_l _ _ _ _ _ h1.
by exists u', l.
Qed.

Lemma eq_mkApps_ind_r pb i u args t :
  eq_term_upto_univ Σ cu cs pb t (mkApps (tInd i u) args) ->
  ∑ u' args', [× t = mkApps (tInd i u') args',
    cmp_global_instance Σ cu pb (IndRef i) #|args| u' u &
    All2 (eq_term_upto_univ Σ cu cs Conv) args' args].
Proof.
move/eq_term_upto_univ_mkApps_r_inv => [u0 [l [[h1 h2] ->]]].
have [u' [-> hu]] := eq_napp_ind_r _ _ _ _ _ h1.
by exists u', l.
Qed.


Lemma eq_napp_const_l pb napp kn ui t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tConst kn ui) t ->
  ∑ ui', (t = tConst kn ui') × cmp_universe_instance (cu Conv) ui ui'.
Proof. move E: (tConst kn ui) => t0 h; case: h E => // c u0 u' hu [-> ->]; by exists u'. Qed.

Lemma eq_napp_lambda_l pb napp na A b t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tLambda na A b) t ->
  ∑ na' A' b', [× t = tLambda na' A' b', eq_binder_annot na na',
    eq_term_upto_univ_napp Σ cu cs Conv 0 A A' & eq_term_upto_univ_napp Σ cu cs Conv 0 b b'].
Proof.
move E: (tLambda na A b) => t0 h; case: h E => // na0 na' a a' b0 b' hn ha hb [-> -> ->].
by exists na', a', b'.
Qed.

Lemma eq_napp_letin_l pb napp na d A b t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tLetIn na d A b) t ->
  ∑ na' d' A' b', [× t = tLetIn na' d' A' b', eq_binder_annot na na',
    eq_term_upto_univ_napp Σ cu cs Conv 0 d d',
    eq_term_upto_univ_napp Σ cu cs Conv 0 A A' & eq_term_upto_univ_napp Σ cu cs Conv 0 b b'].
Proof.
move E: (tLetIn na d A b) => t0 h; case: h E => // na0 na' d0 d' a a' b0 b' hn hd ha hb [-> -> -> ->].
by exists na', d', a', b'.
Qed.

Lemma eq_napp_app_l pb napp f a t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tApp f a) t ->
  ∑ f' a', [× t = tApp f' a', eq_term_upto_univ_napp Σ cu cs pb (S napp) f f' &
    eq_term_upto_univ_napp Σ cu cs Conv 0 a a'].
Proof.
move E: (tApp f a) => t0 h; case: h E => // f0 f' a0 a' hf ha [-> ->].
by exists f', a'.
Qed.

Lemma eq_napp_case_l pb napp ci p c brs t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tCase ci p c brs) t ->
  ∑ p' c' brs', [× t = tCase ci p' c' brs',
    eq_predicate (eq_term_upto_univ_napp Σ cu cs Conv 0) (cu Conv) p p',
    eq_term_upto_univ_napp Σ cu cs Conv 0 c c' &
    eq_branches (eq_term_upto_univ_napp Σ cu cs Conv 0) brs brs'].
Proof.
move E: (tCase ci p c brs) => t0 h; case: h E => // ci0 p0 p' c0 c' brs0 brs' hp hc hb [-> -> -> ->].
by exists p', c', brs'.
Qed.

Lemma eq_napp_proj_l pb napp pr c t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tProj pr c) t ->
  ∑ c', (t = tProj pr c') × eq_term_upto_univ_napp Σ cu cs Conv 0 c c'.
Proof. move E: (tProj pr c) => t0 h; case: h E => // p0 c0 c' hc [-> ->]; by exists c'. Qed.

Lemma eq_napp_fix_l pb napp mfix idx t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tFix mfix idx) t ->
  ∑ mfix', (t = tFix mfix' idx) × eq_mfixpoint (eq_term_upto_univ_napp Σ cu cs Conv 0) mfix mfix'.
Proof. move E: (tFix mfix idx) => t0 h; case: h E => // m m' i hm [-> ->]; by exists m'. Qed.

Lemma eq_napp_cofix_l pb napp mfix idx t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tCoFix mfix idx) t ->
  ∑ mfix', (t = tCoFix mfix' idx) × eq_mfixpoint (eq_term_upto_univ_napp Σ cu cs Conv 0) mfix mfix'.
Proof. move E: (tCoFix mfix idx) => t0 h; case: h E => // m m' i hm [-> ->]; by exists m'. Qed.

Lemma eq_napp_prim_l pb napp p t :
  eq_term_upto_univ_napp Σ cu cs pb napp (tPrim p) t ->
  ∑ p', (t = tPrim p') × onPrims (eq_term_upto_univ_napp Σ cu cs Conv 0) (cu Conv) p p'.
Proof. move E: (tPrim p) => t0 h; case: h E => // i i' hi [->]; by exists i'. Qed.

End EqInv.

(** ** Facts *)

Section Facts.
Context `{R : rew_rules} {cf : checker_flags}.
Implicit Types (Σ : global_env_ext) (Γ : context) (t u v : term) (pb : conv_pb).

(** [prew] is reflexive. *)
Lemma prew_refl (Σ : global_env) t : prew Σ t t.
Proof.
  elim/term_forall_list_ind: t => /=; try by constructor.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs.
    apply: prew_case => //.
    + by elim: hpar => *; constructor.
    + by elim: hbrs => // br brs' [_ h] _ ih; constructor.
  - move=> m n h; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> m n h; constructor.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> [? []] /= x h; constructor; try by constructor.
    move: h => [h1 [h2 h3]]; constructor => //.
    by elim: h3 => *; constructor.
Qed.

Lemma mkApps_tConst_tPrim kn ui args p : mkApps (tConst kn ui) args <> tPrim p.
Proof. by elim/(@rev_ind term): args => // a args _; rw mkApps_app. Qed.

(** A literal has no parallel rule reduct but itself. *)
Lemma prew_tPrim_int_inv (Σ : global_env) i t :
  prew Σ (tPrim (primInt; primIntModel i)) t -> t = tPrim (primInt; primIntModel i).
Proof.
  move E: (tPrim _) => t0 h; case: h E => //.
  - by move=> kn ui args args' u _ _ /esym /mkApps_tConst_tPrim.
  - move=> p p' h [e]; subst p.
    by move E: (primInt; primIntModel i) h => q h; case: h E.
Qed.

Lemma red1_red1x (Σ : global_env) Γ t u : red1 Σ Γ t u -> Σ ;;; Γ |- t ⇝x u.
Proof. exact: red1x_red1. Qed.

Lemma red_redx (Σ : global_env) Γ t u : red Σ Γ t u -> Σ ;;; Γ |- t ⇝x* u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1x_red1.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma rew_step_redx (Σ : global_env) Γ t u : rew_step Σ t u -> Σ ;;; Γ |- t ⇝x* u.
Proof. by move=> h; apply: rt_step; apply: red1x_rew. Qed.

Lemma redx_ctx (Σ : global_env) Γ π t u :
  Σ ;;; Γ ,,, stack_context π |- t ⇝x* u -> Σ ;;; Γ |- zipc t π ⇝x* zipc u π.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1x_ctx.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

(** MetaRocq's cumulativity is included in the extended one: each
    constructor of [cumulSpec0] is mapped to its copy. *)
Lemma cumulSpec0_cumulSpecx Σ Γ pb t u :
  Σ ;;; Γ ⊢ t ≤s[pb] u -> Σ ;;; Γ ⊢ t ≤x[pb] u.
Proof.
  move=> h.
  have undep A B (Rel : A -> B -> Type) (Q : A -> B -> Type) l l' (a : All2 Rel l l') :
    All2_dep (fun x y _ => Q x y) a -> All2 Q l l'.
  { by elim=> [|x y l0 l0' r rs q _ ih]; constructor. }
  have undep_fix Γ0 Δ l l' (H : All2 (fun x y : def term =>
      (Σ ;;; Γ0 ⊢ dtype x ≤s[Conv] dtype y) *
      (Σ ;;; Γ0 ,,, Δ ⊢ dbody x ≤s[Conv] dbody y × rarg x = rarg y ×
       eq_binder_annot (dname x) (dname y))) l l') :
    All2_dep (fun x y _ => (Σ ;;; Γ0 ⊢ dtype x ≤x[Conv] dtype y) *
       (Σ ;;; Γ0 ,,, Δ ⊢ dbody x ≤x[Conv] dbody y)) H ->
    All2 (fun x y : def term =>
      (Σ ;;; Γ0 ⊢ dtype x ≤x[Conv] dtype y) ×
      (Σ ;;; Γ0 ,,, Δ ⊢ dbody x ≤x[Conv] dbody y) × rarg x = rarg y ×
       eq_binder_annot (dname x) (dname y)) l l'.
  { by elim=> // x y l0 l0' [h1 [h2 [h3 h4]]] rs [d1 d2] _ ih; constructor. }
  elim/cumulSpec0_rect: h => {Γ pb t u}; intros; cbn beta in *.
  all: try solve [econstructor; eauto].
  all: repeat match goal with
         | H : All2_dep _ ?a |- _ =>
             lazymatch type of a with
             | All2 (cumulSpec0 _ _ _) _ _ => have := undep _ _ _ _ _ _ _ H; clear H
             end
         end.
  all: try solve [intros; econstructor; eauto].
  - move: Hp X => [hpar [hu [hctx hret]]] /= [dpar [_ dret]].
    apply: cumulx_Case => //.
    + by split; [exact: undep dpar|].
    + by elim: X1 => // x y l l' [e _] _ /= d _ ih; constructor.
  - by apply: cumulx_Fix; apply: (undep_fix _ _ _ _ _ X).
  - by apply: cumulx_CoFix; apply: (undep_fix _ _ _ _ _ X).
  - apply: cumulx_Prim; case: X => [i|f|s|a a' hre ed ety et _ d1 d2 d3]; constructor => //.
    exact: undep d3.
Qed.

Lemma red1x_convSpecηx Σ Γ t u : Σ ;;; Γ |- t ⇝x u -> Σ ;;; Γ |- t =ηx u.
Proof.
  induction 1.
  - by apply: convηx_eta; exact: red1_convSpecη.
  - exact: convηx_rew.
  - by apply: convηx_ctx.
Qed.

Lemma convSpecη_convSpecηx Σ Γ t u : Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- t =ηx u.
Proof. exact: convηx_eta. Qed.

Lemma cumulSpecη_cumulSpecηx Σ Γ t u : Σ ;;; Γ |- t ≤η u -> Σ ;;; Γ |- t ≤ηx u.
Proof.
  elim=> {t u} [t u h|t u h|t u v hΓ hu _ ih1 _ ih2].
  - by apply: cumulηx_conv; apply: convηx_eta.
  - exact: cumulηx_spec.
  - exact: cumulηx_trans ih1 ih2.
Qed.

Lemma pbη_pbηx pb Σ Γ t u : pbη pb Σ Γ t u -> pbηx pb Σ Γ t u.
Proof. by case: pb => /=; [exact: convSpecη_convSpecηx | exact: cumulSpecη_cumulSpecηx]. Qed.

(** Extended reduction keeps well-scopedness ([rr_on_free_vars] for the
    head rule; otherwise as [PrimRed.red1p_open]). *)
Lemma red1x_open (HR : rew_rules_ok R) Σ {wfΣ : wf Σ} Γ t u :
  Σ ;;; Γ |- t ⇝x u -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u _ ih] hΓ ht.
  - by apply: (red1_on_free_vars h ht); rw on_free_vars_ctx_on_ctx_free_vars.
  - exact: rr_on_free_vars HR _ _ _ _ h ht.
  - have [h1 h2 _] := on_free_vars_zipc _ _ _ ht.
    have hΓ' : is_closed_context (Γ ,,, stack_context π) by rw on_free_vars_ctx_app hΓ h2.
    have ht' : is_open_term (Γ ,,, stack_context π) t.
    { by rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ _)). }
    have := ih hΓ' ht'; move: ht.
    rw !is_open_term_closedn !closedn_zip length_app => /andP[-> _] /=.
    by rw Nat.add_comm.
Qed.

Lemma redx_open (HR : rew_rules_ok R) Σ {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝x* u -> is_open_term Γ u.
Proof.
  move=> hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: (red1x_open HR Σ Γ x y h hΓ hx).
  - exact: ih2 (ih1 hx).
Qed.

Lemma ws_x_open {Σ : global_env_ext} pb Γ t u : ws_cumul_pb_x pb Σ Γ t u ->
  [/\ is_closed_context Γ, is_open_term Γ t & is_open_term Γ u].
Proof. by case=> [? ? HΓ Ht Hu _|? ? ? HΓ Ht Hu _ _ _|? ? ? HΓ Ht Hu _ _ _]; split. Qed.

End Facts.
