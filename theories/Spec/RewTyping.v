(** * Typing of PCUIC extended with rewrite rules

    MetaRocq's typing judgment [PCUICTyping.typing] is a closed inductive
    type whose cumulativity rule ([type_Cumul]) hard-wires MetaRocq's
    [cumulSpec0]. With the head rules of a rule set ([RewRules.rew_rules]:
    the primitive operations), typing is not preserved by the extended
    reduction: with [x : P (eqb 1 1)], [g (eqb 1 1) x : bool] steps to
    [g true x], untypable since MetaRocq cannot convert [P (eqb 1 1)]
    to [P true]. Rocq's kernel types it: its conversion has the rules.

    ** The judgment, generic in the conversion ([typing_gen])

    [typing_gen cmp] is MetaRocq's [typing], constructor by constructor,
    with [cmp] in its cumulativity rule ([typeg_Cumul]): it is
    parametrised by the conversion. MetaRocq's own judgment is the
    instance [cmp := cumulSpec0 · · Cumul] ([typing_gen_spec]); the
    extended judgment [typing_x] ([Σ ;;; Γ |-x t : T]) is the instance
    [cmp := cumulSpecx · · Cumul] ([RewRules.cumulx]), for any rule set:
    integers, floats and arrays only give their rules. The premises
    that MetaRocq states with generic combinators are reused as they are
    ([lift_typing], [All_local_env], [ctx_inst], [case_side_conditions],
    [case_branch_typing], [primitive_typing_hyps], [on_def_type],
    [on_def_body]).

    ** What is reused from MetaRocq, and what is not

    - The environment layer is parametric in the conversion and the
      typing predicate ([EnvironmentTyping.GlobalMaps]: [on_global_env
      Pcmp P], [on_global_decl], [lift_typing], [All_local_env]): the
      well-formedness of an environment for the extended system is
      [on_global_env cumulSpecx_pb (lift_typing typing_x)] ([wf_x]),
      without any copy, and MetaRocq's [on_global_env_impl_config]
      transports [wf] to it ([wf_wf_x]). The lemmas of
      [DeclarationTyping]'s [Properties] section
      ([declared_constant_to_gen], ...) are stated for any [Pcmp], [P]
      and apply to [wf_x] as they are.
    - The only functor over the module type [EnvironmentTyping.Typing] is
      [EnvironmentTyping.DeclarationTyping] (instantiated by PCUICTyping
      and by TemplateRocq's Typing). It gives [isType], [isTypeRel],
      [type_local_decl], [wf_local_rel] and the [_to_gen] lemmas, all one
      line on top of [GlobalMaps], and it can only be applied to a
      module whose [typing] is a closed constant: a rule set that is a
      section variable (the integer table [PrimRed.prim_table] is a
      [Context] of the development) cannot be passed to it. Those
      definitions are written here directly ([isType_x], [wf_local_x]).
    - None of PCUIC's metatheory is a functor: weakening, substitution,
      validity, inversion, confluence, subject reduction
      (PCUICWeakeningTyp, PCUICSubstitution, PCUICValidity,
      PCUICInversion, PCUICConfluence, PCUICSR, ...) are stated on
      [PCUICTyping.typing], [red1] and [cumulSpec0] themselves, and
      their induction principle [typing_ind_env] too. They cannot be
      instantiated; the facts the development needs for [typing_x] are
      the record [RewMeta.rew_meta].

    ** Type preservation of each rule ([rew_rules_typed])

    The last condition on a rule set: a rule step at the head preserves
    the type, in the extended judgment. It is what subject reduction
    needs beyond MetaRocq's own cases. For the integers it is
    [PrimRed.prim_step_typing]'s argument (the symbol's declared type
    [int -> int -> R], the spine, the type of the result), replayed with
    the extended inversion and spine lemmas ([RewMeta.prim_rules_typed]).

    ** Inclusions

    MetaRocq-typed terms are [typing_x]-typed ([typing_typing_x]), and a
    MetaRocq-well-formed environment is [wf_x] ([wf_wf_x]): the main
    theorems keep MetaRocq's typing hypotheses on [Σ] and on the
    compared terms, and lift them by inclusion. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality PCUICPosition.
From VMC.Spec Require Import RewRules.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The judgment, generic in the cumulativity of its conversion rule *)

Reserved Notation " Σ ;;; Γ |-[ cmp ] t : T "
  (at level 50, Γ, t, T at next level, format "Σ  ;;;  Γ  |-[ cmp ]  t  :  T").

Inductive typing_gen {cf : checker_flags}
    (cmp : global_env_ext -> context -> term -> term -> Type)
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| typeg_Rel : forall n decl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    nth_error Γ n = Some decl ->
    Σ ;;; Γ |-[cmp] tRel n : lift0 (S n) decl.(decl_type)
| typeg_Sort : forall s,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    wf_sort Σ s ->
    Σ ;;; Γ |-[cmp] tSort s : tSort (Sort.super s)
| typeg_Prod : forall na A B s1 s2,
    lift_typing (typing_gen cmp) Σ Γ (j_vass_s na A s1) ->
    Σ ;;; Γ ,, vass na A |-[cmp] B : tSort s2 ->
    Σ ;;; Γ |-[cmp] tProd na A B : tSort (Sort.sort_of_product s1 s2)
| typeg_Lambda : forall na A t B,
    lift_typing (typing_gen cmp) Σ Γ (j_vass na A) ->
    Σ ;;; Γ ,, vass na A |-[cmp] t : B ->
    Σ ;;; Γ |-[cmp] tLambda na A t : tProd na A B
| typeg_LetIn : forall na b B t A,
    lift_typing (typing_gen cmp) Σ Γ (j_vdef na b B) ->
    Σ ;;; Γ ,, vdef na b B |-[cmp] t : A ->
    Σ ;;; Γ |-[cmp] tLetIn na b B t : tLetIn na b B A
| typeg_App : forall t na A B s u,
    Σ ;;; Γ |-[cmp] tProd na A B : tSort s ->
    Σ ;;; Γ |-[cmp] t : tProd na A B ->
    Σ ;;; Γ |-[cmp] u : A ->
    Σ ;;; Γ |-[cmp] tApp t u : B{0 := u}
| typeg_Const : forall cst u decl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    declared_constant Σ cst decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    Σ ;;; Γ |-[cmp] tConst cst u : decl.(cst_type)@[u]
| typeg_Ind : forall ind u mdecl idecl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    Σ ;;; Γ |-[cmp] tInd ind u : idecl.(ind_type)@[u]
| typeg_Construct : forall ind i u mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    Σ ;;; Γ |-[cmp] tConstruct ind i u : type_of_constructor mdecl cdecl (ind, i) u
| typeg_Case : forall ci p c brs indices ps mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps ->
    Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    case_side_conditions (fun Γ => All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ)
      (typing_gen cmp Σ) Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Γ => All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ)
      (typing_gen cmp Σ) Γ ci p ps mdecl idecl ptm brs ->
    Σ ;;; Γ |-[cmp] tCase ci p c brs : mkApps ptm (indices ++ [c])
| typeg_Proj : forall p c u mdecl idecl cdecl pdecl args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ |-[cmp] tProj p c : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
| typeg_Fix : forall mfix n decl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    fix_guard Σ Γ mfix ->
    nth_error mfix n = Some decl ->
    All (on_def_type (lift_typing1 (typing_gen cmp Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing_gen cmp Σ)) (fix_context mfix) Γ) mfix ->
    wf_fixpoint Σ mfix ->
    Σ ;;; Γ |-[cmp] tFix mfix n : decl.(dtype)
| typeg_CoFix : forall mfix n decl,
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    cofix_guard Σ Γ mfix ->
    nth_error mfix n = Some decl ->
    All (on_def_type (lift_typing1 (typing_gen cmp Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing_gen cmp Σ)) (fix_context mfix) Γ) mfix ->
    wf_cofixpoint Σ mfix ->
    Σ ;;; Γ |-[cmp] tCoFix mfix n : decl.(dtype)
| typeg_Prim p prim_ty cdecl :
    All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ ->
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    declared_constant Σ prim_ty cdecl ->
    primitive_invariants (prim_val_tag p) cdecl ->
    primitive_typing_hyps (typing_gen cmp Σ) Σ Γ p ->
    Σ ;;; Γ |-[cmp] tPrim p : prim_type p prim_ty
| typeg_Cumul : forall t A B s,
    Σ ;;; Γ |-[cmp] t : A ->
    Σ ;;; Γ |-[cmp] B : tSort s ->
    cmp Σ Γ A B ->
    Σ ;;; Γ |-[cmp] t : B
where " Σ ;;; Γ |-[ cmp ] t : T " := (@typing_gen _ cmp Σ Γ t T) : type_scope.

(** MetaRocq's judgment is the instance for [cumulSpec0]. *)
Definition cumulSpec_cmp {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :=
  cumulSpec0 Σ Γ Cumul.

(** ** Structural maps over the premises (transparent, for nested fixpoints) *)

Section MapLift.
Context {c c' : term -> term -> Type} {s s' : term -> sort -> Type}.
Context (fc : forall t T, c t T -> c' t T) (fs : forall t u, s t u -> s' t u).

Definition lift_sorting_map j (w : lift_sorting c s j) : lift_sorting c' s' j :=
  let '(wt, (u; (ws, e))) := w in
  ((match j_term j as o return option_default (fun tm => c tm (j_typ j)) o (unit : Type) ->
        option_default (fun tm => c' tm (j_typ j)) o (unit : Type) with
    | Some tm => fun x => fc tm (j_typ j) x
    | None => fun x => x end) wt,
   (u; (fs _ _ ws, e))).
End MapLift.

Definition lift_typing_map {P Q : term -> term -> Type} (f : forall t T, P t T -> Q t T) j
  (w : lift_typing0 P j) : lift_typing0 Q j :=
  lift_sorting_map f (fun t u => f t (tSort u)) j w.

Section MapLocal.
Context {P Q : context -> judgment -> Type} (f : forall Γ j, P Γ j -> Q Γ j).
Fixpoint All_local_env_map Γ (w : All_local_env P Γ) : All_local_env Q Γ :=
  match w in All_local_env _ Γ return All_local_env Q Γ with
  | localenv_nil => localenv_nil
  | @localenv_cons_abs _ Γ na t w h => localenv_cons_abs (All_local_env_map Γ w) (f _ _ h)
  | @localenv_cons_def _ Γ na b t w h => localenv_cons_def (All_local_env_map Γ w) (f _ _ h)
  end.
End MapLocal.

Section MapAll.
Context {A : Type} {P Q : A -> Type} (f : forall x, P x -> Q x).
Fixpoint All_mapT l (a : All P l) : All Q l :=
  match a in All _ l return All Q l with
  | All_nil => All_nil
  | All_cons x l px a => All_cons (f _ px) (All_mapT _ a)
  end.
End MapAll.

Section MapAll2i.
Context {A B : Type} {P Q : nat -> A -> B -> Type} (f : forall n x y, P n x y -> Q n x y).
Fixpoint All2i_mapT n l l' (a : All2i P n l l') : All2i Q n l l' :=
  match a in All2i _ _ l l' return All2i Q n l l' with
  | All2i_nil => All2i_nil
  | All2i_cons x y l r pxy a => All2i_cons (f _ _ _ pxy) (All2i_mapT (S n) _ _ a)
  end.
End MapAll2i.

Section MapCtxInst.
Context {P Q : context -> term -> term -> Type} (Γ : context) (f : forall t T, P Γ t T -> Q Γ t T).
Fixpoint ctx_inst_map inst Δ (c : ctx_inst P Γ inst Δ) : ctx_inst Q Γ inst Δ :=
  match c in ctx_inst _ _ inst Δ return ctx_inst Q Γ inst Δ with
  | ctx_inst_nil => ctx_inst_nil _ _
  | ctx_inst_ass na t i inst Δ h c => ctx_inst_ass _ _ na t i inst Δ (f _ _ h) (ctx_inst_map _ _ c)
  | ctx_inst_def na b t inst Δ c => ctx_inst_def _ _ na b t inst Δ (ctx_inst_map _ _ c)
  end.
End MapCtxInst.

Section MapPrim.
Context {cf : checker_flags} {P Q : context -> term -> term -> Type} (Σ : global_env_ext) (Γ : context)
  (f : forall t T, P Γ t T -> Q Γ t T).
Definition primitive_typing_hyps_map p (h : primitive_typing_hyps P Σ Γ p) :
  primitive_typing_hyps Q Σ Γ p :=
  match h in primitive_typing_hyps _ _ _ p return primitive_typing_hyps Q Σ Γ p with
  | prim_int_hyps i => prim_int_hyps _ _ _ i
  | prim_float_hyps f => prim_float_hyps _ _ _ f
  | prim_string_hyps s => prim_string_hyps _ _ _ s
  | prim_array_hyps a wfl hty hdef hvalue =>
      prim_array_hyps _ _ _ a wfl (f _ _ hty) (f _ _ hdef) (All_mapT (fun x => f x _) _ hvalue)
  end.
End MapPrim.

(** Monotonicity in the conversion: a structural recursion through the
    nested premises (the maps above), as MetaRocq's [typing_size]. *)
Section Impl.
Context {cf : checker_flags} (cmp cmp' : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext) (hcmp : forall Γ A B, cmp Σ Γ A B -> cmp' Σ Γ A B).

Fixpoint typing_gen_impl_fix Γ t T (d : Σ ;;; Γ |-[cmp] t : T) {struct d} : Σ ;;; Γ |-[cmp'] t : T.
Proof.
  pose WL := All_local_env_map (fun Γ j => lift_typing_map (typing_gen_impl_fix Γ) j).
  case: d.
  - move=> n decl a e; exact: typeg_Rel (WL _ a) e.
  - move=> s a hs; exact: typeg_Sort (WL _ a) hs.
  - move=> na A B s1 s2 hA hB.
    exact: typeg_Prod (lift_typing_map (typing_gen_impl_fix Γ) _ hA) (typing_gen_impl_fix _ _ _ hB).
  - move=> na A t0 B hA ht.
    exact: typeg_Lambda (lift_typing_map (typing_gen_impl_fix Γ) _ hA) (typing_gen_impl_fix _ _ _ ht).
  - move=> na b B t0 A hb ht.
    exact: typeg_LetIn (lift_typing_map (typing_gen_impl_fix Γ) _ hb) (typing_gen_impl_fix _ _ _ ht).
  - move=> t0 na A B s u hP ht hu.
    exact: typeg_App (typing_gen_impl_fix _ _ _ hP) (typing_gen_impl_fix _ _ _ ht)
      (typing_gen_impl_fix _ _ _ hu).
  - move=> cst u decl a hd hc; exact: typeg_Const (WL _ a) hd hc.
  - move=> ind u mdecl idecl a hd hc; exact: typeg_Ind (WL _ a) hd hc.
  - move=> ind i u mdecl idecl cdecl a hd hc; exact: typeg_Construct (WL _ a) hd hc.
  - move=> ci p c brs indices ps mdecl idecl predctx ptm hd hp hc [] ? ? ? wfp ? ? ? ii ? [] ? brs_ty.
    refine (@typeg_Case _ _ _ _ ci p c brs indices ps mdecl idecl hd (typing_gen_impl_fix _ _ _ hp)
      (typing_gen_impl_fix _ _ _ hc) _ _).
    + constructor => //; first exact: WL _ wfp.
      exact: ctx_inst_map (typing_gen_impl_fix Γ) _ _ ii.
    + constructor => //.
      refine (All2i_mapT _ _ _ _ brs_ty) => i cdecl br [e [w [h1 h2]]].
      exact: (e, (WL _ w, (typing_gen_impl_fix _ _ _ h1, typing_gen_impl_fix _ _ _ h2))).
  - move=> p c u mdecl idecl cdecl pdecl args hd hc hl.
    exact: typeg_Proj hd (typing_gen_impl_fix _ _ _ hc) hl.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: typeg_Fix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_gen_impl_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_gen_impl_fix _) _ h) _ hb) hw.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: typeg_CoFix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_gen_impl_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_gen_impl_fix _) _ h) _ hb) hw.
  - move=> p prim_ty cdecl a hp hd hi hh.
    exact: typeg_Prim (WL _ a) hp hd hi (primitive_typing_hyps_map _ _ (typing_gen_impl_fix Γ) _ hh).
  - move=> t0 A B s ht hB hAB.
    exact: typeg_Cumul (typing_gen_impl_fix _ _ _ ht) (typing_gen_impl_fix _ _ _ hB) (hcmp _ _ _ hAB).
Defined.
End Impl.

Lemma typing_gen_impl {cf : checker_flags} (cmp cmp' : global_env_ext -> context -> term -> term -> Type)
    Σ Γ t T :
  (forall Γ A B, cmp Σ Γ A B -> cmp' Σ Γ A B) ->
  Σ ;;; Γ |-[cmp] t : T -> Σ ;;; Γ |-[cmp'] t : T.
Proof. by move=> h; exact: typing_gen_impl_fix. Qed.

(** MetaRocq's [typing] and its copy coincide: the same structural
    recursion, from one judgment to the other. *)
Section Spec.
Context {cf : checker_flags} (Σ : global_env_ext).

Fixpoint typing_typing_gen_fix Γ t T (d : Σ ;;; Γ |- t : T) {struct d} : Σ ;;; Γ |-[cumulSpec_cmp] t : T.
Proof.
  pose WL := All_local_env_map (fun Γ j => lift_typing_map (typing_typing_gen_fix Γ) j).
  case: d.
  - move=> n decl a e; exact: typeg_Rel (WL _ a) e.
  - move=> s a hs; exact: typeg_Sort (WL _ a) hs.
  - move=> na A B s1 s2 hA hB.
    exact: typeg_Prod (lift_typing_map (typing_typing_gen_fix Γ) _ hA) (typing_typing_gen_fix _ _ _ hB).
  - move=> na A t0 B hA ht.
    exact: typeg_Lambda (lift_typing_map (typing_typing_gen_fix Γ) _ hA) (typing_typing_gen_fix _ _ _ ht).
  - move=> na b B t0 A hb ht.
    exact: typeg_LetIn (lift_typing_map (typing_typing_gen_fix Γ) _ hb) (typing_typing_gen_fix _ _ _ ht).
  - move=> t0 na A B s u hP ht hu.
    exact: typeg_App (typing_typing_gen_fix _ _ _ hP) (typing_typing_gen_fix _ _ _ ht)
      (typing_typing_gen_fix _ _ _ hu).
  - move=> cst u decl a hd hc; exact: typeg_Const (WL _ a) hd hc.
  - move=> ind u mdecl idecl a hd hc; exact: typeg_Ind (WL _ a) hd hc.
  - move=> ind i u mdecl idecl cdecl a hd hc; exact: typeg_Construct (WL _ a) hd hc.
  - move=> ci p c brs indices ps mdecl idecl predctx ptm hd hp hc [] ? ? ? wfp ? ? ? ii ? [] ? brs_ty.
    refine (@typeg_Case _ _ _ _ ci p c brs indices ps mdecl idecl hd (typing_typing_gen_fix _ _ _ hp)
      (typing_typing_gen_fix _ _ _ hc) _ _).
    + constructor => //; first exact: WL _ wfp.
      exact: ctx_inst_map (typing_typing_gen_fix Γ) _ _ ii.
    + constructor => //.
      refine (All2i_mapT _ _ _ _ brs_ty) => i cdecl br [e [w [h1 h2]]].
      exact: (e, (WL _ w, (typing_typing_gen_fix _ _ _ h1, typing_typing_gen_fix _ _ _ h2))).
  - move=> p c u mdecl idecl cdecl pdecl args hd hc hl.
    exact: typeg_Proj hd (typing_typing_gen_fix _ _ _ hc) hl.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: typeg_Fix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_typing_gen_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_typing_gen_fix _) _ h) _ hb) hw.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: typeg_CoFix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_typing_gen_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_typing_gen_fix _) _ h) _ hb) hw.
  - move=> p prim_ty cdecl a hp hd hi hh.
    exact: typeg_Prim (WL _ a) hp hd hi (primitive_typing_hyps_map _ _ (typing_typing_gen_fix Γ) _ hh).
  - move=> t0 A B s ht hB hAB.
    exact: typeg_Cumul (typing_typing_gen_fix _ _ _ ht) (typing_typing_gen_fix _ _ _ hB) hAB.
Defined.

Fixpoint typing_gen_typing_fix Γ t T (d : Σ ;;; Γ |-[cumulSpec_cmp] t : T) {struct d} : Σ ;;; Γ |- t : T.
Proof.
  pose WL := All_local_env_map (fun Γ j => lift_typing_map (typing_gen_typing_fix Γ) j).
  case: d.
  - move=> n decl a e; exact: type_Rel (WL _ a) e.
  - move=> s a hs; exact: type_Sort (WL _ a) hs.
  - move=> na A B s1 s2 hA hB.
    exact: type_Prod (lift_typing_map (typing_gen_typing_fix Γ) _ hA) (typing_gen_typing_fix _ _ _ hB).
  - move=> na A t0 B hA ht.
    exact: type_Lambda (lift_typing_map (typing_gen_typing_fix Γ) _ hA) (typing_gen_typing_fix _ _ _ ht).
  - move=> na b B t0 A hb ht.
    exact: type_LetIn (lift_typing_map (typing_gen_typing_fix Γ) _ hb) (typing_gen_typing_fix _ _ _ ht).
  - move=> t0 na A B s u hP ht hu.
    exact: type_App (typing_gen_typing_fix _ _ _ hP) (typing_gen_typing_fix _ _ _ ht)
      (typing_gen_typing_fix _ _ _ hu).
  - move=> cst u decl a hd hc; exact: type_Const (WL _ a) hd hc.
  - move=> ind u mdecl idecl a hd hc; exact: type_Ind (WL _ a) hd hc.
  - move=> ind i u mdecl idecl cdecl a hd hc; exact: type_Construct (WL _ a) hd hc.
  - move=> ci p c brs indices ps mdecl idecl predctx ptm hd hp hc [] ? ? ? wfp ? ? ? ii ? [] ? brs_ty.
    refine (@type_Case _ _ _ ci p c brs indices ps mdecl idecl hd (typing_gen_typing_fix _ _ _ hp)
      (typing_gen_typing_fix _ _ _ hc) _ _).
    + constructor => //; first exact: WL _ wfp.
      exact: ctx_inst_map (typing_gen_typing_fix Γ) _ _ ii.
    + constructor => //.
      refine (All2i_mapT _ _ _ _ brs_ty) => i cdecl br [e [w [h1 h2]]].
      exact: (e, (WL _ w, (typing_gen_typing_fix _ _ _ h1, typing_gen_typing_fix _ _ _ h2))).
  - move=> p c u mdecl idecl cdecl pdecl args hd hc hl.
    exact: type_Proj hd (typing_gen_typing_fix _ _ _ hc) hl.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: type_Fix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_gen_typing_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_gen_typing_fix _) _ h) _ hb) hw.
  - move=> mfix n decl a hg hn ht hb hw.
    exact: type_CoFix (WL _ a) hg hn
      (All_mapT (fun d h => lift_typing_map (typing_gen_typing_fix Γ) _ h) _ ht)
      (All_mapT (fun d h => lift_typing_map (typing_gen_typing_fix _) _ h) _ hb) hw.
  - move=> p prim_ty cdecl a hp hd hi hh.
    exact: type_Prim (WL _ a) hp hd hi (primitive_typing_hyps_map _ _ (typing_gen_typing_fix Γ) _ hh).
  - move=> t0 A B s ht hB hAB.
    exact: type_Cumul (typing_gen_typing_fix _ _ _ ht) (typing_gen_typing_fix _ _ _ hB) hAB.
Defined.
End Spec.

Lemma typing_typing_gen {cf : checker_flags} Σ {wfΣ : wf Σ.1} Γ t T :
  Σ ;;; Γ |- t : T -> Σ ;;; Γ |-[cumulSpec_cmp] t : T.
Proof. exact: typing_typing_gen_fix. Qed.

Lemma typing_gen_typing {cf : checker_flags} Σ Γ t T :
  Σ ;;; Γ |-[cumulSpec_cmp] t : T -> Σ ;;; Γ |- t : T.
Proof. exact: typing_gen_typing_fix. Qed.

(** ** The extended judgment *)

Definition typing_x `{R : rew_rules} {cf : checker_flags} : global_env_ext -> context -> term -> term -> Type :=
  typing_gen cumulx.

Notation " Σ ;;; Γ |-x t : T " := (@typing_x _ _ Σ Γ t T)
  (at level 50, Γ, t, T at next level) : type_scope.

Section Defs.
Context `{R : rew_rules} {cf : checker_flags}.

Definition wf_local_x (Σ : global_env_ext) (Γ : context) : Type :=
  All_local_env (lift_typing1 (typing_x Σ)) Γ.

Definition isType_x (Σ : global_env_ext) (Γ : context) (T : term) : Type :=
  lift_typing typing_x Σ Γ (Typ T).

Definition isTypeRel_x (Σ : global_env_ext) (Γ : context) (T : term) (r : relevance) : Type :=
  lift_typing typing_x Σ Γ (TypRel T r).

Inductive welltyped_x (Σ : global_env_ext) (Γ : context) (t : term) : Prop :=
| iswelltyped_x A : Σ ;;; Γ |-x t : A -> welltyped_x Σ Γ t.

(** As [PCUICArities.typing_spine], with [ws_cumul_pb_x]. *)
Inductive typing_spine_x (Σ : global_env_ext) (Γ : context) : term -> list term -> term -> Type :=
| typex_spine_nil ty ty' :
    isType_x Σ Γ ty ->
    isType_x Σ Γ ty' ->
    ws_cumul_pb_x Cumul Σ Γ ty ty' ->
    typing_spine_x Σ Γ ty [] ty'
| typex_spine_cons ty hd tl na A B B' :
    isType_x Σ Γ ty ->
    isType_x Σ Γ (tProd na A B) ->
    ws_cumul_pb_x Cumul Σ Γ ty (tProd na A B) ->
    Σ ;;; Γ |-x hd : A ->
    typing_spine_x Σ Γ (subst10 hd B) tl B' ->
    typing_spine_x Σ Γ ty (hd :: tl) B'.

Lemma spine_nil_inv Σ Γ ty T : typing_spine_x Σ Γ ty [] T -> ws_cumul_pb_x Cumul Σ Γ ty T.
Proof. by move=> sp; inversion sp. Qed.

Lemma spine_cons_inv Σ Γ ty a l T : typing_spine_x Σ Γ ty (a :: l) T ->
  ∑ na A B, ws_cumul_pb_x Cumul Σ Γ ty (tProd na A B).
Proof. by move=> sp; inversion sp; do 3 eexists; eassumption. Qed.

(** The conversion of the environment layer: [cumulSpecx] for each
    problem. *)
Definition cumulSpecx_pb (Σ : global_env_ext) (Γ : context) (pb : conv_pb) (t u : term) : Type :=
  Σ ;;; Γ ⊢ t ≤x[pb] u.

(** Environments well formed for the extended system: MetaRocq's
    [on_global_env], applied to the extended conversion and typing. *)
Definition wf_x (Σ : global_env) : Type :=
  on_global_env cumulSpecx_pb (lift_typing typing_x) Σ.

Definition wf_ext_x (Σ : global_env_ext) : Type :=
  on_global_env_ext cumulSpecx_pb (lift_typing typing_x) Σ.

(** ** Inclusions *)

Lemma typing_typing_x Σ {wfΣ : wf Σ.1} Γ t T :
  Σ ;;; Γ |- t : T -> Σ ;;; Γ |-x t : T.
Proof.
  move=> h; apply: (typing_gen_impl cumulSpec_cmp).
  - by move=> Γ' A B; exact: cumulSpec0_cumulSpecx.
  - exact: typing_typing_gen.
Qed.

Lemma lift_typing_typing_x Σ {wfΣ : wf Σ.1} Γ j :
  lift_typing typing Σ Γ j -> lift_typing typing_x Σ Γ j.
Proof. by move=> h; apply: (lift_typing_impl h) => t T; exact: typing_typing_x. Qed.

Lemma wf_local_wf_local_x Σ {wfΣ : wf Σ.1} Γ : wf_local Σ Γ -> wf_local_x Σ Γ.
Proof.
  move=> h; apply: (All_local_env_impl _ _ _ h) => Γ' j.
  exact: lift_typing_typing_x.
Qed.

Lemma isType_isType_x Σ {wfΣ : wf Σ.1} Γ T : isType Σ Γ T -> isType_x Σ Γ T.
Proof. exact: lift_typing_typing_x. Qed.

Lemma welltyped_welltyped_x Σ {wfΣ : wf Σ.1} Γ t : welltyped Σ Γ t -> welltyped_x Σ Γ t.
Proof. by case=> A h; exists A; exact: typing_typing_x. Qed.

(** MetaRocq's well-formedness of environments implies the extended one
    ([on_global_env_impl_config]: the prefix environments are [wf]). *)
Lemma wf_wf_x Σ : wf Σ -> wf_x Σ.
Proof.
  apply: on_global_env_impl_config.
  - reflexivity.
  - by move=> Σ' Γ j hwf _ h; apply: (@lift_typing_typing_x Σ' hwf).
  - by move=> Σ' Γ t T pb _ _ h; exact: cumulSpec0_cumulSpecx.
Qed.

Lemma wf_ext_wf_ext_x Σ : wf_ext Σ -> wf_ext_x Σ.
Proof. by case=> hwf hu; split => //; exact: wf_wf_x. Qed.

(** ** Type preservation of each rule *)

Definition rew_rules_typed : Type :=
  forall (Σ : global_env_ext) Γ t u T, wf Σ.1 -> rew_env Σ.1 ->
    rew_step Σ.1 t u -> Σ ;;; Γ |-x t : T -> Σ ;;; Γ |-x u : T.

End Defs.

Arguments rew_rules_typed R {cf}.
