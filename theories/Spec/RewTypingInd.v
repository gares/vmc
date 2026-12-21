(** * Induction principle for the typing judgment generic in its conversion

    [typing_gen_ind_env] is MetaRocq's [PCUICTyping.typing_ind_env] for
    [RewTyping.typing_gen cmp], for any conversion [cmp] of the
    cumulativity rule and any conversion [Pcmp] of the environment layer:
    the environment is well formed for this system ([wf_gen Pcmp Σ],
    i.e. [on_global_env Pcmp (lift_typing (typing_gen cmp))]), and the
    principle gives, besides the property [P] of the derivation, the
    property [Pj] of every judgment of the environment
    ([on_global_env Pcmp Pj Σ]) and the property [PΓ] of the local
    context, by a well-founded induction on the size of the environment
    then of the derivation. It is stated exactly as MetaRocq's, with
    [typing_gen cmp] for [typing], [cmp Σ Γ A B] for [Σ ;;; Γ |- A <=s B]
    and [Pcmp] for [cumulSpec0]; the general version
    [typing_gen_ind_env_app_size] also gives the induction hypothesis for
    every derivation smaller than the two premises of an application.
    For the extended system: [cmp := RewRules.cumulx], [Pcmp :=
    RewTyping.cumulSpecx_pb], and [wf_gen] is [RewTyping.wf_x]
    ([RewTyping.wf_wf_x] from MetaRocq's [wf]).

    The proofs are MetaRocq's (PCUICTyping.v, [typing_size] to
    [typing_ind_env]), ported with these substitutions and kept in their
    original style; the size of a derivation ([typing_gen_size]) and the
    local context of a derivation ([typing_gen_wf_local]) are written
    constructor by constructor. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping PCUICCumulativitySpec PCUICUtils PCUICEquality.
From Equations.Type Require Import Relation.
From Equations Require Import Equations.
From VMC.Spec Require Import RewTyping.
Import ListNotations.

Section Gen.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Pcmp : global_env_ext -> context -> conv_pb -> term -> term -> Type).

Implicit Types (Σ : global_env_ext).

Local Abbreviation wfl Σ Γ := (All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ).

(** Environments well formed for the system. *)
Definition wf_gen (Σ : global_env) : Type :=
  on_global_env Pcmp (lift_typing (typing_gen cmp)) Σ.

(** ** Size of a derivation (as [PCUICTyping.typing_size]) *)

Definition branches_gen_size {Σ Γ} {ci : case_info} {mdecl idecl p ps ptm brs}
   (tsize : forall Γ t T, Σ ;;; Γ |-[cmp] t : T -> size)
  {n ctors}
  (a : All2i (fun i cdecl br =>
     (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
     (let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
      wfl Σ (Γ ,,, brctxty.1) ×
      ((Σ ;;; Γ ,,, brctxty.1 |-[cmp] br.(bbody) : brctxty.2) ×
       (Σ ;;; Γ ,,, brctxty.1 |-[cmp] brctxty.2 : tSort ps)))) n ctors brs) : size :=
  all2i_size _ (fun i x y p =>
    Nat.max (All_local_env_size tsize _ p.2.1)
      (Nat.max (tsize _ _ _ p.2.2.1) (tsize _ _ _ p.2.2.2))) a.

Fixpoint typing_gen_size {Σ Γ t T} (d : Σ ;;; Γ |-[cmp] t : T) {struct d} : size.
Proof.
  case: d.
  - move=> n decl a _; exact (S (All_local_env_size (@typing_gen_size Σ) _ a)).
  - move=> s a _; exact (S (All_local_env_size (@typing_gen_size Σ) _ a)).
  - move=> na A B s1 s2 l d.
    exact (S (Nat.max (typing_gen_size _ _ _ _ d) (lift_typing_size (@typing_gen_size Σ Γ) _ l))).
  - move=> na A t0 B l d.
    exact (S (Nat.max (typing_gen_size _ _ _ _ d) (lift_typing_size (@typing_gen_size Σ Γ) _ l))).
  - move=> na b B t0 A l d.
    exact (S (Nat.max (typing_gen_size _ _ _ _ d) (lift_typing_size (@typing_gen_size Σ Γ) _ l))).
  - move=> t0 na A B s u d1 d2 d3.
    exact (S (Nat.max (typing_gen_size _ _ _ _ d1)
      (Nat.max (typing_gen_size _ _ _ _ d2) (typing_gen_size _ _ _ _ d3)))).
  - move=> cst u decl a _ _; exact (S (S (All_local_env_size (@typing_gen_size Σ) _ a))).
  - move=> ind u mdecl idecl a _ _; exact (S (S (All_local_env_size (@typing_gen_size Σ) _ a))).
  - move=> ind i u mdecl idecl cdecl a _ _;
      exact (S (S (All_local_env_size (@typing_gen_size Σ) _ a))).
  - move=> ci p c brs indices ps mdecl idecl predctx ptm _ d2 d3
      [_ _ _ wf_pctx _ _ _ ind_inst _] [_ brs_ty].
    exact (S (Nat.max (All_local_env_size (@typing_gen_size Σ) _ wf_pctx)
      (Nat.max (ctx_inst_size _ (@typing_gen_size) ind_inst)
        (Nat.max (typing_gen_size _ _ _ _ d2) (Nat.max (typing_gen_size _ _ _ _ d3)
          (branches_gen_size (@typing_gen_size Σ) brs_ty)))))).
  - move=> p c u mdecl idecl cdecl pdecl args _ d _; exact (S (typing_gen_size _ _ _ _ d)).
  - move=> mfix n decl a _ _ a0 a1 _.
    exact (S (Nat.max
      (Nat.max (All_local_env_size (@typing_gen_size Σ) _ a)
        (all_size _ (fun x p => on_def_type_size (@typing_gen_size Σ) _ _ p) a0))
      (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _)
        (fun x p => on_def_body_size (@typing_gen_size Σ) _ _ _ p) a1))).
  - move=> mfix n decl a _ _ a0 a1 _.
    exact (S (Nat.max
      (Nat.max (All_local_env_size (@typing_gen_size Σ) _ a)
        (all_size _ (fun x p => on_def_type_size (@typing_gen_size Σ) _ _ p) a0))
      (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _)
        (fun x p => on_def_body_size (@typing_gen_size Σ) _ _ _ p) a1))).
  - move=> p prim_ty cdecl a _ _ _ p1.
    exact (S (Nat.max (All_local_env_size (@typing_gen_size Σ) _ a)
      (primitive_typing_hyps_size (typing_gen cmp) (@typing_gen_size) _ _ _ p1))).
  - move=> t0 A B s d1 d2 _.
    exact (S (Nat.max (typing_gen_size _ _ _ _ d1) (typing_gen_size _ _ _ _ d2))).
Defined.

Lemma typing_gen_size_pos {Σ Γ t T} (d : Σ ;;; Γ |-[cmp] t : T) : typing_gen_size d > 0.
Proof. destruct d; try destruct c0, c1; cbn; lia. Qed.

(** The local context of a derivation is well formed. *)
Fixpoint typing_gen_wf_local {Σ Γ t T} (d : Σ ;;; Γ |-[cmp] t : T) {struct d} : wfl Σ Γ.
Proof.
  case: d.
  - by move=> n decl a _.
  - by move=> s a _.
  - move=> na A B s1 s2 l _; exact (typing_gen_wf_local _ _ _ _ l.2.π2.1).
  - move=> na A t0 B l _; exact (typing_gen_wf_local _ _ _ _ l.2.π2.1).
  - move=> na b B t0 A l _; exact (typing_gen_wf_local _ _ _ _ l.2.π2.1).
  - move=> t0 na A B s u d1 _ _; exact (typing_gen_wf_local _ _ _ _ d1).
  - by move=> cst u decl a _ _.
  - by move=> ind u mdecl idecl a _ _.
  - by move=> ind i u mdecl idecl cdecl a _ _.
  - move=> ci p c brs indices ps mdecl idecl predctx ptm _ _ d3 _ _.
    exact (typing_gen_wf_local _ _ _ _ d3).
  - move=> p c u mdecl idecl cdecl pdecl args _ d _; exact (typing_gen_wf_local _ _ _ _ d).
  - by move=> mfix n decl a _ _ _ _ _.
  - by move=> mfix n decl a _ _ _ _ _.
  - by move=> p prim_ty cdecl a _ _ _ _.
  - move=> t0 A B s d1 _ _; exact (typing_gen_wf_local _ _ _ _ d1).
Defined.

Lemma typing_gen_wf_local_size {Σ Γ t T} (d : Σ ;;; Γ |-[cmp] t : T) :
  All_local_env_size (@typing_gen_size _) _ (typing_gen_wf_local d) < typing_gen_size d.
Proof.
  move: Σ Γ t T d; fix f 5 => Σ Γ t T d.
  destruct d; try destruct c0, c1; cbn; try lia.
  all: match goal with |- context [typing_gen_wf_local ?X] => pose proof (f _ _ _ _ X) end.
  all: lia.
Qed.

Lemma typeg_Prop Σ : Σ ;;; [] |-[cmp] tSort sProp : tSort Sort.type1.
Proof. by constructor; [constructor|]. Defined.

Definition env_prop_gen (P : forall Σ Γ t T, Type) (Pj : forall Σ Γ j, Type) (PΓ : forall Σ Γ, Type) :=
  forall Σ (wfΣ : wf_gen Σ.1) Γ t T (ty : Σ ;;; Γ |-[cmp] t : T),
  on_global_env Pcmp Pj Σ.1 * (PΓ Σ Γ * P Σ Γ t T).

(** ** The induction principle (as [PCUICTyping.typing_ind_env_app_size]
    and [typing_ind_env]) *)

Lemma typing_gen_ind_env_app_size :
 forall (P : global_env_ext -> context -> term -> term -> Type)
        (Pj : global_env_ext -> context -> judgment -> Type)
        (Pdecl := fun Σ Γ wfΓ t T tyT => P Σ Γ t T)
        (PΓ : global_env_ext -> context -> Type),

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (* (wfΓ : wfl Σ Γ) *) j,
        lift_typing_conj ((typing_gen cmp) Σ) (P Σ) Γ j -> Pj Σ Γ j) ->

   (forall Σ (wfΣ : wf_gen Σ.1)  (Γ : context) (wfΓ : wfl Σ Γ),
        All_local_env_over ((typing_gen cmp) Σ) (Pdecl Σ) Γ wfΓ -> All_local_env (Pj Σ) Γ -> PΓ Σ Γ) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (n : nat) decl,
       nth_error Γ n = Some decl ->
       PΓ Σ Γ ->
       P Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (u : sort),
       PΓ Σ Γ ->
       wf_sort Σ u ->
       P Σ Γ (tSort u) (tSort (Sort.super u))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (t b : term) (s1 s2 : sort),
       PΓ Σ Γ ->
       lift_typing (typing_gen cmp) Σ Γ (j_vass_s na t s1) ->
       Pj Σ Γ (j_vass_s na t s1) ->
       Σ ;;; Γ,, vass na t |-[cmp] b : tSort s2 ->
       P Σ (Γ,, vass na t) b (tSort s2) -> P Σ Γ (tProd na t b) (tSort (Sort.sort_of_product s1 s2))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (t b bty : term),
       PΓ Σ Γ ->
       lift_typing (typing_gen cmp) Σ Γ (j_vass na t) ->
       Pj Σ Γ (j_vass na t) ->
       Σ ;;; Γ,, vass na t |-[cmp] b : bty -> P Σ (Γ,, vass na t) b bty -> P Σ Γ (tLambda na t b) (tProd na t bty)) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (b b_ty b' b'_ty : term),
       PΓ Σ Γ ->
       lift_typing (typing_gen cmp) Σ Γ (j_vdef na b b_ty) ->
       Pj Σ Γ (j_vdef na b b_ty) ->
       Σ ;;; Γ,, vdef na b b_ty |-[cmp] b' : b'_ty ->
       P Σ (Γ,, vdef na b b_ty) b' b'_ty -> P Σ Γ (tLetIn na b b_ty b') (tLetIn na b b_ty b'_ty)) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (t : term) na A B u s,
       PΓ Σ Γ ->
       forall (Hp : Σ ;;; Γ |-[cmp] tProd na A B : tSort s), P Σ Γ (tProd na A B) (tSort s) ->
       forall (Ht : Σ ;;; Γ |-[cmp] t : tProd na A B), P Σ Γ t (tProd na A B) ->

       (* Give a stronger induction hypothesis allowing to crawl under applications *)
       (forall t' T' (Ht' : Σ ;;; Γ |-[cmp] t' : T'), typing_gen_size Ht' <= max (typing_gen_size Ht) (typing_gen_size Hp) -> P Σ Γ t' T') ->

       Σ ;;; Γ |-[cmp] u : A -> P Σ Γ u A ->
       P Σ Γ (tApp t u) (B{0 := u})) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) cst u (decl : constant_body),
       on_global_env Pcmp Pj Σ.1 ->
       PΓ Σ Γ ->
       declared_constant Σ.1 cst decl ->
       consistent_instance_ext Σ decl.(cst_universes) u ->
       P Σ Γ (tConst cst u) (subst_instance u (cst_type decl))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (ind : inductive) u
         mdecl idecl (isdecl : declared_inductive Σ.1 ind mdecl idecl),
       on_global_env Pcmp Pj Σ.1 ->
       PΓ Σ Γ ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       P Σ Γ (tInd ind u) (subst_instance u (ind_type idecl))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (ind : inductive) (i : nat) u
           mdecl idecl cdecl (isdecl : declared_constructor Σ.1 (ind, i) mdecl idecl cdecl),
       on_global_env Pcmp Pj Σ.1 ->
       PΓ Σ Γ ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       P Σ Γ (tConstruct ind i u) (type_of_constructor mdecl cdecl (ind, i) u)) ->

     (forall (Σ : global_env_ext) (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ),
      forall (ci : case_info) p c brs indices ps mdecl idecl
        (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
        on_global_env Pcmp Pj Σ.1 ->
        PΓ Σ Γ ->
        mdecl.(ind_npars) = ci.(ci_npar) ->
        eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        wf_predicate mdecl idecl p ->
        consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
        forall pret : Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps,
        P Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        wfl Σ (Γ ,,, predctx) ->
        PΓ Σ (Γ ,,, predctx) ->
        is_allowed_elimination Σ idecl.(ind_kelim) ps ->
        isSortRel ps ci.(ci_relevance) ->
        ctx_inst (Prop_conj (typing_gen cmp) P Σ) Γ (p.(pparams) ++ indices)
          (List.rev (subst_instance p.(puinst) (mdecl.(ind_params) ,,, idecl.(ind_indices) : context))) ->
        Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
        P Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
        isCoFinite mdecl.(ind_finite) = false ->
        let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
        wf_branches idecl brs ->
        All2i (fun i cdecl br =>
          (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
          let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
          (PΓ Σ (Γ ,,, brctxty.1) ×
          (Prop_conj (typing_gen cmp) P Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2) ×
          (Prop_conj (typing_gen cmp) P Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps)))) 0 idecl.(ind_ctors) brs ->
        P Σ Γ (tCase ci p c brs) (mkApps ptm (indices ++ [c]))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (p : projection) (c : term) u
         mdecl idecl cdecl pdecl (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args,
       on_global_env Pcmp Pj Σ.1 -> PΓ Σ Γ ->
       Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ->
       P Σ Γ c (mkApps (tInd p.(proj_ind) u) args) ->
       #|args| = ind_npars mdecl ->
       P Σ Γ (tProj p c) (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type)))) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (mfix : list (def term)) (n : nat) decl,
       let types := fix_context mfix in
       fix_guard Σ Γ mfix ->
       nth_error mfix n = Some decl ->
       PΓ Σ (Γ ,,, types) ->
       All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
       All (on_def_type (Pj Σ) Γ) mfix ->
       All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
       All (on_def_body (Pj Σ) types Γ) mfix ->
       wf_fixpoint Σ mfix ->
       P Σ Γ (tFix mfix n) decl.(dtype)) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (mfix : list (def term)) (n : nat) decl,
       let types := fix_context mfix in
       cofix_guard Σ Γ mfix ->
       nth_error mfix n = Some decl ->
       PΓ Σ (Γ ,,, types) ->
       All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
       All (on_def_type (Pj Σ) Γ) mfix ->
       All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
       All (on_def_body (Pj Σ) types Γ) mfix ->
       wf_cofixpoint Σ mfix ->
       P Σ Γ (tCoFix mfix n) decl.(dtype)) ->

  (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (p : prim_val term) prim_ty cdecl,
      PΓ Σ Γ ->
      primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
      declared_constant Σ prim_ty cdecl ->
      primitive_invariants (prim_val_tag p) cdecl ->
      primitive_typing_hyps ((typing_gen cmp) Σ) Σ Γ p ->
      primitive_typing_hyps (P Σ) Σ Γ p ->
      P Σ Γ (tPrim p) (prim_type p prim_ty)) ->

   (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (t A B : term) s,
       PΓ Σ Γ ->
       Σ ;;; Γ |-[cmp] t : A ->
       P Σ Γ t A ->
       Σ ;;; Γ |-[cmp] B : tSort s ->
       P Σ Γ B (tSort s) ->
       cmp Σ Γ A B ->
       P Σ Γ t B) ->

      env_prop_gen P Pj PΓ.
Proof.
  intros P Pj Pdecl PΓ.
  intros Xj XΓ X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 Σ wfΣ Γ t T H.
  (* NOTE (Danil): while porting to 8.9, I had to split original "pose" into 2 pieces,
    otherwise it takes forever to execure the "pose", for some reason *)
  pose proof (@Fix_F { Σ & { wfΣ : wf_gen Σ.1 & { Γ & { t & { T & Σ ;;; Γ |-[cmp] t : T }}}}}) as p0.
  specialize (p0 (PCUICUtils.dlexprod (precompose lt (fun Σ => globenv_size (fst Σ)))
                            (fun Σ => precompose lt (fun x => typing_gen_size x.π2.π2.π2.π2)))) as p.
  set (foo := (Σ; wfΣ; Γ; t; _; H) : { Σ & { wfΣ : wf_gen Σ.1 & { Γ & { t & { T & Σ ;;; Γ |-[cmp] t : T }}}}}).
  change Σ with foo.π1.
  change Γ with foo.π2.π2.π1.
  change t with foo.π2.π2.π2.π1.
  change T with foo.π2.π2.π2.π2.π1.
  change H with foo.π2.π2.π2.π2.π2.
  revert foo.
  match goal with
    |- let foo := _ in @?P foo => specialize (p (fun x => P x))
  end.
  forward p; [ | apply p; apply PCUICUtils.wf_dlexprod; intros; apply wf_precompose; apply lt_wf].
  clear p.
  clear Σ wfΣ Γ t T H.
  intros (Σ & wfΣ & Γ & t & t0 & H). simpl.
  intros IH. simpl in IH.
  split.
  - clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13.
    destruct Σ as [Σ φ].
    red. cbn. do 2 red in wfΣ. cbn in wfΣ.
    destruct Σ as [univs Σ]; cbn in *.
    set (Σg:= {| universes := univs; declarations := Σ |}) in *.
    destruct wfΣ; split => //.
    unfold Σg in o |- *; cbn in o.
    rename o into ongu. rename o0 into o. cbn in o |- *.
    destruct o. { constructor. }
    rename o0 into Xg.
    set (wfΣ := (ongu, o) : on_global_env Pcmp (lift_typing (typing_gen cmp)) {| universes := univs; declarations := Σ |}).
    set (Σ':= {| universes := univs; declarations := Σ |}) in *.
    destruct Xg.
    rename on_global_decl_d into Xg.
    constructor; auto; try constructor; auto.
    * unshelve eset (IH' := IH ((Σ', udecl); (wfΣ; []; (tSort sProp); _; _))).
      shelve. simpl. apply typeg_Prop.
      forward IH'. constructor 1; cbn. lia.
      apply IH'; auto.

    * simpl. simpl in *.
      destruct d.
      + apply Xj; tas.
        apply lift_typing_impl with (1 := Xg); intros ?? HT. split; tas.
        specialize (IH ((Σ', udecl); wfΣ; _; _; _; HT)).
        forward IH; [constructor 1; simpl; subst Σ' Σg; cbn; lia|].
        apply IH.
      + red in Xg.
        destruct Xg as [onI onP onNP onV]; constructor; eauto.
        { unshelve eset (IH' := fun p => IH ((Σ', udecl); wfΣ; p) _).
          constructor. cbn; subst Σ' Σg; lia. clearbody IH'. cbn in IH'.
          clear IH; rename IH' into IH.
          eapply Alli_impl; eauto. cbn in IH. clear onI onP onNP onV. intros n x Xg.
          refine {| ind_arity_eq := Xg.(ind_arity_eq);
                    ind_cunivs := Xg.(ind_cunivs) |}.
          - apply onArity in Xg. apply Xj; tas.
            apply lift_typing_impl with (1 := Xg); intros ?? HT. split; tas.
            apply (IH (_; _; _; HT)).
          - pose proof Xg.(onConstructors) as Xg'.
            eapply All2_impl; eauto. intros.
            destruct X as [cass tyeq onctyp oncargs oncind].
            unshelve econstructor; eauto.
            { apply Xj; tas.
              apply lift_typing_impl with (1 := onctyp); intros ?? HT. split; tas.
              apply (IH (_; _; _; HT)). }
            { apply sorts_local_ctx_impl with (1 := oncargs); intros Γ' j Hj. apply Xj; tas.
              apply lift_typing_impl with (1 := Hj); intros ?? HT. split; tas.
              apply (IH (_; _; _; HT)). }
            { eapply ctx_inst_impl with (1 := oncind); intros ?? Hj. apply Xj; tas.
              apply lift_typing_impl with (1 := Hj); intros ?? Hs. split; tas.
              apply (IH (_; _; _; Hs)). }
          - pose proof (onProjections Xg); auto.
          - pose proof (ind_sorts Xg) as Xg'. unfold check_ind_sorts in *.
            destruct Sort.to_family; auto.
            split. apply Xg'. destruct indices_matter; auto.
            eapply type_local_ctx_impl. eapply Xg'. auto. intros ?? Hj. apply Xj; tas.
            apply lift_typing_impl with (1 := Hj); intros ?? HT. split; tas.
            apply (IH (_; _; _; HT)).
           - apply Xg.(ind_relevance_compat).
           - apply (onIndices Xg). }
        { apply All_local_env_impl with (1 := onP); intros ?? Hj. apply Xj; tas.
          apply lift_typing_impl with (1 := Hj); intros ?? HT. split; tas.
          apply (IH ((Σ', udecl); (wfΣ; _; _; _; HT))).
          constructor 1. simpl. subst Σ' Σg; cbn; lia. }

  - assert (forall Γ t T (Hty : Σ ;;; Γ |-[cmp] t : T),
                  typing_gen_size Hty < typing_gen_size H ->
                  on_global_env Pcmp Pj Σ.1 * P Σ Γ t T).
    { intros.
      specialize (IH (Σ; wfΣ; _; _; _; Hty)).
      simpl in IH.
      forward IH.
      constructor 2. simpl. apply H0.
      split; apply IH. }
    (* rename X13 into X14. *)

    assert (Hdecls: typing_gen_size H > 1 -> on_global_env Pcmp Pj Σ.1).
    { specialize (X14 _ _ _  (typeg_Prop _)).
      cbn in X14. intros Hle. apply X14. lia. }

    assert (Hjudg : forall Γ j (Hj : lift_typing (typing_gen cmp) Σ Γ j),
        lift_typing_size (fun t T H => @typing_gen_size Σ Γ t T H) _ Hj < typing_gen_size H ->
        Pj Σ Γ j).
    { intros ?? Hj Hlt.
      apply Xj; tas.
      eapply lift_typing_size_impl with (Psize := fun t T H => @typing_gen_size _ _ t T H) (tu := Hj).
      intros ?? Hty Hlt'; split; tas.
      apply X14 with (Hty := Hty). set (size_mid := lift_typing_size _ _ Hj) in *. lia. }
    clear Xj.

    assert (Hwf : forall Γ' (Hwf : wfl Σ Γ'),
      All_local_env_size (@typing_gen_size _) _ Hwf < typing_gen_size H ->
      PΓ Σ Γ').
    { intros. eapply (XΓ _ _ _ Hwf); auto.
    + clear -Pdecl wfΣ X14 H0.
      revert Hwf H0.
      induction Hwf; cbn in *; simpl in *; constructor.
      - simpl in *. apply IHHwf. lia.
      - red. apply (X14 _ _ _ t2.2.π2.1). cbn. lia.
      - simpl in *. apply IHHwf. lia.
      - red. apply (X14 _ _ _ t2.1). cbn. lia.
      - red. apply (X14 _ _ _ t2.2.π2.1). cbn. lia.
    + revert Hwf H0.
      induction Hwf; cbn in *; simpl in *; constructor.
      1,3: apply IHHwf; lia.
      all: eapply Hjudg with (Hj := t2); simpl; cbn.
      all: lia. }

    assert (Htywf : forall Γ' t T (Hty : Σ ;;; Γ' |-[cmp] t : T),
      typing_gen_size Hty <= typing_gen_size H ->
      PΓ Σ Γ').
    { intros. eapply (Hwf _ (typing_gen_wf_local Hty)); auto.
      pose proof (typing_gen_wf_local_size Hty). lia. }

    clear IH.
    assert (pΓ : PΓ Σ Γ).
    { apply (Htywf _ _ _ H). lia. }
    split; auto.
    set (wfΓ := typing_gen_wf_local H); clearbody wfΓ.

    destruct H; simpl in pΓ;
      try solve [  match reverse goal with
                      H : _ |- _ => eapply H
                    end; eauto;
                    unshelve eapply X14; simpl; auto with arith].

    all: try solve [ match reverse goal with H : _ |- _ => eapply H end;
      eauto; [ unshelve eapply Hjudg | unshelve eapply X14 ]; simpl; auto with arith ].

    -- match reverse goal with
          H : _ |- _ => eapply H
          end; eauto. all:try unshelve eapply X14; simpl; auto; try lia.
        exact H. 2:exact H0. 1-2:lia.
        simpl. instantiate (1:= H). instantiate (1:=H0).
        intros.
        eapply X14. instantiate (1 := Ht').
        simpl. lia.

    -- match reverse goal with
        H : _ |- _ => eapply H
        end; eauto.
        simpl in Hdecls. apply Hdecls; lia.

    -- eapply X6; eauto.
      apply Hdecls; simpl; lia.

    -- eapply X7; eauto. apply Hdecls; simpl; lia.

    -- simpl in pΓ. destruct c0, c1.
       eapply (X8 Σ wfΣ Γ (typing_gen_wf_local H0) ci); eauto.
        ++ eapply (X14 _ _ _ H); eauto. rw /predctx; simpl; lia.
        ++ eapply (X14 _ _ _ H); eauto. rw /predctx; simpl; lia.
        ++ eapply (Hwf _ wf_pctx). rw /predctx; simpl.
          change (fun Γ t T (Hty : Σ ;;; Γ |-[cmp] t : T) => typing_gen_size Hty) with (@typing_gen_size Σ).
          lia.
        ++ clear -ind_inst X14.
          assert (forall Γ' t T (Hty : Σ;;; Γ' |-[cmp] t : T),
            typing_gen_size Hty <= ctx_inst_size _ (@typing_gen_size) ind_inst ->
            P Σ Γ' t T).
          { intros. eapply (X14 _ _ _ Hty). simpl.
            change (fun _ _ _ _ H => typing_gen_size H) with (@typing_gen_size).
            lia. }
          clear -X ind_inst.
          revert ind_inst X.
          generalize (List.rev (subst_instance (puinst p) (ind_params mdecl ,,, ind_indices idecl : context))).
          generalize (pparams p ++ indices).
          intros l c ctxi IH; induction ctxi; constructor; eauto.
          * split; tas. eapply (IH _ _ _ t0); simpl; auto. lia.
          * eapply IHctxi. intros. eapply (IH _ _ _ Hty). simpl. lia.
          * eapply IHctxi. intros. eapply (IH _ _ _ Hty). simpl. lia.

        ++ eapply (X14 _ _ _ H0); simpl. lia.
        ++ clear Hdecls. simpl in Hwf, Htywf, X14.
          clear -Hwf Htywf X14.
          subst ptm predctx; induction brs_ty.
          ** constructor.
          ** destruct r0 as [eq [wfcbc [t t0]]]. constructor.
              --- split; auto. intros brctxty.
                  repeat split.
                  +++ eapply (Hwf _ wfcbc); eauto. simpl.
                    change (fun _ _ _ _ H => typing_gen_size H) with (@typing_gen_size).
                    change (fun _ _ _ H => typing_gen_size H) with (@typing_gen_size Σ).
                    lia.
                  +++ exact t.
                  +++ unshelve eapply (X14 _ _ _ t _); eauto.
                      simpl. lia.
                  +++ simpl; auto with arith.
                  +++ eapply (X14 _ _ _ t0); eauto. simpl; auto with arith.
                      lia.
              --- apply IHbrs_ty; auto. intros. apply (X14 _ _ _ Hty).
                  simpl. clear -H1; lia.
                  intros.
                  eapply (Hwf _ Hwf0). simpl. clear -H1; lia.
                  intros.
                  eapply (Htywf _ _ _ Hty). simpl; clear -H1. lia.

    -- eapply X9; eauto. apply Hdecls; simpl.
        pose proof (typing_gen_size_pos H). lia.
        eapply (X14 _ _ _  H). simpl. lia.

    -- clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X11 X12.
        eapply X10; eauto; clear X10. simpl in *.
        * assert(forall Γ0 (t T : term) (Hty : Σ;;; Γ0 |-[cmp] t : T),
                  typing_gen_size Hty <
                  S (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _) (fun x p => on_def_body_size (@typing_gen_size Σ) _ _ _ p) a1) ->
                  PΓ Σ Γ0).
          {intros. eapply (Htywf _ _ _ Hty); eauto. lia. }
          destruct mfix. now rw nth_error_nil in e.
          depelim a1. destruct o as (t & ?).
          eapply (X _ _ _ t). unfold on_def_body_sorting_size at 1. simpl. lia.
        * assert(forall j Hj,
                    lift_typing_size (fun t T H => @typing_gen_size Σ Γ t T H) j Hj <
                    S (all_size _ (fun x p => on_def_type_size (@typing_gen_size Σ) _ _ p) a0) ->
                    Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            eapply Nat.lt_le_trans; first eassumption.
            apply: le_n_S; exact: Nat.le_trans (Nat.le_max_r _ _) (Nat.le_max_l _ _). }
          clear -a0 X.
          induction a0; constructor.
          ++ eapply X with (Hj := p). cbn.
            unfold on_def_type_sorting_size, lift_sorting_size, option_default_size in *.
            cbn in *. lia.
          ++ apply IHa0. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.
        * simpl in X14.
          assert (forall Γ, wfl Σ Γ ->
                  forall j Hj,
                  lift_typing_size (fun t T H => @typing_gen_size Σ Γ t T H) j Hj <
                  S (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _) (fun x p => on_def_body_size (fun Γ t T H => @typing_gen_size Σ Γ t T H) _ _ _ p) a1) ->
                  Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            eapply Nat.lt_le_trans; first eassumption.
            apply: le_n_S; exact: Nat.le_max_r. }
          clear -a1 X.
          remember (fix_context mfix) as mfixcontext eqn:e. clear e.
          induction a1; constructor.
          ++ eapply X with (Hj := p). 1: eapply typing_gen_wf_local, p.1. cbn. lia.
          ++ apply IHa1. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.

    -- clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X12.
        eapply X11; eauto; clear X11. simpl in *.
        * assert(forall Γ0 (t T : term) (Hty : Σ;;; Γ0 |-[cmp] t : T),
                  typing_gen_size Hty <
                  S (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _) (fun x p => on_def_body_size (@typing_gen_size Σ) _ _ _ p) a1) ->
                  PΓ Σ Γ0).
          {intros. eapply (Htywf _ _ _ Hty); eauto. lia. }
          destruct mfix. now rw nth_error_nil in e.
          depelim a1. destruct o as (t & ?).
          eapply (X _ _ _ t). unfold on_def_body_sorting_size at 1. simpl. lia.
        * assert(forall j Hj,
                    lift_typing_size (fun t T H => @typing_gen_size Σ Γ t T H) j Hj <
                    S (all_size _ (fun x p => on_def_type_size (@typing_gen_size Σ) _ _ p) a0) ->
                    Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            eapply Nat.lt_le_trans; first eassumption.
            apply: le_n_S; exact: Nat.le_trans (Nat.le_max_r _ _) (Nat.le_max_l _ _). }
          clear -a0 X.
          induction a0; constructor.
          ++ eapply X with (Hj := p). cbn.
            unfold on_def_type_sorting_size, lift_sorting_size, option_default_size in *.
            cbn in *. lia.
          ++ apply IHa0. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.
        * simpl in X14.
          assert (forall Γ, wfl Σ Γ ->
                  forall j Hj,
                  lift_typing_size (fun t T H => @typing_gen_size Σ Γ t T H) j Hj <
                  S (all_size (on_def_body (lift_typing (typing_gen cmp) _) _ _) (fun x p => on_def_body_size (fun Γ t T H => @typing_gen_size Σ Γ t T H) _ _ _ p) a1) ->
                  Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            eapply Nat.lt_le_trans; first eassumption.
            apply: le_n_S; exact: Nat.le_max_r. }
          clear -a1 X.
          remember (fix_context mfix) as mfixcontext eqn:e. clear e.
          induction a1; constructor.
          ++ eapply X with (Hj := p). 1: eapply typing_gen_wf_local, p.1. cbn. lia.
          ++ apply IHa1. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.

    -- eapply X12; tea.
       clear -p2 X14.
       simpl in X14. destruct p2; constructor; auto.
       * eapply (X14 _ _ _ hty). simpl. lia.
       * eapply (X14 _ _ _ hdef). simpl. lia.
       * simpl in X14. eapply (All_map_size (fun t p => @typing_gen_size Σ Γ t (array_type a0) p) _ hvalue); tea.
         intros x p hs. apply (X14 _ _ _ p). simpl. lia.
Unshelve. all: assumption.
Qed.


Lemma typing_gen_ind_env :
  forall (P : global_env_ext -> context -> term -> term -> Type)
         (Pj : global_env_ext -> context -> judgment -> Type)
         (Pdecl := fun Σ Γ wfΓ t T tyT => P Σ Γ t T)
         (PΓ : global_env_ext -> context -> Type),

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (* (wfΓ : wfl Σ Γ) *) j,
         lift_typing_conj ((typing_gen cmp) Σ) (P Σ) Γ j -> Pj Σ Γ j) ->

    (forall Σ (wfΣ : wf_gen Σ.1)  (Γ : context) (wfΓ : wfl Σ Γ),
         All_local_env_over ((typing_gen cmp) Σ) (Pdecl Σ) Γ wfΓ -> All_local_env (Pj Σ) Γ -> PΓ Σ Γ) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (n : nat) decl,
        nth_error Γ n = Some decl ->
        PΓ Σ Γ ->
        P Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (u : sort),
        PΓ Σ Γ ->
        wf_sort Σ u ->
        P Σ Γ (tSort u) (tSort (Sort.super u))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (t b : term) (s1 s2 : sort),
        PΓ Σ Γ ->
        lift_typing (typing_gen cmp) Σ Γ (j_vass_s na t s1) ->
        Pj Σ Γ (j_vass_s na t s1) ->
        Σ ;;; Γ,, vass na t |-[cmp] b : tSort s2 ->
        P Σ (Γ,, vass na t) b (tSort s2) -> P Σ Γ (tProd na t b) (tSort (Sort.sort_of_product s1 s2))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (t b bty : term),
        PΓ Σ Γ ->
        lift_typing (typing_gen cmp) Σ Γ (j_vass na t) ->
        Pj Σ Γ (j_vass na t) ->
        Σ ;;; Γ,, vass na t |-[cmp] b : bty -> P Σ (Γ,, vass na t) b bty -> P Σ Γ (tLambda na t b) (tProd na t bty)) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (na : aname) (b b_ty b' b'_ty : term),
        PΓ Σ Γ ->
        lift_typing (typing_gen cmp) Σ Γ (j_vdef na b b_ty) ->
        Pj Σ Γ (j_vdef na b b_ty) ->
        Σ ;;; Γ,, vdef na b b_ty |-[cmp] b' : b'_ty ->
        P Σ (Γ,, vdef na b b_ty) b' b'_ty -> P Σ Γ (tLetIn na b b_ty b') (tLetIn na b b_ty b'_ty)) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (t : term) na A B u s,
        PΓ Σ Γ ->
        Σ ;;; Γ |-[cmp] tProd na A B : tSort s -> P Σ Γ (tProd na A B) (tSort s) ->
        Σ ;;; Γ |-[cmp] t : tProd na A B -> P Σ Γ t (tProd na A B) ->
        Σ ;;; Γ |-[cmp] u : A -> P Σ Γ u A ->
        P Σ Γ (tApp t u) (B{0 := u})) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) cst u (decl : constant_body),
        on_global_env Pcmp Pj Σ.1 ->
        PΓ Σ Γ ->
        declared_constant Σ.1 cst decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        P Σ Γ (tConst cst u) (subst_instance u (cst_type decl))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (ind : inductive) u
          mdecl idecl (isdecl : declared_inductive Σ.1 ind mdecl idecl),
        on_global_env Pcmp Pj Σ.1 ->
        PΓ Σ Γ ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        P Σ Γ (tInd ind u) (subst_instance u (ind_type idecl))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (ind : inductive) (i : nat) u
            mdecl idecl cdecl (isdecl : declared_constructor Σ.1 (ind, i) mdecl idecl cdecl),
        on_global_env Pcmp Pj Σ.1 ->
        PΓ Σ Γ ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        P Σ Γ (tConstruct ind i u) (type_of_constructor mdecl cdecl (ind, i) u)) ->

    (forall (Σ : global_env_ext) (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ),
    forall (ci : case_info) p c brs indices ps mdecl idecl
      (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
      on_global_env Pcmp Pj Σ.1 ->
      PΓ Σ Γ ->
      mdecl.(ind_npars) = ci.(ci_npar) ->
      eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      wf_predicate mdecl idecl p ->
      consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
      wfl Σ (Γ ,,, predctx) ->
      forall pret : Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps,
      P Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
      PΓ Σ (Γ ,,, predctx) ->
      is_allowed_elimination Σ idecl.(ind_kelim) ps ->
      isSortRel ps ci.(ci_relevance) ->
      ctx_inst (Prop_conj (typing_gen cmp) P Σ) Γ (p.(pparams) ++ indices)
        (List.rev (subst_instance p.(puinst) (mdecl.(ind_params) ,,, idecl.(ind_indices) : context))) ->
      Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
      P Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
      isCoFinite mdecl.(ind_finite) = false ->
      let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
      wf_branches idecl brs ->
      All2i (fun i cdecl br =>
        (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
        (PΓ Σ (Γ ,,, brctxty.1) ×
          Prop_conj (typing_gen cmp) P Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
          Prop_conj (typing_gen cmp) P Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) 0 idecl.(ind_ctors) brs ->
      P Σ Γ (tCase ci p c brs) (mkApps ptm (indices ++ [c]))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (p : projection) (c : term) u
          mdecl idecl cdecl pdecl (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args,
        on_global_env Pcmp Pj Σ.1 -> PΓ Σ Γ ->
        Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ->
        P Σ Γ c (mkApps (tInd p.(proj_ind) u) args) ->
        #|args| = ind_npars mdecl ->
        P Σ Γ (tProj p c) (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type)))) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (mfix : list (def term)) (n : nat) decl,
        let types := fix_context mfix in
        fix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        PΓ Σ (Γ ,,, types) ->
        All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
        All (on_def_type (Pj Σ) Γ) mfix ->
        All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
        All (on_def_body (Pj Σ) types Γ) mfix ->
        wf_fixpoint Σ mfix ->
        P Σ Γ (tFix mfix n) decl.(dtype)) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (mfix : list (def term)) (n : nat) decl,
        let types := fix_context mfix in
        cofix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        PΓ Σ (Γ ,,, types) ->
        All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
        All (on_def_type (Pj Σ) Γ) mfix ->
        All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
        All (on_def_body (Pj Σ) types Γ) mfix ->
        wf_cofixpoint Σ mfix ->
        P Σ Γ (tCoFix mfix n) decl.(dtype)) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (p : prim_val term) prim_ty cdecl,
        PΓ Σ Γ ->
        primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
        declared_constant Σ prim_ty cdecl ->
        primitive_invariants (prim_val_tag p) cdecl ->
        primitive_typing_hyps ((typing_gen cmp) Σ) Σ Γ p ->
        primitive_typing_hyps (P Σ) Σ Γ p ->
        P Σ Γ (tPrim p) (prim_type p prim_ty)) ->

    (forall Σ (wfΣ : wf_gen Σ.1) (Γ : context) (wfΓ : wfl Σ Γ) (t A B : term) s,
        PΓ Σ Γ ->
        Σ ;;; Γ |-[cmp] t : A ->
        P Σ Γ t A ->
        Σ ;;; Γ |-[cmp] B : tSort s ->
        P Σ Γ B (tSort s) ->
        cmp Σ Γ A B ->
        P Σ Γ t B) ->

       env_prop_gen P Pj PΓ.
Proof.
  intros P Pj Pdecl PΓ; unfold env_prop_gen.
  intros Xj XΓ X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 Σ wfΣ Γ t T H.
  apply typing_gen_ind_env_app_size; eauto.
Qed.


End Gen.

(** ** A structural induction principle for a fixed environment

    [typing_gen_ind_fixed]: the cases of [typing_gen_ind_env] for one
    environment [Σ], without the well-formedness of [Σ] nor the property
    of its declarations (the cases may use other facts about [Σ], e.g.
    MetaRocq's [wf Σ]), and without the property of the context of the
    bodies of a fixpoint; proved by structural recursion through the
    nested premises (the maps of RewTyping.v), as [typing_gen_wf_local]. *)

Section Fixed.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext).
Context (P : context -> term -> term -> Type) (Pj : context -> judgment -> Type)
  (PΓ : context -> Type).

Local Abbreviation wfl Γ := (All_local_env (lift_typing1 (typing_gen cmp Σ)) Γ).
Local Abbreviation TP := (Prop_local_conj (typing_gen cmp Σ) P).

Context (Xj : forall Γ j, lift_typing_conj (typing_gen cmp Σ) P Γ j -> Pj Γ j).
Context (XΓ : forall Γ (wfΓ : wfl Γ), All_local_env Pj Γ -> PΓ Γ).
Context (XRel : forall Γ (wfΓ : wfl Γ) n decl,
  nth_error Γ n = Some decl -> PΓ Γ -> P Γ (tRel n) (lift0 (S n) decl.(decl_type))).
Context (XSort : forall Γ (wfΓ : wfl Γ) u,
  PΓ Γ -> wf_sort Σ u -> P Γ (tSort u) (tSort (Sort.super u))).
Context (XProd : forall Γ (wfΓ : wfl Γ) na t b s1 s2,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vass_s na t s1) -> Pj Γ (j_vass_s na t s1) ->
  Σ ;;; Γ ,, vass na t |-[cmp] b : tSort s2 -> P (Γ ,, vass na t) b (tSort s2) ->
  P Γ (tProd na t b) (tSort (Sort.sort_of_product s1 s2))).
Context (XLambda : forall Γ (wfΓ : wfl Γ) na t b bty,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vass na t) -> Pj Γ (j_vass na t) ->
  Σ ;;; Γ ,, vass na t |-[cmp] b : bty -> P (Γ ,, vass na t) b bty ->
  P Γ (tLambda na t b) (tProd na t bty)).
Context (XLetIn : forall Γ (wfΓ : wfl Γ) na b b_ty b' b'_ty,
  PΓ Γ -> lift_typing (typing_gen cmp) Σ Γ (j_vdef na b b_ty) -> Pj Γ (j_vdef na b b_ty) ->
  Σ ;;; Γ ,, vdef na b b_ty |-[cmp] b' : b'_ty -> P (Γ ,, vdef na b b_ty) b' b'_ty ->
  P Γ (tLetIn na b b_ty b') (tLetIn na b b_ty b'_ty)).
Context (XApp : forall Γ (wfΓ : wfl Γ) t na A B u s,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] tProd na A B : tSort s -> P Γ (tProd na A B) (tSort s) ->
  Σ ;;; Γ |-[cmp] t : tProd na A B -> P Γ t (tProd na A B) ->
  Σ ;;; Γ |-[cmp] u : A -> P Γ u A ->
  P Γ (tApp t u) (B {0 := u})).
Context (XConst : forall Γ (wfΓ : wfl Γ) cst u (decl : constant_body),
  PΓ Γ -> declared_constant Σ.1 cst decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  P Γ (tConst cst u) (subst_instance u (cst_type decl))).
Context (XInd : forall Γ (wfΓ : wfl Γ) ind u mdecl idecl,
  declared_inductive Σ.1 ind mdecl idecl -> PΓ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  P Γ (tInd ind u) (subst_instance u (ind_type idecl))).
Context (XConstruct : forall Γ (wfΓ : wfl Γ) ind i u mdecl idecl cdecl,
  declared_constructor Σ.1 (ind, i) mdecl idecl cdecl -> PΓ Γ ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  P Γ (tConstruct ind i u) (type_of_constructor mdecl cdecl (ind, i) u)).
Context (XCase : forall Γ (wfΓ : wfl Γ) ci p c brs indices ps mdecl idecl
  (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
  PΓ Γ ->
  mdecl.(ind_npars) = ci.(ci_npar) ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  wf_predicate mdecl idecl p ->
  consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
  wfl (Γ ,,, predctx) ->
  forall pret : Σ ;;; Γ ,,, predctx |-[cmp] p.(preturn) : tSort ps,
  P (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  PΓ (Γ ,,, predctx) ->
  is_allowed_elimination Σ idecl.(ind_kelim) ps ->
  isSortRel ps ci.(ci_relevance) ->
  ctx_inst TP Γ (p.(pparams) ++ indices)
    (List.rev (subst_instance p.(puinst) (mdecl.(ind_params) ,,, idecl.(ind_indices) : context))) ->
  Σ ;;; Γ |-[cmp] c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  P Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  isCoFinite mdecl.(ind_finite) = false ->
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  wf_branches idecl brs ->
  All2i (fun i cdecl br =>
    (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
    (PΓ (Γ ,,, brctxty.1) ×
      TP (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
      TP (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) 0 idecl.(ind_ctors) brs ->
  P Γ (tCase ci p c brs) (mkApps ptm (indices ++ [c]))).
Context (XProj : forall Γ (wfΓ : wfl Γ) (p : projection) c u mdecl idecl cdecl pdecl
  (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] c : mkApps (tInd p.(proj_ind) u) args ->
  P Γ c (mkApps (tInd p.(proj_ind) u) args) ->
  #|args| = ind_npars mdecl ->
  P Γ (tProj p c) (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type)))).
Context (XFix : forall Γ (wfΓ : wfl Γ) mfix n decl,
  let types := fix_context mfix in
  PΓ Γ ->
  fix_guard Σ Γ mfix ->
  nth_error mfix n = Some decl ->
  All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
  All (on_def_type Pj Γ) mfix ->
  All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
  All (on_def_body Pj types Γ) mfix ->
  wf_fixpoint Σ mfix ->
  P Γ (tFix mfix n) decl.(dtype)).
Context (XCoFix : forall Γ (wfΓ : wfl Γ) mfix n decl,
  let types := fix_context mfix in
  PΓ Γ ->
  cofix_guard Σ Γ mfix ->
  nth_error mfix n = Some decl ->
  All (on_def_type (lift_typing (typing_gen cmp) Σ) Γ) mfix ->
  All (on_def_type Pj Γ) mfix ->
  All (on_def_body (lift_typing (typing_gen cmp) Σ) types Γ) mfix ->
  All (on_def_body Pj types Γ) mfix ->
  wf_cofixpoint Σ mfix ->
  P Γ (tCoFix mfix n) decl.(dtype)).
Context (XPrim : forall Γ (wfΓ : wfl Γ) (p : prim_val term) prim_ty cdecl,
  PΓ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps (typing_gen cmp Σ) Σ Γ p ->
  primitive_typing_hyps (fun Γ t T => P Γ t T) Σ Γ p ->
  P Γ (tPrim p) (prim_type p prim_ty)).
Context (XCumul : forall Γ (wfΓ : wfl Γ) t A B s,
  PΓ Γ ->
  Σ ;;; Γ |-[cmp] t : A -> P Γ t A ->
  Σ ;;; Γ |-[cmp] B : tSort s -> P Γ B (tSort s) ->
  cmp Σ Γ A B ->
  P Γ t B).

Fixpoint typing_gen_ind_fixed Γ t T (d : Σ ;;; Γ |-[cmp] t : T) {struct d} : PΓ Γ × P Γ t T.
Proof.
  pose LJ := fun Γ j (l : lift_typing0 (typing_gen cmp Σ Γ) j) =>
    Xj Γ j (lift_typing_map (fun t T d => (d, (typing_gen_ind_fixed Γ t T d).2)) j l).
  pose WL := fun Γ (a : wfl Γ) => XΓ Γ a (All_local_env_map LJ Γ a).
  pose IH := fun Γ t T (d : Σ ;;; Γ |-[cmp] t : T) => (typing_gen_ind_fixed Γ t T d).2.
  pose IHΓ := fun Γ t T (d : Σ ;;; Γ |-[cmp] t : T) => (typing_gen_ind_fixed Γ t T d).1.
  case: d.
  - move=> n decl a e; exact (WL _ a, XRel _ a _ _ e (WL _ a)).
  - move=> s a hs; exact (WL _ a, XSort _ a _ (WL _ a) hs).
  - move=> na A B s1 s2 l d.
    exact (IHΓ _ _ _ l.2.π2.1, XProd _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> na A t0 B l d.
    exact (IHΓ _ _ _ l.2.π2.1, XLambda _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> na b B t0 A l d.
    exact (IHΓ _ _ _ l.2.π2.1, XLetIn _ (typing_gen_wf_local cmp l.2.π2.1) _ _ _ _ _
      (IHΓ _ _ _ l.2.π2.1) l (LJ _ _ l) d (IH _ _ _ d)).
  - move=> t0 na A B s u d1 d2 d3.
    exact (IHΓ _ _ _ d1, XApp _ (typing_gen_wf_local cmp d1) _ _ _ _ _ _ (IHΓ _ _ _ d1)
      d1 (IH _ _ _ d1) d2 (IH _ _ _ d2) d3 (IH _ _ _ d3)).
  - move=> cst u decl a hd hc; exact (WL _ a, XConst _ a _ _ _ (WL _ a) hd hc).
  - move=> ind u mdecl idecl a hd hc; exact (WL _ a, XInd _ a _ _ _ _ hd (WL _ a) hc).
  - move=> ind i u mdecl idecl cdecl a hd hc;
      exact (WL _ a, XConstruct _ a _ _ _ _ _ _ hd (WL _ a) hc).
  - move=> ci p c brs indices ps mdecl idecl predctx ptm hd hp hc
      [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance ind_inst not_cofinite]
      [wf_brs brs_ty].
    split; first exact (IHΓ _ _ _ hc).
    apply: (XCase _ (typing_gen_wf_local cmp hc) ci p c brs indices ps mdecl idecl hd
      (IHΓ _ _ _ hc) eq_npars conv_pctx wf_pred cons wf_pctx hp (IH _ _ _ hp) (IHΓ _ _ _ hp)
      allowed_elim elim_relevance
      (ctx_inst_map _ (fun t T d => (d, IH _ _ _ d)) _ _ ind_inst)
      hc (IH _ _ _ hc) not_cofinite wf_brs).
    refine (All2i_mapT _ _ _ _ brs_ty) => i cdecl br [e [w [h1 h2]]].
    exact (e, (IHΓ _ _ _ h1, ((h1, IH _ _ _ h1), (h2, IH _ _ _ h2)))).
  - move=> p c u mdecl idecl cdecl pdecl args hd hc hl.
    exact (IHΓ _ _ _ hc, XProj _ (typing_gen_wf_local cmp hc) _ _ _ _ _ _ _ hd _ (IHΓ _ _ _ hc)
      hc (IH _ _ _ hc) hl).
  - move=> mfix n decl a hg hn ht hb hw.
    exact (WL _ a, XFix _ a _ _ _ (WL _ a) hg hn ht (All_mapT (fun d h => LJ _ _ h) _ ht)
      hb (All_mapT (fun d h => LJ _ _ h) _ hb) hw).
  - move=> mfix n decl a hg hn ht hb hw.
    exact (WL _ a, XCoFix _ a _ _ _ (WL _ a) hg hn ht (All_mapT (fun d h => LJ _ _ h) _ ht)
      hb (All_mapT (fun d h => LJ _ _ h) _ hb) hw).
  - move=> p prim_ty cdecl a hp hd hi hh.
    exact (WL _ a, XPrim _ a _ _ _ (WL _ a) hp hd hi hh
      (primitive_typing_hyps_map _ _ (fun t T d => IH _ _ _ d) _ hh)).
  - move=> t0 A B s d1 d2 hc.
    exact (IHΓ _ _ _ d1, XCumul _ (typing_gen_wf_local cmp d1) _ _ _ _ (IHΓ _ _ _ d1)
      d1 (IH _ _ _ d1) d2 (IH _ _ _ d2) hc).
Defined.

End Fixed.

(** The extended judgment: the former field [rmb_typing_wf_local] of
    the former hypothesis record [rew_meta_base] (RewMetaProved.v). *)
Lemma typing_x_wf_local `{R : RewRules.rew_rules} {cf : checker_flags} (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t T :
  RewRules.rew_env Σ -> Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ.
Proof. by move=> _; exact: typing_gen_wf_local. Qed.
