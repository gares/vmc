(** * Eta: typing facts of the postponement

    - [welltyped_x_zipc_proof]: MetaRocq's
      [PCUICSafeLemmata.welltyped_context] for [typing_x]: a subterm of a
      typed term is typed in the context of its position. One stack entry
      at a time ([welltyped_x_fill]), by the generic inversions of
      RewTypingInv.v (with a trivial relation on the types); the return
      type and branches of a match are typed in contexts equal to the
      stack's ([PCUICCasesContexts.inst_case_predicate_context_eq],
      [inst_case_branch_context_eq]), the parameters by [ind_inst].
    - [typing_x_lambda_sort_proof]: a lambda is not a type (its type is
      convertible to a product, which reduces only to products).
    - [typing_x_case_not_prod_all], [typing_x_proj_not_prod_all],
      [typing_x_fix_arg_not_prod_all]: a match scrutinee, a projected term
      and the recursive argument of an applied fixpoint have a type, an
      applied inductive type, that does not reduce to a product
      ([ind_redx_not_prod]); so not all their types do. This is the form
      [EtaDefs.re_aux_prod] (which concludes for every type) combines
      with. The statements for an arbitrary type [C] would need
      principal types (MetaRocq's [PCUICPrincipality], not replayed for
      [typing_x]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition PCUICCases PCUICCasesContexts.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInv RewMetaRed RewMeta
     RewMetaProved.
Import ListNotations.

Set Default Goal Selector "!".

Section Typed.
Context `{R : rew_rules} {cf : checker_flags}.

(** An applied inductive type does not reduce to a product. *)
Lemma ind_redx_not_prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ ind u args
    na A B :
  rew_env Σ -> Σ ;;; Γ |- mkApps (tInd ind u) args ⇝x* tProd na A B -> False.
Proof.
move=> hE /(rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE) [args' [e _]].
move: e; case: args' => [|a l] //=.
elim: l (tInd ind u) a => [|x l ih] f b //=.
exact: ih.
Qed.

Lemma typing_x_lambda_sort_proof (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ na A b s :
  rew_env Σ -> Σ ;;; Γ |-x tLambda na A b : tSort s -> False.
Proof.
move=> hE /(rmb_inversion_Lambda MB Σ _ _ _ _ _ hE) [B [_ _ h]].
have [na' [A' [B' [hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ hE h.
by have := rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ hE hr.
Qed.

(** A term with an applied inductive type has a type that is not a product. *)
Lemma ind_typed_not_all_prod (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ c ind u args :
  rew_env Σ -> Σ ;;; Γ |-x c : mkApps (tInd ind u) args ->
  (forall C, Σ ;;; Γ |-x c : C -> ∑ na A B, Σ ;;; Γ |- C ⇝x* tProd na A B) -> False.
Proof.
move=> hE hc /(_ _ hc) [na [A [B h]]].
exact: (ind_redx_not_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ hE h).
Qed.

Lemma typing_x_case_not_prod_all (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ ci p c brs T :
  rew_env Σ -> Σ ;;; Γ |-x tCase ci p c brs : T ->
  (forall C, Σ ;;; Γ |-x c : C -> ∑ na A B, Σ ;;; Γ |- C ⇝x* tProd na A B) -> False.
Proof.
move=> hE /(rmb_inversion_Case MB Σ _ _ _ _ _ _ hE) [mdecl [idecl [_ [indices [cid _]]]]] hall.
destruct cid; exact: (ind_typed_not_all_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE scrut_ty hall).
Qed.

Lemma typing_x_proj_not_prod_all (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ pr c T :
  rew_env Σ -> Σ ;;; Γ |-x tProj pr c : T ->
  (forall C, Σ ;;; Γ |-x c : C -> ∑ na A B, Σ ;;; Γ |- C ⇝x* tProd na A B) -> False.
Proof.
move=> hE /(rmb_inversion_Proj MB Σ _ _ _ _ hE) [u [_ [_ [_ [_ [args [_ hc _ _]]]]]]].
exact: (ind_typed_not_all_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE hc).
Qed.

Lemma typing_x_fix_arg_not_prod_all (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ}
    Γ mfix idx args d a T :
  rew_env Σ -> Σ ;;; Γ |-x mkApps (tFix mfix idx) args : T ->
  nth_error mfix idx = Some d -> nth_error args d.(rarg) = Some a ->
  (forall C, Σ ;;; Γ |-x a : C -> ∑ na A B, Σ ;;; Γ |- C ⇝x* tProd na A B) -> False.
Proof.
move=> hE ht hd ha.
have [A [hA hsp]] := rmb_inversion_mkApps MB Σ _ _ _ _ hE ht.
have [decl [_ hnth htys _ hwf hcum]] := rmb_inversion_Fix MB Σ _ _ _ _ hE hA.
move: hnth; rw hd => -[ed]; subst decl.
have hty : isType_x Σ Γ (dtype d).
{ apply: isTypeRel_x_isType_x; exact: (nth_error_all hd htys). }
have hsp' := rmb_typing_spine_strengthen MB Σ _ _ _ _ _ hE hsp hty hcum.
have := rmb_wf_fixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ hE hwf hd hty (hsp' wfΣ).
rw ha => -[ind [u [indargs [harg _]]]].
exact: (ind_typed_not_all_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE harg).
Qed.

End Typed.

(** ** Subterms of typed terms are typed *)

Section Subterm.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).

(** The generic inversions of RewTypingInv.v, with no conclusion on the
    type of the term. *)
Ltac inv lem :=
  move/(lem cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt)
          (fun _ _ _ _ _ _ _ _ _ _ => tt)).

Lemma ctx_inst_welltyped_x Γ args Δ t :
  ctx_inst (typing_x Σ) Γ args Δ -> In t args -> welltyped_x Σ Γ t.
Proof.
elim=> [|na T i inst Δ' hi _ ih|na b T inst Δ' _ ih] //=.
by case=> [<-|/ih]; [exists T|].
Qed.

Lemma welltyped_x_fill Γ t se :
  welltyped_x Σ Γ (fill_hole t se) -> welltyped_x Σ (Γ ,,, stack_entry_context se) t.
Proof.
case=> T; case: se => /=.
- by move=> v; inv inversion_App => -[na [A [B [h _]]]]; exists (tProd na A B).
- by move=> u; inv inversion_App => -[na [A [B [_ [h _]]]]]; exists A.
- by move=> ? ? ?; inv inversion_App => -[na [A [B [_ [h _]]]]]; exists A.
- move=> [[mfix1 [na b r|na ty r]] mfix2] idx h.
  all: have [decl [_ [_ [hty [hbd _]]]]] := inversion_Fix cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt) (fun _ _ _ _ _ _ _ _ _ _ => tt) h.
  all: rw /= in hty hbd *.
  + have [_ hc] := All_app hty; inversion_clear hc as [|? ? hd].
    by move: hd => [_ [s [hs _]]]; exists (tSort s).
  + have [_ hc] := All_app hbd; inversion_clear hc as [|? ? hd]; move: hd => [hb _].
    by move: hb; rw /= fix_context_fix_context_alt map_app /= => hb; eexists; exact: hb.
- by move=> ? ? ?; inv inversion_App => -[na [A [B [_ [h _]]]]]; exists A.
- move=> [[mfix1 [na b r|na ty r]] mfix2] idx h.
  all: have [decl [_ [_ [hty [hbd _]]]]] := inversion_CoFix cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt) (fun _ _ _ _ _ _ _ _ _ _ => tt) h.
  all: rw /= in hty hbd *.
  + have [_ hc] := All_app hty; inversion_clear hc as [|? ? hd].
    by move: hd => [_ [s [hs _]]]; exists (tSort s).
  + have [_ hc] := All_app hbd; inversion_clear hc as [|? ? hd]; move: hd => [hb _].
    by move: hb; rw /= fix_context_fix_context_alt map_app /= => hb; eexists; exact: hb.
- (* parameters: [ind_inst]; return type: [inst_case_predicate_context_eq] *)
  move=> ci [params1 params2 pu pctx pret|pars pu pctx] c brs h.
  all: have [mdecl [idecl [_ [indices [cid _]]]]] := inversion_Case cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt) (fun _ _ _ _ _ _ _ _ _ _ => tt) h.
  all: destruct cid; rw /= in ind_inst pret_ty conv_pctx *.
  + apply: (ctx_inst_welltyped_x _ _ _ _ ind_inst).
    by rw in_app_iff in_app_iff /=; tauto.
  + exists (tSort ps); move: pret_ty.
    by rw /predctx (@inst_case_predicate_context_eq _ _ _
      (fill_predicate_hole (pred_hole_return pars pu pctx) t) conv_pctx).
- move=> ci p brs h.
  have [mdecl [idecl [_ [indices [cid _]]]]] := inversion_Case cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt) (fun _ _ _ _ _ _ _ _ _ _ => tt) h.
  by destruct cid; eexists; exact: scrut_ty.
- (* branch: [inst_case_branch_context_eq] *)
  move=> ci p c [[brs1 [bctx]] brs2] h.
  have [mdecl [idecl [_ [indices [cid _]]]]] := inversion_Case cumulx Σ (fun _ _ _ => unit) (fun _ _ _ _ => tt) (fun _ _ _ _ _ _ _ _ _ _ => tt) h.
  destruct cid; rw /= in brs_ty *.
  have [cs1 [cs2 [_ [_ ha]]]] := All2i_app_inv_r _ _ _ _ _ brs_ty.
  depelim ha; case: p0 => heq [_ [hb _]].
  have e := @inst_case_branch_context_eq ci mdecl x p {| bcontext := bctx; bbody := t |} heq.
  by move: e hb; rw /case_branch_context /= => -> hb; eexists; exact hb.
- by move=> pr; inv inversion_Proj => -[u [_ [_ [_ [_ [args [_ [h _]]]]]]]]; eexists; exact h.
- by move=> na B; inv inversion_Prod => -[s1 [s2 [[_ [s [h _]]] _]]]; eexists; exact h.
- by move=> na A; inv inversion_Prod => -[s1 [s2 [_ [h _]]]]; eexists; exact h.
- by move=> na b; inv inversion_Lambda => -[B [[_ [s [h _]]] _]]; eexists; exact h.
- by move=> na A; inv inversion_Lambda => -[B [_ [h _]]]; eexists; exact h.
- by move=> na B b; inv inversion_LetIn => -[A [[h _] _]]; eexists; exact h.
- by move=> na b b'; inv inversion_LetIn => -[A [[_ [s [h _]]] _]]; eexists; exact h.
- by move=> na b B; inv inversion_LetIn => -[A [_ [h _]]]; eexists; exact h.
- move=> l l0 def; inv inversion_Prim => -[pty [cd [_ _ _ _ hh _]]].
  by depelim hh; eexists; exact hty.
- move=> l l0 ty; inv inversion_Prim => -[pty [cd [_ _ _ _ hh _]]].
  by depelim hh; eexists; exact hdef.
- move=> l bef after def ty; inv inversion_Prim => -[pty [cd [_ _ _ _ hh _]]].
  depelim hh; have [_ hc] := All_app hvalue.
  by inversion_clear hc; eexists; eassumption.
Qed.

Lemma welltyped_x_zipc_proof (MB : rew_meta R) {wfΣ : wf Σ} Γ t π :
  rew_env Σ -> welltyped_x Σ Γ (zipc t π) -> welltyped_x Σ (Γ ,,, stack_context π) t.
Proof.
move=> _; elim: π t => [|se π ih] t //= /ih /welltyped_x_fill.
by rw /app_context app_assoc.
Qed.

End Subterm.
