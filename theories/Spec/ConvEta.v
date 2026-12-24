(** * Declarative conversion with lambda-eta

    [convSpecη Σ Γ t u] is MetaRocq's declarative conversion [convSpec]
    ([PCUICCumulativitySpec], [cumulSpec0 Σ Γ Conv]) closed under the
    lambda-eta rule

      [tLambda na A (tApp (lift0 1 t) (tRel 0)) ≡ t],

    and under changes of relevance annotations ([relevance_step], rule
    [convη_rel]), under symmetry, transitivity, and one generic congruence rule for
    one-hole contexts:

      [Σ ;;; Γ ,,, stack_context π |- t =η u  ->
       Σ ;;; Γ |- zipc t π =η zipc u π]      (rule [convη_ctx]).

    It is the target relation of the soundness theorem of VM conversion
    (README.theorems.md).

    ** Design choices

    - {b Inclusion, not a copy.}  [convSpec] is included as one rule, instead
      of copying the 30 rules of [cumulSpec0].  Its congruence rules do not
      reach under an eta step, hence the congruence rule below.
    - {b One generic congruence rule (decided with the user).}  The one-hole
      contexts are MetaRocq's stacks ([PCUICPosition]: [stack], [zipc],
      [stack_context]), used as they are: they cover every position of
      every constructor (both sides of [tApp]; domains and bodies of
      [tLambda] and [tProd]; the three positions of [tLetIn]; parameters,
      return type, scrutinee and branch bodies of [tCase]; [tProj]; types
      and bodies of [tFix] and [tCoFix]; primitive arrays), and
      [stack_context] gives the context of the hole (the binder of a
      lambda or product, [inst_case_predicate_context] for the return type,
      [inst_case_branch_context] for a branch, [fix_context] for a fixpoint
      body).  The only constructor without positions is [tEvar], which has
      no stack entry in [PCUICPosition] and no typing rule in PCUIC (and
      never occurs in a well-typed term).  The binder contexts of a match
      ([pcontext], [bcontext]) are not positions, as in [PCUICPosition].
      The rule has no side condition, as the congruences of [cumulSpec0].
    - {b Congruences on several positions are derived.}  A one-hole rule
      changes one position; changing several ([convSpecη_App],
      [convSpecη_Lambda], [convSpecη_Prod], [convSpecη_Case],
      [convSpecη_Fix], [convSpecη_CoFix]) chains one-hole steps by
      transitivity, so these lemmas carry its well-scopedness conditions:
      [is_closed_context Γ] and both sides well-scoped in [Γ].  (The
      congruences [convη_App] and [convη_Lambda] of the previous version
      had none; they are not derivable without them, since the
      transitivity rule is restricted.)  One-position congruences
      ([convSpecη_App_l], [convSpecη_Lambda_bd], [convSpecη_Proj], ...,
      and [convSpecη_fill] for any stack entry) have no side condition.
      The derived lemmas order the steps so that each premise is stated in
      the context of the left-hand side, as in [cumulSpec0]: bodies before
      domains, fixpoint bodies before fixpoint types, return type and
      branches before parameters.
    - {b Untyped eta.}  The eta rule has no typing premise and the domain [A]
      is arbitrary, as in Rocq's kernel, and as in the VM, whose closures do
      not record the domain of a lambda.  With beta this identifies
      [tLambda na A b] and [tLambda na B b] for every [A] and [B]
      (eta-expand one side, then beta-reduce).  Decided with the user: keep
      it untyped, faithful to the VM; the main theorem assumes [t] and [u]
      well-typed, where this domain irrelevance is harmless.
    - {b Relevance annotations are not compared (decided with the user).}
      [convSpec] compares the relevances of binders and of matches
      ([eq_binder_annot] in [cumul_Prod], [cumul_Lambda], [cumul_LetIn],
      [cumul_Fix], [cumul_CoFix]; the same [case_info] in [cumul_Case]).
      Rocq's kernel does not: its conversion ignores the annotation of
      the second binder of two products, lambdas or blocks of
      (co)fixpoints, and compares only the inductive type of two matches
      (rocq/kernel/conversion.ml:566, 554, 701, 721 and 852), and neither does
      the VM, whose values carry no annotation. Proving that two
      convertible well-typed types have sorts of the same relevance needs
      more than confluence up to the erasure of domains and annotations
      (a normalization argument; Gilbert's thesis, "A type theory with
      definitional proof-irrelevance", 2019, gets it from a logical
      relation, §4.3.3, and calls the marks "inferrable data" without
      proof for Coq; see README.theorems.md), so the relation includes the rule
      [convη_rel], which changes the annotations at the head of a term
      ([relevance_step]): the binder annotations of [tLambda], [tProd],
      [tLetIn], [tFix] and [tCoFix], and the [ci_relevance] of [tCase].
      With the congruence rule, any annotation in a term can be changed.
      The binder contexts of a match ([pcontext], [bcontext]) are not
      positions: the typing of the match fixes their annotations from its
      inductive type.
    - {b Well-scoped transitivity.}  As MetaRocq's [cumul_Trans], the
      transitivity rule requires [is_closed_context Γ] and that the middle
      term be well-scoped in [Γ] ([is_open_term Γ u]); this keeps the
      relation within the well-scoped world of [ws_cumul_pb].  Symmetry and
      the congruence rule have no side condition, again as in [cumulSpec0].
    - Only conversion ([Conv]) is extended here. The kernel runs the VM's
      test for cumulativity too ([Vconv.vm_conv CUMUL]); the corresponding
      relation, [cumulSpecη], is the closure of [convSpecη] and MetaRocq's
      [cumulSpec] under transitivity ([CumulEta.v]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion PCUICPosition PCUICInduction
     PCUICSigmaCalculus.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From MetaRocq.PCUIC Require PCUICClosed.

Set Default Goal Selector "!".

(** [relevance_step t u]: [u] is [t] with other annotations at its head:
    the binder annotation (name and relevance) of a [tLambda], [tProd] or
    [tLetIn], those of the functions of a [tFix] or [tCoFix], or the
    relevance of a [tCase] ([ci_relevance]; same inductive type and number
    of parameters). *)
Definition relevance_def (d d' : def term) : Prop :=
  [/\ d'.(dtype) = d.(dtype), d'.(dbody) = d.(dbody) & d'.(rarg) = d.(rarg)].

Inductive relevance_step : term -> term -> Type :=
| relevance_Lambda na na' A t : relevance_step (tLambda na A t) (tLambda na' A t)
| relevance_Prod na na' A B : relevance_step (tProd na A B) (tProd na' A B)
| relevance_LetIn na na' b B t : relevance_step (tLetIn na b B t) (tLetIn na' b B t)
| relevance_Case ci ci' p c brs :
    ci'.(ci_ind) = ci.(ci_ind) -> ci'.(ci_npar) = ci.(ci_npar) ->
    relevance_step (tCase ci p c brs) (tCase ci' p c brs)
| relevance_Fix mfix mfix' idx :
    All2 relevance_def mfix mfix' -> relevance_step (tFix mfix idx) (tFix mfix' idx)
| relevance_CoFix mfix mfix' idx :
    All2 relevance_def mfix mfix' -> relevance_step (tCoFix mfix idx) (tCoFix mfix' idx).

Inductive convSpecη {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| convη_spec t u :
    Σ ;;; Γ |- t =s u ->
    convSpecη Σ Γ t u
| convη_eta na A t :
    convSpecη Σ Γ (tLambda na A (tApp (lift0 1 t) (tRel 0))) t
| convη_rel t u :
    relevance_step t u ->
    convSpecη Σ Γ t u
| convη_sym t u :
    convSpecη Σ Γ t u ->
    convSpecη Σ Γ u t
| convη_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    convSpecη Σ Γ t u ->
    convSpecη Σ Γ u v ->
    convSpecη Σ Γ t v
| convη_ctx (π : stack) t u :
    convSpecη Σ (Γ ,,, stack_context π) t u ->
    convSpecη Σ Γ (zipc t π) (zipc u π).

Notation " Σ ;;; Γ |- t =η u " := (@convSpecη _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

(** [#k-1 … #0]. *)
Fixpoint rels (k : nat) : list term :=
  match k with
  | 0 => []
  | S k => tRel k :: rels k
  end.

Lemma length_rels k : #|rels k| = k.
Proof. by elim: k => //= k ->. Qed.

Section Rels.
Local Open Scope sigma_scope.

Lemma rels_add p q : rels (p + q) = map (lift0 q) (rels p) ++ rels q.
Proof. by elim: p => //= p ->; rw Nat.add_comm. Qed.

Lemma in_rels k x : In x (rels k) -> exists i, x = tRel i /\ i < k.
Proof. elim: k => //= k ih [<-|/ih [i [-> h]]]; [exists k|exists i]; split => //; lia. Qed.

Lemma list_size_rels d : list_size PCUICSize.size (rels d) = d + d.
Proof. by elim: d => //= d ->; lia. Qed.

Lemma nth_error_rev_rels j i : i < j -> nth_error (List.rev (rels j)) i = Some (tRel i).
Proof.
  elim: j i => [|j IH] i Hi /=; first lia.
  case: (Nat.lt_ge_cases i j) => H.
  - by rw nth_error_app1 ?List.length_rev ?length_rels // IH.
  - have -> : i = j by lia.
    by rw nth_error_app2 List.length_rev length_rels // Nat.sub_diag.
Qed.

Lemma map_lift_rels n k r : r <= k -> map (lift n k) (rels r) = rels r.
Proof.
elim: r => //= r IH H; rw (IH ltac:(lia)).
by case: Nat.leb_spec => //; lia.
Qed.

Lemma subst_rels_ge s k n : n <= k -> map (subst s k) (rels n) = rels n.
Proof.
elim: n => //= n IH Hn; rw IH; first lia.
by case: (Nat.leb_spec k n) => //; lia.
Qed.

Lemma subst_rels ts σ : map (subst (List.rev ts ++ σ) 0) (rels #|ts|) = ts.
Proof.
  elim: ts σ => //= t ts IH σ.
  rw -app_assoc IH /= Nat.sub_0_r nth_error_app2; first by rw List.length_rev.
  rw List.length_rev Nat.sub_diag /=.
  by rw lift0_p.
Qed.

Lemma subst_ids_lift j k t : subst (List.rev (rels j)) k (lift j (k + j) t) = t.
Proof.
  induction t in k |- * using term_forall_list_ind; simpl; eauto;
    try (f_equal; rewrite -> ?map_map_compose, ?compose_on_snd, ?compose_map_def,
                  ?length_map, ?Nat.add_assoc, ?map_predicate_map_predicate; solve_all).
  case: (Nat.leb_spec (k + j) n) => H1.
  - rw (_ : (k <=? j + n) = true); first by apply/Nat.leb_spec0; lia.
    rw (proj2 (nth_error_None _ _)); first by rw List.length_rev length_rels; lia.
    by rw List.length_rev length_rels; congr tRel; lia.
  - case: (Nat.leb_spec k n) => H2 //.
    rw nth_error_rev_rels; first lia.
    by rw /=; congr tRel; lia.
Qed.

Lemma map_subst_instance_rels u k : map (subst_instance u) (rels k) = rels k.
Proof. by elim: k => //= k ->. Qed.

Lemma length_peel_env j σ : #|List.rev (rels j) ++ map (lift0 j) σ| = j + #|σ|.
Proof. by rw length_app List.length_rev length_rels length_map. Qed.

Lemma closedn_lift_rels k n t : closedn k t -> closedn (n + k) (mkApps (lift0 n t) (rels n)).
Proof.
move=> Ht; rw PCUICClosed.closedn_mkApps; apply/andP; split.
- by have := PCUICClosed.closedn_lift n k 0 t Ht; rw Nat.add_comm.
- have : forall r, r <= n + k -> forallb (closedn (n + k)) (rels r).
  + by elim=> //= r IH Hr; rw IH; [lia | rw andbT; apply/Nat.ltb_spec0; lia].
  + by apply; lia.
Qed.

Lemma closedn_lift_rels_pred k n t :
  0 < n -> closedn (S k) t -> closedn (k + n) (mkApps (lift0 (n - 1) t) (rels (n - 1))).
Proof. by move=> Hn /(closedn_lift_rels _ (n - 1)); rw (_ : n - 1 + S k = k + n); first lia. Qed.

Lemma on_free_vars_rels P k : forallb (on_free_vars (shiftnP k P)) (rels k).
Proof.
  apply/forallb_forall => x /in_rels [i [-> h]] /=; rw /shiftnP.
  by case: (Nat.ltb_spec i k) => //; lia.
Qed.

Lemma inst_rels n σ : map (inst (⇑^n σ)) (rels n) = rels n.
Proof.
suff H : forall k, k <= n -> map (inst (⇑^n σ)) (rels k) = rels k by apply: H.
elim=> [|k IH] Hk //=.
rw IH; first lia.
by rw Upn_lt //; lia.
Qed.

Lemma map_inst_up_rels k σ : map (inst (up k σ)) (rels k) = rels k.
Proof.
  rw -{2}(map_id (rels k)); apply: map_ext_in => x /in_rels [i [-> h]] /=.
  exact: up_lt.
Qed.

Lemma inst_rels_consn l σ : map (inst (List.rev l ⋅n σ)) (rels #|l|) = l.
Proof.
elim: l σ => //= x l IH σ.
have E t : inst ((List.rev l ++ [x]) ⋅n σ) t = inst (List.rev l ⋅n (x ⋅ σ)) t.
{ apply: inst_ext => i; rw (subst_consn_app i) /subst_consn.
  case: (nth_error _ _) => //; case: (_ - _) => [|k] //=.
  by case: k => [|k] /=. }
have -> : map (inst ((List.rev l ++ [x]) ⋅n σ)) (rels #|l|) = l.
{ rw -[RHS](IH (x ⋅ σ)); apply: map_ext => t; exact: E. }
rw (subst_consn_app #|l|) subst_consn_ge List.length_rev // Nat.sub_diag.
by rw /subst_consn.
Qed.

End Rels.

Section ConvSpecEta.
Context {cf : checker_flags} (Σ : global_env_ext).
Implicit Types (Γ : context) (t u v : term).

Lemma convSpec_convSpecη Γ t u : Σ ;;; Γ |- t =s u -> Σ ;;; Γ |- t =η u.
Proof. exact: convη_spec. Qed.

Lemma convSpecη_refl Γ t : Σ ;;; Γ |- t =η t.
Proof. by apply: convη_spec; apply: cumul_Refl. Qed.

Lemma convSpecη_sym Γ t u : Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- u =η t.
Proof. exact: convη_sym. Qed.

Lemma convSpecη_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- u =η v -> Σ ;;; Γ |- t =η v.
Proof. exact: convη_trans. Qed.

Lemma convSpecη_eta Γ na A t :
  Σ ;;; Γ |- tLambda na A (tApp (lift0 1 t) (tRel 0)) =η t.
Proof. exact: convη_eta. Qed.

(** ** Congruence *)

Lemma convSpecη_ctx Γ π t u :
  Σ ;;; Γ ,,, stack_context π |- t =η u ->
  Σ ;;; Γ |- zipc t π =η zipc u π.
Proof. exact: convη_ctx. Qed.

(** One stack entry: a hole directly below a constructor. *)
Lemma convSpecη_fill Γ se t u :
  Σ ;;; Γ ,,, stack_entry_context se |- t =η u ->
  Σ ;;; Γ |- fill_hole t se =η fill_hole u se.
Proof. by move=> h; apply: (convη_ctx _ _ [se]) => /=; rw app_nil_r. Qed.

(** One position at a time: no side condition. *)
Lemma convSpecη_App_l Γ t t' u :
  Σ ;;; Γ |- t =η t' -> Σ ;;; Γ |- tApp t u =η tApp t' u.
Proof. exact: (convSpecη_fill _ (App_l u)). Qed.

Lemma convSpecη_App_r Γ t u u' :
  Σ ;;; Γ |- u =η u' -> Σ ;;; Γ |- tApp t u =η tApp t u'.
Proof. exact: (convSpecη_fill _ (App_r t)). Qed.

Lemma convSpecη_Lambda_ty Γ na A A' t :
  Σ ;;; Γ |- A =η A' -> Σ ;;; Γ |- tLambda na A t =η tLambda na A' t.
Proof. exact: (convSpecη_fill _ (Lambda_ty na t)). Qed.

Lemma convSpecη_Lambda_bd Γ na A t t' :
  Σ ;;; Γ ,, vass na A |- t =η t' -> Σ ;;; Γ |- tLambda na A t =η tLambda na A t'.
Proof. exact: (convSpecη_fill _ (Lambda_bd na A)). Qed.

Lemma convSpecη_Prod_l Γ na A A' B :
  Σ ;;; Γ |- A =η A' -> Σ ;;; Γ |- tProd na A B =η tProd na A' B.
Proof. exact: (convSpecη_fill _ (Prod_l na B)). Qed.

Lemma convSpecη_Prod_r Γ na A B B' :
  Σ ;;; Γ ,, vass na A |- B =η B' -> Σ ;;; Γ |- tProd na A B =η tProd na A B'.
Proof. exact: (convSpecη_fill _ (Prod_r na A)). Qed.

Lemma convSpecη_Proj Γ p c c' :
  Σ ;;; Γ |- c =η c' -> Σ ;;; Γ |- tProj p c =η tProj p c'.
Proof. exact: (convSpecη_fill _ (Proj p)). Qed.

(** Several positions at once: transitivity, hence its well-scopedness
    conditions; both sides being well-scoped suffices. *)
Lemma convSpecη_App Γ t t' u u' :
  is_closed_context Γ ->
  is_open_term Γ (tApp t u) -> is_open_term Γ (tApp t' u') ->
  Σ ;;; Γ |- t =η t' -> Σ ;;; Γ |- u =η u' ->
  Σ ;;; Γ |- tApp t u =η tApp t' u'.
Proof.
  move=> hΓ /= /andP[_ hu] /andP[ht' _] h1 h2.
  apply: (convSpecη_trans _ _ (tApp t' u) _ hΓ).
  { by rw /= ht' hu. }
  { exact: convSpecη_App_l. }
  exact: convSpecη_App_r.
Qed.

Lemma convSpecη_Lambda Γ na na' A A' t t' :
  is_closed_context Γ ->
  is_open_term Γ (tLambda na A t) -> is_open_term Γ (tLambda na' A' t') ->
  Σ ;;; Γ |- A =η A' -> Σ ;;; Γ ,, vass na A |- t =η t' ->
  Σ ;;; Γ |- tLambda na A t =η tLambda na' A' t'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' ht'] h1 h2.
  apply: (convSpecη_trans _ _ (tLambda na A t') _ hΓ).
  { by rw /= hA ht'. }
  { exact: convSpecη_Lambda_bd. }
  apply: (convSpecη_trans _ _ (tLambda na A' t') _ hΓ).
  { by rw /= hA' ht'. }
  { exact: convSpecη_Lambda_ty. }
  exact: convη_rel (relevance_Lambda _ _ _ _).
Qed.

Lemma convSpecη_Prod Γ na na' A A' B B' :
  is_closed_context Γ ->
  is_open_term Γ (tProd na A B) -> is_open_term Γ (tProd na' A' B') ->
  Σ ;;; Γ |- A =η A' -> Σ ;;; Γ ,, vass na A |- B =η B' ->
  Σ ;;; Γ |- tProd na A B =η tProd na' A' B'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' hB'] h1 h2.
  apply: (convSpecη_trans _ _ (tProd na A B') _ hΓ).
  { by rw /= hA hB'. }
  { exact: convSpecη_Prod_r. }
  apply: (convSpecη_trans _ _ (tProd na A' B') _ hΓ).
  { by rw /= hA' hB'. }
  { exact: convSpecη_Prod_l. }
  exact: convη_rel (relevance_Prod _ _ _ _).
Qed.

(** Changing the elements of a list one by one, from left to right.  [Q]
    gives the well-scopedness of the elements, so that every intermediate
    list is well-scoped. *)
Lemma convSpecη_list {A : Type} Γ (F : list A -> term) (R : A -> A -> Type)
    (Q : A -> bool) l l' :
  is_closed_context Γ ->
  (forall m, #|m| = #|l| -> forallb Q m -> is_open_term Γ (F m)) ->
  forallb Q l -> forallb Q l' ->
  All2 R l l' ->
  (forall l1 l1' x x' l2, All2 R l1 l1' -> R x x' -> l = l1 ++ x :: l2 ->
     Σ ;;; Γ |- F (l1' ++ x :: l2) =η F (l1' ++ x' :: l2)) ->
  Σ ;;; Γ |- F l =η F l'.
Proof.
  move=> hΓ + + + hl; elim: hl F => [|x x' l1 l1' hx hl ih] F hF hQ hQ' hstep.
  - exact: convSpecη_refl.
  - move: hQ hQ' => /= /andP[_ hQ] /andP[hx' hQ'].
    apply: (convSpecη_trans _ _ (F (x' :: l1))).
    + exact: hΓ.
    + by apply: hF => //=; rw hx'.
    + exact: (hstep [] [] x x' l1).
    + apply: (ih (fun m => F (x' :: m))) => //.
      * by move=> m hm hm'; apply: hF => /=; [rw hm|rw hx'].
      * move=> l2 l2' y y' l3 h12 hy e.
        apply: (hstep (x :: l2) (x' :: l2') y y' l3) => //=.
        -- exact: All2_cons.
        -- by rw e.
Qed.

Lemma map_def_sig_All2 {R : def term -> def term -> Type} l l' :
  (forall d d', R d d' -> def_sig d' = def_sig d) ->
  All2 R l l' -> map def_sig l' = map def_sig l.
Proof. by move=> hR; elim=> //= d d' {}l {}l' /hR -> _ ->. Qed.

(** Fixpoints and cofixpoints: first the bodies, whose context
    [fix_context mfix] mentions the types, then the types.  [mk] and [E] are
    [tFix]/[Fix] or [tCoFix]/[CoFix]. *)
Lemma convSpecη_mfix Γ (mk : mfixpoint term -> term)
    (E : mfix_hole -> stack_entry) mfix mfix' :
  (forall mh t, fill_hole t (E mh) = mk (fill_mfix_hole mh t)) ->
  (forall mh, stack_entry_context (E mh) = mfix_hole_context mh) ->
  (forall P m, on_free_vars P (mk m) =
     forallb (test_def (on_free_vars P) (on_free_vars (shiftnP #|m| P))) m) ->
  is_closed_context Γ ->
  is_open_term Γ (mk mfix) -> is_open_term Γ (mk mfix') ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =η d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =η d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- mk mfix =η mk mfix'.
Proof.
  move=> hfill hctx hfv hΓ; rw !hfv => hl hr hall.
  rw -(All2_length hall) in hr.
  set Q := test_def _ _ in hl hr.
  (* The intermediate list: the types of [mfix], the bodies of [mfix']. *)
  have [mid [h1 h2]] : {mid & All2 (fun d y => [× y.(dname) = d.(dname),
      y.(dtype) = d.(dtype), y.(rarg) = d.(rarg) &
      Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =η y.(dbody)]) mfix mid ×
    All2 (fun y d' => [× d'.(dname) = y.(dname), d'.(rarg) = y.(rarg),
      d'.(dbody) = y.(dbody) & Σ ;;; Γ |- y.(dtype) =η d'.(dtype)]) mid mfix'}.
  { apply: (All2_split _ _ _ _ _ _ hall) => d d' [hn hr' ht hb].
    by exists (mkdef _ d.(dname) d.(dtype) d'.(dbody) d.(rarg)). }
  have hmid : forallb Q mid.
  { have ht : All (fun y => is_open_term Γ y.(dtype)) mid.
    { apply: (All2_All_right (All2_All_mix_left (forallb_All _ _ hl) h1)).
      by move=> d y [+ [_ e _ _]]; rw /Q /test_def e => /andP[]. }
    have hb : All (fun y => on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0))
                              y.(dbody)) mid.
    { apply: (All2_All_left (All2_All_mix_right (forallb_All _ _ hr) h2)).
      by move=> y d' [[_ _ e _]]; rw /Q /test_def e => /andP[]. }
    apply: All_forallb; apply: (All_impl (All_mix ht hb)) => y [hy1 hy2].
    by rw /Q /test_def hy1 hy2. }
  have hscope m : #|m| = #|mfix| -> forallb Q m -> is_open_term Γ (mk m).
  { by rw hfv => ->. }
  have hmidlen : #|mid| = #|mfix| by rw (All2_length h1).
  apply: (convSpecη_trans _ _ (mk mid)) => //.
  - exact: hscope.
  - apply: (convSpecη_list _ mk _ Q _ _ hΓ hscope hl hmid h1).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 h11 [/= -> -> -> hb] e.
    have := convSpecη_fill Γ (E (l1', def_hole_body na ty ra, l2)) b b'.
    rw !hfill /=; apply.
    rw hctx /= (map_def_sig_All2 _ _ _ h11).
    + by move=> d d' [hn ht _ _]; rw /def_sig hn ht.
    + by move: hb; rw e fix_context_fix_context_alt map_app.
  - have hscope' m : #|m| = #|mid| -> forallb Q m -> is_open_term Γ (mk m).
    { by rw hmidlen; exact: hscope. }
    apply: (convSpecη_list _ mk _ Q _ _ hΓ hscope' hmid hr h2).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 _ [/= -> -> -> ht] _.
    have := convSpecη_fill Γ (E (l1', def_hole_type na b ra, l2)) ty ty'.
    by rw !hfill hctx /=; apply.
Qed.

(** The names and recursive arguments of the definitions are kept; a
    renaming is one more [convSpec] step ([cumul_Fix], [cumul_CoFix]). *)
Lemma convSpecη_Fix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tFix mfix idx) -> is_open_term Γ (tFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =η d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =η d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tFix mfix idx =η tFix mfix' idx.
Proof.
  exact: (convSpecη_mfix _ (fun m => tFix m idx) (fun mh => Fix mh idx)).
Qed.

Lemma convSpecη_CoFix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tCoFix mfix idx) -> is_open_term Γ (tCoFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =η d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =η d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tCoFix mfix idx =η tCoFix mfix' idx.
Proof.
  exact: (convSpecη_mfix _ (fun m => tCoFix m idx) (fun mh => CoFix mh idx)).
Qed.

(** Matches: first the return type and the branches, whose contexts mention
    the parameters, then the scrutinee, then the parameters.  The universe
    instance and the binder contexts of the predicate and of the branches are
    kept (they are not positions of a stack). *)
Lemma convSpecη_Case Γ ci p p' c c' brs brs' :
  is_closed_context Γ ->
  is_open_term Γ (tCase ci p c brs) -> is_open_term Γ (tCase ci p' c' brs') ->
  p'.(puinst) = p.(puinst) -> p'.(pcontext) = p.(pcontext) ->
  All2 (convSpecη Σ Γ) p.(pparams) p'.(pparams) ->
  Σ ;;; Γ ,,, inst_case_predicate_context p |- p.(preturn) =η p'.(preturn) ->
  Σ ;;; Γ |- c =η c' ->
  All2 (fun br br' => br'.(bcontext) = br.(bcontext) ×
     Σ ;;; Γ ,,, inst_case_branch_context p br |- br.(bbody) =η br'.(bbody))
    brs brs' ->
  Σ ;;; Γ |- tCase ci p c brs =η tCase ci p' c' brs'.
Proof.
  case: p p' => [pars u ctx ret] [pars' u' ctx' ret'] /= hΓ hl hr eu ectx.
  subst u' ctx' => hpars hret hc hbrs.
  have hlen := All2_length hpars.
  move: hl hr => /= /and5P[hpl hrl hxl hcl hbl] /and5P[hpr hrr _ hcr hbr].
  rw -hlen in hbr.
  set Q := (fun br : branch term => _) in hbl hbr.
  set p1 := {| pparams := pars; puinst := u; pcontext := ctx; preturn := ret' |}.
  (* the return type *)
  apply: (convSpecη_trans _ _ (tCase ci p1 c brs) _ hΓ).
  { by rw /= hpl hrr hxl hcl hbl. }
  { exact: (convSpecη_fill _ (Case_pred ci (pred_hole_return pars u ctx) c brs)). }
  (* the branches *)
  apply: (convSpecη_trans _ _ (tCase ci p1 c brs') _ hΓ).
  { by rw /= hpl hrr hxl hcl hbr. }
  { apply: (convSpecη_list _ (fun m => tCase ci p1 c m) _ Q _ _ hΓ _ hbl hbr hbrs).
    - by move=> m _ hm; rw /= hpl hrr hxl hcl hm.
    - move=> l1 l1' [bctx b] [bctx' b'] l2 _ [/= -> hb] _.
      exact: (convSpecη_fill _
                (Case_branch ci p1 c (l1', branch_hole_body bctx, l2))). }
  (* the scrutinee *)
  apply: (convSpecη_trans _ _ (tCase ci p1 c' brs') _ hΓ).
  { by rw /= hpl hrr hxl hcr hbr. }
  { exact: (convSpecη_fill _ (Case_discr ci p1 brs')). }
  (* the parameters *)
  apply: (convSpecη_list _ (fun m => tCase ci (mk_predicate m u ctx ret') c' brs')
            _ _ _ _ hΓ _ hpl hpr hpars).
  - by move=> m hm hm'; rw /= hm' hrr hm hxl hcr hbr.
  - move=> l1 l1' x x' l2 _ hx _.
    exact: (convSpecη_fill _
              (Case_pred ci (pred_hole_params l1' l2 u ctx ret') c' brs')).
Qed.

(** One-step reduction is included without any side condition. *)
Lemma red1_convSpecη Γ t u : red1 Σ Γ t u -> Σ ;;; Γ |- t =η u.
Proof. by move=> h; apply: convη_spec; apply: red1_cumulSpec. Qed.

(** Multi-step reduction needs the well-scopedness conditions of
    transitivity, and [wf Σ] to know that reducts stay well-scoped
    ([red1_on_free_vars] unfolds constant bodies). *)
Lemma red_convSpecη {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t ->
  red Σ Γ t u -> Σ ;;; Γ |- t =η u.
Proof.
  move=> hΓ ht h; apply: convη_spec; apply: cumulAlgo_cumulSpec.
  exact: red_ws_cumul_pb (into_closed_red h hΓ ht).
Qed.

End ConvSpecEta.
