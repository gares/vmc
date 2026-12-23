(** * Eta: congruences of the conversion with eta and rules

    The derived congruences of ConvEta.v ([convSpecη_App], [convSpecη_Case],
    [convSpecη_Fix], ...), restated for [=ηx] ([RewRules.convSpecηx]),
    with the same proofs: one position at a time, through well-scoped
    middle terms. Also: applications to a list of arguments
    ([convSpecηx_mkApps_l]), let-ins and array literals. Used by
    EtaJoin*.v to rebuild [=ηx] from equality up to universes. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion PCUICPosition.
From VMC.Spec Require Import ConvEta RewRules.
From VMC.Util Require Import Lists.

Set Default Goal Selector "!".

Section ConvSpecEtaX.
Context `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext).
Implicit Types (Γ : context) (t u v : term).

Lemma convSpecηx_refl Γ t : Σ ;;; Γ |- t =ηx t.
Proof. apply: convηx_eta; exact: convSpecη_refl. Qed.

Lemma convSpecηx_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  Σ ;;; Γ |- t =ηx u -> Σ ;;; Γ |- u =ηx v -> Σ ;;; Γ |- t =ηx v.
Proof. exact: convηx_trans. Qed.

(** ** Congruence *)

Lemma convSpecηx_ctx Γ π t u :
  Σ ;;; Γ ,,, stack_context π |- t =ηx u ->
  Σ ;;; Γ |- zipc t π =ηx zipc u π.
Proof. exact: convηx_ctx. Qed.

(** One stack entry: a hole directly below a constructor. *)
Lemma convSpecηx_fill Γ se t u :
  Σ ;;; Γ ,,, stack_entry_context se |- t =ηx u ->
  Σ ;;; Γ |- fill_hole t se =ηx fill_hole u se.
Proof. by move=> h; apply: (convηx_ctx _ _ [se]) => /=; rw app_nil_r. Qed.

(** One position at a time: no side condition. *)
Lemma convSpecηx_App_l Γ t t' u :
  Σ ;;; Γ |- t =ηx t' -> Σ ;;; Γ |- tApp t u =ηx tApp t' u.
Proof. exact: (convSpecηx_fill _ (App_l u)). Qed.

Lemma convSpecηx_App_r Γ t u u' :
  Σ ;;; Γ |- u =ηx u' -> Σ ;;; Γ |- tApp t u =ηx tApp t u'.
Proof. exact: (convSpecηx_fill _ (App_r t)). Qed.

Lemma convSpecηx_Lambda_ty Γ na A A' t :
  Σ ;;; Γ |- A =ηx A' -> Σ ;;; Γ |- tLambda na A t =ηx tLambda na A' t.
Proof. exact: (convSpecηx_fill _ (Lambda_ty na t)). Qed.

Lemma convSpecηx_Lambda_bd Γ na A t t' :
  Σ ;;; Γ ,, vass na A |- t =ηx t' -> Σ ;;; Γ |- tLambda na A t =ηx tLambda na A t'.
Proof. exact: (convSpecηx_fill _ (Lambda_bd na A)). Qed.

Lemma convSpecηx_Prod_l Γ na A A' B :
  Σ ;;; Γ |- A =ηx A' -> Σ ;;; Γ |- tProd na A B =ηx tProd na A' B.
Proof. exact: (convSpecηx_fill _ (Prod_l na B)). Qed.

Lemma convSpecηx_Prod_r Γ na A B B' :
  Σ ;;; Γ ,, vass na A |- B =ηx B' -> Σ ;;; Γ |- tProd na A B =ηx tProd na A B'.
Proof. exact: (convSpecηx_fill _ (Prod_r na A)). Qed.

Lemma convSpecηx_Proj Γ p c c' :
  Σ ;;; Γ |- c =ηx c' -> Σ ;;; Γ |- tProj p c =ηx tProj p c'.
Proof. exact: (convSpecηx_fill _ (Proj p)). Qed.

(** Several positions at once: transitivity, hence its well-scopedness
    conditions; both sides being well-scoped suffices. *)
Lemma convSpecηx_App Γ t t' u u' :
  is_closed_context Γ ->
  is_open_term Γ (tApp t u) -> is_open_term Γ (tApp t' u') ->
  Σ ;;; Γ |- t =ηx t' -> Σ ;;; Γ |- u =ηx u' ->
  Σ ;;; Γ |- tApp t u =ηx tApp t' u'.
Proof.
  move=> hΓ /= /andP[_ hu] /andP[ht' _] h1 h2.
  apply: (convSpecηx_trans _ _ (tApp t' u) _ hΓ).
  { by rw /= ht' hu. }
  { exact: convSpecηx_App_l. }
  exact: convSpecηx_App_r.
Qed.

Lemma convSpecηx_Lambda Γ na na' A A' t t' :
  is_closed_context Γ ->
  is_open_term Γ (tLambda na A t) -> is_open_term Γ (tLambda na' A' t') ->
  Σ ;;; Γ |- A =ηx A' -> Σ ;;; Γ ,, vass na A |- t =ηx t' ->
  Σ ;;; Γ |- tLambda na A t =ηx tLambda na' A' t'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' ht'] h1 h2.
  apply: (convSpecηx_trans _ _ (tLambda na A t') _ hΓ).
  { by rw /= hA ht'. }
  { exact: convSpecηx_Lambda_bd. }
  apply: (convSpecηx_trans _ _ (tLambda na A' t') _ hΓ).
  { by rw /= hA' ht'. }
  { exact: convSpecηx_Lambda_ty. }
  apply: convηx_eta; exact: convη_rel (relevance_Lambda _ _ _ _).
Qed.

Lemma convSpecηx_Prod Γ na na' A A' B B' :
  is_closed_context Γ ->
  is_open_term Γ (tProd na A B) -> is_open_term Γ (tProd na' A' B') ->
  Σ ;;; Γ |- A =ηx A' -> Σ ;;; Γ ,, vass na A |- B =ηx B' ->
  Σ ;;; Γ |- tProd na A B =ηx tProd na' A' B'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' hB'] h1 h2.
  apply: (convSpecηx_trans _ _ (tProd na A B') _ hΓ).
  { by rw /= hA hB'. }
  { exact: convSpecηx_Prod_r. }
  apply: (convSpecηx_trans _ _ (tProd na A' B') _ hΓ).
  { by rw /= hA' hB'. }
  { exact: convSpecηx_Prod_l. }
  apply: convηx_eta; exact: convη_rel (relevance_Prod _ _ _ _).
Qed.

(** Changing the elements of a list one by one, from left to right.  [Q]
    gives the well-scopedness of the elements, so that every intermediate
    list is well-scoped. *)
Lemma convSpecηx_list {A : Type} Γ (F : list A -> term) (Rel : A -> A -> Type)
    (Q : A -> bool) l l' :
  is_closed_context Γ ->
  (forall m, #|m| = #|l| -> forallb Q m -> is_open_term Γ (F m)) ->
  forallb Q l -> forallb Q l' ->
  All2 Rel l l' ->
  (forall l1 l1' x x' l2, All2 Rel l1 l1' -> Rel x x' -> l = l1 ++ x :: l2 ->
     Σ ;;; Γ |- F (l1' ++ x :: l2) =ηx F (l1' ++ x' :: l2)) ->
  Σ ;;; Γ |- F l =ηx F l'.
Proof.
  move=> hΓ + + + hl; elim: hl F => [|x x' l1 l1' hx hl ih] F hF hQ hQ' hstep.
  - exact: convSpecηx_refl.
  - move: hQ hQ' => /= /andP[_ hQ] /andP[hx' hQ'].
    apply: (convSpecηx_trans _ _ (F (x' :: l1))).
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

(** Fixpoints and cofixpoints: first the bodies, whose context
    [fix_context mfix] mentions the types, then the types.  [mk] and [E] are
    [tFix]/[Fix] or [tCoFix]/[CoFix]. *)
Lemma convSpecηx_mfix Γ (mk : mfixpoint term -> term)
    (E : mfix_hole -> stack_entry) mfix mfix' :
  (forall mh t, fill_hole t (E mh) = mk (fill_mfix_hole mh t)) ->
  (forall mh, stack_entry_context (E mh) = mfix_hole_context mh) ->
  (forall P m, on_free_vars P (mk m) =
     forallb (test_def (on_free_vars P) (on_free_vars (shiftnP #|m| P))) m) ->
  is_closed_context Γ ->
  is_open_term Γ (mk mfix) -> is_open_term Γ (mk mfix') ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηx d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηx d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- mk mfix =ηx mk mfix'.
Proof.
  move=> hfill hctx hfv hΓ; rw !hfv => hl hr hall.
  rw -(All2_length hall) in hr.
  set Q := test_def _ _ in hl hr.
  (* The intermediate list: the types of [mfix], the bodies of [mfix']. *)
  have [mid [h1 h2]] : {mid & All2 (fun d y => [× y.(dname) = d.(dname),
      y.(dtype) = d.(dtype), y.(rarg) = d.(rarg) &
      Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηx y.(dbody)]) mfix mid ×
    All2 (fun y d' => [× d'.(dname) = y.(dname), d'.(rarg) = y.(rarg),
      d'.(dbody) = y.(dbody) & Σ ;;; Γ |- y.(dtype) =ηx d'.(dtype)]) mid mfix'}.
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
  apply: (convSpecηx_trans _ _ (mk mid)) => //.
  - exact: hscope.
  - apply: (convSpecηx_list _ mk _ Q _ _ hΓ hscope hl hmid h1).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 h11 [/= -> -> -> hb] e.
    have := convSpecηx_fill Γ (E (l1', def_hole_body na ty ra, l2)) b b'.
    rw !hfill /=; apply.
    rw hctx /= (map_def_sig_All2 _ _ _ h11).
    + by move=> d d' [hn ht _ _]; rw /def_sig hn ht.
    + by move: hb; rw e fix_context_fix_context_alt map_app.
  - have hscope' m : #|m| = #|mid| -> forallb Q m -> is_open_term Γ (mk m).
    { by rw hmidlen; exact: hscope. }
    apply: (convSpecηx_list _ mk _ Q _ _ hΓ hscope' hmid hr h2).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 _ [/= -> -> -> ht] _.
    have := convSpecηx_fill Γ (E (l1', def_hole_type na b ra, l2)) ty ty'.
    by rw !hfill hctx /=; apply.
Qed.

(** The names and recursive arguments of the definitions are kept; a
    renaming is one more [convSpec] step ([cumul_Fix], [cumul_CoFix]). *)
Lemma convSpecηx_Fix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tFix mfix idx) -> is_open_term Γ (tFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηx d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηx d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tFix mfix idx =ηx tFix mfix' idx.
Proof.
  exact: (convSpecηx_mfix _ (fun m => tFix m idx) (fun mh => Fix mh idx)).
Qed.

Lemma convSpecηx_CoFix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tCoFix mfix idx) -> is_open_term Γ (tCoFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηx d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηx d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tCoFix mfix idx =ηx tCoFix mfix' idx.
Proof.
  exact: (convSpecηx_mfix _ (fun m => tCoFix m idx) (fun mh => CoFix mh idx)).
Qed.

(** Matches: first the return type and the branches, whose contexts mention
    the parameters, then the scrutinee, then the parameters.  The universe
    instance and the binder contexts of the predicate and of the branches are
    kept (they are not positions of a stack). *)
Lemma convSpecηx_Case Γ ci p p' c c' brs brs' :
  is_closed_context Γ ->
  is_open_term Γ (tCase ci p c brs) -> is_open_term Γ (tCase ci p' c' brs') ->
  p'.(puinst) = p.(puinst) -> p'.(pcontext) = p.(pcontext) ->
  All2 (convSpecηx Σ Γ) p.(pparams) p'.(pparams) ->
  Σ ;;; Γ ,,, inst_case_predicate_context p |- p.(preturn) =ηx p'.(preturn) ->
  Σ ;;; Γ |- c =ηx c' ->
  All2 (fun br br' => br'.(bcontext) = br.(bcontext) ×
     Σ ;;; Γ ,,, inst_case_branch_context p br |- br.(bbody) =ηx br'.(bbody))
    brs brs' ->
  Σ ;;; Γ |- tCase ci p c brs =ηx tCase ci p' c' brs'.
Proof.
  case: p p' => [pars u ctx ret] [pars' u' ctx' ret'] /= hΓ hl hr eu ectx.
  subst u' ctx' => hpars hret hc hbrs.
  have hlen := All2_length hpars.
  move: hl hr => /= /and5P[hpl hrl hxl hcl hbl] /and5P[hpr hrr _ hcr hbr].
  rw -hlen in hbr.
  set Q := (fun br : branch term => _) in hbl hbr.
  set p1 := {| pparams := pars; puinst := u; pcontext := ctx; preturn := ret' |}.
  (* the return type *)
  apply: (convSpecηx_trans _ _ (tCase ci p1 c brs) _ hΓ).
  { by rw /= hpl hrr hxl hcl hbl. }
  { exact: (convSpecηx_fill _ (Case_pred ci (pred_hole_return pars u ctx) c brs)). }
  (* the branches *)
  apply: (convSpecηx_trans _ _ (tCase ci p1 c brs') _ hΓ).
  { by rw /= hpl hrr hxl hcl hbr. }
  { apply: (convSpecηx_list _ (fun m => tCase ci p1 c m) _ Q _ _ hΓ _ hbl hbr hbrs).
    - by move=> m _ hm; rw /= hpl hrr hxl hcl hm.
    - move=> l1 l1' [bctx b] [bctx' b'] l2 _ [/= -> hb] _.
      exact: (convSpecηx_fill _
                (Case_branch ci p1 c (l1', branch_hole_body bctx, l2))). }
  (* the scrutinee *)
  apply: (convSpecηx_trans _ _ (tCase ci p1 c' brs') _ hΓ).
  { by rw /= hpl hrr hxl hcr hbr. }
  { exact: (convSpecηx_fill _ (Case_discr ci p1 brs')). }
  (* the parameters *)
  apply: (convSpecηx_list _ (fun m => tCase ci (mk_predicate m u ctx ret') c' brs')
            _ _ _ _ hΓ _ hpl hpr hpars).
  - by move=> m hm hm'; rw /= hm' hrr hm hxl hcr hbr.
  - move=> l1 l1' x x' l2 _ hx _.
    exact: (convSpecηx_fill _
              (Case_pred ci (pred_hole_params l1' l2 u ctx ret') c' brs')).
Qed.

(** Applications to a list of arguments: no side condition. *)
Lemma convSpecηx_mkApps_l Γ t u args :
  Σ ;;; Γ |- t =ηx u -> Σ ;;; Γ |- mkApps t args =ηx mkApps u args.
Proof. elim: args t u => //= a args ih t u h; apply: ih; exact: convSpecηx_App_l. Qed.

(** Let-ins: first the body, then the type, then the definition. *)
Lemma convSpecηx_LetIn Γ na na' d d' A A' b b' :
  is_closed_context Γ ->
  is_open_term Γ (tLetIn na d A b) -> is_open_term Γ (tLetIn na' d' A' b') ->
  Σ ;;; Γ |- d =ηx d' -> Σ ;;; Γ |- A =ηx A' -> Σ ;;; Γ ,, vdef na d A |- b =ηx b' ->
  Σ ;;; Γ |- tLetIn na d A b =ηx tLetIn na' d' A' b'.
Proof.
  move=> hΓ /= /and3P[hd hA _] /and3P[hd' hA' hb'] h1 h2 h3.
  apply: (convSpecηx_trans _ _ (tLetIn na d A b') _ hΓ).
  { by rw /= hd hA hb'. }
  { exact: (convSpecηx_fill _ (LetIn_in na d A)). }
  apply: (convSpecηx_trans _ _ (tLetIn na d A' b') _ hΓ).
  { by rw /= hd hA' hb'. }
  { exact: (convSpecηx_fill _ (LetIn_ty na d b')). }
  apply: (convSpecηx_trans _ _ (tLetIn na d' A' b') _ hΓ).
  { by rw /= hd' hA' hb'. }
  { exact: (convSpecηx_fill _ (LetIn_bd na A' b')). }
  apply: convηx_eta; exact: convη_rel (relevance_LetIn _ _ _ _ _).
Qed.

(** Array literals: first the default value, then the type, then the
    values; the universe is kept. *)
Lemma convSpecηx_Array Γ a a' :
  is_closed_context Γ ->
  is_open_term Γ (tPrim (primArray; primArrayModel a)) ->
  is_open_term Γ (tPrim (primArray; primArrayModel a')) ->
  a'.(array_universe) = a.(array_universe) ->
  Σ ;;; Γ |- a.(array_default) =ηx a'.(array_default) ->
  Σ ;;; Γ |- a.(array_type) =ηx a'.(array_type) ->
  All2 (convSpecηx Σ Γ) a.(array_value) a'.(array_value) ->
  Σ ;;; Γ |- tPrim (primArray; primArrayModel a) =ηx tPrim (primArray; primArrayModel a').
Proof.
  case: a a' => [l ty d vs] [l' ty' d' vs'] /= hΓ hl hr el hd hty hv; subst l'.
  move: hl hr; cbn => /andP[/andP[hl1 hl2] hl3] /andP[/andP[hr1 hr2] hr3].
  pose F m := tPrim (primArray; primArrayModel
    {| array_universe := l; array_type := ty'; array_default := d'; array_value := m |}).
  have hF m : forallb (is_open_term Γ) m -> is_open_term Γ (F m).
  { by move=> hm; cbn; rw hm hr2 hr3. }
  apply: (convSpecηx_trans _ _ (tPrim (primArray; primArrayModel
    {| array_universe := l; array_type := ty; array_default := d'; array_value := vs |})) _ hΓ).
  { by cbn; rw hl1 hr2 hl3. }
  { exact: (convSpecηx_fill _ (PrimArray_def l vs ty)). }
  apply: (convSpecηx_trans _ _ (F vs) _ hΓ (hF _ hl1)).
  { exact: (convSpecηx_fill _ (PrimArray_ty l vs d')). }
  apply: (convSpecηx_list _ F _ (is_open_term Γ) _ _ hΓ (fun m _ => hF m) hl1 hr1 hv).
  move=> l1 l1' x x' l2 _ hx _.
  exact: (convSpecηx_fill _ (PrimArray_val l l1' l2 d' ty')).
Qed.

End ConvSpecEtaX.
