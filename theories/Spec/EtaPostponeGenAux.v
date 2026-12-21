(** * Eta postponement with auxiliary rules: auxiliary steps of the erased term

    [px_lift_aux_proof]: parallel auxiliary
    steps [pa] of [N] are followed, in an expansion [M] of [N], by
    context-free steps [aredx] and replacements [radd]. By induction on
    [px]; at an auxiliary step [t ⇝ λ^j. r] ([aux_head]), the expansion
    of [t] beta-reduces along its spine ([px_spine]) either to the same
    head applied to expansions of the arguments, whose literal arguments
    are literals ([px_rpat], safety), hence an instance of the same
    patterns, replaced by [λ^j. r̃]; or to a lambda, under which the step
    goes on with one variable less, the last one by [px_head_rule].
    [red1xp_split_proof]: an extended step with the auxiliary rules is an
    extended step without them, or an auxiliary step under a stack,
    whose iterated rule ([eta_rule]) is an [auxh] up to the domain
    erasure. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInduction.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewMetaCumulWs EtaDefs EtaBasic EtaConfl EtaPattern
     EtaPostponeBase EtaPostponeSpine EtaPostponeLift EtaPostponeGen.
From VMC.Spec Require EtaCRMin EtaCRSim.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Parallel steps: one congruence layer, induction *)

Section Par.
Context (H : term -> term -> Type).

Inductive pparc (P : term -> term -> Type) : term -> term -> Type :=
| pparc_rel n : pparc P (tRel n) (tRel n)
| pparc_var i : pparc P (tVar i) (tVar i)
| pparc_evar ev l : pparc P (tEvar ev l) (tEvar ev l)
| pparc_sort s : pparc P (tSort s) (tSort s)
| pparc_prod na A A' B B' : P A A' -> P B B' -> pparc P (tProd na A B) (tProd na A' B')
| pparc_lambda na A A' b b' : P A A' -> P b b' -> pparc P (tLambda na A b) (tLambda na A' b')
| pparc_letin na d d' A A' b b' :
    P d d' -> P A A' -> P b b' -> pparc P (tLetIn na d A b) (tLetIn na d' A' b')
| pparc_app f f' a a' : P f f' -> P a a' -> pparc P (tApp f a) (tApp f' a')
| pparc_const kn ui : pparc P (tConst kn ui) (tConst kn ui)
| pparc_inductive i ui : pparc P (tInd i ui) (tInd i ui)
| pparc_construct i k ui : pparc P (tConstruct i k ui) (tConstruct i k ui)
| pparc_case ci p p' c c' brs brs' :
    All2 P p.(pparams) p'.(pparams) ->
    p.(puinst) = p'.(puinst) -> p.(pcontext) = p'.(pcontext) ->
    P p.(preturn) p'.(preturn) -> P c c' ->
    All2 (fun br br' => (br.(bcontext) = br'.(bcontext)) × P br.(bbody) br'.(bbody)) brs brs' ->
    pparc P (tCase ci p c brs) (tCase ci p' c' brs')
| pparc_proj pr c c' : P c c' -> pparc P (tProj pr c) (tProj pr c')
| pparc_fix mfix mfix' idx :
    All2 (fun d d' => P d.(dtype) d'.(dtype) × P d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    pparc P (tFix mfix idx) (tFix mfix' idx)
| pparc_cofix mfix mfix' idx :
    All2 (fun d d' => P d.(dtype) d'.(dtype) × P d.(dbody) d'.(dbody) ×
      (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
    pparc P (tCoFix mfix idx) (tCoFix mfix' idx)
| pparc_prim p p' : onPrims P eq p p' -> pparc P (tPrim p) (tPrim p').

Section Rect.
Context (Q : term -> term -> Type).
Hypothesis Hh : forall t u, H t u -> Q t u.
Hypothesis Hc : forall t u, pparc (fun x y => ppar H x y × Q x y) t u -> Q t u.

Fixpoint ppar_rect_all t u (h : ppar H t u) {struct h} : Q t u :=
  match h with
  | ppar_head t u x => Hh t u x
  | ppar_rel n => Hc _ _ (pparc_rel _ n)
  | ppar_var i => Hc _ _ (pparc_var _ i)
  | ppar_evar ev l => Hc _ _ (pparc_evar _ ev l)
  | ppar_sort s => Hc _ _ (pparc_sort _ s)
  | ppar_prod na A A' B B' h1 h2 =>
      Hc _ _ (pparc_prod _ na A A' B B' (h1, ppar_rect_all _ _ h1) (h2, ppar_rect_all _ _ h2))
  | ppar_lambda na A A' b b' h1 h2 =>
      Hc _ _ (pparc_lambda _ na A A' b b' (h1, ppar_rect_all _ _ h1) (h2, ppar_rect_all _ _ h2))
  | ppar_letin na d d' A A' b b' h1 h2 h3 =>
      Hc _ _ (pparc_letin _ na d d' A A' b b' (h1, ppar_rect_all _ _ h1)
        (h2, ppar_rect_all _ _ h2) (h3, ppar_rect_all _ _ h3))
  | ppar_app f f' a a' h1 h2 =>
      Hc _ _ (pparc_app _ f f' a a' (h1, ppar_rect_all _ _ h1) (h2, ppar_rect_all _ _ h2))
  | ppar_const kn ui => Hc _ _ (pparc_const _ kn ui)
  | ppar_inductive i ui => Hc _ _ (pparc_inductive _ i ui)
  | ppar_construct i k ui => Hc _ _ (pparc_construct _ i k ui)
  | ppar_case ci p p' c c' brs brs' hpar hu hctx hret hc hbrs =>
      Hc _ _ (pparc_case _ ci p p' c c' brs brs'
        (All2_mapr (fun x y h => (h, ppar_rect_all x y h)) hpar) hu hctx
        (hret, ppar_rect_all _ _ hret) (hc, ppar_rect_all _ _ hc)
        (All2_mapr (fun br br' (x : _ × _) => (x.1, (x.2, ppar_rect_all _ _ x.2))) hbrs))
  | ppar_proj pr c c' h1 => Hc _ _ (pparc_proj _ pr c c' (h1, ppar_rect_all _ _ h1))
  | ppar_fix mfix mfix' idx a =>
      Hc _ _ (pparc_fix _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) =>
          ((x.1, ppar_rect_all _ _ x.1), ((x.2.1, ppar_rect_all _ _ x.2.1), x.2.2))) a))
  | ppar_cofix mfix mfix' idx a =>
      Hc _ _ (pparc_cofix _ mfix mfix' idx
        (All2_mapr (fun d d' (x : _ × (_ × _)) =>
          ((x.1, ppar_rect_all _ _ x.1), ((x.2.1, ppar_rect_all _ _ x.2.1), x.2.2))) a))
  | ppar_prim p p' o =>
      Hc _ _ (pparc_prim _ p p' (onPrims_mapr (fun x y h => (h, ppar_rect_all x y h)) o))
  end.

End Rect.

Lemma ppar_refl t : ppar H t t.
Proof.
  elim/term_forall_list_ind: t => /=.
  - move=> n; exact: ppar_rel.
  - move=> i; exact: ppar_var.
  - move=> n l _; exact: ppar_evar.
  - move=> s; exact: ppar_sort.
  - by move=> na A hA B hB; apply: ppar_prod.
  - by move=> na A hA b hb; apply: ppar_lambda.
  - by move=> na d hd A hA b hb; apply: ppar_letin.
  - by move=> f hf a ha; apply: ppar_app.
  - move=> *; exact: ppar_const.
  - move=> *; exact: ppar_inductive.
  - move=> *; exact: ppar_construct.
  - move=> ci p [hpar [_ hret]] c hc brs hbrs; apply: ppar_case => //.
    + by elim: hpar => *; constructor.
    + by elim: hbrs => // br brs' [_ h] _ ih; constructor.
  - by move=> s c h; apply: ppar_proj.
  - move=> m n h; apply: ppar_fix.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> m n h; apply: ppar_cofix.
    by elim: h => // d m' [h1 h2] _ ih; constructor.
  - move=> [? []] /= x h; apply: ppar_prim; constructor; try by constructor.
    all: move: h => [h1 [h2 h3]] //.
    by elim: h3 => *; constructor.
Qed.

Lemma ppar_fill se t u : ppar H t u -> ppar H (fill_hole t se) (fill_hole u se).
Proof.
  have rd : forall l : mfixpoint term, All2 (fun d d' => ppar H d.(dtype) d'.(dtype) ×
    ppar H d.(dbody) d'.(dbody) × (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) l l.
  { by move=> l; apply: All2_refl => d; split; [exact: ppar_refl|split; [exact: ppar_refl|]]. }
  have rb : forall l : list (branch term), All2 (fun br br' =>
    (br.(bcontext) = br'.(bcontext)) × ppar H br.(bbody) br'.(bbody)) l l.
  { by move=> l; apply: All2_refl => br; split => //; exact: ppar_refl. }
  have rl : forall l, All2 (ppar H) l l by move=> l; apply: All2_refl; exact: ppar_refl.
  have r := ppar_refl.
  move=> h; case: se => /=.
  - by move=> v; apply: ppar_app.
  - by move=> v; apply: ppar_app.
  - by move=> *; apply: ppar_app.
  - move=> [[m1 [na bd ra|na ty ra]] m2] idx /=; apply: ppar_fix; apply: All2_app => //;
      constructor => //=.
  - by move=> *; apply: ppar_app.
  - move=> [[m1 [na bd ra|na ty ra]] m2] idx /=; apply: ppar_cofix; apply: All2_app => //;
      constructor => //=.
  - move=> ci [p1 p2 ui ctx ret|pars ui ctx] c brs /=; apply: ppar_case => //=.
    by apply: All2_app => //; constructor.
  - by move=> *; apply: ppar_case.
  - move=> ci p c [[b1 [ctx]] b2] /=; apply: ppar_case => //=.
    by apply: All2_app => //; constructor.
  - by move=> *; apply: ppar_proj.
  - by move=> *; apply: ppar_prod.
  - by move=> *; apply: ppar_prod.
  - by move=> *; apply: ppar_lambda.
  - by move=> *; apply: ppar_lambda.
  - by move=> *; apply: ppar_letin.
  - by move=> *; apply: ppar_letin.
  - by move=> *; apply: ppar_letin.
  - by move=> *; apply: ppar_prim; constructor.
  - by move=> *; apply: ppar_prim; constructor.
  - move=> *; apply: ppar_prim; constructor => //=.
    by apply: All2_app => //; constructor.
Qed.

Lemma ppar_zipc π t u : ppar H t u -> ppar H (zipc t π) (zipc u π).
Proof. by elim: π t u => [|se π ih] t u //= h; apply: ih; exact: ppar_fill. Qed.

Lemma ppar_inst (hH : forall σ t u, H t u -> H t.[σ] u.[σ]) σ t u :
  ppar H t u -> ppar H t.[σ] u.[σ].
Proof.
  move=> h; move: σ; apply: (ppar_rect_all (fun t u => forall σ, ppar H t.[σ] u.[σ])) h.
  - by move=> t0 u0 h σ; apply: ppar_head; exact: hH.
  - move=> t0 u0 c σ; case: c => /=; try by move=> *; exact: ppar_refl.
    + by move=> na A A' B B' [_ h1] [_ h2]; apply: ppar_prod; [exact: h1|exact: h2].
    + by move=> na A A' b b' [_ h1] [_ h2]; apply: ppar_lambda; [exact: h1|exact: h2].
    + by move=> na d d' A A' b b' [_ h1] [_ h2] [_ h3]; apply: ppar_letin;
        [exact: h1|exact: h2|exact: h3].
    + by move=> f f' a a' [_ h1] [_ h2]; apply: ppar_app; [exact: h1|exact: h2].
    + move=> ci p p' c c' brs brs' hpar hu hctx [_ hret] [_ hc] hbrs.
      apply: ppar_case => //=.
      * by apply: All2_map_peta hpar _ => x y [_ h]; exact: h.
      * rw hctx; exact: hret.
      * apply: All2_map_peta hbrs _ => x y [e [_ h]] /=; split => //.
        rw e; exact: h.
    + by move=> pr c c' [_ h]; apply: ppar_proj; exact: h.
    + move=> mfix mfix' idx a; apply: ppar_fix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2|]].
    + move=> mfix mfix' idx a; apply: ppar_cofix; rw (All2_length a).
      apply: All2_map_peta a _ => x y [[_ h1] [[_ h2] e]] /=.
      by split; [exact: h1|split; [exact: h2|]].
    + move=> p p' o; apply: ppar_prim.
      case: o => [i|f0|s|a a' hu [_ hd] [_ ht] hv] /=; try by constructor.
      constructor => //=.
      by apply: All2_map_peta hv _ => x y [_ h]; exact: h.
Qed.

End Par.

(** ** Lists *)

Lemma All2_trip3 {A B C D E} (P : A -> B -> Type) (Q : A -> C -> Type) (S : B -> Type)
    (T : B -> D -> Type) (U : D -> E -> Type) (V : C -> E -> Type) l l' l2 :
  All2 P l l' -> All2 Q l l2 -> All S l' ->
  (forall a b c, P a b -> Q a c -> S b -> ∑ d e, [× T b d, U d e & V c e]) ->
  ∑ l3 l4, [× All2 T l' l3, All2 U l3 l4 & All2 V l2 l4].
Proof.
  move=> h; elim: h l2 => [|a b l0 l0' r _ ih] l2 hq hs hf.
  - by depelim hq; exists [], []; split; constructor.
  - depelim hq; depelim hs.
    have [d [e [hT hU hV]]] := hf _ _ _ r q s.
    have [l3 [l4 [h1 h2 h3]]] := ih _ hq hs hf.
    by exists (d :: l3), (e :: l4); split; constructor.
Qed.

(** ** Instances of patterns *)

Lemma lift_mkApps_tConst_inv n k t kn ui l : lift n k t = mkApps (tConst kn ui) l ->
  ∑ l', (t = mkApps (tConst kn ui) l') × (l = map (lift n k) l').
Proof.
  elim/(@rev_ind term): l t => [|a l ih] t /=.
  - by case: t => //= ? ? [-> ->]; exists [].
  - rw mkApps_app /=; case: t => //= f a0 [/ih [l' [-> ->]] <-].
    by exists (l' ++ [a0]); rw mkApps_app map_app.
Qed.

Lemma rpat_split ps xss l1 l2 : rpat_inst ps xss -> map2 rpat_fill ps xss = l1 ++ l2 ->
  ∑ ps1 ps2 xss1 xss2, [× ps = ps1 ++ ps2, xss = xss1 ++ xss2, rpat_inst ps1 xss1,
    rpat_inst ps2 xss2, map2 rpat_fill ps1 xss1 = l1 & map2 rpat_fill ps2 xss2 = l2].
Proof.
  move=> hi; elim: hi l1 => [|p xs ps' xss0 e hi ih] [|a l1] //= E.
  - by exists [], [], [], []; split => //; constructor.
  - by exists [], (p :: ps'), [], (xs :: xss0); split => //; constructor.
  - case: E => ea /ih [ps1 [ps2 [xss1 [xss2 [-> -> h1 h2 e1 e2]]]]].
    exists (p :: ps1), ps2, (xs :: xss1), xss2; split => //=; first by constructor.
    by rw e1 ea.
Qed.

Lemma px_lams j t u : px t u -> px (EtaCRMin.lams j t) (EtaCRMin.lams j u).
Proof. by elim: j => //= j ih h; apply: px_c; apply: pxc_lambda; exact: ih. Qed.

Section Aux.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R) (HE : rew_rules_eta R).

Lemma auxh_inst Σ σ t u : auxh Σ t u -> auxh Σ t.[σ] u.[σ].
Proof.
  move=> [j [r [hj h ->]]]; exists j, r.[up j σ]; split => //.
  - have := rr_inst HR Σ (up j σ) _ _ h.
    by rw inst_mkApps EtaCRMin.inst_up_lift0 EtaCRMin.map_inst_up_rels.
  - exact: EtaCRMin.inst_lams.
Qed.

Lemma pa_lift0 Σ t u : pa Σ t u -> pa Σ (lift0 1 t) (lift0 1 u).
Proof.
  move=> h; have := ppar_inst _ (auxh_inst Σ) (ren (lift_renaming 1 0)) _ _ h.
  by rw -(rename_inst (lift_renaming 1 0) t) -(rename_inst (lift_renaming 1 0) u) -!lift_rename.
Qed.

(** ** An auxiliary step at the head *)

Lemma aux_head (Σ : global_env) j : rew_env Σ -> forall N r M, 0 < j ->
  rew_step Σ (mkApps (lift0 j N) (EtaCRMin.rels j)) r -> px N M -> asafe Σ M ->
  ∑ M1 M', [× aredx Σ M M1, radd Σ M1 M' & px (EtaCRMin.lams j r) M'].
Proof.
  move=> henv; elim: j => [|j ih] N r M hj hst hp hs; first lia.
  have [kn [ui [ps [xss [r0 [E er hi _ hall]]]]]] := re_pattern HE Σ _ _ henv hst.
  have [l0 e0] := EtaCRSim.mkApps_tConst_prefix _ _ _ _ _ E.
  have [args [eN el0]] := lift_mkApps_tConst_inv _ _ _ _ _ _ e0; subst N l0.
  move: E; rw EtaCRMin.mkApps_lift_rels => /mkApps_eq_inj /(_ erefl erefl) [_ E].
  have [ps1 [ps2 [xss1 [xss2 [eps exs hi1 hi2 E1 E2]]]]] := rpat_split _ _ _ _ hi (esym E).
  subst ps xss.
  have [yss [exs1 eargs hy]] := EtaCRMin.unlift_map2_rpat_fill _ _ _ _ hi1 E1.
  subst xss1 args.
  case: (px_spine Σ (tConst kn ui) _ _ isT hp) =>
    [[h' [ms [rm [/pxc_tConst_inv eh hms]]]]|[na [A [b [rm [hb _]]]]]].
  - (* the expansion reduces to an instance of the patterns: it is replaced *)
    subst h'.
    have [_ hsm] := asafe_mkApps _ _ _ (asafe_aredx _ _ _ hs rm).
    have [yss' [r1 hy' hx]] := All2_px_rpat Σ _ _ _ hy hms hsm.
    set r' := subst0 (concat (map (map (lift0 (S j))) yss' ++ xss2)) r0.
    exists (mkApps (tConst kn ui) (map2 rpat_fill ps1 yss')), (EtaCRMin.lams (S j) r'); split.
    + apply: aredx_trans rm _; apply: aredx_mkApps; [exact: aredx_refl|exact: r1].
    + apply: ppar_head; exists (S j), r'; split => //.
      rw EtaCRMin.mkApps_lift_rels (EtaCRMin.map_lift_rpat_fill _ _ _ _ hy') -E2 -map2_app.
      * by rw length_map (All2_length hy').
      * exact: All2_length hi2.
      * apply: hall; apply: All2_app => //.
        by rw -[ps1]map_id; apply: All2_map_peta hy' _ => x y e; rw length_map.
    + rw er; apply: px_lams; apply: px_subst (px_refl r0); rw !concat_app; apply: All2_app.
      * apply: All2_concat_px; apply: All2_map_peta hx _ => x y h.
        by apply: All2_map_peta h _ => a c hc; exact: px_lift.
      * by apply: All2_refl => x; exact: px_refl.
  - (* the expansion reduces to a lambda: the step goes on under it *)
    have hsb := asafe_lambda _ _ _ _ (asafe_aredx _ _ _ hs rm).
    case: j ih hj hst {hi e0 hi1 E E1 E2 er hall} => [|j] ih _ hst.
    + move: hst; rw EtaCRMin.mkApps_lift_rels /= => hst.
      have hb' : px (mkApps (tConst kn ui)
          ((map (lift0 1) (map2 rpat_fill ps1 yss) ++ [tRel 0]) ++ [])) b.
      { by rw app_nil_r mkApps_app /= -(lift_mkApps 1 0 (tConst kn ui)). }
      have [b' [rb pb]] := px_head_rule HR HE Σ _ kn ui _ [] r b henv (le_n _) hst hb' hsb.
      exists (tLambda na A b'), (tLambda na A b'); split.
      * exact: aredx_trans rm (aredx_lambda _ _ _ _ _ rb).
      * exact: ppar_refl.
      * by apply: px_c; apply: pxc_lambda.
    + move: hst; rw EtaCRSim.lift_rels_succ => hst.
      have [b1 [b' [rb ab pb]]] := ih _ _ _ ltac:(lia) hst hb hsb.
      exists (tLambda na A b1), (tLambda na A b'); split.
      * exact: aredx_trans rm (aredx_lambda _ _ _ _ _ rb).
      * by apply: ppar_lambda => //; exact: ppar_refl.
      * by apply: px_c; apply: pxc_lambda.
Qed.

(** ** The auxiliary steps *)

Lemma px_lift_aux_proof (Σ : global_env) N N' M : rew_env Σ ->
  pa Σ N N' -> px N M -> asafe Σ M ->
  ∑ M1 M', [× aredx Σ M M1, radd Σ M1 M' & px N' M'].
Proof.
  move=> henv + h; move: N'; apply: (px_rect_all (fun k m => forall k', pa Σ k k' ->
    asafe Σ m -> ∑ M1 M', [× aredx Σ m M1, radd Σ M1 M' & px k' M'])) h.
  - move=> na A k b _ ih k' hk hs.
    have hk1 : pa Σ (tApp (lift0 1 k) (tRel 0)) (tApp (lift0 1 k') (tRel 0)).
    { apply: ppar_app; [exact: pa_lift0|exact: ppar_rel]. }
    have [b1 [b' [rb ab pb]]] := ih _ hk1 (asafe_lambda _ _ _ _ hs).
    exists (tLambda na A b1), (tLambda na A b'); split.
    + exact: aredx_lambda.
    + by apply: ppar_lambda => //; exact: ppar_refl.
    + exact: px_eta.
  - move=> k m c k' hk hs.
    have hrefl : k' = k -> ∑ M1 M', [× aredx Σ m M1, radd Σ M1 M' & px k' M'].
    { move=> ->; exists m, m; split; [exact: aredx_refl|exact: ppar_refl|].
      apply: px_c; exact: (pxc_map (fun x y (p : px x y × _) => p.1) c). }
    case: hk c hs hrefl.
    all: try by move=> *; match goal with h : _ = _ -> _ |- _ => exact: h erefl end.
    (* an auxiliary step *)
    + move=> t u [j [r [hj hr ->]]] c hs _.
      exact: (aux_head Σ j henv t r m hj hr
        (px_c _ _ (pxc_map (fun x y (p : px x y × _) => p.1) c)) hs).
    (* prod *)
    + move=> na A A' B B' hA hB c hs _.
      move E: (tProd na A B) c => k0 c; case: c E hs => //
        na0 na' A0 A2 B0 B2 [_ ihA] [_ ihB] [? ? ?] hs; subst.
      have [A3 [A4 [rA aA pA]]] := ihA _ hA (asafe_fill _ _ (Prod_l na' B2) hs).
      have [B3 [B4 [rB aB pB]]] := ihB _ hB (asafe_fill _ _ (Prod_r na' A2) hs).
      exists (tProd na' A3 B3), (tProd na' A4 B4); split.
      * by move=> Γ; apply: redx_prod; [exact: rA|exact: rB].
      * exact: ppar_prod.
      * by apply: px_c; constructor.
    (* lambda *)
    + move=> na A A' b b' hA hb c hs _.
      move E: (tLambda na A b) c => k0 c; case: c E hs => // na0 na' A0 A2 b0 b2 [_ ihb] [? ? ?] hs.
      subst.
      have [b3 [b4 [rb ab pb]]] := ihb _ hb (asafe_lambda _ _ _ _ hs).
      exists (tLambda na' A2 b3), (tLambda na' A2 b4); split.
      * exact: aredx_lambda.
      * by apply: ppar_lambda => //; exact: ppar_refl.
      * by apply: px_c; constructor.
    (* letin *)
    + move=> na d d' A A' b b' hd hA hb c hs _.
      move E: (tLetIn na d A b) c => k0 c; case: c E hs => //
        na0 na' d0 d2 A0 A2 b0 b2 [_ ihd] [_ ihA] [_ ihb] [? ? ? ?] hs; subst.
      have [d3 [d4 [rd ad pd]]] := ihd _ hd (asafe_fill _ _ (LetIn_bd na' A2 b2) hs).
      have [A3 [A4 [rA aA pA]]] := ihA _ hA (asafe_fill _ _ (LetIn_ty na' d2 b2) hs).
      have [b3 [b4 [rb ab pb]]] := ihb _ hb (asafe_fill _ _ (LetIn_in na' d2 A2) hs).
      exists (tLetIn na' d3 A3 b3), (tLetIn na' d4 A4 b4); split.
      * move=> Γ; apply: rt_trans (redx_letin_head _ _ _ _ _ _ _ _ (rd Γ) (rA Γ)) _.
        exact: redx_letin_body.
      * exact: ppar_letin.
      * by apply: px_c; constructor.
    (* app *)
    + move=> f f' a a' hf ha c hs _.
      move E: (tApp f a) c => k0 c; case: c E hs => // f0 f2 a0 a2 [_ ihf] [_ iha] [? ?] hs; subst.
      have [f3 [f4 [rf af pf]]] := ihf _ hf (asafe_app_l _ _ _ hs).
      have [a3 [a4 [ra aa pa']]] := iha _ ha (asafe_app_r _ _ _ hs).
      exists (tApp f3 a3), (tApp f4 a4); split.
      * exact: aredx_app.
      * exact: ppar_app.
      * by apply: px_c; constructor.
    (* case *)
    + move=> ci p p' c c' brs brs' hpar hu hctx hret hc hbrs c0 hs _.
      move E: (tCase ci p c brs) c0 => k0 c0; case: c0 E hs => //
        ci0 ci' p0 p2 c1 c2 brs0 brs2 eci hpar0 hu0 hctx0 [_ ihr] [_ ihc] hbrs0 [? ? ? ?] hs; subst.
      case: p2 hpar0 hu0 hctx0 ihr hs => pars' u' ctx' ret' /= hpar0 hu0 hctx0 ihr hs.
      have spar : All (asafe Σ) pars'.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate l u' ctx' ret') c2 brs2) id) hs.
        move=> l1 a0 l2 ->.
        by exists (Case_pred ci' (pred_hole_params l1 l2 u' ctx' ret') c2 brs2). }
      have sbrs : All (fun br => asafe Σ (bbody br)) brs2.
      { apply: (asafe_list _ (fun l => tCase ci' (mk_predicate pars' u' ctx' ret') c2 l) bbody) hs.
        move=> l1 [bctx bb] l2 ->.
        by exists (Case_branch ci' (mk_predicate pars' u' ctx' ret') c2
          (l1, branch_hole_body bctx, l2)). }
      have [pars3 [pars4 [rp ap pp]]] : ∑ l3 l4,
        [× All2 (aredx Σ) pars' l3, All2 (radd Σ) l3 l4 & All2 px (pparams p') l4].
      { apply: (All2_trip3 _ _ _ _ _ _ _ _ _ hpar0 hpar spar) => a0 b0 c3 [_ ih] h0 s0.
        exact: ih _ h0 s0. }
      have [ret3 [ret4 [rr ar pr]]] :=
        ihr _ hret (asafe_fill _ _ (Case_pred ci' (pred_hole_return pars' u' ctx') c2 brs2) hs).
      have [c3 [c4 [rc ac pc]]] :=
        ihc _ hc (asafe_fill _ _ (Case_discr ci' (mk_predicate pars' u' ctx' ret') brs2) hs).
      have [brs3 [brs4 [rb ab pb]]] : ∑ l3 l4, [×
        All2 (fun br br3 => (bcontext br3 = bcontext br) × aredx Σ (bbody br) (bbody br3))
          brs2 l3,
        All2 (fun br3 br4 => (bcontext br3 = bcontext br4) × radd Σ (bbody br3) (bbody br4))
          l3 l4 &
        All2 (fun br' br4 => (bcontext br' = bcontext br4) × px (bbody br') (bbody br4)) brs' l4].
      { apply: (All2_trip3 _ _ _ _ _ _ _ _ _ hbrs0 hbrs sbrs) => br br2 br' [e [_ ih]] [e2 h] s0.
        have [b3 [b4 [r3 a3 p3]]] := ih _ h s0.
        exists {| bcontext := bcontext br2; bbody := b3 |},
          {| bcontext := bcontext br2; bbody := b4 |}; split => //=.
        by rw -e2 e. }
      exists (tCase ci' (mk_predicate pars3 u' ctx' ret3) c3 brs3),
        (tCase ci' (mk_predicate pars4 u' ctx' ret4) c4 brs4); split.
      * move=> Γ.
        apply: rt_trans (redx_case_heads Σ Γ ci' (mk_predicate pars' u' ctx' ret') c2 c3 brs2
          pars3 _ (rc Γ)) _.
        { by apply: All2_mapr rp => x y h; exact: h. }
        apply: (redx_case_bodies Σ Γ ci' (mk_predicate pars3 u' ctx' ret') c3 brs2 ret3 brs3)
          => /=.
        { exact: rr. }
        { by apply: All2_mapr rb => x y [e h]; split => //; exact: h. }
      * by apply: ppar_case.
      * apply: px_c; apply: pxc_case => //=; [by rw -hu hu0|by rw -hctx hctx0].
    (* proj *)
    + move=> pr c c' hc c0 hs _.
      move E: (tProj pr c) c0 => k0 c0; case: c0 E hs => // pr0 c1 c2 [_ ihc] [<- ?] hs; subst.
      have [c3 [c4 [rc ac pc]]] := ihc _ hc (asafe_fill _ _ (Proj pr) hs).
      exists (tProj pr c3), (tProj pr c4); split.
      * by move=> Γ; apply: redx_proj; exact: rc.
      * exact: ppar_proj.
      * by apply: px_c; constructor.
    (* fix *)
    + move=> mfix mfix' idx a c0 hs _.
      move E: (tFix mfix idx) c0 => k0 c0; case: c0 E hs => //
        mfix0 mfix2 idx0 a0 [? <-] hs; subst.
      have st : All (fun d => asafe Σ (dtype d)) mfix2.
      { apply: (asafe_list _ (fun l => tFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_type na bd ra, l2) idx). }
      have sb : All (fun d => asafe Σ (dbody d)) mfix2.
      { apply: (asafe_list _ (fun l => tFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (Fix (l1, def_hole_body na ty ra, l2) idx). }
      have [m3 [m4 [rm am pm]]] : ∑ l3 l4, [×
        All2 (fun d d3 => [× dname d = dname d3, rarg d = rarg d3, aredx Σ (dtype d) (dtype d3) &
          aredx Σ (dbody d) (dbody d3)]) mfix2 l3,
        All2 (fun d3 d4 => radd Σ (dtype d3) (dtype d4) × radd Σ (dbody d3) (dbody d4) ×
          (dname d3 = dname d4) × (rarg d3 = rarg d4)) l3 l4 &
        All2 (fun d' d4 => px (dtype d') (dtype d4) × (px (dbody d') (dbody d4) ×
          (rarg d' = rarg d4))) mfix' l4].
      { apply: (All2_trip3 _ _ _ _ _ _ _ _ _ a0 a (All_mix st sb)) =>
          d d2 d' [[_ iht] [[_ ihb] er]] [h1 [h2 [_ er2]]] [s1 s2].
        have [t3 [t4 [rt at' pt]]] := iht _ h1 s1; have [b3 [b4 [rb ab pb]]] := ihb _ h2 s2.
        exists {| dname := dname d2; dtype := t3; dbody := b3; rarg := rarg d2 |},
          {| dname := dname d2; dtype := t4; dbody := b4; rarg := rarg d2 |}.
        by split => //=; split => //; split => //; rw -er2 er. }
      exists (tFix m3 idx), (tFix m4 idx); split.
      * move=> Γ; apply: (redx_fix_congr_gen Σ true).
        by apply: All2_mapr rm => x y [e1 e2 h1 h2]; split.
      * exact: ppar_fix.
      * by apply: px_c; constructor.
    (* cofix *)
    + move=> mfix mfix' idx a c0 hs _.
      move E: (tCoFix mfix idx) c0 => k0 c0; case: c0 E hs => //
        mfix0 mfix2 idx0 a0 [? <-] hs; subst.
      have st : All (fun d => asafe Σ (dtype d)) mfix2.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dtype) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_type na bd ra, l2) idx). }
      have sb : All (fun d => asafe Σ (dbody d)) mfix2.
      { apply: (asafe_list _ (fun l => tCoFix l idx) dbody) hs => l1 [na ty bd ra] l2 ->.
        by exists (CoFix (l1, def_hole_body na ty ra, l2) idx). }
      have [m3 [m4 [rm am pm]]] : ∑ l3 l4, [×
        All2 (fun d d3 => [× dname d = dname d3, rarg d = rarg d3, aredx Σ (dtype d) (dtype d3) &
          aredx Σ (dbody d) (dbody d3)]) mfix2 l3,
        All2 (fun d3 d4 => radd Σ (dtype d3) (dtype d4) × radd Σ (dbody d3) (dbody d4) ×
          (dname d3 = dname d4) × (rarg d3 = rarg d4)) l3 l4 &
        All2 (fun d' d4 => px (dtype d') (dtype d4) × (px (dbody d') (dbody d4) ×
          (rarg d' = rarg d4))) mfix' l4].
      { apply: (All2_trip3 _ _ _ _ _ _ _ _ _ a0 a (All_mix st sb)) =>
          d d2 d' [[_ iht] [[_ ihb] er]] [h1 [h2 [_ er2]]] [s1 s2].
        have [t3 [t4 [rt at' pt]]] := iht _ h1 s1; have [b3 [b4 [rb ab pb]]] := ihb _ h2 s2.
        exists {| dname := dname d2; dtype := t3; dbody := b3; rarg := rarg d2 |},
          {| dname := dname d2; dtype := t4; dbody := b4; rarg := rarg d2 |}.
        by split => //=; split => //; split => //; rw -er2 er. }
      exists (tCoFix m3 idx), (tCoFix m4 idx); split.
      * move=> Γ; apply: (redx_fix_congr_gen Σ false).
        by apply: All2_mapr rm => x y [e1 e2 h1 h2]; split.
      * exact: ppar_cofix.
      * by apply: px_c; constructor.
    (* prim *)
    + move=> p p' o c0 hs hr.
      move E: (tPrim p) c0 => k0 c0; case: c0 E hs hr => // p0 p2 o0 [?] hs hr; subst.
      case: o0 o hs hr => [i|f|s0|a a2 hu [_ ihd] [_ iht] hv] o hs hr.
      1-3: by apply: hr; depelim o.
      move E: (primArray; primArrayModel a) o => q o; case: o E => // a1 a' hu' hd' ht' hv' E.
      have {}E : a1 = a by case: E.
      subst a1; case: a2 hu ihd iht hv hs {hr} => u2 ty2 d2 v2 /= hu ihd iht hv hs.
      have [d3 [d4 [rd ad pd]]] := ihd _ hd' (asafe_fill _ _ (PrimArray_def u2 v2 ty2) hs).
      have [t3 [t4 [rt at' pt]]] := iht _ ht' (asafe_fill _ _ (PrimArray_ty u2 v2 d2) hs).
      have sv : All (asafe Σ) v2.
      { apply: (asafe_list _ (fun l => tPrim (primArray; primArrayModel {| array_universe := u2;
          array_type := ty2; array_default := d2; array_value := l |})) id) hs => l1 a0 l2 ->.
        by exists (PrimArray_val u2 l1 l2 d2 ty2). }
      have [v3 [v4 [rv av pv]]] : ∑ l3 l4,
        [× All2 (aredx Σ) v2 l3, All2 (radd Σ) l3 l4 & All2 px (array_value a') l4].
      { apply: (All2_trip3 _ _ _ _ _ _ _ _ _ hv hv' sv) => a0 b0 c3 [_ ih] h0 s1.
        exact: ih _ h0 s1. }
      exists (tPrim (primArray; primArrayModel {| array_universe := u2; array_type := t3;
        array_default := d3; array_value := v3 |})),
        (tPrim (primArray; primArrayModel {| array_universe := u2; array_type := t4;
        array_default := d4; array_value := v4 |})); split.
      * move=> Γ; apply: redx_array; [exact: rt|exact: rd|].
        by apply: All2_mapr rv => x y h; exact: h.
      * by apply: ppar_prim; constructor.
      * apply: px_c; apply: pxc_prim; constructor => //=; by rw -hu' hu.
Qed.

Lemma eta_rule_auxh Σ t u : eta_rule Σ t u -> ∑ v, auxh Σ t v × (erase_dom v = erase_dom u).
Proof.
  elim=> {t u} [na D t r h|na D t r _ [v [[j [r0 [hj h ->]]] e]]].
  - exists (EtaCRMin.lams 1 r); split => //; exists 1, r; split => //.
  - exists (EtaCRMin.lams (S j) r0); split; last by rw /= e.
    exists (S j), r0; split => //; first lia.
    by rw EtaCRSim.lift_rels_succ.
Qed.

Lemma red1xp_split_proof (Σ : global_env) Γ t u : rew_env Σ -> red1xp Σ Γ t u ->
  (Σ ;;; Γ |- t ⇝x u) + ∑ v, pa Σ t v × (erase_dom v = erase_dom u).
Proof using HR HE.
  move=> _; rw /red1xp; elim=> {Γ t u}.
  - by move=> Γ t u h; left; exact: red1x_red1.
  - move=> Γ t u /= [h|h]; first by left; exact: red1x_rew.
    right; have [v [hv e]] := eta_rule_auxh _ _ _ h.
    by exists v; split => //; exact: ppar_head.
  - move=> Γ π t u _ [h|[v [hv e]]]; first by left; exact: red1x_ctx.
    right; exists (zipc v π); split; [exact: ppar_zipc|exact: EtaCRSim.erase_dom_zipc].
Qed.

End Aux.
