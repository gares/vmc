(** * Eta postponement with auxiliary rules: virtual reducts under substitution

    [vr] ([EtaPostponeGen]) is closed under
    instantiation: a [closed_subst] [σ] of [M]'s context, pointwise
    related to the substitution [τ] of [M̃] ([vr_inst_gen]; the reductions
    [M ⇝x* M0] recorded at the nodes and the chains of the regions by
    [RewMetaSubst.redx_inst], the auxiliary rules by [eta_rule_inst]).
    Hence weakening ([vr_weaken_proof], [vr_lift0]), substitution
    ([vr_subst1_proof], [vr_subst_proof]), case contexts and iota
    ([vr_iota_red_proof]), fixpoint unfolding ([vr_unfold_gen_proof]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICPosition PCUICSigmaCalculus
     PCUICInstDef PCUICClosedTyp PCUICInstConv PCUICOnFreeVarsConv PCUICSubstitution
     PCUICRenameDef PCUICClosed PCUICWeakeningConv PCUICInduction PCUICCases PCUICInstTyp
     PCUICConvCumInversion PCUICContexts PCUICSpine.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingClosed RewMeta RewMetaRed RewMetaRename
     RewMetaSubst EtaDefs EtaBasic EtaPostponeBase EtaPostponeGen.
From MetaRocq.PCUIC Require PCUICParallelReductionConfluence.
From VMC.Spec Require EtaCRMin.
Import ListNotations.

Set Default Goal Selector "!".

Section Subst.
Context `{R : rew_rules} {cf : checker_flags} (HR : rew_rules_ok R).

Lemma eta_rule_inst Σ σ m u : eta_rule Σ m u -> ∑ u', eta_rule Σ m.[σ] u'.
Proof.
  move=> h; elim: h σ => {m u} [na D t r h|na D t r _ ih] σ.
  - exists (tLambda na D r.[up 1 σ]); apply: er_rule.
    have := rr_inst HR Σ (up 1 σ) _ _ h.
    by rw /= EtaCRMin.inst_up_lift0 (EtaCRMin.up_lt 1).
  - have [u' h] := ih (up 1 σ); exists (tLambda na D u'); apply: er_eta.
    by move: h; rw /= EtaCRMin.inst_up_lift0 (EtaCRMin.up_lt 1).
Qed.

Lemma vdom_inst σ : map_decl (inst σ) vdom = vdom.
Proof. by []. Qed.

Section Gen.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ)
  (Rel : context -> term -> term -> Type)
  (Hrel : forall Δ x y, Rel Δ x y -> vr Σ Δ x y)
  (Hrel0 : forall Δ i, Rel Δ (tRel i) (tRel i))
  (Hlift : forall Δ d x y, is_closed_context (Δ ,, d) -> is_open_term Δ x -> Rel Δ x y ->
    Rel (Δ ,, d) (lift0 1 x) (lift0 1 y)).

Definition prel (n : nat) (Δ : context) σ τ : Type :=
  forall i, i < n -> is_open_term Δ (σ i) × Rel Δ (σ i) (τ i).

Lemma prel_up n Δ Ξ σ τ : is_closed_context (Δ ,,, Ξ) ->
  prel n Δ σ τ -> prel (#|Ξ| + n) (Δ ,,, Ξ) (up #|Ξ| σ) (up #|Ξ| τ).
Proof.
  elim: Ξ => [|d Ξ ih] /= hΞ hp.
  - move=> i hi.
    have e : forall s : nat -> term, up 0 s i = s i.
    { by move=> s0; rw /up /= rename_ren_id Nat.sub_0_r. }
    by rw !e; apply: hp.
  - move=> i hi; rw on_free_vars_ctx_snoc in hΞ; case/andP: hΞ => hΞ' hd.
    have e : forall s : nat -> term, up (S #|Ξ|) s i = up 1 (up #|Ξ| s) i.
    { by move=> s0; rw up_up. }
    rw !e; have ih' := ih hΞ' hp.
    clear e; case: i hi => [|j] hj.
    + by rw !(EtaCRMin.up_lt 1) //.
    + have [ho hr] := ih' j ltac:(lia).
      have hu : forall s : nat -> term, up 1 s (S j) = lift0 1 (s j).
      { by move=> s0; rw /up /= Nat.sub_0_r lift0_rename. }
      rw !hu; split.
      * exact: (PCUICConversion.is_open_term_lift (Δ ,,, Ξ) [] [d] _ ho).
      * by apply: Hlift => //; rw on_free_vars_ctx_snoc hΞ'.
Qed.

Lemma vr_inst_gen Γ Δ σ τ t t' :
  closed_subst Γ σ Δ -> is_closed_context Γ -> is_open_term Γ t -> prel #|Γ| Δ σ τ ->
  vr Σ Γ t t' -> vr Σ Δ t.[σ] t'.[τ].
Proof.
  move=> hσ hΓ ht hp h; move: Δ σ τ hσ hΓ ht hp.
  apply: (vr_rect_all Σ (fun Γ t t' => forall Δ σ τ, closed_subst Γ σ Δ -> is_closed_context Γ ->
    is_open_term Γ t -> prel #|Γ| Δ σ τ -> vr Σ Δ t.[σ] t'.[τ])) h => {Γ t t'}.
  - move=> Γ M m u r' r hM ha hr hv ih Δ σ τ hσ hΓ hMo hp /=.
    have hm := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΓ hMo hM.
    have hM' := redx_inst HR Σ (wfΣ := wfΣ) _ _ _ _ _ hE hσ.2.2 hΓ hMo hM.
    have [u' ha'] := eta_rule_inst Σ σ m u ha.
    have hΓ' : is_closed_context (Γ ,, vdom) by rw on_free_vars_ctx_snoc hΓ.
    have hσ' : closed_subst (Γ ,, vdom) (up 1 σ) (Δ ,, vdom).
    { exact: (closed_subst_up_vass (na := eta_ann) (A := eta_dom) hσ). }
    have ho : is_open_term (Γ ,, vdom) (tApp (lift0 1 m) (tRel 0)).
    { rw /= andbT; exact: (PCUICConversion.is_open_term_lift Γ [] [vdom] _ hm). }
    have hr' := redx_inst HR Σ (wfΣ := wfΣ) _ _ _ _ _ hE hσ'.2.2 hΓ' ho hr.
    rw /= EtaCRMin.inst_up_lift0 (EtaCRMin.up_lt 1) // in hr'.
    have ho' : is_open_term (Γ ,, vdom) r' by exact: (redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΓ' ho hr).
    apply: (vr_reg _ _ _ _ u' r'.[up 1 σ]) hM' ha' hr' _.
    apply: ih => //.
    by rw /= -[S #|Γ|]/(#|[vdom]| + #|Γ|); apply: prel_up => //; rw on_free_vars_ctx_snoc hσ.1.
  - move=> Γ M M0 M1 hM c Δ σ τ hσ hΓ hMo hp.
    have ho := redx_open HR Σ (wfΣ := wfΣ) _ _ _ hΓ hMo hM.
    apply: (vr_redx_l _ _ _ _ _ (redx_inst HR Σ (wfΣ := wfΣ) _ _ _ _ _ hE hσ.2.2 hΓ hMo hM)).
    move: c ho; clear hM hMo => c ho.
    have hvc : forall x y, vrc (vr Σ) Δ x y -> vr Σ Δ x y.
    { by move=> x y c0; apply: vr_c c0; exact: rt_refl. }
    have hvass : forall na A, is_open_term Γ A ->
      [× closed_subst (Γ ,, vass na A) (up 1 σ) (Δ ,, vass na A.[σ]),
         is_closed_context (Γ ,, vass na A) &
         prel #|Γ ,, vass na A| (Δ ,, vass na A.[σ]) (up 1 σ) (up 1 τ)].
    { move=> na A hA; have hA' := inst_is_open_term _ _ _ _ hσ hΓ hA; split.
      - exact: closed_subst_up_vass hσ hA'.
      - by rw on_free_vars_ctx_snoc hΓ /on_free_vars_decl /test_decl /= hA.
      - rw /= -[S #|Γ|]/(#|[vass na A.[σ]]| + #|Γ|); apply: prel_up => //.
        by rw on_free_vars_ctx_snoc hσ.1 /on_free_vars_decl /test_decl /= hA'. }
    have hl : forall l l', All2 (fun x y => vr Σ Γ x y × (forall Δ0 σ0 τ0, closed_subst Γ σ0 Δ0 ->
        is_closed_context Γ -> is_open_term Γ x -> prel #|Γ| Δ0 σ0 τ0 -> vr Σ Δ0 x.[σ0] y.[τ0]))
        l l' -> forallb (is_open_term Γ) l -> All2 (vr Σ Δ) (map (inst σ) l) (map (inst τ) l').
    { move=> l l'; elim=> [|x y l0 l0' [_ ih] _ ihl] //= /andP[hx hl0]; constructor.
      - exact: ih.
      - exact: ihl. }
    case: c ho => /=.
    all: try by move=> *; apply: hvc; constructor.
    + move=> n hn; apply: Hrel.
      have hn' : n < #|Γ| by move: hn; rw /shiftnP orbF => /Nat.ltb_lt.
      exact: (hp n hn').2.
    + by move=> ev l l' a hl0; apply: hvc; constructor; exact: hl.
    + move=> na A A' B B' [_ ihA] [_ ihB] /andP[hA hB]; apply: hvc; constructor; first exact: ihA.
      have [h1 h2 h3] := hvass na A hA; apply: ihB => //.
      by rw -(shiftnP_add 1).
    + move=> na A A' B B' [_ ihA] [_ ihB] /andP[hA hB]; apply: hvc; constructor; first exact: ihA.
      have [h1 h2 h3] := hvass na A hA; apply: ihB => //.
      by rw -(shiftnP_add 1).
    + move=> na d d' A A' b b' [_ ihd] [_ ihA] [_ ihb] /and3P[hd hA hb]; apply: hvc; constructor.
      * exact: ihd.
      * exact: ihA.
      * have hd' := inst_is_open_term _ _ _ _ hσ hΓ hd.
        have hA' := inst_is_open_term _ _ _ _ hσ hΓ hA.
        apply: ihb.
        -- exact: closed_subst_up_vdef hσ hA' hd'.
        -- exact: on_free_vars_ctx_snoc_def hΓ hd hA.
        -- by rw -(shiftnP_add 1).
        -- rw /= -[S #|Γ|]/(#|[vdef na d.[σ] A.[σ]]| + #|Γ|); apply: prel_up => //.
           exact: on_free_vars_ctx_snoc_def hσ.1 hd' hA'.
    + move=> f f' a a' [_ ihf] [_ iha] /andP[hf ha]; apply: hvc; constructor.
      * exact: ihf.
      * exact: iha.
    + move=> ci p p' c c' brs brs' hpar hu hctx [_ ihr] [_ ihc] hbrs
        /and5P[hpA hretA hctxA hcA hbrsA].
      rw test_context_k_closed_on_free_vars_ctx in hctxA.
      apply: hvc; apply: vrc_case => //=.
      * exact: hl.
      * rw inst_case_predicate_context_inst //.
        have [hcs hcl] := closed_subst_inst_case_context _ _ _ _ (puinst p) _ hσ hΓ hpA hctxA.
        apply: ihr => //.
        -- by rw is_open_term_app inst_case_predicate_context_length.
        -- rw length_app inst_case_predicate_context_length Nat.add_comm.
           have := prel_up #|Γ| Δ (inst_context σ (inst_case_predicate_context p)) σ τ hcs.1 hp.
           by rw -hctx Nat.add_comm inst_context_length inst_case_predicate_context_length.
      * exact: ihc.
      * elim: hbrs hbrsA => [|br br' l0 l0' [e [_ ihb]] _ ihl] //= /andP[/andP[hbc hbb] hl0].
        constructor; last exact: ihl.
        split => //=.
        rw test_context_k_closed_on_free_vars_ctx in hbc.
        rw inst_case_branch_context_inst //.
        have [hcs hcl] := closed_subst_inst_case_context _ _ _ _ (puinst p) _ hσ hΓ hpA hbc.
        apply: ihb => //.
        -- by rw is_open_term_app inst_case_branch_context_length.
        -- rw length_app inst_case_branch_context_length Nat.add_comm.
           have := prel_up #|Γ| Δ (inst_context σ (inst_case_branch_context p br)) σ τ hcs.1 hp.
           by rw -e Nat.add_comm inst_context_length inst_case_branch_context_length.
    + move=> pr c c' [_ ihc] hc; apply: hvc; constructor; exact: ihc.
    + move=> mfix mfix' idx a hm; apply: hvc; constructor.
      have el := All2_length a; rw -el.
      have [hcs hcl] := closed_subst_fix_context _ _ _ _ hσ hΓ hm.
      have hp' : prel #|Γ ,,, fix_context mfix| (Δ ,,, fix_context (map (map_def (inst σ)
          (inst (up #|mfix| σ))) mfix)) (up #|mfix| σ) (up #|mfix| τ).
      { rw inst_fix_context_up length_app fix_context_length Nat.add_comm.
        have := prel_up #|Γ| Δ (inst_context σ (fix_context mfix)) σ τ hcs.1 hp.
        by rw Nat.add_comm inst_context_length fix_context_length. }
      rw -inst_fix_context_up in hcs.
      set n := #|mfix| in hm hcs hp' *. set Ξ := Δ ,,, fix_context _ in hcs hp' *.
      set Γ' := Γ ,,, fix_context mfix in a hcs hp' hcl *.
      have eΓ : #|Γ'| = n + #|Γ| by rw /Γ' length_app fix_context_length.
      clearbody n Ξ Γ'; clear el.
      elim: a hm => [|d d' l0 l0' [[_ iht] [[_ ihb] [e1 e2]]] _ ihl] //= /andP[/andP[hd1 hd2] hl0].
      constructor; last exact: ihl.
      split; first exact: iht.
      split; last by split.
      by apply: ihb => //; rw /= eΓ -shiftnP_add.
    + move=> mfix mfix' idx a hm; apply: hvc; constructor.
      have el := All2_length a; rw -el.
      have [hcs hcl] := closed_subst_fix_context _ _ _ _ hσ hΓ hm.
      have hp' : prel #|Γ ,,, fix_context mfix| (Δ ,,, fix_context (map (map_def (inst σ)
          (inst (up #|mfix| σ))) mfix)) (up #|mfix| σ) (up #|mfix| τ).
      { rw inst_fix_context_up length_app fix_context_length Nat.add_comm.
        have := prel_up #|Γ| Δ (inst_context σ (fix_context mfix)) σ τ hcs.1 hp.
        by rw Nat.add_comm inst_context_length fix_context_length. }
      rw -inst_fix_context_up in hcs.
      set n := #|mfix| in hm hcs hp' *. set Ξ := Δ ,,, fix_context _ in hcs hp' *.
      set Γ' := Γ ,,, fix_context mfix in a hcs hp' hcl *.
      have eΓ : #|Γ'| = n + #|Γ| by rw /Γ' length_app fix_context_length.
      clearbody n Ξ Γ'; clear el.
      elim: a hm => [|d d' l0 l0' [[_ iht] [[_ ihb] [e1 e2]]] _ ihl] //= /andP[/andP[hd1 hd2] hl0].
      constructor; last exact: ihl.
      split; first exact: iht.
      split; last by split.
      by apply: ihb => //; rw /= eΓ -shiftnP_add.
    + move=> p p' hpp hpo; apply: hvc; apply: vrc_prim.
      case: hpp hpo => /=; try by constructor.
      move=> a a' hu [_ ihd] [_ iht] hv /= /andP[/andP[hv1 hd1] ht1]; constructor => //=.
      * exact: ihd.
      * exact: iht.
      * exact: hl.
Qed.

End Gen.

Section Inst.
Context (Σ : global_env_ext) {wfΣ : wf Σ} (hE : rew_env Σ).

Lemma prel_closed_subst Γ Δ σ : closed_subst Γ σ Δ -> prel (fun _ => eq) #|Γ| Δ σ σ.
Proof.
  move=> hσ i hi; split => //.
  have [d hd] : ∑ d, nth_error Γ i = Some d.
  { case h : (nth_error Γ i) => [d|]; first by exists d.
    by move/nth_error_None: h; lia. }
  exact: hσ.2.1 _ _ hd.
Qed.

Lemma vr_weaken_proof Γ Γ' Γ'' t t' :
  is_closed_context (Γ ,,, Γ') -> is_closed_context (Γ ,,, Γ'') -> is_open_term (Γ ,,, Γ') t ->
  vr Σ (Γ ,,, Γ') t t' ->
  vr Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') (lift #|Γ''| #|Γ'| t) (lift #|Γ''| #|Γ'| t').
Proof.
  move=> hΓ hΓ'' ht h; rw !lift_rename (rename_inst _ t) (rename_inst _ t').
  have hσ := urenaming_closed_subst xpred0 _ _ _ (weakening_renaming _ Γ Γ' Γ'')
    (PCUICConversion.is_closed_context_lift _ _ _ hΓ hΓ'').
  apply: (vr_inst_gen Σ hE (fun _ => eq)) hσ hΓ ht (prel_closed_subst _ _ _ hσ) h.
  - by move=> ??? <-; exact: vr_refl.
  - by [].
  - by move=> ???? _ _ ->.
Qed.

Lemma vr_lift0 Δ d t t' : is_closed_context (Δ ,, d) -> is_open_term Δ t -> vr Σ Δ t t' ->
  vr Σ (Δ ,, d) (lift0 1 t) (lift0 1 t').
Proof.
  move=> hd ht h; have hΔ : is_closed_context Δ by rw on_free_vars_ctx_snoc in hd; case/andP: hd.
  exact: (vr_weaken_proof Δ [] [d] t t' hΔ hd ht h).
Qed.

Lemma vr_subst1_proof Γ d a a' t t' : untyped_subslet Γ [a] [d] -> is_open_term Γ a ->
  is_closed_context (Γ ,, d) -> is_open_term (Γ ,, d) t -> vr Σ Γ a a' -> vr Σ (Γ ,, d) t t' ->
  vr Σ Γ (t {0 := a}) (t' {0 := a'}).
Proof.
  move=> hs ha hΓ ht hv h; rw /subst1 !subst_inst.
  have hσ := untyped_subslet_closed_subst Γ [d] [] [a] hs ltac:(by rw /= ha) hΓ.
  apply: (vr_inst_gen Σ hE (vr Σ)) hσ hΓ ht _ h => //.
  - by move=> *; exact: vr_refl.
  - by move=> ????; exact: vr_lift0.
  - move=> [|j] /= hj; rw !Upn_0.
    + by split.
    + split; last exact: vr_refl.
      rw /subst_consn /= nth_error_nil Nat.sub_0_r /= /shiftnP.
      by apply/orP; left; apply/Nat.ltb_lt; lia.
Qed.
Lemma vr_subst_proof Γ Ξ Γ' s s' t t' : untyped_subslet Γ s Ξ -> forallb (is_open_term Γ) s ->
  is_closed_context (Γ ,,, Ξ ,,, Γ') -> is_open_term (Γ ,,, Ξ ,,, Γ') t ->
  All2 (vr Σ Γ) s s' -> vr Σ (Γ ,,, Ξ ,,, Γ') t t' ->
  vr Σ (Γ ,,, subst_context s 0 Γ') (subst s #|Γ'| t) (subst s' #|Γ'| t').
Proof.
  move=> hs ho hΓ ht a h; rw !subst_inst.
  have hσ := untyped_subslet_closed_subst Γ Ξ Γ' s hs ho hΓ.
  have el := All2_length a.
  have hp : prel (vr Σ) #|Γ ,,, Ξ ,,, Γ'| (Γ ,,, subst_context s 0 Γ') (⇑^#|Γ'| (s ⋅n ids))
    (⇑^#|Γ'| (s' ⋅n ids)).
  { move=> i hi; split.
    - have [d hd] : ∑ d, nth_error (Γ ,,, Ξ ,,, Γ') i = Some d.
      { case h0 : (nth_error _ i) => [d|]; first by exists d.
        by move/nth_error_None: h0; lia. }
      exact: hσ.2.1 _ _ hd.
    - rw -!up_Upn /up; case E: (#|Γ'| <=? i); last exact: vr_refl.
      move/Nat.leb_le: E => hk.
      have e : forall x, rename (Nat.add #|Γ'|) x = lift0 #|Γ'| x.
      { move=> x; rw lift_rename; apply: rename_ext => j; by rw /lift_renaming /=. }
      rw !e /subst_consn; case E: (nth_error s (i - #|Γ'|)) => [x|].
      + have [x' [E' hx]] := All2_nth_error_Some _ _ a E; rw E'.
        have hΓ0 : is_closed_context Γ.
        { by move: hσ.1; rw on_free_vars_ctx_app => /andP[]. }
        have hxo : is_open_term Γ x by exact: (nth_error_forallb E ho).
        have := vr_weaken_proof Γ [] (subst_context s 0 Γ') x x' hΓ0 hσ.1 hxo hx.
        by rw /= subst_context_length.
      + move/nth_error_None: E => E.
        have E' : nth_error s' (i - #|Γ'|) = None by apply/nth_error_None; lia.
        rw E' el; exact: vr_refl. }
  apply: (vr_inst_gen Σ hE (vr Σ)) hσ hΓ ht hp h.
  - by [].
  - by move=> *; exact: vr_refl.
  - by move=> ????; exact: vr_lift0.
Qed.
(** ** Case contexts, [expand_lets], [iota_red] *)

Lemma repeat_vdom_props (Γ : context) n :
  [× assumption_context (repeat vdom n), context_assumptions (repeat vdom n) = n,
     #|repeat vdom n| = n & on_free_vars_ctx (shiftnP #|Γ| xpred0) (repeat vdom n)].
Proof.
  elim: n => [|n [h1 h2 h3 h4]] /=; first by split => //; constructor.
  split => //=; [by constructor|by rw h2|by rw h3|].
  by rw on_free_vars_ctx_snoc h4.
Qed.

Lemma cvr_ext_subst_context_proof Δ pars pars' ctx : is_closed_context Δ ->
  forallb (is_open_term Δ) pars -> on_free_vars_ctx (closedP #|pars| xpredT) ctx ->
  All2 (vr Σ Δ) pars pars' ->
  cvr_ext Σ Δ (subst_context (List.rev pars) 0 ctx) (subst_context (List.rev pars') 0 ctx).
Proof.
  move=> hΔ ho hc a.
  have [hP1 hP2 hP3 hP4] := repeat_vdom_props Δ #|pars|.
  have hs : untyped_subslet Δ (List.rev pars) (repeat vdom #|pars|).
  { by apply: untyped_subslet_ass => //; rw List.length_rev hP2. }
  have ho' : forallb (is_open_term Δ) (List.rev pars) by rw forallb_rev.
  have a' := All2_rev _ _ _ _ _ a.
  elim: ctx hc => [|d ctx ih] hc; first by constructor.
  move: hc; rw -/(snoc ctx d) on_free_vars_ctx_snoc => /andP[hc hd].
  rw /snoc !subst_context_snoc; constructor; first exact: ih.
  move: hd; case: d => na [b|] ty; rw /on_free_vars_decl /test_decl /= => hd //.
  move/andP: hd => [hb _].
  have hcl : is_closed_context (Δ ,,, repeat vdom #|pars| ,,, ctx).
  { rw !on_free_vars_ctx_app hΔ /= length_app hP3 hP4 /=.
    apply: on_free_vars_ctx_impl hc => i; rw /closedP /shiftnP.
    by case: (Nat.ltb_spec i #|pars|) => // hi _; apply/orP; left; apply/Nat.ltb_lt; lia. }
  have hbo : is_open_term (Δ ,,, repeat vdom #|pars| ,,, ctx) b.
  { apply: on_free_vars_impl hb => i; rw /closedP /shiftnP !length_app hP3.
    case: (Nat.ltb_spec i #|ctx|) => hi //= h; apply/orP; left; apply/Nat.ltb_lt; try lia.
    move: h; case: (Nat.ltb_spec (i - #|ctx|) #|pars|) => // ? _; lia. }
  have := vr_subst_proof Δ (repeat vdom #|pars|) ctx _ _ b b hs ho' hcl hbo a' (vr_refl Σ _ b).
  by rw Nat.add_0_r.
Qed.
Lemma vr_expand_lets_gen Δ C C' b b' :
  is_closed_context (Δ ,,, C) -> is_open_term (Δ ,,, C) b ->
  forallb (is_open_term (Δ ,,, smash_context [] C)) (extended_subst C 0) ->
  All2 (vr Σ (Δ ,,, smash_context [] C)) (extended_subst C 0) (extended_subst C' 0) ->
  context_assumptions C = context_assumptions C' -> #|C| = #|C'| ->
  vr Σ (Δ ,,, C) b b' ->
  vr Σ (Δ ,,, smash_context [] C) (expand_lets C b) (expand_lets C' b') ×
  is_open_term (Δ ,,, smash_context [] C) (expand_lets C b).
Proof.
  move=> hΓ hb hes a eca el h.
  have hs : is_closed_context (Δ ,,, smash_context [] C) := is_closed_context_smash_end hΓ.
  have esl : #|smash_context [] C| = context_assumptions C by rw smash_context_length.
  rw /expand_lets /expand_lets_k -eca -el /=.
  have hw := vr_weaken_proof Δ C (smash_context [] C) b b' hΓ hs hb h.
  rw esl in hw.
  have hcl : is_closed_context
    (Δ ,,, smash_context [] C ,,, lift_context (context_assumptions C) 0 C).
  { have := PCUICConversion.is_closed_context_lift _ _ _ hΓ hs; by rw esl. }
  have hlo : is_open_term (Δ ,,, smash_context [] C ,,, lift_context (context_assumptions C) 0 C)
    (lift (context_assumptions C) #|C| b).
  { have := PCUICConversion.is_open_term_lift Δ C (smash_context [] C) b hb; by rw esl. }
  split.
  - have := vr_subst_proof (Δ ,,, smash_context [] C) (lift_context (context_assumptions C) 0 C) []
      _ _ _ _ (untyped_subslet_extended_subst Δ C) hes hcl hlo a hw.
    by [].
  - apply: on_free_vars_subst => //.
    move: hlo; rw /= !length_app lift_context_length extended_subst_length shiftnP_add.
    by rw Nat.add_assoc.
Qed.

Lemma vr_extended_subst Δ C C' : is_closed_context (Δ ,,, C) -> cvr_ext Σ Δ C C' ->
  [× All2 (vr Σ (Δ ,,, smash_context [] C)) (extended_subst C 0) (extended_subst C' 0),
     forallb (is_open_term (Δ ,,, smash_context [] C)) (extended_subst C 0),
     context_assumptions C = context_assumptions C' & #|C| = #|C'|].
Proof.
  move=> + h; elim: h => [|d d' Γ Γ' h ih hd] hΓ; first by split => //=; constructor.
  move: hΓ; rw -/(snoc (Δ ,,, Γ) d) on_free_vars_ctx_snoc => /andP[hΓ0 hdo].
  have [a0 ho0 eca el] := ih hΓ0.
  move: hd hdo; case: d => na [b|] ty; case: d' => na' [b'|] ty' //= hd hdo.
  - have hbo : is_open_term (Δ ,,, Γ) b.
    { by move: hdo; rw /on_free_vars_decl /test_decl /= length_app => /andP[]. }
    have [hv ho] := vr_expand_lets_gen Δ Γ Γ' b b' hΓ0 hbo ho0 a0 eca el hd.
    move: hv ho; rw /expand_lets /expand_lets_k /= !extended_subst_length -eca -el.
    have e0 : subst_context [b] 0 [] = [] by [].
    move=> hv ho; split => //=; rw e0 !Nat.add_0_r.
    + by constructor.
    + by rw ho ho0.
  - set d := {| decl_name := na; decl_body := None; decl_type := ty |}.
    have hsm := is_closed_context_smash_end (Γ := Δ) (Δ := d :: Γ).
    rw /= in hsm; move: hsm.
    rw smash_context_acc (lift_extended_subst Γ 1) (lift_extended_subst Γ' 1).
    set d2 := subst_context _ 0 _.
    have [d3 e3] : ∑ d3, d2 = [d3] by eexists; reflexivity.
    rw e3 /= => hsm.
    have hcl : is_closed_context ((Δ ,,, smash_context [] Γ) ,, d3).
    { by apply: hsm; rw on_free_vars_ctx_snoc; apply/andP; split. }
    split; [|rw forallb_map; apply: forallb_impl ho0 => x _ hx|by rw eca|by rw el].
    + constructor; first exact: vr_refl.
      elim: a0 ho0 => [|x y l l' hx _ ihl] //= /andP[hxo hlo]; constructor.
      * exact: vr_lift0 hcl hxo hx.
      * exact: ihl.
    + exact: (PCUICConversion.is_open_term_lift (Δ ,,, smash_context [] Γ) [] [d3] _ hx).
Qed.
Lemma vr_iota_red_proof Δ npar p p' args args' br br' :
  is_closed_context Δ -> forallb (is_open_term Δ) (pparams p) ->
  on_free_vars_ctx (closedP #|pparams p| xpredT) (bcontext br) ->
  is_open_term (Δ ,,, inst_case_branch_context p br) (bbody br) ->
  forallb (is_open_term Δ) args -> #|args| = npar + context_assumptions (bcontext br) ->
  All2 (vr Σ Δ) (pparams p) (pparams p') -> puinst p = puinst p' -> bcontext br = bcontext br' ->
  vr Σ (Δ ,,, inst_case_branch_context p br) (bbody br) (bbody br') ->
  All2 (vr Σ Δ) args args' ->
  vr Σ Δ (iota_red npar p args br) (iota_red npar p' args' br').
Proof.
  move=> hΔ hpo hc hbo hao hl hp hu hctx hb ha.
  set C := inst_case_branch_context p br.
  have hce : cvr_ext Σ Δ C (inst_case_branch_context p' br').
  { rw /C /inst_case_branch_context /inst_case_context -hu -hctx.
    apply: cvr_ext_subst_context_proof => //; by rw on_free_vars_ctx_subst_instance. }
  have hCcl : is_closed_context (Δ ,,, C).
  { exact: (on_free_vars_ctx_inst_case_context xpred0 Δ _ _ _ hpo hc hΔ). }
  have [a0 ho0 eca el] := vr_extended_subst Δ C _ hCcl hce.
  have [hv ho] := vr_expand_lets_gen Δ C _ _ _ hCcl hbo ho0 a0 eca el hb.
  rw /iota_red -/C.
  have hsm := is_closed_context_smash_end hCcl.
  have hca : context_assumptions C = context_assumptions (bcontext br).
  { by rw /C /inst_case_branch_context /inst_case_context context_assumptions_subst_context
      context_assumptions_subst_instance. }
  have hs : untyped_subslet Δ (List.rev (skipn npar args)) (smash_context [] C).
  { apply: untyped_subslet_ass.
    - by apply: smash_context_assumption_context; constructor.
    - by rw List.length_rev length_skipn context_assumptions_smash_context /= hca hl; lia. }
  have hso : forallb (is_open_term Δ) (List.rev (skipn npar args)).
  { by rw forallb_rev; apply: forallb_skipn. }
  exact: (vr_subst_proof Δ (smash_context [] C) [] _ _ _ _ hs hso hsm ho
    (All2_rev _ _ _ _ _ (All2_skipn _ _ _ _ _ _ ha)) hv).
Qed.

Lemma vr_fix_subst_gen (isfix : bool) Δ mfix mfix' :
  All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
    vr Σ (Δ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  All2 (vr Σ Δ) (if isfix then fix_subst mfix else cofix_subst mfix)
    (if isfix then fix_subst mfix' else cofix_subst mfix').
Proof.
  move=> a; have el := All2_length a.
  case: isfix; rw /fix_subst /cofix_subst -el; elim: #|mfix| => [|n ih] /=; constructor => //.
  - by apply: vr_c; constructor.
  - by apply: vr_c; constructor.
Qed.

Lemma vr_unfold_gen_proof (isfix : bool) Δ mfix mfix' idx narg fn :
  is_closed_context Δ ->
  forallb (test_def (is_open_term Δ) (on_free_vars (shiftnP #|mfix| (shiftnP #|Δ| xpred0)))) mfix ->
  All2 (fun d d' => vr Σ Δ d.(dtype) d'.(dtype) ×
    vr Σ (Δ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
    (d.(dname) = d'.(dname)) × (d.(rarg) = d'.(rarg))) mfix mfix' ->
  (if isfix then unfold_fix mfix idx else unfold_cofix mfix idx) = Some (narg, fn) ->
  ∑ fn', ((if isfix then unfold_fix mfix' idx else unfold_cofix mfix' idx) = Some (narg, fn')) ×
    vr Σ Δ fn fn'.
Proof.
  move=> hΔ hm a.
  have hcl : is_closed_context (Δ ,,, fix_context mfix).
  { rw on_free_vars_ctx_app hΔ /=; apply: on_free_vars_fix_context.
    exact: forallb_All hm. }
  have hs : untyped_subslet Δ (if isfix then fix_subst mfix else cofix_subst mfix) (fix_context mfix).
  { apply: untyped_subslet_ass; first exact: PCUICParallelReductionConfluence.fix_context_assumption_context.
    rw assumption_context_length; first exact: PCUICParallelReductionConfluence.fix_context_assumption_context.
    by case: (isfix); rw ?fix_subst_length ?cofix_subst_length fix_context_length. }
  have hso : forallb (is_open_term Δ) (if isfix then fix_subst mfix else cofix_subst mfix).
  { case: (isfix); rw /fix_subst /cofix_subst; elim: #|mfix| => [|n ih] //=; by rw ih andbT. }
  have hfs := vr_fix_subst_gen isfix Δ mfix mfix' a.
  have hun : forall d, nth_error mfix idx = Some d ->
    ∑ d', nth_error mfix' idx = Some d' × (rarg d = rarg d') ×
      vr Σ Δ (subst0 (if isfix then fix_subst mfix else cofix_subst mfix) (dbody d))
        (subst0 (if isfix then fix_subst mfix' else cofix_subst mfix') (dbody d')).
  { move=> d E; have [d' [E' [_ [hb [_ er]]]]] := All2_nth_error_Some _ _ a E.
    exists d'; split => //; split => //.
    have hbo : is_open_term (Δ ,,, fix_context mfix) (dbody d).
    { move: (nth_error_forallb E hm) => /andP[_].
      by rw length_app fix_context_length shiftnP_add. }
    exact: (vr_subst_proof Δ (fix_context mfix) [] _ _ _ _ hs hso hcl hbo hfs hb). }
  rw /unfold_fix /unfold_cofix; case E: (nth_error mfix idx) => [d|];
    last by case: isfix {hs hso hfs hun}.
  have [d' [E' [er hv]]] := hun d E; rw E'.
  by case: isfix {hs hso hfs hun} hv => hv [<- <-]; eexists; (split; [rw er|exact: hv]).
Qed.

End Inst.

End Subst.
