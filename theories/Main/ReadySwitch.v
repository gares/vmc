(** * Re-entries into a typed stuck match make progress

    The L3 conversion test (Refine/ConvL3.v) re-enters the machine on a
    stuck match: it runs the return-type code ([Vm.type_of_switch]) and the
    branches on every constructor of the matched inductive type applied to
    fresh variables ([Vm.apply_switch], [Conv.branch_arg]). For a match
    that is [sw_typed] (Main/ReadyDefs.v), these runs do not go wrong (L1
    progress, [Progress.not_wrong_ren]) and their results are typed again:
    - [sw_type_reentry]: the return-type code. When the predicate context
      is empty it is code for the return type, a term typed by a sort in
      the context of the match; its value is [typed_at]. Otherwise it is a
      λ-abstraction of exactly [#|pcontext p|] binders: its code cannot
      merge more binders, since a function of more arguments ([lam_like],
      [VmInv.lam_like_type_prod]) would have a type reducing to a product,
      not a sort. Its value is a closure that is [clos_typed]: applied to
      fresh variables it runs code for the return type, typed in the
      context extended by the instantiated predicate context
      ([Conv.subst_peel]).
    - [sw_branch_reentry]: the branch of each constructor ([Conv.rtbl]),
      whose body is typed in the context extended by the instantiated
      branch context ([inversion_Case]); the branch exists and has the
      arity of the constructor ([Translate.branches_const],
      [branches_block]); its value is [typed_at] ([Conv.branch_side]).
    - [sw_typed_weaken]: [sw_typed] survives going under binders, by
      MetaRocq's weakening with [j] assumptions of type [Prop] and the
      lifting of the substitution ([lift_subst_pred],
      [lift_subst_brs]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICInversion PCUICSR PCUICConversion PCUICCasesContexts PCUICWeakeningTyp
  PCUICRedTypeIrrelevance PCUICOnFreeVars.
From VMC.Spec Require Import ConvEta.
From VMC.Compile Require Import Sim SimBack Progress.
From VMC.Lambda Require Import Syntax Translate Eval Otr Ctable Denote OtrInst ConvLift Conv Canonical
  OptimizeCorrect VmInv VmEta CtableSound.
From VMC.Main Require Import ReentrySwitch ReadyDefs.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Running a branch *)

Lemma run_switch_ok_run G ρ brs a w : run_switch_ok G ρ brs a w -> run_switch G ρ brs a w.
Proof.
case=> [tag b v Hb He|tag vs ids b v Ht Hb _ He].
- exact: rs_int Hb ((eval_ok_eval G).1 _ _ _ He).
- exact: rs_block Ht Hb ((eval_ok_eval G).1 _ _ _ He).
Qed.

Lemma run_switch_ok_fixok G (HG : consts_bodies G)
    ρ brs a v :
  run_switch_ok G ρ brs a v -> forallb (fixok G) ρ -> consts_brs G brs -> fixok G a -> fixok G v.
Proof.
move=> Hrs Hρ Hcb; move: Hcb; rw /consts_brs => /andP [Hcs Hbs]; move: Hrs.
case=> [tag b v' Hb He|tag vs ids b v' _ Hb _ He] Ha.
- exact: (eval_ok_fixok G HG).1 _ _ _ He Hρ (nth_error_forallb Hb Hcs).
- apply: (eval_ok_fixok G HG).1 _ _ _ He _ (nth_error_forallb Hb Hbs).
  by move: Ha => /= Ha; rw forallb_rev_app Hρ Ha.
Qed.

Lemma fixok_branch_arg G K tag ar : fixok G (branch_arg K tag ar).
Proof. by rw /branch_arg; case: (ar =? 0) => //=; exact: fixok_fresh. Qed.

Lemma swok_branch_arg G K tag ar : swok G (branch_arg K tag ar).
Proof. by rw /branch_arg; case: (ar =? 0) => //=; exact: swok_fresh. Qed.

(** ** Contexts *)

Lemma wt_in_of {cf : checker_flags} (Σ : global_env_ext) Γ t :
  welltyped_x Σ Γ t -> wt_in Σ Γ t.
Proof. by move=> H; exists Γ; split => //; exact: ctx_lb_refl. Qed.

Section Switch.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** The function slots ([ReadyDefs.slots_ok]). *)
Variable (sl : nat -> Prop).

Let Hcc := ccode_soundness Σ wfΣ.
Let Hccons := ccode_consts Σ wfΣ HPT.
Local Abbreviation fixok := (fixok (ccode Σ)).
Local Abbreviation swok := (swok (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation switch_safe := (switch_safe (ccode Σ)).
Local Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).

Lemma wf_local_sprop Γ n : wf_local Σ Γ -> wf_local Σ (Γ ,,, sprop_ctx n).
Proof.
move=> HΓ; elim: n => [|n IH] //=.
apply: localenv_cons_abs => //.
split => //; exists (Sort.super sProp); split => //.
by apply: type_Sort.
Qed.

(** The same for the extended typing. *)
Lemma wf_local_x_sprop Γ n : wf_local_x Σ Γ -> wf_local_x Σ (Γ ,,, sprop_ctx n).
Proof.
move=> HΓ; elim: n => [|n IH] //=.
apply: localenv_cons_abs => //.
split => //; exists (Sort.super sProp); split => //.
by apply: (@typeg_Sort _ cumulx).
Qed.

(** A well-formed context (extended typing) is closed: it types [Prop]. *)
Lemma wf_local_x_closed Γ : wf_local_x Σ Γ -> is_closed_context Γ.
Proof.
move=> HΓ.
apply: (typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ (tSort sProp)
  (tSort (Sort.super sProp))).
by apply: (@typeg_Sort _ cumulx).
Qed.

Lemma typed_ctx_wf_local Γ t T : Σ ;;; Γ |-x t : T -> wf_local_x Σ Γ.
Proof. exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT). Qed.

Lemma typed_ctx_closed Γ t T : Σ ;;; Γ |-x t : T -> is_closed_context Γ.
Proof. exact: (typing_x_closed_context (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _). Qed.

(** ** Slots under more binders *)

Lemma slots_ok_app Ξ Δ : is_closed_context (Ξ ,,, Δ) -> slots_ok Σ sl Ξ -> slots_ok Σ sl (Ξ ,,, Δ).
Proof.
move=> Hw H m Hm; have [Hlt Hp] := H m Hm.
rw app_context_length; split; first lia.
have -> : #|Δ| + #|Ξ| - S m = #|Δ| + (#|Ξ| - S m) by lia.
exact: (prod_decl_app (MB := MB) Σ _ _ _ wfΣ HPT Hw Hp).
Qed.

Lemma slots_ok_skipn Ξ n : is_closed_context Ξ -> slots_ok Σ sl (skipn n Ξ) -> slots_ok Σ sl Ξ.
Proof.
move=> Hw H; have E : Ξ = skipn n Ξ ,,, firstn n Ξ by rw /app_context firstn_skipn.
by rw E; apply: slots_ok_app => //; rw -E.
Qed.

(** The hypothesis of [Progress.not_wrong_ren_sl] for the renaming of
    [den]. *)
Lemma slots_Hsl_K Ξ K : #|Ξ| = K -> slots_ok Σ sl Ξ ->
  forall n ind u iargs, sl n -> Σ ;;; Ξ |-x tRel (K - S n) : mkApps (tInd ind u) iargs -> False.
Proof. by move=> <- H; exact: (slots_Hsl (MB := MB) Σ _ _ wfΣ HPT H). Qed.

(** What the typing of a match gives: its inductive type, the typing of
    its return type by a sort and of each branch body. *)
Lemma sw_inv Ξ ci p c brs :
  welltyped_x Σ Ξ (tCase ci p c brs) ->
  exists mdecl idecl ps,
    lookup_inductive Σ (ci_ind ci) = Some (mdecl, idecl) /\
    ∥ Σ ;;; Ξ ,,, inst_case_predicate_context p |-x preturn p : tSort ps ∥ /\
    (forall i cdecl br, nth_error (ind_ctors idecl) i = Some cdecl -> nth_error brs i = Some br ->
       welltyped_x Σ (Ξ ,,, inst_case_branch_context p br) (bbody br)).
Proof.
move=> [T /(rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT) [mdecl [idecl [isdecl [indices [D _]]]]]].
destruct D as [ps _ pctx wfp _ wfpctx cpc pret _ _ _ _ _ ptm _ brsty].
have Ec := inst_case_predicate_context_eq cpc.
move: pret; rw /pctx Ec => pret.
exists mdecl, idecl, ps; split.
  exact: declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) isdecl).
split; first by constructor.
move=> i cdecl br Hc Hb.
have [He [_ [Hty _]]] := All2i_nth_error brsty Hc Hb.
move: Hty; rw case_branch_type_fst (inst_case_branch_context_eq He) => Hty.
exact: iswelltyped_x Hty.
Qed.

(** The return-type code of a typed match is not a λ-abstraction of more
    binders than its predicate context: the return type has a sort as
    type. *)
Lemma ret_not_lam Γ σ k p lt ps :
  otr Σ (preturn p) lt -> Σ ;;; Γ |-x subst σ k (preturn p) : tSort ps ->
  forall ids b, lt <> Llam ids b.
Proof.
move=> Hlt Hret ids b Elt; subst lt.
have [Hn _] := otr_Llam_inv _ _ _ _ Hlt.
have HL : lam_like Σ (S (#|ids| - 1)) (subst σ k (preturn p)).
  apply: lam_like_subst; have -> : S (#|ids| - 1) = #|ids| by lia.
  exact: otr_Llam_like Hlt.
have [na [A [B [/redp_redx Hr]]]] := lam_like_type_prod Σ wfΣ HPT _ _ _ _ HL Hret.
by move: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr).
Qed.

(** The environment of a body run under [j] fresh variables. *)
Lemma env_under K j ρ σ :
  Forall2 (den Σ K) ρ σ -> forallb (ok K) ρ ->
  Forall2 (den Σ (K + j)) (List.rev (fresh K j) ++ ρ) (List.rev (rels j) ++ map (lift0 j) σ).
Proof.
move=> Hρ Hoρ; apply: Forall2_app; first exact: Forall2_rev (den_fresh Σ K j).
exact: den_lift_all.
Qed.

(* INTERFACE: to prove *)
Lemma sw_type_reentry_inst K ci ρ pt brs :
  cur_inst ρ <> None ->
  sw_typed Σ sl K ci ρ pt brs ->
  ~ wrong sl ρ pt /\
  (forall vt, eval_ok ρ pt vt ->
     (typed_at Σ sl K vt /\ ok K vt /\ fixok vt /\ swok vt) \/
     (exists n b, vt = Vclos ρ n b /\ clos_typed Σ sl K ρ n b)).
Proof using wfΣ Hmk HPT CB MB SR. Admitted.

Theorem sw_type_reentry K ci ρ pt brs :
  sw_typed Σ sl K ci ρ pt brs ->
  ~ wrong sl ρ pt /\
  (forall vt, eval_ok ρ pt vt ->
     (typed_at Σ sl K vt /\ ok K vt /\ fixok vt /\ swok vt) \/
     (exists n b, vt = Vclos ρ n b /\ clos_typed Σ sl K ρ n b)).
Proof.
case Hι: (cur_inst ρ) => [u|]; first by move=> Hsw; apply: sw_type_reentry_inst Hsw; rw Hι.
move=> [Hoρ [Hfρ [Hsρ [Hpt [Hbrs [Hkpt [Hkbrs [Ξ [ρ0 [ι [σ [p [tbrs [mib [oib [lt [ns [lbs [cs [bs [c
  [Eρ [HΞ [Hρ [Hi [Hnp [Hass [Hlt [Hns [Hlbs [Hlob [Ept [Ebrs [_ [Hwt Hsl]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
have Eι := cur_inst_slot_den _ _ _ _ ι Hρ; rw -Eρ Hι in Eι; subst ι.
move: Eρ; rw /= app_nil_r => Eρ; subst ρ0; rw inst_pred_None inst_brs_None in Hwt.
have [mdecl [idecl [ps [_ [[Hret] _]]]]] := sw_inv _ _ _ _ _ Hwt.
set Δ := inst_case_predicate_context _ in Hret.
have HslΔ : slots_ok Σ sl (Ξ ,,, Δ).
  by apply: slots_ok_app => //; exact: typed_ctx_closed Hret.
have HΔ : #|Δ| = #|pcontext p| by rw /Δ inst_case_predicate_context_length.
move: Hret; rw /= Nat.add_0_r => Hret.
have Hnl := ret_not_lam _ _ _ _ _ _ Hlt Hret.
have Hco : forallb codeok ρ by move: Hoρ; rw ok_split => /andP [].
case: (Nat.eq_dec #|pcontext p| 0) => Hj.
- have En : ns = [] by apply/length_zero_iff_nil; rw Hns.
  subst ns pt; rw /= in Hpt *.
  move: Hret; rw Hj => Hret.
  split.
  + apply: (not_wrong_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => K - S l) (Ξ ,,, Δ) ρ lt (preturn p) σ _ _
      Hlt _ Hret Hpt Hkpt Hco Hfρ).
      by apply: slots_Hsl_K HslΔ; rw app_context_length HΔ Hj HΞ.
    exact/Forall2_den_reindex.
  + move=> vt He; left.
    have He' := (eval_ok_eval (ccode Σ)).1 _ _ _ He.
    have [t' [Hr [Hd Hok]]] := eval_den Σ wfΣ Hcc Hmk HPT (Ξ ,,, Δ) K ρ lt vt (preturn p) σ He' Hlt Hρ Hoρ Hpt
      (wt_in_of _ _ _ (iswelltyped_x Hret)).
    split; last split => //; last split.
    * exists (Ξ ,,, Δ), t'; split; first by rw app_context_length HΔ Hj HΞ.
      do 2 (split => //); exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Hret) Hr).
    * exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hfρ Hkpt.
    * exact: (eval_ok_swok _ Hccons).1 _ _ _ He Hsρ Hkpt.
- have {}Ept : pt = Llam ns lt.
    rw Ept; apply: mkLlam_nonlam => // En; move: Hns; rw En /=; lia.
  subst pt.
  split; first by move=> Hw; inversion Hw.
  move=> vt He; right; have -> : vt = Vclos ρ #|ns| lt by inversion He.
  exists #|ns|, lt; split => //.
  split; first by rw Hns; lia.
  do 3 (split => //).
  have Hcl : closedL (#|ns| + #|ρ|) lt by move: Hpt => /=; rw Nat.add_comm.
  split => //.
  split; first exact: Hkpt.
  exists (Ξ ,,, Δ), ρ, None, (List.rev (rels #|ns|) ++ map (lift0 #|ns|) σ),
    (lift #|ns| (#|ns| + #|σ|) (preturn p)).
  split; first by rw /= app_nil_r.
  split; first by rw app_context_length HΔ HΞ -Hns; lia.
  split; first exact: env_under.
  split; first by apply: otr_lift Hlt; rw -(Forall2_length Hρ).
  split; first by left.
  have := subst_peel σ #|ns| 0 (preturn p); rw /= => ->.
  split; first by rw Hns; exact: iswelltyped_x Hret.
  by rw Hns -HΔ /app_context skipn_all_app.
Qed.

(* INTERFACE: to prove *)
Lemma sw_branch_reentry_inst K ci ρ pt brs tag ar :
  cur_inst ρ <> None ->
  sw_typed Σ sl K ci ρ pt brs -> In (tag, ar) (Conv.rtbl Σ ci) ->
  switch_safe sl ρ brs (branch_arg K tag ar) /\
  (0 < ar -> 0 < tag <= #|nonconstant_branches brs|) /\
  (forall w, run_switch_ok ρ brs (branch_arg K tag ar) w ->
     typed_at Σ sl (K + ar) w /\ ok (K + ar) w /\ fixok w /\ swok w).
Proof using wfΣ Hmk HPT CB MB SR. Admitted.

Theorem sw_branch_reentry K ci ρ pt brs tag ar :
  sw_typed Σ sl K ci ρ pt brs -> In (tag, ar) (Conv.rtbl Σ ci) ->
  switch_safe sl ρ brs (branch_arg K tag ar) /\
  (0 < ar -> 0 < tag <= #|nonconstant_branches brs|) /\
  (forall w, run_switch_ok ρ brs (branch_arg K tag ar) w ->
     typed_at Σ sl (K + ar) w /\ ok (K + ar) w /\ fixok w /\ swok w).
Proof.
case Hι: (cur_inst ρ) => [u|]; first by move=> Hsw; apply: sw_branch_reentry_inst Hsw; rw Hι.
move=> [Hoρ [Hfρ [Hsρ [Hpt [Hbrs [Hkpt [Hkbrs [Ξ [ρ0 [ι [σ [p [tbrs [mib [oib [lt [ns [lbs [cs [bs [c
  [Eρ [HΞ [Hρ [Hi [Hnp [Hass [Hlt [Hns [Hlbs [Hlob [Ept [Ebrs [_ [Hwt Hsl]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
have Eι := cur_inst_slot_den _ _ _ _ ι Hρ; rw -Eρ Hι in Eι; subst ι.
move: Eρ; rw /= app_nil_r => Eρ; subst ρ0; rw inst_pred_None inst_brs_None in Hwt.
rw /rtbl Hi => Hin; have [c' Hc'] := In_nth_error _ _ Hin.
move: Hc'; rw nth_error_mapi /cstr_arities nth_error_map.
case Ec: (nth_error (ind_ctors oib) c') => [cdecl|] //= [<- <-].
have [mdecl [idecl [ps [Hi' [_ Hbt]]]]] := sw_inv _ _ _ _ _ Hwt.
move: Hi'; rw Hi => -[? ?]; subst mdecl idecl.
have [br [Hbr [Hlen Hass']]] :=
  Forall2_nth_error_Some _ _ (lambda_of_branches_ctx _ _ _ _ _ Hlob) Ec.
have [lb [Hlb Elb]] := Forall2_nth_error_Some _ _ Hlbs Hbr.
set br' := map_branch_k (subst σ) id 0 br.
have [T HT] : welltyped_x Σ (Ξ ,,, inst_case_branch_context (map_predicate_k id (subst σ) 0 p) br')
    (subst σ (cstr_arity cdecl) (bbody br)).
  have := Hbt _ _ _ Ec (map_nth_error _ _ _ Hbr).
  by rw /br' /= Nat.add_0_r Hlen.
set Ξ' := Ξ ,,, _ in HT.
have HslΞ' : slots_ok Σ sl Ξ' by apply: slots_ok_app => //; exact: typed_ctx_closed HT.
have HΞ' : #|Ξ'| = K + (cstr_arity cdecl).
  by rw /Ξ' app_context_length inst_case_branch_context_length /br' /= Hlen HΞ Nat.add_comm.
have Hco : forallb codeok ρ by move: Hoρ; rw ok_split => /andP [].
have Hbrs' := Hbrs; move: Hbrs'; rw Ebrs => /andP [Hclc Hclb].
have Hkbrs' := Hkbrs; move: Hkbrs'; rw Ebrs /consts_brs => /andP [Hkc Hkb].
subst pt brs; rw /=.
split; last split; last first.
- move=> w Hrs.
  have Hrs' := run_switch_ok_run _ _ _ _ _ Hrs.
  have [t' [Hr [Hd Hok]]] := branch_side Σ wfΣ Hcc Hmk HPT Ξ' K ρ σ _ _ _ _ _ c' cdecl br w (CB _ _ _ Hi) Hlob Hlbs Ec Hbr
    Hrs' Hρ Hoρ Hbrs ltac:(by rw HΞ') ltac:(exact: wt_in_of _ _ _ (iswelltyped_x HT)).
  split; last split => //; last split.
  + exists Ξ', t'; split; first by rw HΞ'.
    do 2 (split => //); exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x HT) Hr).
  + by apply: run_switch_ok_fixok Hccons _ _ _ _ Hrs Hfρ Hkbrs _; exact: fixok_branch_arg.
  + by apply: run_switch_ok_swok Hccons _ _ _ _ Hrs Hsρ Hkbrs _; exact: swok_branch_arg.
- case: (Nat.eq_dec (cstr_arity cdecl) 0) => Ha; first lia.
  move=> _.
  have [br0 [lb0 [Hbr0 [_ [Hbs _]]]]] := branches_block _ _ _ _ _ _ _ Hlob Ec Ha.
  have Htag : 0 < ctor_tag (map cstr_arity (ind_ctors oib)) c'.
    by rw /ctor_tag (nth_map_arity _ _ _ Ec); case: Nat.eqb_spec => // ?; lia.
  split => //; move: Hbs => /nth_error_Some_length; lia.
- rw /branch_arg; case: (Nat.eqb_spec (cstr_arity cdecl) 0) => Ha.
  + have [br0 [lb0 [Hbr0 [Hlb0 [Hcs _]]]]] := branches_const _ _ _ _ _ _ _ Hlob Ec Ha.
    move: Hbr0 Hlb0; rw Hbr nth_error_map Hlb => -[?] /= -[?]; subst br0 lb0.
    rw ctor_tag_int_tag; last by rw length_map; exact: CB _ _ _ Hi.
    exists lb; split => //.
    have Hcl : closedL #|ρ| lb := All_nth_error _ _ _ _ _ (forallb_All _ _ Hclc) Hcs.
    have Hk : consts_ok (ccode Σ) lb := nth_error_forallb Hcs Hkc.
    move: HT; rw Ha => HT.
    apply: (not_wrong_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => K - S l) Ξ' ρ lb (bbody br) σ T _ Elb _ HT
      Hcl Hk Hco Hfρ).
      by apply: slots_Hsl_K HslΞ'; rw HΞ' Ha Nat.add_0_r.
    exact/Forall2_den_reindex.
  + have [br0 [lb0 [Hbr0 [Hlb0 [Hbs [_ Hlen0]]]]]] := branches_block _ _ _ _ _ _ _ Hlob Ec Ha.
    move: Hbr0 Hlb0; rw Hbr nth_error_map Hlb => -[?] /= -[?]; subst br0 lb0.
    have Htag : 0 < ctor_tag (map cstr_arity (ind_ctors oib)) c'.
      by rw /ctor_tag (nth_map_arity _ _ _ Ec); case: Nat.eqb_spec => // ?; lia.
    split => //.
    exists (List.rev (map decl_name (bcontext br))), lb.
    split => //.
    split; first by rw List.length_rev length_map length_fresh Hlen.
    have Hcl : closedL ((cstr_arity cdecl) + #|ρ|) lb.
      move: (All_nth_error _ _ _ _ _ (forallb_All _ _ Hclb) Hbs) => /=.
      by rw List.length_rev length_map Hlen Nat.add_comm.
    have HT' : Σ ;;; Ξ' |-x
        subst (List.rev (rels (cstr_arity cdecl)) ++ map (lift0 (cstr_arity cdecl)) σ) 0
        (lift (cstr_arity cdecl) ((cstr_arity cdecl) + #|σ|) (bbody br)) : T.
      by have := subst_peel σ (cstr_arity cdecl) 0 (bbody br); rw /= => ->.
    have Hk : consts_ok (ccode Σ) lb := nth_error_forallb Hbs Hkb.
    apply: (not_wrong_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => (K + (cstr_arity cdecl)) - S l) Ξ' _ lb
      _ _ T _ _ _ HT'); first exact: slots_Hsl_K HslΞ'.
    * by apply: otr_lift Elb; rw -(Forall2_length Hρ).
    * exact/Forall2_den_reindex/env_under.
    * by rw length_app List.length_rev length_fresh.
    * exact: Hk.
    * by rw forallb_rev_app codeok_fresh.
    * by rw forallb_rev_app fixok_fresh.
Qed.

(* INTERFACE: to prove *)
Lemma sw_typed_weaken_inst K j ci ρ pt brs :
  cur_inst ρ <> None -> sw_typed Σ sl K ci ρ pt brs -> sw_typed Σ sl (K + j) ci ρ pt brs.
Proof using wfΣ HPT MB. Admitted.

Lemma sw_typed_weaken K j ci ρ pt brs :
  sw_typed Σ sl K ci ρ pt brs -> sw_typed Σ sl (K + j) ci ρ pt brs.
Proof.
case Hι: (cur_inst ρ) => [u|]; first by move=> Hsw; apply: sw_typed_weaken_inst Hsw; rw Hι.
move=> [Hoρ [Hfρ [Hsρ [Hpt [Hbrs [Hkpt [Hkbrs [Ξ [ρ0 [ι [σ [p [tbrs [mib [oib [lt [ns [lbs [cs [bs [c
  [Eρ [HΞ [Hρ [Hi [Hnp [Hass [Hlt [Hns [Hlbs [Hlob [Ept [Ebrs [_ [[T HT] Hsl]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
have Eι := cur_inst_slot_den _ _ _ _ ι Hρ; rw -Eρ Hι in Eι; subst ι.
move: Eρ; rw /= app_nil_r => Eρ; subst ρ0; rw inst_pred_None inst_brs_None in HT.
have Hlen := Forall2_length Hρ.
subst pt brs.
split; first by apply: forallb_ok_mono Hoρ; lia.
do 6 (split => //).
have Hlbs' : Forall2 (fun br lb => otr Σ (bbody br) lb) (map_branches_k (lift j) id #|σ| tbrs) lbs.
{ have Hcl := lob_closed _ _ _ _ _ #|ρ| Hlob Hbrs.
  elim: Hlbs Hcl => {Hlob} [|br lb brs' lbs' Hbr _ IH] Hcl /=; first by constructor.
  inversion Hcl as [|? ? ? ? Hc Hcl']; subst; constructor; last exact: IH.
  by rw /=; apply: otr_lift Hbr; rw -Hlen Nat.add_comm. }
exists (Ξ ,,, sprop_ctx j), ρ, None, (map (lift0 j) σ), (map_predicate_k id (lift j) #|σ| p),
  (map_branches_k (lift j) id #|σ| tbrs), mib, oib, lt, ns, lbs, cs, bs, (lift0 j c).
split; first by rw /= app_nil_r.
split; first by rw app_context_length sprop_ctx_length HΞ; lia.
split; first exact: den_lift_all.
do 3 (split => //).
split.
  rw /=; apply: otr_lift Hlt.
  by move: (closedL_mkLlam_inv _ _ _ Hpt); rw Hns -Hlen Nat.add_comm.
do 2 (split => //).
split; first by rw lob_map_ctx.
do 2 (split => //).
split; first by left.
rw inst_pred_None inst_brs_None.
split; last by apply: slots_ok_app => //; exact: wf_local_x_closed (wf_local_x_sprop _ _ (typed_ctx_wf_local _ _ _ HT)).
exists (lift0 j T).
have := rmb_weakening MB Σ (wfΣ := wfΣ) Ξ (sprop_ctx j) _ _ HPT (wf_local_x_sprop _ _ (typed_ctx_wf_local _ _ _ HT)) HT.
by rw sprop_ctx_length lift_tCase lift_subst_pred lift_subst_brs.
Qed.

End Switch.

End PrimTable.
