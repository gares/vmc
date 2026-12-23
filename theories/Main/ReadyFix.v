(** * Re-entries into a typed block of fixpoints make progress

    The L3 conversion test (Refine/ConvL3.v) re-enters the machine on a
    block of fixpoints ([Vm.reduce_fix], [Vm.apply_whd]). For a block
    that is [fix_typed] (Main/ReadyDefs.v), these runs do not go wrong (L1
    progress, [Progress.not_wrong_ren_sl]) and their results are ready:
    - [fix_type_reentry]: the type of each function, typed by a sort in
      the context of the block ([inversion_Fix]); its value denotes a
      reduct of it ([Conv.eval_den]), hence is ready ([typed_vready]).
    - [fix_body_ready]: the body of each function closed over fresh
      variables for the functions of the block ([Conv.fix_bodies]) is a
      closure denoting the substituted body ([Conv.fix_body_den]), typed
      in the context of the block extended by [fix_context]. The fresh
      variables of the functions are new slots ([slots_fix]): their types
      are products ([Progress.fix_slots_prod]).
    - [fix_eta_reentry]: the block applied to one fresh variable (eta).
      It has fewer arguments than its recursive argument needs ([swok]),
      so its type reduces to a product ([Canonical.fix_partial_type_prod])
      and its application to [tRel 0] is typed under one more binder
      ([ReadyClos.app_rel0_typed]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICInversion PCUICSR PCUICConversion PCUICValidity PCUICGeneration.
From VMC.Compile Require Import Sim SimBack Progress.
From VMC.Lambda Require Import Syntax Translate Eval Otr Denote ConvLift Conv Canonical
  OptimizeCorrect Ctable CtableSound.
From VMC.Main Require Import ReadyDefs ReadySwitch ReadyClos.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** The slots of the bodies of a block of [n] functions compared at depth
    [K]: the slots [sl] and the fresh variables [K .. K + n - 1] of the
    functions of the block. *)
Definition slots_fix (sl : nat -> Prop) (K n : nat) : nat -> Prop :=
  fun m => sl m \/ (K <= m /\ m < K + n).

Section Fix.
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
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).

(** The code of a [fix_typed] block names only constants that evaluate. *)
Lemma fix_typed_consts K ρ defs i args :
  fix_typed Σ sl K ρ defs i args -> consts_defs (ccode Σ) defs.
Proof. by move=> [_ [_]]; rw swok_vfix => /andP [_]. Qed.

(** What [fix_typed] gives: the denotation and typing of the block. *)
Lemma fix_typed_inv K ρ defs i args :
  cur_inst ρ = None ->
  fix_typed Σ sl K ρ defs i args ->
  exists Ξ σ mfix ts, #|Ξ| = K /\ Forall2 (den Σ K) ρ σ /\ otr_defs Σ mfix defs /\
    Forall2 (den Σ K) args ts /\ den Σ K (Vfix ρ defs i args) (mkApps (tFix (msub σ mfix) i) ts) /\
    welltyped_x Σ Ξ (mkApps (tFix (msub σ mfix) i) ts) /\
    slots_ok Σ sl Ξ /\ forallb (ok K) ρ /\ closed_defs #|ρ| defs /\ forallb (ok K) args /\
    forallb swok ρ /\ forallb swok args.
Proof.
move=> Hni [[Ξ [t [HK [Hd [HT Hsl]]]]] [Ho]]; rw swok_vfix => /andP [/andP [/andP [Hsρ Hsa] _] _].
move: Hd; rw /den /reindex /= => Hd.
inversion Hd as [| | | | |? σ mfix ? ? ? ts Hρ Hdefs Hargs| | | | | | | | |]; subst.
2: by exfalso; match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ => move: (f_equal cur_inst E) end;
    rw cur_inst_ren cur_inst_snoc Hni.
move: Ho; rw ok_Vfix => /andP [/andP [Hoρ Hcd] Hoa].
exists Ξ, σ, mfix, ts.
split => //; split; first exact: (Forall2_den_reindex Σ _ ρ σ).2.
split => //; split; first exact: (Forall2_den_reindex Σ _ args ts).2.
by do 8 (split => //).
Qed.

(* INTERFACE: to prove *)
Lemma fix_type_reentry_inst K ρ defs i args j d :
  cur_inst ρ <> None ->
  fix_typed Σ sl K ρ defs i args -> nth_error defs j = Some d ->
  ~ wrong sl ρ (lf_type d) /\ (forall vt, eval_ok ρ (lf_type d) vt -> vready Σ sl K vt).
Proof using wfΣ Hmk HPT MB SR. Admitted.

Theorem fix_type_reentry K ρ defs i args j d :
  fix_typed Σ sl K ρ defs i args -> nth_error defs j = Some d ->
  ~ wrong sl ρ (lf_type d) /\ (forall vt, eval_ok ρ (lf_type d) vt -> vready Σ sl K vt).
Proof.
case Hni: (cur_inst ρ) => [u0|]; first by apply: (fix_type_reentry_inst K ρ defs i args j d); rw Hni.
move=> Hft Hj.
have [Ξ [σ [mfix [ts [HK [Hρ [Hdefs [Hargs [_ [HT [Hsl [Hoρ [Hcd [Hoa [Hsρ Hsa]]]]]]]]]]]]]]] :=
  fix_typed_inv _ _ _ _ _ Hni Hft.
have [[T' HF] _] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ HT.
have [_ [_ _ Hty _ _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
have [dd [Hdd [_ [Hot _]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hj Hdefs.
have Hn : nth_error (msub σ mfix) j = Some (map_def (subst σ 0) (subst σ (#|mfix| + 0)) dd)
  by rw /msub nth_error_map Hdd.
have [_ [s [Hs _]]] := isTypeRel_x_isType_x Σ _ _ _ (All_nth_error _ _ _ _ _ Hty Hn).
rw /= in Hs.
have [Hcl _] := closed_defs_nth _ _ _ _ Hcd Hj.
have Hco : forallb codeok ρ by move: Hoρ; rw ok_split => /andP [].
have Hfρ : forallb fixok ρ := forallb_swok_fixok _ _ Hsρ.
have Hkty : consts_ok (ccode Σ) (lf_type d).
  by move: (nth_error_forallb Hj (fix_typed_consts _ _ _ _ _ Hft)); case: d {Hj Hot Hcl} => r ty bd
    /= /andP [].
split.
- apply: (not_wrong_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => K - S l) Ξ ρ (lf_type d) (dtype dd) σ _ _
    Hot _ Hs Hcl Hkty Hco Hfρ).
    exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ K HK Hsl).
  exact/Forall2_den_reindex.
- move=> vt He.
  have [t' [Hr [Hd Hok]]] := eval_den Σ wfΣ Hcc Hmk HPT Ξ K ρ _ vt _ σ ((eval_ok_eval (ccode Σ)).1 _ _ _ He) Hot Hρ Hoρ Hcl
    (wt_in_of _ _ _ (iswelltyped_x Hs)).
  apply: typed_vready => //.
  + exists Ξ, t'; do 2 (split => //); split => //.
    exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Hs) Hr).
  + exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hfρ Hkty.
  + exact: (eval_ok_swok _ Hccons).1 _ _ _ He Hsρ Hkty.
Qed.

(* INTERFACE: to prove *)
Lemma fix_body_ready_inst K ρ defs i args j d ids b :
  cur_inst ρ <> None ->
  fix_typed Σ sl K ρ defs i args -> nth_error defs j = Some d ->
  decompose_Llam (lf_body d) = (ids, b) -> 0 < #|ids| ->
  vready Σ (slots_fix sl K #|defs|) (K + #|defs|) (Vclos (List.rev (fresh K #|defs|) ++ ρ) #|ids| b).
Proof using wfΣ HPT MB SR. Admitted.

Theorem fix_body_ready K ρ defs i args j d ids b :
  fix_typed Σ sl K ρ defs i args -> nth_error defs j = Some d ->
  decompose_Llam (lf_body d) = (ids, b) -> 0 < #|ids| ->
  vready Σ (slots_fix sl K #|defs|) (K + #|defs|) (Vclos (List.rev (fresh K #|defs|) ++ ρ) #|ids| b).
Proof.
case Hni: (cur_inst ρ) => [u0|]; first by apply: (fix_body_ready_inst K ρ defs i args j d ids b); rw Hni.
move=> Hft Hj Hdec Hpos.
have [Ξ [σ [mfix [ts [HK [Hρ [Hdefs [Hargs [_ [HT [Hsl [Hoρ [Hcd [Hoa [Hsρ Hsa]]]]]]]]]]]]]]] :=
  fix_typed_inv _ _ _ _ _ Hni Hft.
set n := #|defs|.
have Hm : #|mfix| = n := Forall2_length Hdefs.
have [[T' HF] _] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ HT.
have [_ [_ _ _ Hbodies _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
have [dd [Hdd [_ [_ Hob]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hj Hdefs.
have Hn : nth_error (msub σ mfix) j = Some (map_def (subst σ 0) (subst σ (#|mfix| + 0)) dd)
  by rw /msub nth_error_map Hdd.
have Hb := (All_nth_error _ _ _ _ _ Hbodies Hn).1; rw /= Nat.add_0_r Hm in Hb.
set Ξ' := Ξ ,,, fix_context (msub σ mfix) in Hb.
have HΞ' : #|Ξ'| = K + n by rw /Ξ' app_context_length fix_context_length length_msub Hm HK; lia.
have [_ Hclb] := closed_defs_nth _ _ _ _ Hcd Hj.
have [Hden Hok] := fix_body_den Σ K n ρ σ _ _ ids b Hρ Hoρ Hclb Hob Hdec Hpos.
have Hsw : swok (Vclos (List.rev (fresh K n) ++ ρ) #|ids| b).
  rw swok_clos forallb_rev_app swok_fresh Hsρ /=.
  exact: consts_body _ _ _ _ _ _ (fix_typed_consts _ _ _ _ _ Hft) Hj Hdec.
apply: typed_vready => //.
- exists Ξ', (subst σ n (dbody dd)); split => //; split => //; split; first exact: iswelltyped_x Hb.
  move=> m [Hsm|[Hm1 Hm2]].
  + exact: (slots_ok_app Σ wfΣ HPT (MB := MB) sl Ξ _ (typed_ctx_closed Σ wfΣ HPT (MB := MB) _ _ _ Hb) Hsl m Hsm).
  + rw HΞ'; split; first lia.
    rw /Ξ'; apply: (fix_slots_prod (MB := MB) Σ _ _ _ _ _ wfΣ HPT HF); rw length_msub Hm; lia.
- exact: swok_fixok.
Qed.

(* INTERFACE: to prove *)
Lemma fix_eta_reentry_inst K ρ defs i args :
  cur_inst ρ <> None ->
  fix_typed Σ sl K ρ defs i args ->
  ~ wrong_apply sl (Vfix ρ defs i args) [fresh_var K] /\
  (forall w, apply_ok (Vfix ρ defs i args) [fresh_var K] w -> vready Σ sl (S K) w).
Proof using wfΣ Hmk HPT MB SR. Admitted.

Theorem fix_eta_reentry K ρ defs i args :
  fix_typed Σ sl K ρ defs i args ->
  ~ wrong_apply sl (Vfix ρ defs i args) [fresh_var K] /\
  (forall w, apply_ok (Vfix ρ defs i args) [fresh_var K] w -> vready Σ sl (S K) w).
Proof.
case Hni: (cur_inst ρ) => [u0|]; first by apply: (fix_eta_reentry_inst K ρ defs i args); rw Hni.
move=> Hft; have [_ [Hof Hsf]] := Hft.
have [Ξ [σ [mfix [ts [HK [Hρ [Hdefs [Hargs [Hdf [[T HT] [Hsl [Hoρ [Hcd [Hoa [Hsρ Hsa]]]]]]]]]]]]]]] :=
  fix_typed_inv _ _ _ _ _ Hni Hft.
(* the block has fewer arguments than its recursive argument needs *)
have [[T' HF] _] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ (iswelltyped_x HT).
have [decl [_ Hi _ _ _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
move: Hi; rw /msub nth_error_map; case Edd: (nth_error mfix i) => [dd|] //= [Edecl]; subst decl.
have [ld [Eld [Hr _]]] := Forall2_nth_error_Some _ _ Hdefs Edd.
have Hle : #|ts| <= rarg dd.
  move: Hsf; rw swok_vfix => /andP [/andP [_]]; rw Eld Hr -(Forall2_length Hargs).
  by move/Nat.leb_le.
have Hn : nth_error (msub σ mfix) i = Some (map_def (subst σ 0) (subst σ (#|mfix| + 0)) dd)
  by rw /msub nth_error_map Edd.
have [na [A [B [Hred]]]] := fix_partial_type_prod Σ wfΣ (prim_env HPT) Ξ _ i _ ts T Hn Hle HT.
have Happ := app_rel0_typed Σ wfΣ HPT (MB := MB) _ _ _ _ _ (type_reduction_x (MB := MB) (SR := SR) (wfΣ := wfΣ) Σ _ _ _ _ HPT HT Hred).
set Ξ' := Ξ ,, vass na A in Happ.
have HΞ' : #|Ξ'| = S K by rw /Ξ' /= HK.
have Hsl' : slots_ok Σ sl Ξ' := slots_ok_app Σ wfΣ HPT (MB := MB) sl Ξ [vass na A] (typed_ctx_closed Σ wfΣ HPT (MB := MB) _ _ _ Happ) Hsl.
(* the denotations at depth [S K] *)
have /andP [Hcf Hlf] := Hof.
have Hdf' : den Σ (S K) (Vfix ρ defs i args) (lift0 1 (mkApps (tFix (msub σ mfix) i) ts)).
  by have := den_lift Σ K 1 _ _ Hdf Hcf Hlf; rw Nat.add_1_r.
have Hdv : Forall2 (den Σ (S K)) [fresh_var K] [tRel 0].
  by have := den_fresh Σ K 1; rw Nat.add_1_r.
have Hff : fixok (Vfix ρ defs i args) := swok_fixok _ _ Hsf.
split.
- apply: (not_wrong_apply_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => S K - S l) Ξ' _ _ _ [tRel 0] _ Hdf'
    ((Forall2_den_reindex Σ _ _ _).1 Hdv) (iswelltyped_x Happ)) => //.
  exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ' (S K) HΞ' Hsl').
- move=> w Hw.
  have Hovs : forallb (ok (S K)) [fresh_var K] by have := ok_fresh (S K) K 1 ltac:(lia).
  have [t' [Hr' [Hd' Hok']]] := apply_den Σ wfΣ Hcc Hmk HPT Ξ' (S K) _ _ w _ [tRel 0]
    ((eval_ok_eval (ccode Σ)).2.2 _ _ _ Hw) Hdf' Hdv (ok_mono K (S K) _ ltac:(lia) Hof) Hovs
    (wt_in_of _ _ _ (iswelltyped_x Happ)).
  apply: typed_vready => //.
  + exists Ξ', t'; do 2 (split => //); split => //.
    exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Happ) Hr').
  + exact: (eval_ok_fixok _ Hccons).2.2 _ _ _ Hw Hff erefl.
  + exact: (eval_ok_swok _ Hccons).2.2 _ _ _ Hw Hsf erefl.
Qed.

End Fix.

End PrimTable.
