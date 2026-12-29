(** * The L3 conversion test refines [conv_val_m] on typed values

    [ConvL3Sound.conv3_refines] assumes [conv_ready] of the two values:
    every re-entry of the comparison has an L1 run, recursively. Here that
    hypothesis is replaced by [vready] (Main/ReadyDefs.v), which follows
    from typing ([ReadyClos.typed_vready]): each re-entry of the L3
    derivation is an L3 run that reached [final], so its L1 run exists
    as soon as L1 does not go wrong there (Main/ConvL3Back.v), and typing
    gives that (Main/ReadyClos.v for closures, Main/ReadySwitch.v for
    stuck matches); the results are typed again, hence [vready].

    The fragment the model reads, which [conv_ready] also asserted, is
    obtained as follows: stuck matches and stuck fixpoints are stuck on
    accumulators that are not function slots ([vready], from [swok] and
    typing; [aready_scrut]).

    Fixpoints ([cw3_fix], [cw3_fix_app], [cs3_fix], [conv_fix3]): the
    blocks the two words point into are read as the L1 blocks
    (ConvL3Fix.read_fix_reads: the same function, the recursive arguments
    of [check_fix] are [lf_rarg], the number of types is the number of
    functions); each type run is an L1 evaluation of the type in the
    environment of the block (ConvL3Fix.fix_type_run, progress from
    typing: ReadyFix.fix_type_reentry); the bodies of [mk_fix_body3] read
    as [Conv.fix_bodies] with the slots [k .. k + n - 1] added
    ([ReadyFix.slots_fix], ConvL3Fix.fix_bodies_read; a body of arity 0
    has arity 0 in the model too, which [decompose_vfun2] rejects) and are
    ready ([ReadyFix.fix_body_ready]); eta on a fixpoint applies it to a
    fresh variable ([ReadyFix.fix_eta_reentry]). The comparison of the
    bodies is at the slots of the path ([sl] in the motives).

    [conv3_refines_typed] is [conv3_refines] with [vready] in place of
    [conv_ready]. The proof follows [conv3_refines_all] node by node. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICWeakeningTyp PCUICGeneration.
From VMC.Machine Require Values Machine PrimInt.
From VMC.Machine Require Import Opcodes.
From VMC.Compile Require SimEmit.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack Progress.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvM ConvL3Read ConvL3Code ConvL3Whd
  ConvL3Reentry ConvL3Sound ReadyDefs ReadyClos ReadySwitch ConvL3Back ReadyFix ConvL3Fix.
From VMC.Lambda   Require Import Syntax Eval ConvLift Conv Denote OtrInst OptimizeCorrect Ctable CtableSound.
From MetaRocq.PCUIC Require PCUICAstUtils PCUICInversion PCUICSR PCUICConversion PCUICValidity.
From VMC.Lambda Require Otr LiftL ClosProd Translate.
From VMC.Main Require VrelMono.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From stdpp Require fin_maps.
From VMC.Util Require StdppLists.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Readiness is kept under more fresh variables *)

Scheme vready_mut := Induction for vready Sort Prop
  with aready_mut := Induction for aready Sort Prop.

Section Weaken.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context {UB : univs_bounded Σ}.
Context (HPT : prim_table_wf Σ) {MB : rew_meta prim_rules}.
Variable (sl : nat -> Prop).

Lemma typed_at_weaken K j v : typed_at Σ sl K v -> ok K v -> typed_at Σ sl (K + j) v.
Proof.
move=> [Ξ [t [HK [Hd [[T HT] Hsl]]]]] Ho.
have Hw : wf_local_x Σ (Ξ ,,, sprop_ctx j).
  apply: (wf_local_x_sprop Σ); exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HT).
exists (Ξ ,,, sprop_ctx j), (lift j 0 t).
split; first by rw app_context_length sprop_ctx_length HK; lia.
split; first by have := den_liftk Σ K 0 j v t; rw !Nat.add_0_r; apply.
split; last exact: (slots_ok_app Σ wfΣ HPT (MB := MB) sl _ _ (wf_local_x_closed Σ wfΣ HPT (MB := MB) _ Hw) Hsl).
exists (lift0 j T).
by have := rmb_weakening MB Σ (wfΣ := wfΣ) Ξ (sprop_ctx j) _ _ HPT Hw HT; rw sprop_ctx_length.
Qed.

Lemma fix_typed_weaken K j ρ defs i args :
  fix_typed Σ sl K ρ defs i args -> fix_typed Σ sl (K + j) ρ defs i args.
Proof.
move=> [Ht [Ho Hs]]; split; first exact: typed_at_weaken.
split => //; move: Ho; rw /ok => /andP [-> Hl].
exact: (levels_lt_mono_all K (K + j) ltac:(lia)).1 _ Hl.
Qed.

Lemma cofix_typed_weaken K j ρ defs i args :
  cofix_typed Σ sl K ρ defs i args -> cofix_typed Σ sl (K + j) ρ defs i args.
Proof.
move=> [Ht [Ho Hs]]; split; first exact: typed_at_weaken.
split => //; move: Ho; rw /ok => /andP [-> Hl].
exact: (levels_lt_mono_all K (K + j) ltac:(lia)).1 _ Hl.
Qed.

Lemma vready_weaken_all K j :
  (forall v, vready Σ sl K v -> vready Σ sl (K + j) v) /\
  (forall a, aready Σ sl K a -> aready Σ sl (K + j) a).
Proof.
have H := vready_mut _ _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
have H' := aready_mut _ _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
split; [apply: H|apply: H'].
all: try (by move=> ρ n b Hc; constructor; exact: clos_typed_weaken Hc).
all: try (by move=> *; constructor).
all: try (by move=> tag vs _ IH; constructor).
all: try (by move=> a args _ IHa _ IH; constructor).
all: try (by move=> ρ defs i args Hf _ IH; constructor => //; exact: fix_typed_weaken).
all: try (by move=> ρ defs i args Hf _ IH; constructor => //; exact: cofix_typed_weaken).
all: try (by move=> a0 args0 ρ defs i args _ IH Hns Hf _ IHa; constructor => //; exact: fix_typed_weaken).
all: by move=> a args ci ρ pt brs _ IH Hns Hs; constructor => //; exact: sw_typed_weaken Hs.
Qed.

Lemma vready_weaken K j v : vready Σ sl K v -> vready Σ sl (K + j) v.
Proof. exact: (vready_weaken_all K j).1. Qed.

Lemma vready_fresh K k : vready Σ sl K (fresh_var k).
Proof. by constructor => //; constructor. Qed.

End Weaken.

(** ** Re-entries into a typed block of cofixpoints make progress

    As ReadyFix.v for fixpoints: [Vm.reduce_cofix] runs the types of a
    [cofix_typed] block, which do not go wrong and whose values are ready
    ([cofix_type_reentry], [inversion_CoFix]); and the bodies as
    [mk_cofix_body] gives them, in the environment of the fresh variables
    [K .. K + n - 1] of the cofixpoints ([Conv.cofix_body_val]): the body
    of a cofixpoint is code for the eta-expansion of the body of the term
    along its type ([Otr.cofix_body_code], [OtrInst.cofix_body_code_eta]),
    typed in the context of the block extended by [fix_context]; a body
    without parameters does not go wrong there, and the closure or value
    is ready at [K + n] ([cofix_body_reentry]). *)

Section CofixReady.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variable (sl : nat -> Prop).
Let Hcc := ccode_soundness Σ wfΣ.
Let Hccons := ccode_consts Σ wfΣ HPT.
#[local] Abbreviation fixok := (fixok (ccode Σ)).
#[local] Abbreviation swok := (swok (ccode Σ)).
#[local] Abbreviation eval_ok := (eval_ok (ccode Σ)).
#[local] Abbreviation wrong := (SimBack.wrong (ccode Σ)).

Lemma cofix_typed_consts K ρ defs i args :
  cofix_typed Σ sl K ρ defs i args ->
  forallb (fun '(ty, bd) => consts_ok (ccode Σ) ty && consts_ok (ccode Σ) bd) defs.
Proof. by move=> [_ [_]] /= /andP [_]. Qed.

(** What [cofix_typed] gives: the denotation and typing of the block,
    built in the instance [ι]. *)
Lemma cofix_typed_inv K ρ defs i args :
  cofix_typed Σ sl K ρ defs i args ->
  exists Ξ σ ι mfix ts, #|Ξ| = K /\ ienv Σ K ρ σ ι /\ iclosed ι #|σ| (tCoFix mfix i) /\
    Otr.otr_cofix_defs Σ mfix defs /\
    welltyped_x Σ Ξ (mkApps (tCoFix (msub σ (inst_mfix ι mfix)) i) ts) /\
    slots_ok Σ sl Ξ /\ forallb (ok K) ρ /\ LiftL.closed_cofix_defs #|ρ| defs /\ forallb swok ρ.
Proof.
move=> [[Ξ [t [HK [Hd [HT Hsl]]]]] [Ho Hsw]].
have [σ [ι [mfix [ts [Hρ [Hic [Hdefs [_ E]]]]]]]] := den_Vcofix_inv Σ _ _ _ _ _ _ Hd; subst t.
move: Ho; rw ok_Vcofix => /andP [/andP [Hoρ Hcd] _].
move: Hsw => /= /andP [/andP [/andP [Hsρ _] _] _].
by exists Ξ, σ, ι, mfix, ts; do 8 (split => //).
Qed.

Theorem cofix_type_reentry K ρ defs i args j ty bd :
  cofix_typed Σ sl K ρ defs i args -> nth_error defs j = Some (ty, bd) ->
  ~ wrong sl ρ ty /\ (forall vt, eval_ok ρ ty vt -> vready Σ sl K vt).
Proof.
move=> Hct Hj.
have [Ξ [σ [ι [mfix [ts [HK [Hρ [Hic [Hdefs [HT [Hsl [Hoρ [Hcd Hsρ]]]]]]]]]]]]] := cofix_typed_inv _ _ _ _ _ Hct.
have [[T' HF] _] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ HT.
have [decl [_ _ Hty _ _ _]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
have [dd [Hdd [Hot _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hj Hdefs.
have [d' [Hn [Edt _]]] := nth_error_msub_inst_mfix σ ι mfix j dd Hdd.
have [_ [s [Hs _]]] := isTypeRel_x_isType_x Σ _ _ _ (All_nth_error _ _ _ _ _ Hty Hn).
rw /= Edt in Hs; rw /= in Hot.
have /andP [Hict _] := iclosed_cofix_nth _ _ _ _ _ _ Hic Hdd.
have [Hcl _] := LiftL.closed_cofix_defs_nth _ _ _ _ Hcd Hj; rw /= in Hcl.
have Hco : forallb codeok ρ by move: Hoρ; rw ok_split => /andP [].
have Hfρ : forallb fixok ρ := forallb_swok_fixok _ _ Hsρ.
have Hkty : consts_ok (ccode Σ) ty.
  by move: (nth_error_forallb Hj (cofix_typed_consts _ _ _ _ _ Hct)) => /andP [].
split; first exact: (not_wrong_inst_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => K - S l) Ξ ρ ty ι (dtype dd) σ _
  (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ K HK Hsl) (slots_Hslp_K Σ wfΣ HPT (MB := MB) sl Ξ K HK Hsl) Hot (ienv_inst_env _ _ _ _ _ Hρ) (iclosed_closedn _ _ _ Hict)
  Hs Hcl Hkty Hco Hfρ).
move=> vt He.
have [t' [Hr [Hd Hok]]] := eval_den_inst Σ wfΣ Hcc Hmk HPT Ξ K ρ _ vt _ σ ι
  ((eval_ok_eval (ccode Σ)).1 _ _ _ He) Hot Hρ Hoρ Hcl Hict (wt_in_of _ _ _ (iswelltyped_x Hs)).
apply: typed_vready => //.
+ exists Ξ, t'; do 2 (split => //); split => //.
  exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Hs) Hr).
+ exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hfρ Hkty.
+ exact: (eval_ok_swok _ Hccons).1 _ _ _ He Hsρ Hkty.
Qed.

(** The bodies: a body without parameters does not go wrong in the
    environment of the fresh variables of the block, and the body as
    [mk_cofix_body] gives it ([ConvM.cofix_body_ok]) is ready at
    [K + #|defs|]. *)
Theorem cofix_body_reentry K ρ defs i args j ty bd :
  cofix_typed Σ sl K ρ defs i args -> nth_error defs j = Some (ty, bd) ->
  (forall b, decompose_Llam bd = ([], b) -> ~ wrong sl (List.rev (fresh K #|defs|) ++ ρ) b) /\
  (forall vb, cofix_body_ok Σ (List.rev (fresh K #|defs|) ++ ρ) (ty, bd) vb ->
     vready Σ sl (K + #|defs|) vb).
Proof.
move=> Hct Hj.
have [Ξ [σ [ι [mfix [ts [HK [Hρ [Hic [Hdefs [HT [Hsl [Hoρ [Hcd Hsρ]]]]]]]]]]]]] := cofix_typed_inv _ _ _ _ _ Hct.
set n := #|defs|.
have Hm : #|mfix| = n := Forall2_length Hdefs.
have [[T' HF] _] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ HT.
have [decl [_ _ _ Hbodies _ _]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
have [dd [Hdd [_ [Hcode Hrok]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hj Hdefs.
rw /= in Hcode.
have [d' [Hn [Edt Edb]]] := nth_error_msub_inst_mfix σ ι mfix j dd Hdd.
have Hb := (All_nth_error _ _ _ _ _ Hbodies Hn).1.
rw /= Edt Edb fix_context_length length_msub length_inst_mfix Hm in Hb.
set Ξ' := Ξ ,,, fix_context (msub σ (inst_mfix ι mfix)) in Hb.
have HΞ' : #|Ξ'| = K + n.
  by rw /Ξ' app_context_length fix_context_length length_msub length_inst_mfix Hm HK; lia.
pose proof (typed_ctx_closed Σ wfΣ HPT (MB := MB) _ _ _ Hb) as Hwl.
have Hsl' : slots_ok Σ sl Ξ' := slots_ok_app Σ wfΣ HPT (MB := MB) sl Ξ _ Hwl Hsl.
have [_ Hclb] := LiftL.closed_cofix_defs_nth _ _ _ _ Hcd Hj; rw /= in Hclb.
have /andP [Hict Hicb] := iclosed_cofix_nth _ _ _ _ _ _ Hic Hdd; rw Hm in Hicb.
have Hkbd : consts_ok (ccode Σ) bd.
  by move: (nth_error_forallb Hj (cofix_typed_consts _ _ _ _ _ Hct)) => /andP [].
(* the environment of the bodies, at depth [K + n] *)
set ρ' := List.rev (fresh K n) ++ ρ.
set σ' := List.rev (ConvEta.rels n) ++ map (lift0 n) σ.
have Hρ' : ienv Σ (K + n) ρ' σ' ι := ienv_fresh Σ K n ρ σ ι Hρ Hoρ.
have Hlσ' : #|σ'| = n + #|σ| by rw /σ' length_app List.length_rev ConvEta.length_rels length_map.
have Hoρ' : forallb (ok (K + n)) ρ'.
  rw /ρ' forallb_app forallb_rev ok_fresh //.
  by apply: forallb_ok_mono Hoρ; lia.
have Hsρ' : forallb swok ρ' by rw /ρ' forallb_rev_app swok_fresh Hsρ.
split.
- (* a body without parameters: the body of the term, at the variables of the block *)
  move=> b Hdec.
  have [_ Hob] := cofix_body_code_decompose _ _ _ _ Hcode Hdec.
  rw /= lift0_id in Hob.
  have Hcb := closedL_decompose _ _ _ _ Hclb Hdec; rw /= Nat.add_0_r in Hcb.
  have Es : Otr.otr Σ (lift n (n + #|σ|) (dbody dd)) b.
    by apply: (otr_lift_ienv Σ K ρ σ ι n n _ _ Hρ _ Hob Hicb); rw Nat.add_comm.
  have Hty' : @typing_x prim_rules _ Σ Ξ' (subst σ' 0 (inst_term ι (lift n (0 + n + #|σ|) (dbody dd))))
      (lift0 n (subst σ 0 (inst_term ι (dtype dd)))).
    by rw inst_term_lift /σ' subst_peel.
  apply: (not_wrong_inst_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => (K + n) - S l) Ξ' ρ' b ι _ σ' _
    (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ' (K + n) HΞ' Hsl')
    (slots_Hslp_K Σ wfΣ HPT (MB := MB) sl Ξ' (K + n) HΞ' Hsl') Es (ienv_inst_env _ _ _ _ _ Hρ') _ Hty').
  + by apply: iclosed_closedn; rw Hlσ'; apply: iclosed_lift.
  + by rw /ρ' length_app List.length_rev length_fresh; move: Hcb; rw Nat.add_comm.
  + exact: consts_decompose Hkbd Hdec.
  + by move: Hoρ'; rw ok_split => /andP [].
  + exact: forallb_swok_fixok.
- (* the closure or the value: the eta-expansion of the body along its type *)
  move=> vb Hvb.
  have /andP [Hpi _] := Hrok.
  have Hot : Otr.otr Σ (Translate.eta_prod (lift0 n (dtype dd)) (dbody dd)) bd.
    by apply: cofix_body_code_eta Hcode; rw Translate.prod_arity_lift.
  have Hty' : @typing_x prim_rules _ Σ Ξ'
      (subst σ n (inst_term ι (Translate.eta_prod (lift0 n (dtype dd)) (dbody dd))))
      (lift0 n (subst σ 0 (inst_term ι (dtype dd)))).
    rw inst_term_eta_prod inst_term_lift eta_prod_subst ?prod_ind_inst_term //.
    exact: (VmInv.eta_prod_typing Σ wfΣ HPT).
  have Hice : iclosed ι (n + #|σ|) (Translate.eta_prod (lift0 n (dtype dd)) (dbody dd)).
    move: Hict Hicb; case: (ι) => //= _ Hct' Hcb'; apply: Translate.closedn_eta_prod => //.
    by rw Nat.add_comm; exact: PCUICClosed.closedn_lift.
  have [c [Hr [Hd Hok]]] := cofix_body_den_gen Σ wfΣ Hcc Hmk HPT Ξ' K n ρ σ ι _ (ty, bd) vb HΞ' Hρ Hoρ
    Hclb Hot Hice (cofix_body_of_ok Σ _ _ _ Hvb) (wt_in_of _ _ _ (iswelltyped_x Hty')).
  have Hsw : swok vb.
  { inversion Hvb as [ty' bd' ids b Hdec Hne|ty' bd' b v Hdec He]; subst.
    + by rw swok_clos Hsρ' /=; exact: (consts_decompose _ _ _ _ Hkbd Hdec).
    + exact: (eval_ok_swok _ Hccons).1 _ _ _ He Hsρ' (consts_decompose _ _ _ _ Hkbd Hdec). }
  apply: typed_vready => //.
  + exists Ξ', c; split => //; split => //; split => //.
    exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Hty') Hr).
  + exact: swok_fixok.
Qed.

End CofixReady.


(** ** The stack of an accumulator, and head normal forms *)

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
Variables (ge : glob_env) (D : odec) (sl : nat -> Prop).

Definition zip_vready (k : nat) (z : zipper) : Prop :=
  match z with
  | Zapp vs => forall v, In v vs -> vready Σ sl k v
  | Zswitch ci ρ pt brs => sw_typed Σ sl k ci ρ pt brs
  | Zfix ρ defs i args => fix_typed Σ sl k ρ defs i args /\ forall v, In v args -> vready Σ sl k v
  | Zproj _ => True
  end.

Lemma vready_accu_inv k a args :
  vready Σ sl k (Vaccu a args) -> aready Σ sl k a /\ forall v, In v args -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

Lemma aready_switch_inv k a args ci ρ pt brs :
  aready Σ sl k (Aswitch (Vaccu a args) ci ρ pt brs) ->
  vready Σ sl k (Vaccu a args) /\ ~ slot sl (Vaccu a args) /\ sw_typed Σ sl k ci ρ pt brs.
Proof. by move=> H; inversion H. Qed.

Lemma aready_fix_inv k a args0 ρ defs i args : aready Σ sl k (Afix (Vaccu a args0) ρ defs i args) ->
  vready Σ sl k (Vaccu a args0) /\ ~ slot sl (Vaccu a args0) /\ fix_typed Σ sl k ρ defs i args /\
  forall v, In v args -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

Lemma aready_proj_inv k a args n : aready Σ sl k (Aproj n (Vaccu a args)) ->
  vready Σ sl k (Vaccu a args) /\ ~ slot sl (Vaccu a args).
Proof. by move=> H; inversion H. Qed.

Lemma accu_vready_gen k : forall a args stk,
  vready Σ sl k (Vaccu a args) -> Forall (zip_vready k) stk ->
  Forall (zip_vready k) (whd_accu a args stk).2.
Proof.
fix IH 1 => a args stk Hr Hs.
have [Ha Hargs] := vready_accu_inv _ _ _ Hr.
have Hs' : Forall (zip_vready k) (match args with [] => stk | _ :: _ => Zapp args :: stk end).
  by case: (args) Hargs => [|v args'] Hargs //; constructor.
clear Hr Hargs; case: a Ha Hs' => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs|n acc|kn] Ha Hs' //=.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  have [Hr' [_ Hsw]] := aready_switch_inv _ _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
- move: Hs'; case: (match args with [] => stk | _ :: _ => Zapp args :: stk end)
    => [|[[|[] args0]|? ? ? ?|? ? ? ?|?] stk0] //= Hs'.
  move=> H; inversion H as [|? ? Hz Hst]; subst.
  clear H; case: stk0 Hz => [|v vs] Hz //=; constructor => // w Hw; apply: Hz; by right.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  have [Hr' [_ [Hft Hfa]]] := aready_fix_inv _ _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  have [Hr' _] := aready_proj_inv _ _ _ _ Ha.
  by apply: IH => //; constructor.
Qed.

Lemma accu_vready k a args lh lstk :
  vready Σ sl k (Vaccu a args) -> whd_accu a args [] = (lh, lstk) -> Forall (zip_vready k) lstk.
Proof.
move=> Hr Hw. have := accu_vready_gen k a args [] Hr (Forall_nil _).
by rw Hw.
Qed.


(** The scrutinees of the stuck matches and fixpoints of a ready
    accumulator are accumulators, not bare slots. *)
Lemma aready_scrut k a : aready Σ sl k a -> scrut_ok sl a.
Proof.
move=> H; apply: (aready_mut _ _ Σ sl k (fun v _ => forall a args, v = Vaccu a args -> scrut_ok sl a)
  (fun a _ => scrut_ok sl a)) H => //.
- by move=> a0 args _ IH _ _ a' args' [<- _].
- by move=> a0 args ci ρ pt brs _ IH Hns _; split => //; exact: IH _ _ erefl.
- by move=> a0 args0 ρ defs i args _ IH Hns _ _ _; split => //; exact: IH _ _ erefl.
- by move=> a0 args n _ IH Hns; split => //; exact: IH _ _ erefl.
Qed.

(** [ConvL3Fix.whd_val3_reads_gen] with [vready]. *)
Lemma whd_val3_reads_r (R : rside) X h w v k d :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> rreads ge R sl X h w v ->
  vready Σ sl k v ->
  whd_val3 (rs_side ge R) h w d -> (forall u, v <> Vuinst u) -> whd_reads ge R sl X h d v.
Proof.
move=> Hok Hs Hrd Hr Hw Hni; apply: (whd_val3_reads_gen ge D (ccode Σ) R sl X h w v d Hok Hs Hrd _ Hni Hw).
by move=> la args Ev; subst v; apply: aready_scrut; exact: (vready_accu_inv _ _ _ Hr).1.
Qed.

End Whd.

(** ** One side of the comparison *)

Section Side.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** The side runs in the environment [ge] of its program. The facts
    [machine_apply], [machine_type], ... of the relation are about any
    program compiled in [gem], which need not be [ge]. *)
Variables (ge gem : glob_env) (D : odec).
Context {GG : ge_global ge} {GGm : ge_global gem}.
Hypothesis (Hgem : const_gd_ok gem).

#[local] Abbreviation apply_ok := (apply_ok (ccode Σ)).
#[local] Abbreviation eval_ok := (eval_ok (ccode Σ)).
#[local] Abbreviation fixok := (fixok (ccode Σ)).
#[local] Abbreviation swok := (swok (ccode Σ)).
#[local] Abbreviation apply_sl := (apply_sl (ccode Σ)).
#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply gem Σ f vs v).

Lemma vready_block sl k t vs : vready Σ sl k (Vblock t vs) -> forall v, In v vs -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

(** The values of the re-entries are ready. *)
Lemma vready_of_typed sl K v :
  (typed_at Σ sl K v /\ ok K v /\ fixok v /\ swok v) \/
  (exists ρ n b, v = Vclos ρ n b /\ clos_typed Σ sl K ρ n b) -> vready Σ sl K v.
Proof.
case=> [[Ht [Ho [Hf Hs]]]|[ρ [n [b [-> Hc]]]]]; last by constructor.
exact: (typed_vready Σ wfΣ HPT (MB := MB) (SR := SR) sl K v Ht Ho Hf Hs).
Qed.

(** A cofixpoint that has fewer arguments than the abstractions of its
    body: L1 can apply it to one more ([Eval.apply_cofix]). A cofixpoint
    with all its arguments has an applied inductive type, and is applied
    to a fresh variable only when it is compared with a closure, which
    typing excludes; L1 is stuck there ([wap_cofix_arity]), the VM is not,
    and the L1 relation has the rule [Conv.cw_eta_cofix] for the pair
    ([eta_ok_or_sat]). *)
Definition cofix_partial (defs : list (lambda * lambda)) (i : nat) (args : list value) : Prop :=
  exists ty bd ids b, nth_error defs i = Some (ty, bd) /\ decompose_Llam bd = (ids, b) /\
    #|args| < #|ids|.

Definition eta_ok (v : value) : Prop :=
  forall ρ defs i args, v = Vcofix ρ defs i args -> cofix_partial defs i args.

(** The type of a cofixpoint with fewer arguments than the abstractions of
    its body is a product: the body of a well-typed cofixpoint abstracts
    exactly the products of its type ([Progress.cofix_value_facts]). *)
Lemma cofix_partial_prod Γ ρ defs i args t T :
  denote Σ (Vcofix ρ defs i args) t -> Σ ;;; Γ |-x t : T -> cofix_partial defs i args ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
move=> Hden HT [ty [bd [ids [b [Hd [Hb Hlt]]]]]].
have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [Hc E]]]]]]]] := denote_cofix_inv Σ _ _ _ _ _ Hden; subst t.
move: HT; rw subst_inst_tCoFix => HT.
have [dd Hdd] : exists dd, nth_error mfix i = Some dd.
{ have := cofix_wt_nth Σ wfΣ HPT (MB := MB) _ _ _ _ (iswelltyped_x HT); rw /msub nth_error_map.
  case E: (nth_error (inst_mfix ι mfix) i) => [d|] // _.
  by have [dd [Hdd _]] := nth_error_inst_mfix_inv _ _ _ _ E; exists dd. }
have [[ty' bd'] [Hnd [Hty [Hbd /andP [Hpi _]]]]] := Forall2_nth_error_Some _ _ Hdefs Hdd.
move: Hnd; rw Hd => -[? ?]; subst ty' bd'.
have [ns [x [Ebd [Hns Hx]]]] := Hbd.
have Ear : cofix_ar bd = #|ns| + cofix_ar x by move: Ebd => /= ->; exact: cofix_ar_mkLlam.
have [d' [Hn' [Edt Edb]]] := nth_error_msub_inst_mfix σ0 ι mfix i dd Hdd.
have Hpi1 : Translate.prod_ind (inst_term ι (dtype dd)) by rw prod_ind_inst_term.
have Hpi' := Translate.prod_ind_subst σ0 _ Hpi1.
have Har := Translate.prod_arity_subst σ0 _ Hpi1; rw prod_arity_inst_term -Hns in Har.
have [_ _ hsp Hbody] := cofix_spine Σ wfΣ HPT _ _ _ _ _ _ Hn' HT.
rw Edt in hsp; rw Edt Edb in Hbody.
have Hl := Otr.lam_like_subst _ σ0 (#|mfix| + #|ns|) _ _ (lam_like_inst_term Σ ι _ _ (otr_cofix_ar Σ _ _ Hx)).
rw inst_term_mkApps inst_term_lift inst_term_rels in Hl.
have H0 : cofix_ar x = 0.
{ apply: (lam_like_saturated_ind Σ wfΣ HPT _ _ _ _ Hbody).
    by rw Translate.prod_ind_lift.
  rw Translate.prod_arity_lift Har /=.
  move: Hl; rw subst_mkApps ConvEta.subst_rels_ge; last lia.
  by rw -commut_lift_subst_rec; last lia. }
have [Δ [ind0 [u0 [args0 [E Hca]]]]] := Translate.prod_ind_split _ Hpi'.
move: hsp; rw /= E => hsp.
have Hlt' : #|ts0| < context_assumptions Δ.
  by move: Hlt; rw Hca Har -(cofix_ar_decompose _ _ _ Hb) Ear H0 -(Forall2_length Hargs); lia.
have [na [A [B Hr]]] := ClosProd.typing_spine_partial_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ hsp Hlt'.
by exists na, A, B; constructor.
Qed.

(** A typed cofixpoint with fewer arguments than the abstractions of its
    body, applied to one more argument, a fresh variable, is ready one
    level deeper (as [ReadyFix.fix_eta_reentry]). *)
Lemma cofix_fresh_vready sl K ρ defs i args :
  cofix_typed Σ sl K ρ defs i args -> cofix_partial defs i args ->
  vready Σ sl (S K) (Vcofix ρ defs i (args ++ [fresh_var K])).
Proof.
move=> Hct Hp; have [[Ξ [t [HK [Hdt [[T HT] Hsl]]]]] [Hof Hsf]] := Hct.
have [na [A [B [Hred]]]] : exists na A B, ∥ Σ ;;; Ξ |- T ⇝x* tProd na A B ∥.
{ move: Hdt; rw /den /reindex /= => Hdt.
  apply: cofix_partial_prod Hdt HT _.
  by case: Hp => [ty [bd [ids [b [Hd [Hb Hlt]]]]]]; exists ty, bd, ids, b; rw length_map. }
have Happ := app_rel0_typed Σ wfΣ HPT (MB := MB) _ _ _ _ _ (type_reduction_x (MB := MB) (SR := SR) (wfΣ := wfΣ) Σ _ _ _ _ HPT HT Hred).
set Ξ' := Ξ ,, vass na A in Happ.
have HΞ' : #|Ξ'| = S K by rw /Ξ' /= HK.
have Hsl' : slots_ok Σ sl Ξ' := slots_ok_app Σ wfΣ HPT (MB := MB) sl Ξ [vass na A] (typed_ctx_closed Σ wfΣ HPT (MB := MB) _ _ _ Happ) Hsl.
have /andP [Hcf Hlf] := Hof.
have Hdf' : den Σ (S K) (Vcofix ρ defs i args) (lift0 1 t).
  by have := den_lift Σ K 1 _ _ Hdt Hcf Hlf; rw Nat.add_1_r.
have Hdv : Forall2 (den Σ (S K)) [fresh_var K] [tRel 0].
  by have := den_fresh Σ K 1; rw Nat.add_1_r.
have Hff : fixok (Vcofix ρ defs i args) := swok_fixok _ _ Hsf.
have Hw : apply_ok (Vcofix ρ defs i args) [fresh_var K] (Vcofix ρ defs i (args ++ [fresh_var K])).
{ case: Hp => [ty [bd [ids [b [Hd [Hb Hlt]]]]]].
  by apply: ok_apply_cofix Hd Hb _ => //; rw length_app /=; lia. }
have Hovs : forallb (ok (S K)) [fresh_var K] by have := ok_fresh (S K) K 1 ltac:(lia).
have [t' [Hr' [Hd' Hok']]] := apply_den Σ wfΣ (ccode_soundness Σ wfΣ) Hmk HPT Ξ' (S K) _ _ _ _ [tRel 0]
  ((eval_ok_eval (ccode Σ)).2.2 _ _ _ Hw) Hdf' Hdv (ok_mono K (S K) _ ltac:(lia) Hof) Hovs
  (wt_in_of _ _ _ (iswelltyped_x Happ)).
apply: typed_vready => //.
- exists Ξ', t'; do 2 (split => //); split.
  + exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x Happ) Hr').
  + exact: Hsl'.
- exact: (eval_ok_fixok _ (ccode_consts Σ wfΣ HPT)).2.2 _ _ _ Hw Hff erefl.
- exact: (eval_ok_swok _ (ccode_consts Σ wfΣ HPT)).2.2 _ _ _ Hw Hsf erefl.
Qed.

(** [apply_whd3]: one fresh variable, the eta case. *)
Lemma eta_side_r (R : rside) sl X h k d h' r v :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> vready Σ sl k v ->
  whd_reads ge R sl X h d v -> eta_ok v -> apply_whd3 D (rs_side ge R) h k d h' r ->
  exists w, Am v [fresh_var k] w /\ rpost ge (ccode Σ) R sl X h' r w /\
    vready Σ sl (S k) w /\ is_fun3 d = is_clos v.
Proof.
move=> Hok Hs Hy Hd Heta Ha.
have [f [Hf [Haf [E Hw]]]] : exists f, rreads ge R sl X h f v /\
    apply_fresh3 D (rs_side ge R) h f k 1 h' r /\
    is_fun3 d = is_clos v /\ exists w, apply_sl sl v [fresh_var k] w /\ vready Σ sl (S k) w.
{ case: Ha Hd => [f h1 r1 Haf|w0 a stk h1 r1 Haf|w0 f0 o h1 r1 Haf|w0 cf0 o h1 r1 Haf] /=.
  - move=> [Hr [ρ [n [b Ev]]]]; subst v; exists f; do 3 (split => //).
    inversion Hy as [ρ' n' b' Hc| | | | | | |]; subst.
    have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b 1 Hc ltac:(lia) ltac:(case: Hc; lia).
    have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h f _ k 1 h1 r1 Hok Hr Hs Haf ltac:(lia) Hnw.
    exists w; split => //; rw -Nat.add_1_r; apply: Hres.
    exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
  - move=> [Hr [la [args [lh [lstk [Ev _]]]]]]; subst v; exists w0; do 3 (split => //).
    exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: sl_apply_accu.
    inversion Hy as [| | |a' args' Ha' Hargs| | | |]; subst.
    rw -Nat.add_1_r; apply: rd_accu; first exact: (vready_weaken_all Σ wfΣ HPT sl k 1).2.
    move=> v; rw in_app_iff => -[Hv|[<-|//]]; first exact: (vready_weaken Σ wfΣ HPT sl _ _ _ (Hargs _ Hv)).
    exact: vready_fresh.
  - (* a fixpoint ([apply_whd] on [Vfix]) *)
    move=> [Hr [ρ [defs [i [args [Ev _]]]]]]; rw Ev in Hy Hr *; exists w0.
    do 3 (split => //).
    inversion Hy as [| | | |? ? ? ? Hft _| | |]; subst.
    have [Hnw Hres] := fix_eta_reentry Σ wfΣ Hmk HPT sl k ρ defs i args Hft.
    have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h w0 _ k 1 h1 r1 Hok Hr Hs Haf ltac:(lia) Hnw.
    exists w; split => //; apply: Hres.
    exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
  - (* a cofixpoint ([apply_whd] on [Vcofix]): the accumulator of its cell is applied *)
    move=> [Hr [ρ [defs [i [args [Ev _]]]]]]; rw Ev in Hy Hr Heta *; exists w0.
    do 3 (split => //).
    inversion Hy as [| | | | |? ? ? ? Hct Hya| |]; subst.
    have Hp := Heta _ _ _ _ erefl.
    have [ty [bd [ids [b [Hd [Hb Hlt]]]]]] := Hp.
    exists (Vcofix ρ defs i (args ++ [fresh_var k])); split.
    + apply: sl_apply_cofix Hd Hb _ => //; rw length_app /=; lia.
    + exact: cofix_fresh_vready. }
have [w [Hok1 Hy']] := Hw.
have Hp := reentry_apply (UB := ccode_univs_bounded Σ UB) (GG := GG) ge D (ccode Σ) R sl X h f v k 1 h' r w Hok Hf Hs Haf Hok1.
exists w; split => //.
have Hok1' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hok1.
by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
Qed.

(** [decompose_vfun2] on one side: [m] fresh variables. *)
Lemma fun_side_r (R : rside) sl X h k f ρ n b m h' r :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> vready Σ sl k (Vclos ρ n b) ->
  rreads ge R sl X h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rpost ge (ccode Σ) R sl X h' r w /\
    vready Σ sl (k + m) w.
Proof.
move=> Hok Hg Hy Hf Hm Hmn Haf.
inversion Hy as [ρ' n' b' Hc| | | | | | |]; subst.
have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b m Hc Hm Hmn.
have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h f _ k m h' r Hok Hf Hg Haf Hm Hnw.
have Hp := reentry_apply (UB := ccode_univs_bounded Σ UB) (GG := GG) ge D (ccode Σ) R sl X h f _ k m h' r w Hok Hf Hg Haf Hw.
have Hw' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
exists w; split; first by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
by split => //; apply: Hres.
Qed.

(** A body of [mk_fix_body]'s copy: read as the closure of [fix_bodies],
    or of arity 0 ([decompose_vfun2] asserts against it). *)
Definition body_ok (R : rside) sl X h K w v : Prop :=
  (rreads ge R sl X h w v /\ vready Σ sl K v /\ exists ρ n b, v = Vclos ρ n b) \/
  closure_arity3 (rs_side ge R) h w = Some 0%Z.

#[local] Abbreviation TCm := (fun ρ t v => eval_ok ρ t v /\ machine_cofixtype gem Σ ρ t v).
#[local] Abbreviation CBm := (fun ρ d v => cofix_body_ok Σ ρ d v /\ machine_cofix_body gem Σ ρ d v).

(** ** The closure of the body of a cofixpoint

    [whd_val3] reads the accumulator of a cofixpoint, a cell of the store,
    as [W3cofix w cf o], where [cf] is field 0 of the atom of the cell: the
    closure [Sim.cofix_clos] of the body of the cofixpoint ([Sim.cell_okW],
    forced or not). [cofix_cf_reads] is what [conv_cofix3] needs of it: the
    block of cofixpoints it comes from, whose cofixpoints are the cells
    [l0 ..] of the world, and whose cells hold the closures of its bodies
    ([Sim.cofix_block]). *)
Definition cofix_cf_reads (R : rside) sl X h (cf : Model.word) ρ defs i : Prop :=
  exists md lbls tcs FVT fvs l0 lb,
    cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT /\
    mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
       nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) /\
    univ_fv ge ρ FVT fvs /\
    (forall j, j < #|defs| -> nth_error (sn_W X) (l0 + j) = Some (Vcofix ρ defs j [])) /\
    nth_error lbls i = Some lb /\
    rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cf /\
    cofix_block (prog_lpos ge (rs_lam R)) (sn_sto X) #|defs| l0 fvs tcs lbls.

Definition whd_cofix_ok (R : rside) sl X h (d : whd3) (v : value) : Prop :=
  match d with
  | W3cofix _ cf _ => forall ρ defs i args, v = Vcofix ρ defs i args -> cofix_cf_reads R sl X h cf ρ defs i
  | _ => True
  end.

Lemma whd_val3_cofix_ok (R : rside) sl X h w v d :
  rsnap ge (ccode Σ) R sl X h -> rreads ge R sl X h w v ->
  whd_val3 (rs_side ge R) h w d -> whd_cofix_ok R sl X h d v.
Proof.
move=> Hs [x [Hx Hv]] Hw; case: d Hw => // w0 cf0 o Hw ρ defs i args Ev; subst v.
inversion Hw as [| | | | | | | | |b c f1 ba args3 t cf' fa Hb Hia Hba Ht|]; subst.
move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl| |]; subst.
inversion Hx as [| | | | | | | | |l' b' Hlb| | | ]; subst.
have [cl0 [wa [ws [Hcl0 [Hb' [Hwat Hws]]]]]] :=
  Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [_ [Hcc [Hmo [Hwf [HFV [Huf [HW0 [Hlb' [Hat Hblk]]]]]]]]]]]]]]]]]] :=
  cell_cofix_block ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl
    (ccode Σ) (sn_W X) (sn_sto X) l ρ defs i args (si_sto _ _ _ _ _ _ _ _ _ _ Hs) Hl.
rw Hcl in Hcl0; case: Hcl0 => ?; subst cl0.
move: Hb'; rw Hb => -[*]; subst.
exists md, lbls, tcs, FVT, fvs, l0, lb; do 7 (split => //); split => //.
case: Hat => [E|[r [w1 [E _]]]]; rw E in Hwat;
  inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 Htg Hfs0 _| | | | | | | | | | ]; subst;
  move: Hb0; rw Hba => -[_ Efs]; subst; by inversion Hfs0.
Qed.

(** ** The blocks of cofixpoints *)

(** The closure of the body of a cofixpoint, as a word: its code is the
    position of the body. *)
Lemma rrepr_clos_code (R : rside) X h p info env b :
  rrepr R X h (Values.Vclos (Values.Cpos p) info env) (Model.WPtr b) ->
  exists ws, base.lookup b h = Some (Model.Block Model.Closure_tag (Model.WCode p :: ws)).
Proof.
move=> Hx; inversion Hx; subst.
match goal with H : Repr.repr_cp _ _ _ |- _ => move: H => /= ? end; subst.
by eexists; eassumption.
Qed.

(** The closures [cfs] that [read_cofix] reads from the accumulators of a
    block ([cofix_block]: the cells [l0 ..] of the store) are the
    closures of the bodies of the block. *)
Lemma cofix_cfs_reads (R : rside) sl X h cw fs tcs3 cfs n l0 fvs tcs lbls c0 c1 ws j cfj :
  rsnap ge (ccode Σ) R sl X h -> read_cofix (rs_side ge R) h cw fs tcs3 cfs ->
  fs = Model.WCode c0 :: Model.WInt c1 :: ws ->
  Forall2 (rrepr R X h) (map Values.Vref (seq l0 n) ++ fvs ++ [Values.Vcodes tcs]) ws ->
  cofix_block (prog_lpos ge (rs_lam R)) (sn_sto X) n l0 fvs tcs lbls -> #|lbls| = n ->
  base.lookup j cfs = Some cfj -> j < n ->
  exists lbj, nth_error lbls j = Some lbj /\
    rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) n l0 fvs tcs lbj) cfj.
Proof.
move=> Hs Hrc Efs Hws [_ [_ Hblk]] Hlen Hj Hjn.
destruct Hrc as [b fs tv tcs3 cfs Eb Hb Hlast Htv Hlc Hcfs]; subst fs.
have [a [w [o [Ha Hw]]]] := Hcfs j cfj Hj.
rw Nat.add_comm /= in Ha.
have [x [Hx Hxa]] : exists x, nth_error (map Values.Vref (seq l0 n) ++ fvs ++ [Values.Vcodes tcs]) j
    = Some x /\ rrepr R X h x a.
  rw -StdppLists.nth_error_lookup in Ha.
  have [x [Hx Hxa]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ha Hws.
  by exists x.
move: Hx; rw nth_error_app1 ?length_map ?length_seq // nth_error_map nth_error_seq.
case: Nat.ltb_spec => // _ [Ex]; subst x.
have [lbj Hlbj] : exists lbj, nth_error lbls j = Some lbj.
  case E: (nth_error lbls j) => [lbj|]; first by exists lbj.
  by move/nth_error_None: E; lia.
exists lbj; split => //.
have [clj [Hclj Hat]] := Hblk _ _ Hlbj.
inversion Hw as [| | | | | | | | |b0 c f1 ba args3 t cw' fa Hb0 Hia Hba Ht|]; subst.
inversion Hxa as [| | | | | | | | |l' b' Hlb| | | ]; subst.
have [cl0 [wa [ws0 [Hcl0 [Hb' [Hwat Hws0]]]]]] :=
  Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
rw Hcl0 in Hclj; case: Hclj => ?; subst cl0.
move: Hb'; rw Hb0 => -[*]; subst.
move: Hat; case: (Values.cell_atom clj) Hwat => //= t0 [|f0 fs0] //= Hwat [Ef]; subst f0.
inversion Hwat as [| |? ? b1 ws1 Hb1 Htg Hfs1 _| | | | | | | | | | ]; subst.
move: Hb1; rw Hba => -[_ Efs]; subst.
by inversion Hfs1.
Qed.

(** The position [i] of [current_cofix3] is the index of the cofixpoint:
    the bodies of a block start at distinct positions. *)
Lemma current_cofix_index (R : rside) sl X h cw fs tcs3 cfs n l0 fvs tcs lbls ws i i1 lb :
  rsnap ge (ccode Σ) R sl X h -> read_cofix (rs_side ge R) h cw fs tcs3 cfs ->
  fs = Model.WCode (prog_lpos ge (rs_lam R) lb) :: Model.WInt Values.closure_info :: ws ->
  Forall2 (rrepr R X h) (map Values.Vref (seq l0 n) ++ fvs ++ [Values.Vcodes tcs]) ws ->
  cofix_block (prog_lpos ge (rs_lam R)) (sn_sto X) n l0 fvs tcs lbls -> #|lbls| = n ->
  nth_error lbls i1 = Some lb ->
  current_cofix3 cw cfs i -> #|cfs| = n -> i = i1.
Proof.
move=> Hs Hrc Efs Hws Hblk Hlen Hlb [Hi _] Hcn.
have Hin : i < n by rw -Hcn; move: Hi; rw -StdppLists.nth_error_lookup => /nth_error_Some_length.
have [lbi [Hlbi Hxi]] := cofix_cfs_reads R sl X h cw fs tcs3 cfs n l0 fvs tcs lbls _ _ ws i cw
  Hs Hrc Efs Hws Hblk Hlen Hi Hin.
have [b Eb] : exists b, cw = Model.WPtr b by destruct Hrc; eexists; eassumption.
subst cw.
have [ws' Hb] := rrepr_clos_code _ _ _ _ _ _ _ Hxi.
inversion Hrc as [b' fs' tv tcs3' cfs' Eb Hb' Hlast Htv Hlc Hcfs]; subst.
case: Eb => ?; subst b'.
rw Hb in Hb'; case: Hb' => Ep _.
have [_ [Hnd _]] := Hblk.
apply: (proj1 (NoDup_nth_error _) Hnd); first by rw length_map; lia.
by rw !nth_error_map Hlbi Hlb /= Ep.
Qed.

(** ** The bodies of a block of cofixpoints *)

Lemma not_cell_ins (m : Repr.locmap) l b0 b :
  Repr.not_cell m b -> b <> b0 -> Repr.not_cell (base.insert l b0 m) b.
Proof.
move=> Hn Hne l'; case: (Nat.eq_dec l' l) => [->|Hl].
- by rw stdpp.fin_maps.lookup_insert_eq => -[E]; apply: Hne.
- by rw stdpp.fin_maps.lookup_insert_ne //; congruence.
Qed.

(** [fresh_repr] for the location map of a snapshot extended with the
    self accumulator [bs] of [mk_cofix_body3]: the blocks of the fresh
    variables are not [bs]. *)
Lemma fresh_repr_self (R : rside) sl X h0 k ws l bs bat :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h0 -> fresh_ok D (rs_side ge R) h0 k ws ->
  base.lookup bs h0 = Some (Model.Block Model.Closure_tag [Model.WCode (rs_acc R); Model.WInt 2; Model.WPtr bat]) ->
  base.lookup bat h0 = Some (Model.Block Model.Atom_cofix_tag [Model.WInt 0]) ->
  exists xs, Forall2 (Repr.repr_val (rs_acc R) (rs_fw R) (base.insert l bs (sn_m X)) h0) xs ws /\
    Forall2 (rs_vrel ge R sl (sn_W X)) (fresh k #|ws|) xs.
Proof.
move=> Hok Hs + Hbs Hbat; elim: ws k => [|w ws IH] k /=; first by exists [].
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs Hvs]]].
have [key [Ep Ek]] := so_rel_fw _ _ _ _ Hok _ _ _ Hp; subst p.
have Hbb : b <> bs.
  by move=> E; subst b; move: Hb; rw Hbs => -[E]; subst ba; rw Hbat in Hba.
have Hbab : ba <> bs by move=> E; subst ba; rw Hbs in Hba.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; constructor => //.
- have Hnb := rel_accu_not_cell _ _ _ _ _ _ _ _ _ Hs Hb Hba.
  have Hnba := rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hba ltac:(by []).
  apply: Repr.repr_clos Hb _ _ _ (not_cell_ins _ _ _ _ Hnb Hbb) => //.
  constructor => //.
  apply: Repr.RBlock Hba _ _ (not_cell_ins _ _ _ _ Hnba Hbab); first by vm_compute.
  constructor => //; apply: Repr.RForeign.
  move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
  case: (rs_fw R key) => //= bp [bl [Hbl Ht]]; split; first by exists bl.
  case: bl Hbl Ht => t fs /= Hbl Ht.
  apply: not_cell_ins (rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hbl Ht) _.
  by move=> E; subst bp; move: Hbl; rw Hbs => -[E _]; apply: Ht.
- apply: Sim.vr_accu => //; apply: Sim.ar_rel => // kn Ekn; subst key.
  exact: so_const_norel _ _ _ _ Hok _ _ _ Hp.
Qed.

(** The body [j] of a block of cofixpoints that [mk_cofix_body3] runs:
    the run is the machine's run from [ConvM.cofix_body_state], in the
    snapshot extended with the self accumulator; the body, if it has no
    parameters, evaluates ([ConvM.cofix_body_back]), and the result reads
    as its value ([ConvM.machine_cofix_body_of_ok]). *)
Lemma cofix_body_run (R : rside) sl X h cw md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs k j ty bd
    lbj h1 r :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h ->
  cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
     nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) ->
  univ_fv ge ρ FVT fvs ->
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cw ->
  read_cofix (rs_side ge R) h cw fs tcs3 cfs ->
  nth_error defs j = Some (ty, bd) -> nth_error lbls j = Some lbj ->
  mk_cofix_body3 D (rs_side ge R) h k fs #|defs| (prog_lpos ge (rs_lam R) lbj) h1 r ->
  (forall b, decompose_Llam bd = ([], b) ->
     ~ SimBack.wrong (ccode Σ) sl (List.rev (fresh k #|defs|) ++ ρ) b) ->
  exists vb, cofix_body_ok Σ (List.rev (fresh k #|defs|) ++ ρ) (ty, bd) vb /\
    exists X', rsnap ge (ccode Σ) R sl X' h1 /\ rreads ge R sl X' h1 r vb.
Proof.
move=> Hok Hs Hcc Hmo Hwf HFV Huf Hx Hrc Hd Hl Hmcb Hnw.
have [_ [b [ws [Ecw [Efs Hws]]]]] := read_cofix_types ge R X h cw #|defs| l0 fvs tcs lb fs tcs3 cfs Hx Hrc.
subst fs.
case: Hmcb => h0 rels be bat bs h1' r' Hsub Hhp Hbe Hbat Hbs Hne Hfr Hlr Hbe0 Hbat0 Hbs0 Hrun.
set n := #|defs| in Hlr Hbe0 Hws *.
set lpos := prog_lpos ge (rs_lam R) in Hx Hbe0 Hws *.
set σ := sn_sto X.
set m := sn_m X.
have Hsi : Repr.store_inv (rs_acc R) (rs_fw R) m h σ := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
(* the heap without the self accumulator *)
set hA := base.delete bs h0.
have HsubA : base.subseteq h hA.
  apply/stdpp.fin_maps.map_subseteq_spec => b' x Hb'.
  rw /hA stdpp.fin_maps.lookup_delete_ne; first exact: stdpp.fin_maps.lookup_weaken Hb' Hsub.
  by move=> E; subst b'; rw Hbs in Hb'.
have Hbat_bs : bat <> bs by move=> E; subst bat; rw Hbs0 in Hbat0.
have HsiA := Repr.store_inv_weaken _ _ _ _ _ _ HsubA Hsi.
have Hatom : Repr.repr_val (rs_acc R) (rs_fw R) m hA
    (Values.Vblock Values.atom_cofix_tag [val_unit]) (Model.WPtr bat).
{ apply: (Repr.RBlock _ _ _ _ _ _ _ [Model.WInt 0]).
  - by rw /hA stdpp.fin_maps.lookup_delete_ne; [exact: Hbat0|congruence].
  - by vm_compute.
  - by constructor; [exact: Repr.RInt|constructor].
  - exact: Repr.store_inv_fresh _ _ _ _ _ _ Hsi Hbat. }
have [Hsi0 [Hext Hmm]] := Repr.store_inv_alloc_cell (rs_acc R) (rs_fw R) m hA σ bs
  (Values.Vblock Values.atom_cofix_tag [val_unit]) [] (Model.WPtr bat) [] HsiA
  (stdpp.fin_maps.lookup_delete_eq _ _) Hatom (Forall2_nil _).
have Eh0 : base.insert bs (Model.Block Model.Closure_tag
    [Model.WCode (rs_acc R); Model.WInt Values.closure_info; Model.WPtr bat]) hA = h0.
  exact: stdpp.fin_maps.insert_delete_id Hbs0.
rw Eh0 in Hsi0 Hext.
set m0 := base.insert (length σ) bs m in Hsi0 Hext Hmm.
have Hext0 : forall v w, rrepr R X h v w -> Repr.repr_val (rs_acc R) (rs_fw R) m0 h0 v w.
  by move=> v w H; apply: Hext; exact: Repr.repr_val_weaken HsubA H.
(* the fresh variables *)
have [xs [Hxs Hvs]] := fresh_repr_self R sl X h0 k rels (length σ) bs bat Hok
  (rsnap_weaken _ _ _ _ _ _ _ Hsub Hs) Hfr Hbs0 Hbat0.
rw Hlr in Hvs.
(* the closure of the body: the fresh variables, then the free variables *)
have [ws1 [ws2 [Hws1 [Hws2 Ews]]]] := Forall2_app_inv_l _ _ Hws; subst ws.
have Hl1 : #|ws1| = n by rw -(Forall2_length Hws1) length_map length_seq.
have Hws2' : Forall2 (Repr.repr_val (rs_acc R) (rs_fw R) m0 h0) (fvs ++ [Values.Vcodes tcs]) ws2.
  by elim: Hws2 => [|v w vs ws' Hvw _ IH]; constructor => //; exact: Hext0.
have Ebe : base.lookup be h0 = Some (Model.Block Model.Closure_tag
    (Model.WCode (lpos lbj) :: Model.WInt Values.closure_info :: rels ++ ws2)).
  by rw Hbe0 /= -Hl1 skipn_all_app.
have Hclos : Repr.repr_val (rs_acc R) (rs_fw R) m0 h0
    (Values.Vclos (Values.Cpos (lpos lbj)) Values.closure_info (xs ++ fvs ++ [Values.Vcodes tcs]))
    (Model.WPtr be).
{ apply: (Repr.repr_clos _ _ _ _ _ _ _ _ _ (rels ++ ws2) Ebe) => //.
  - exact: (@Forall2_app _ _ _ xs (fvs ++ [Values.Vcodes tcs]) rels ws2 Hxs Hws2').
  - exact: not_cell_ins _ _ _ _ (Repr.store_inv_fresh _ _ _ _ _ _ Hsi Hbe) Hne. }
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) m0
    (apply_st (rs_side ge R) (lpos lbj) (Model.WPtr be) [Model.WPtr bs] h0)
    (cofix_body_state lpos (rs_stop R) lbj xs fvs tcs [] σ).
{ constructor => /=.
  - by [].
  - constructor.
    + by apply: Repr.RRef; rw /m0 stdpp.fin_maps.lookup_insert_eq.
    + by rw ?app_nil_r; repeat constructor.
  - exact: Hclos.
  - exact: Hclos.
  - by [].
  - exact: Hsi0. }
have Hgd0 : SimSwitch.repr_gd (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) m0 h0.
  apply: (SimSwitch.repr_gd_ext _ _ _ _ _ _ _ (fun v w _ H => Hext v w H)).
  exact: SimSwitch.repr_gd_weaken _ _ _ _ _ _ HsubA (si_gd _ _ _ _ _ _ _ _ _ _ Hs).
have Hcs := rsnap_consts ge (ccode Σ) R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have Hacc := cofix_body_back_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge (rs_prog ge R) (pg_globals (rs_P ge R)) lpos (rs_ak R) sl
  (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls tcs FVT fvs j ty bd lbj xs (rs_stop R) [] σ Hcc Hmo Hwf HFV
  Huf Hd Hl Hvs Hnw (so_stop _ _ _ _ Hok) Hsto.
move: Hrun => [σ1 [Hrun [Hfin Eh]]]; subst h1'.
have [s' [Hstar Hfinal]] := run_final ge D (ccode Σ) R (mk_snap (sn_W X) σ m0) _ _ _ _ Hok Hload Hgd0
  Hrun Hfin Hacc.
(* the value of the body *)
have [vb [Hcbs Hcbo]] : exists vb,
    cofix_body_sl (ccode Σ) sl (List.rev (fresh k n) ++ ρ) (ty, bd) vb /\
    cofix_body_ok Σ (List.rev (fresh k n) ++ ρ) (ty, bd) vb.
{ case Eb: (decompose_Llam bd) => [[|id ids] b0].
  - have [v Hv] := cofix_body_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) lpos (rs_ak R) sl
      (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls tcs FVT fvs j ty bd b0 lbj xs (rs_stop R) [] σ s' Hcc
      Hmo Hwf HFV Huf Hd Hl Eb Hvs (Hnw _ Eb) Hsto Hstar Hfinal.
    exists v; split; first exact: cbs_val Eb Hv.
    exact: cbo_val Eb ((eval_sl_ok (ccode Σ) sl).1 _ _ _ Hv).
  - by eexists; split; [apply: cbs_fun Eb _|apply: cbo_fun Eb _]. }
have [X' [w [_ [Hs' [Hw Hvw]]]]] := machine_cofix_body_of_ok ge Σ (so_const_gd _ _ _ _ Hok) _ _ vb Hcbo
  sl (rs_ak R) (rs_acc R) (rs_fw R) (rs_lam R) (rs_gdp R) X m0 md ρ k defs i lbls tcs FVT fvs j lbj xs
  (rs_stop R) [] (apply_st (rs_side ge R) (lpos lbj) (Model.WPtr be) [Model.WPtr bs] h0) σ1 r'
  (rsnap_weaken _ _ _ _ _ _ _ Hsub Hs) erefl Hcc Hmo Hwf HFV Huf Hd Hl Hvs Hcbs
  (so_stop _ _ _ _ Hok) (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) Hgd0 Hload Hrun Hfin.
by exists vb; split => //; exists X'; split => //; exists w.
Qed.

Lemma code_of_clos (R : rside) X h p info env w c :
  rrepr R X h (Values.Vclos (Values.Cpos p) info env) w -> code_of h w = Some c -> c = p.
Proof.
move=> Hx; inversion Hx; subst.
match goal with H : Repr.repr_cp _ _ _ |- _ => move: H => /= ? end; subst.
by rw /code_of; match goal with H : base.lookup _ _ = Some _ |- _ => rw H end => -[].
Qed.

(** One side of [ccofix3]: the block read by [read_cofix] is the block of
    the cofixpoint, its current cofixpoint is the cofixpoint, and the runs
    of the types and of the bodies read as their L1 values. *)
Lemma cofix_side (R : rside) sl X h cw ρ defs i1 args k fs tcs3 cfs i tys bds :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h ->
  cofix_cf_reads R sl X h cw ρ defs i1 -> cofix_typed Σ sl k ρ defs i1 args ->
  read_cofix (rs_side ge R) h cw fs tcs3 cfs -> current_cofix3 cw cfs i ->
  Forall2 (fun tc hr => run3 (rs_side ge R) (fixtype_st tc cw h) hr.1 hr.2) tcs3 tys ->
  Forall2 (fun cfj hr => exists c, code_of h cfj = Some c /\
             mk_cofix_body3 D (rs_side ge R) h k fs (length tcs3) c hr.1 hr.2) cfs bds ->
  length tcs3 = #|defs| /\ i = i1 /\
  (exists vts, Forall2 (fun d vt => TCm ρ d.1 vt) defs vts /\
     Forall2 (fun hr vt => exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\ rreads ge R sl X' hr.1 hr.2 vt /\
                vready Σ sl k vt) tys vts) /\
  (exists vbs, Forall2 (CBm (List.rev (fresh k #|defs|) ++ ρ)) defs vbs /\
     Forall2 (fun hr vb => exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\ rreads ge R sl X' hr.1 hr.2 vb /\
                vready Σ sl (k + #|defs|) vb) bds vbs).
Proof.
move=> Hok Hs [md [lbls [tcs [FVT [fvs [l0 [lb [Hcc [Hmo [Hwf [HFV [Huf [_ [Hlb [Hx Hblk]]]]]]]]]]]]]]] Hct Hrc Hcur
  Hty Hbd.
have [Htcs [b [ws [Ecw [Efs Hws]]]]] := read_cofix_types ge R X h cw #|defs| l0 fvs tcs lb fs tcs3 cfs
  Hx Hrc.
have [Hlt _] := Hblk.
have Hll : #|lbls| = #|defs| by case: Hcc.
have Hl3 : length tcs3 = #|defs| by rw -(Forall2_length Htcs).
have Hlc : length cfs = length tcs3 by case: Hrc.
have Ei := current_cofix_index R sl X h cw fs tcs3 cfs #|defs| l0 fvs tcs lbls ws i i1 lb Hs Hrc Efs Hws
  Hblk Hll Hlb Hcur ltac:(by rw Hlc).
split => //; split => //; split.
- apply: Forall2_build2; first by rw -(Forall2_length Hty).
  move=> j [ty bd] hr Ed Ehr.
  have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  have [Hnw Hvr] := cofix_type_reentry Σ wfΣ Hmk HPT sl k ρ defs i1 args j ty bd Hct Ed.
  have [vt [Hev [X' [_ [Hs' Hrd]]]]] := cofix_type_run ge D (ccode Σ) R sl X h cw md ρ defs i1 lbls tcs FVT
    fvs l0 lb fs tcs3 cfs j ty bd tc hr.1 hr.2 Hok Hs Hcc Hmo Hwf HFV Huf Hx Hrc Ed Etc Hrun Hnw.
  have Hev' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev.
  exists vt; split; first by split => //; apply: (machine_cofixtype_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  by exists X'; do 2 (split => //); apply: Hvr.
- apply: Forall2_build2; first by rw -(Forall2_length Hbd) Hlc.
  move=> j [ty bd] hr Ed Ehr.
  have [cfj [Ecfj [c [Hc Hmcb]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hbd.
  have Hj : j < #|defs| by apply: nth_error_Some_length Ed.
  have [lbj [Hlbj Hxj]] := cofix_cfs_reads R sl X h cw fs tcs3 cfs #|defs| l0 fvs tcs lbls _ _ ws j cfj
    Hs Hrc Efs Hws Hblk Hll ltac:(by rw -StdppLists.nth_error_lookup) Hj.
  have Ec := code_of_clos _ _ _ _ _ _ _ _ Hxj Hc; subst c.
  rw Hl3 in Hmcb.
  have [Hnw Hready] := cofix_body_reentry Σ wfΣ Hmk HPT sl k ρ defs i1 args j ty bd Hct Ed.
  have [vb [Hcbo [X' [Hs' Hrd]]]] := cofix_body_run R sl X h cw md ρ defs i1 lbls tcs FVT fvs l0 lb fs tcs3
    cfs k j ty bd lbj hr.1 hr.2 Hok Hs Hcc Hmo Hwf HFV Huf Hx Hrc Ed Hlbj Hmcb Hnw.
  exists vb; split.
  + by split => //; apply: (machine_cofix_body_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  + by exists X'; do 2 (split => //); apply: Hready.
Qed.

(** The branches of a typed stuck match are those of the reloc table of
    its inductive type ([Translate.branches_const], [branches_block]). *)
Lemma sw_typed_rtbl_brs sl K ci ρ pt brs :
  sw_typed Σ sl K ci ρ pt brs -> rtbl_brs (Conv.rtbl Σ ci) brs.
Proof.
move=> [_ [_ [_ [_ [_ [_ [_ [Ξ [_ [_ [σ [p [tbrs [mib [oib [lt [ns [lbs [cs [bs [c
  [_ [_ [_ [Hi [_ [_ [_ [_ [_ [Hlob [_ [Ebrs _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
subst brs => tag ar; rw /rtbl Hi => /(In_nth_error _ _) [c'].
rw nth_error_mapi /Translate.cstr_arities nth_error_map.
case Ec: (nth_error (ind_ctors oib) c') => [cdecl|] //= [<- <-].
case: Nat.eqb_spec => Ha.
- have [br0 [lb0 [_ [_ [Hcs _]]]]] := Translate.branches_const _ _ _ _ _ _ _ Hlob Ec Ha.
  exact: nth_error_Some_length Hcs.
- have [br0 [lb0 [_ [_ [Hbs [_ Hlen]]]]]] := Translate.branches_block _ _ _ _ _ _ _ Hlob Ec Ha.
  split; first by rw /Translate.ctor_tag (nth_map_arity _ _ _ Ec); case: Nat.eqb_spec => // ?; lia.
  exists (List.rev (map decl_name (bcontext br0))), lb0; split => //.
  by rw List.length_rev length_map.
Qed.

(** The reloc table of a typed stuck match fits the VM's immediates: the
    compiler's checks on the code of the match bound its branches
    ([ConvL3Reentry.arel_switch_wf]). *)
Lemma arel_rtbl_fits_typed (R : rside) sl W sl' K acc ci ρ pt brs xa :
  rs_arel ge R sl W (Aswitch acc ci ρ pt brs) xa -> sw_typed Σ sl' K ci ρ pt brs ->
  rtbl_fits (Conv.rtbl Σ ci).
Proof.
move=> Har Hsw; have [Hnc [Hnb Har']] := arel_switch_wf ge _ _ _ _ _ _ _ _ _ Har.
exact: rtbl_fits_brs (sw_typed_rtbl_brs _ _ _ _ _ _ Hsw) Hnc Hnb Har'.
Qed.

End Side.

(** ** The refinement *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** Each side has its own compiler environment, [ge1] and [ge2]. The
    [machine_*] facts of the relation are stated with [ge1] for both sides:
    they hold of any environment whose constants satisfy [const_gd_ok]. *)
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.

#[local] Abbreviation apply_ok := (apply_ok (ccode Σ)).
#[local] Abbreviation eval_ok := (eval_ok (ccode Σ)).
#[local] Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).
#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply ge1 Σ f vs v).
#[local] Abbreviation Em := (fun ρ t v => eval_ok ρ t v /\ machine_type ge1 Σ ρ t v).
#[local] Abbreviation Bm :=
  (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ge1 Σ ρ brs a v).
#[local] Abbreviation Tm := (fun ρ t v => eval_ok ρ t v /\ machine_fixtype ge1 Σ ρ t v).
#[local] Abbreviation TCm := (fun ρ t v => eval_ok ρ t v /\ machine_cofixtype ge1 Σ ρ t v).
#[local] Abbreviation CBm := (fun ρ d v => cofix_body_ok Σ ρ d v /\ machine_cofix_body ge1 Σ ρ d v).

Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge1 D (ccode Σ) R1) (HR2 : side_ok ge2 D (ccode Σ) R2)
  (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
  (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci).
Let Hgd1 : const_gd_ok ge1 := so_const_gd _ _ _ _ HR1.

#[local] Abbreviation sw_reads ge R sl X h ci ρ pt brs zw sw3 rt tc :=
  (exists acc xacc xz, rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs)
       (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
     rrepr R X h xz zw /\ read_switch h zw sw3 /\ read_annot h (s3_annot sw3) rt tc).

(** ** The motives of the induction on [conv3] *)

Definition P_tys (k : nat) (tys1 tys2 : list (heap * Model.word)) : Prop :=
  forall sl vts1 vts2,
    Forall2 (fun hr vt => exists X, rsnap ge1 (ccode Σ) R1 sl X hr.1 /\ rreads ge1 R1 sl X hr.1 hr.2 vt /\
               vready Σ sl k vt) tys1 vts1 ->
    Forall2 (fun hr vt => exists X, rsnap ge2 (ccode Σ) R2 sl X hr.1 /\ rreads ge2 R2 sl X hr.1 hr.2 vt /\
               vready Σ sl k vt) tys2 vts2 ->
    conv_args_with Σ Am Em Bm Tm TCm CBm k vts1 vts2.

Definition P_funs (k : nat) (h1 : heap) (bs1 : list Model.word) (h2 : heap) (bs2 : list Model.word)
    : Prop :=
  forall sl X1 X2 vs1 vs2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    Forall2 (body_ok Σ ge1 R1 sl X1 h1 k) bs1 vs1 -> Forall2 (body_ok Σ ge2 R2 sl X2 h2 k) bs2 vs2 ->
    conv_args_with Σ Am Em Bm Tm TCm CBm k vs1 vs2.

Definition P_fix (k : nat) (h1 : heap) (f1 : Model.word) (h2 : heap) (f2 : Model.word) : Prop :=
  forall sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    rreads ge1 R1 sl X1 h1 f1 (Vfix ρ1 defs1 i1 []) -> rreads ge2 R2 sl X2 h2 f2 (Vfix ρ2 defs2 i2 []) ->
    fix_typed Σ sl k ρ1 defs1 i1 args1 -> fix_typed Σ sl k ρ2 defs2 i2 args2 ->
    i1 = i2 /\ conv_fix_with Σ Am Em Bm Tm TCm CBm k ρ1 defs1 ρ2 defs2.

Definition P_cofix (k : nat) (h1 : heap) (cf1 : Model.word) (h2 : heap) (cf2 : Model.word) : Prop :=
  forall sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    cofix_cf_reads ge1 R1 sl X1 h1 cf1 ρ1 defs1 i1 -> cofix_cf_reads ge2 R2 sl X2 h2 cf2 ρ2 defs2 i2 ->
    cofix_typed Σ sl k ρ1 defs1 i1 args1 -> cofix_typed Σ sl k ρ2 defs2 i2 args2 ->
    i1 = i2 /\ conv_cofix_with Σ Am Em Bm Tm TCm CBm k ρ1 defs1 ρ2 defs2.

(** ** The cases left open

    Each is the statement of one node of the induction below, with the
    induction hypotheses of its premises. *)

(** Eta on a cofixpoint that has all its arguments: L1's [apply] is stuck
    ([Eval.apply_cofix]) where the VM runs the accumulator of the cell.
    Typing excludes the pair (a closure has a product type, such a
    cofixpoint an applied inductive type), and the L1 relation has the rule
    [Conv.cw_eta_cofix] for it, whose soundness is vacuous; the node is
    then split on the shape of each side. *)
Lemma eta_ok_or_sat v : eta_ok v \/ cofix_sat v.
Proof.
case: v => [ρ n b|tag|tag vs|a vs|ρ defs i args|ρ defs i args|?|? ?];
  try by left => ? ? ? ? E; discriminate E.
case Hn: (nth_error defs i) => [[ty bd]|].
- case: (le_lt_dec #|(decompose_Llam bd).1| #|args|) => H.
  + by right; exists ρ, defs, i, args; split => // ty' bd'; rw Hn => -[_ <-].
  + left => ? ? ? ? [_ <- <- <-]; exists ty, bd, (decompose_Llam bd).1, (decompose_Llam bd).2.
    by split => //; split => //; case: (decompose_Llam bd).
- by right; exists ρ, defs, i, args; split => // ty' bd'; rw Hn.
Qed.

Lemma apply_whd3_is_fun (ge : glob_env) (R : rside) sl X h k d h' r v :
  whd_reads ge R sl X h d v -> apply_whd3 D (rs_side ge R) h k d h' r -> is_fun3 d = is_clos v.
Proof.
move=> Hd Ha; case: Ha Hd => [f h1 r1 _|w0 a stk h1 r1 _|w0 f0 o h1 r1 _|w0 cf0 o h1 r1 _] /=.
- by move=> [_ [ρ [n [b ->]]]].
- by move=> [_ [la [args [lh [lstk [-> _]]]]]].
- by move=> [_ [ρ [defs [i [args [-> _]]]]]].
- by move=> [_ [ρ [defs [i [args [-> _]]]]]].
Qed.

(** A snapshot stays one at larger slots: the store invariant is monotone
    in the slots ([VrelMono.store_inv_mono]), and the rest of a snapshot
    does not depend on them. *)
Lemma rsnap_slots_mono (ge : glob_env) (R : rside) sl sl' X h :
  (forall m, sl m -> sl' m) -> rsnap ge (ccode Σ) R sl X h -> rsnap ge (ccode Σ) R sl' X h.
Proof.
move=> Hsl [H1 H2 H3 H4]; split => //.
exact: (VrelMono.store_inv_mono _ _ _ _ _ _ _ Hsl _ _ _ H1).
Qed.

(** The snapshot of the heap of the copy of a block of fixpoints, at the
    slots [slots_fix sl k n] of its functions. *)
Lemma rsnap_slots_fix (ge : glob_env) (R : rside) sl X h k n :
  rsnap ge (ccode Σ) R sl X h -> rsnap ge (ccode Σ) R (slots_fix sl k n) X h.
Proof. by apply: rsnap_slots_mono => m Hm; left. Qed.

(** The node [cfix3]: two blocks of fixpoints. The types are read by
    [ConvL3Fix.fix_type_run], the bodies by [ConvL3Fix.fix_bodies_read]. *)
Lemma cfix3_typed k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2 :
  read_fix h1 f1 b1 i fs1 cs1 tcs1 inf1 -> read_fix h2 f2 b2 i fs2 cs2 tcs2 inf2 ->
  length tcs1 = length tcs2 ->
  Forall2 (fun c1 c2 => exists r, Model.operand (rs_prog ge1 R1) (c1 + 1) = Some r /\
                         Model.operand (rs_prog ge2 R2) (c2 + 1) = Some r) cs1 cs2 ->
  Forall2 (fun tc hr => run3 (rs_side ge1 R1) (fixtype_st tc (Model.ptr_word b1 (inf1 - 2)) h1) hr.1 hr.2)
    tcs1 tys1 ->
  Forall2 (fun tc hr => run3 (rs_side ge2 R2) (fixtype_st tc (Model.ptr_word b2 (inf2 - 2)) h2) hr.1 hr.2)
    tcs2 tys2 ->
  mk_fix_body3 (rs_side ge1 R1) h1 k fs1 cs1 inf1 h1' bs1 ->
  mk_fix_body3 (rs_side ge2 R2) h2 k fs2 cs2 inf2 h2' bs2 ->
  P_tys k tys1 tys2 -> P_funs (k + length tcs1) h1' bs1 h2' bs2 ->
  P_fix k h1 f1 h2 f2.
Proof.
move=> Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 IHt IHf
  sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hr1 Hr2 Hft1 Hft2.
have Hfw1 := so_fw_code _ _ _ _ HR1; have Hfw2 := so_fw_code _ _ _ _ HR2.
have [Ei1 [Hl1 [Einf1 [md1 [lbls1 [FVT1 [fvs1 [ws1 [Hfc1 [_ [Hwf1 [HFV1 [_ [Ecs1 [Efs1 [Hws1 _]]]]]]]]]]]]]]]] :=
  read_fix_reads ge1 R1 sl X1 h1 f1 ρ1 defs1 i1 b1 i fs1 cs1 tcs1 inf1 Hfw1 Hr1 Hrf1.
have [Ei2 [Hl2 [Einf2 [md2 [lbls2 [FVT2 [fvs2 [ws2 [Hfc2 [_ [Hwf2 [HFV2 [_ [Ecs2 [Efs2 [Hws2 _]]]]]]]]]]]]]]]] :=
  read_fix_reads ge2 R2 sl X2 h2 f2 ρ2 defs2 i2 b2 i fs2 cs2 tcs2 inf2 Hfw2 Hr2 Hrf2.
have Hnd : #|defs1| = #|defs2| by rw -Hl1 -Hl2.
split; first by rw -Ei1 -Ei2.
(* the recursive arguments *)
have Hrarg : map lf_rarg defs1 = map lf_rarg defs2.
{ apply: nth_error_ext => j; rw !nth_error_map.
  case E1: (nth_error defs1 j) => [d1|]; case E2: (nth_error defs2 j) => [d2|] //=.
  - have Hj : j < #|defs1| by apply/nth_error_Some; rw E1.
    have [l1 El1] : exists l, nth_error lbls1 j = Some l.
      case E: (nth_error lbls1 j) => [l|]; first by exists l.
      by move/nth_error_None: E; have [Hll _] := Hfc1; rw Hll; lia.
    have [l2 El2] : exists l, nth_error lbls2 j = Some l.
      case E: (nth_error lbls2 j) => [l|]; first by exists l.
      by move/nth_error_None: E; have [Hll _] := Hfc2; rw Hll; lia.
    have Ec1 : nth_error cs1 j = Some (prog_lpos ge1 (rs_lam R1) l1) by rw Ecs1 nth_error_map El1.
    have Ec2 : nth_error cs2 j = Some (prog_lpos ge2 (rs_lam R2) l2) by rw Ecs2 nth_error_map El2.
    have [c2 [Ec2' [r [Hop1 Hop2]]]] := Forall2_nth_error_Some _ _ Hra Ec1.
    rw Ec2 in Ec2'; case: Ec2' => ?; subst c2.
    have := fix_rarg_operand _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc1 E1 El1 Hwf1.
    have := fix_rarg_operand _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc2 E2 El2 Hwf2.
    rw /rs_side /= in Hop1 Hop2; rw Hop1 Hop2 => -[E2'] [E1'].
    by congr Some; lia.
  - by move/nth_error_None: E2; have := nth_error_Some_length E1; lia.
  - by move/nth_error_None: E1; have := nth_error_Some_length E2; lia. }
(* the types *)
have Htypes : forall ge R X h f ρ defs i0 args b fs cs tcs inf tys, ge_global ge ->
    side_ok ge D (ccode Σ) R -> rreads ge R sl X h f (Vfix ρ defs i0 []) -> rsnap ge (ccode Σ) R sl X h ->
    read_fix h f b i fs cs tcs inf -> length tcs = #|defs| ->
    fix_typed Σ sl k ρ defs i0 args ->
    Forall2 (fun tc hr => run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2)
      tcs tys ->
    exists vts, Forall2 (fun d vt => Tm ρ (lf_type d) vt) defs vts /\
      Forall2 (fun hr vt => exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\ rreads ge R sl X' hr.1 hr.2 vt /\
                 vready Σ sl k vt) tys vts.
{ move=> ge R X h f ρ defs i0 args b fs cs tcs inf tys GG HR Hr Hs Hrf Hl Hft Hty.
  apply: Forall2_build2; first by rw -(Forall2_length Hty) Hl.
  move=> j d hr Ed Ehr.
  have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  have [Hnw Hvr] := fix_type_reentry Σ wfΣ Hmk HPT sl k ρ defs i0 args j d Hft Ed.
  have [vt [Hev [X' [_ [Hs' Hrd]]]]] := fix_type_run ge D (ccode Σ) R sl X h f ρ defs i0 b i fs cs tcs inf
    j d tc hr.1 hr.2 (so_fw_code _ _ _ _ HR) HR Hr Hs Hrf Ed Etc Hrun Hnw.
  have Hev' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev.
  exists vt; split; first by split => //; apply: (machine_fixtype_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  by exists X'; do 2 (split => //); apply: Hvr. }
have [vts1 [Hvt1 Hrd1]] := Htypes ge1 R1 X1 h1 f1 ρ1 defs1 i1 args1 b1 fs1 cs1 tcs1 inf1 tys1 GG1 HR1 Hr1 Hs1
  Hrf1 Hl1 Hft1 Hty1.
have [vts2 [Hvt2 Hrd2]] := Htypes ge2 R2 X2 h2 f2 ρ2 defs2 i2 args2 b2 fs2 cs2 tcs2 inf2 tys2 GG2 HR2 Hr2 Hs2
  Hrf2 Hl2 Hft2 Hty2.
(* the bodies *)
have Hbodies : forall ge R X h f ρ defs i0 args b fs cs tcs inf h' bs,
    side_ok ge D (ccode Σ) R -> rreads ge R sl X h f (Vfix ρ defs i0 []) -> rsnap ge (ccode Σ) R sl X h ->
    read_fix h f b i fs cs tcs inf -> fix_typed Σ sl k ρ defs i0 args ->
    mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
    rsnap ge (ccode Σ) R (slots_fix sl k #|defs|) X h' /\
    Forall2 (body_ok Σ ge R (slots_fix sl k #|defs|) X h' (k + #|defs|)) bs (fix_bodies k ρ defs).
{ move=> ge R X h f ρ defs i0 args b fs cs tcs inf h' bs HR Hr Hs Hrf Hft Hmb.
  have [Hs' [Hlb Hbd]] := fix_bodies_read ge D (ccode Σ) R sl X h f ρ defs i0 b i fs cs tcs inf k h' bs
    (so_fw_code _ _ _ _ HR) HR Hr Hs Hrf Hmb.
  split; first exact: rsnap_slots_fix.
  apply: Forall2_of_nth; first by rw /fix_bodies length_map Hlb.
  move=> j w v Ew; rw /fix_bodies nth_error_map.
  case Ed: (nth_error defs j) => [d|] //= [<-].
  case Edc: (decompose_Llam (lf_body d)) => [ids b0].
  have [H0 Hpos] := Hbd j d ids b0 w Ed Edc Ew.
  case: (Nat.eq_dec #|ids| 0) => Hz; first by right; exact: H0 Hz.
  left; split; first exact: Hpos ltac:(lia).
  rw /fix_body_val Edc; split; last by do 3 eexists.
  exact: (fix_body_ready Σ wfΣ HPT (MB := MB) (SR := SR) sl k ρ defs i0 args j d ids b0 Hft Ed Edc ltac:(lia)). }
have [Hs1' Hb1] := Hbodies ge1 R1 X1 h1 f1 ρ1 defs1 i1 args1 b1 fs1 cs1 tcs1 inf1 h1' bs1 HR1 Hr1 Hs1 Hrf1
  Hft1 Hmb1.
have [Hs2' Hb2] := Hbodies ge2 R2 X2 h2 f2 ρ2 defs2 i2 args2 b2 fs2 cs2 tcs2 inf2 h2' bs2 HR2 Hr2 Hs2 Hrf2
  Hft2 Hmb2.
rw -Hnd in Hb2 Hs2'.
apply: (cfixw _ _ _ _ _ _ _ _ _ _ _ _ vts1 vts2 Hrarg Hvt1 Hvt2).
- exact: (IHt sl _ _ Hrd1 Hrd2).
- rw Hl1 in IHf; exact: (IHf _ _ _ _ _ Hs1' Hs2' Hb1 Hb2).
Qed.

(** The node [ccofix3]: two blocks of cofixpoints ([cofix_side] on each
    side). The cofixpoint [i] that [current_cofix3] finds by comparing
    the closures of the bodies is the cofixpoint of the L1 values: the
    closure read from the accumulator [l0 + j] of the block is the closure
    of the body [j] ([Sim.cofix_block]), and the bodies of a block start
    at distinct positions. The types run by [Vm.reduce_cofix] evaluate in
    L1 and read as their values ([ConvL3Fix.cofix_type_run], progress and
    readiness by [cofix_type_reentry]); each body run by [mk_cofix_body3]
    is the machine's run from [ConvM.cofix_body_state] in the snapshot
    extended with the self accumulator ([cofix_body_run]): it evaluates in
    L1 ([ConvM.cofix_body_back]), reads as its value
    ([ConvM.machine_cofix_body_of_ok]) and is ready at [k + n]
    ([cofix_body_reentry]). *)
Lemma ccofix3_typed k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 :
  read_cofix (rs_side ge1 R1) h1 cf1 fs1 tcs1 cfs1 -> read_cofix (rs_side ge2 R2) h2 cf2 fs2 tcs2 cfs2 ->
  current_cofix3 cf1 cfs1 i -> current_cofix3 cf2 cfs2 i ->
  length tcs1 = length tcs2 ->
  Forall2 (fun tc hr => run3 (rs_side ge1 R1) (fixtype_st tc cf1 h1) hr.1 hr.2) tcs1 tys1 ->
  Forall2 (fun tc hr => run3 (rs_side ge2 R2) (fixtype_st tc cf2 h2) hr.1 hr.2) tcs2 tys2 ->
  Forall2 (fun cfj hr => exists c, code_of h1 cfj = Some c /\
             mk_cofix_body3 D (rs_side ge1 R1) h1 k fs1 (length tcs1) c hr.1 hr.2) cfs1 bds1 ->
  Forall2 (fun cfj hr => exists c, code_of h2 cfj = Some c /\
             mk_cofix_body3 D (rs_side ge2 R2) h2 k fs2 (length tcs2) c hr.1 hr.2) cfs2 bds2 ->
  P_tys k tys1 tys2 -> P_tys (k + length tcs1) bds1 bds2 ->
  P_cofix k h1 cf1 h2 cf2.
Proof.
move=> Hrc1 Hrc2 Hcur1 Hcur2 Hn Hty1 Hty2 Hbd1 Hbd2 IHt IHb
  sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hr1 Hr2 Hct1 Hct2.
have [Hl1 [Ei1 [[vts1 [Hvt1 Hrd1]] [vbs1 [Hvb1 Hbr1]]]]] :=
  cofix_side Σ wfΣ Hmk HPT ge1 ge1 D Hgd1 R1 sl X1 h1 cf1 ρ1 defs1 i1 args1 k fs1 tcs1 cfs1 i tys1
    bds1 HR1 Hs1 Hr1 Hct1 Hrc1 Hcur1 Hty1 Hbd1.
have [Hl2 [Ei2 [[vts2 [Hvt2 Hrd2]] [vbs2 [Hvb2 Hbr2]]]]] :=
  cofix_side Σ wfΣ Hmk HPT ge2 ge1 D Hgd1 R2 sl X2 h2 cf2 ρ2 defs2 i2 args2 k fs2 tcs2 cfs2 i tys2
    bds2 HR2 Hs2 Hr2 Hct2 Hrc2 Hcur2 Hty2 Hbd2.
have Hnd : #|defs1| = #|defs2| by rw -Hl1 -Hl2.
split; first by rw -Ei1 -Ei2.
apply: (ccofixw _ _ _ _ _ _ _ _ _ _ _ _ vts1 vts2 vbs1 vbs2 Hnd Hvt1 Hvt2 _ Hvb1 Hvb2).
- exact: (IHt sl _ _ Hrd1 Hrd2).
- rw Hl1 in IHb; rw -Hnd in Hbr2; exact: (IHb sl _ _ Hbr1 Hbr2).
Qed.

(** ** The refinement *)

Theorem conv3_refines_typed_all :
  (forall pb k h1 w1 h2 w2, conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
   forall sl X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     rreads ge1 R1 sl X1 h1 w1 v1 -> rreads ge2 R2 sl X2 h2 w2 v2 ->
     vready Σ sl k v1 -> vready Σ sl k v2 -> conv_val_m ge1 Σ pb k v1 v2).
Proof.
apply: (conv3_mut (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2)
  (fun pb k h1 w1 h2 w2 _ => forall sl X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     rreads ge1 R1 sl X1 h1 w1 v1 -> rreads ge2 R2 sl X2 h2 w2 v2 ->
     vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_val_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 d1 h2 d2 _ => forall sl X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     whd_reads ge1 R1 sl X1 h1 d1 v1 -> whd_reads ge2 R2 sl X2 h2 d2 v2 ->
     whd_cofix_ok ge1 R1 sl X1 h1 d1 v1 -> whd_cofix_ok ge2 R2 sl X2 h2 d2 v2 ->
     vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_whd_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 f1 h2 f2 _ => forall sl X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     rreads ge1 R1 sl X1 h1 f1 v1 -> rreads ge2 R2 sl X2 h2 f2 v2 ->
     vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_fun_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 a1 s1 h2 a2 s2 _ => forall sl X1 X2 la1 ls1 la2 ls2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     atom_reads ge1 R1 h1 a1 la1 -> Forall2 (zip_reads ge1 R1 sl X1 h1) s1 ls1 ->
     atom_reads ge2 R2 h2 a2 la2 -> Forall2 (zip_reads ge2 R2 sl X2 h2) s2 ls2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_atom_with Σ Am Em Bm Tm TCm CBm pb k la1 ls1 la2 ls2)
  (fun k h1 s1 h2 s2 _ => forall sl X1 X2 ls1 ls2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     Forall2 (zip_reads ge1 R1 sl X1 h1) s1 ls1 -> Forall2 (zip_reads ge2 R2 sl X2 h2) s2 ls2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_stack_with Σ Am Em Bm Tm TCm CBm k ls1 ls2)
  (fun k h1 sw1 tc1 h2 sw2 tc2 rt _ => forall sl X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     rt = rtbl_z lrt -> incl lrt (Conv.rtbl Σ ci1) -> Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 ->
     sw_reads ge1 R1 sl X1 h1 ci1 ρ1 pt1 brs1 zw1 sw1 rt1 tc1 ->
     sw_reads ge2 R2 sl X2 h2 ci2 ρ2 pt2 brs2 zw2 sw2 rt2 tc2 ->
     sw_typed Σ sl k ci1 ρ1 pt1 brs1 -> sw_typed Σ sl k ci2 ρ2 pt2 brs2 ->
     conv_branches_with Σ Am Em Bm Tm TCm CBm k ρ1 brs1 ρ2 brs2 lrt)
  (fun k h1 ws1 h2 ws2 _ => forall sl X1 X2 vs1 vs2,
     rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
     Forall2 (rreadsU ge1 R1 sl X1 h1) ws1 vs1 -> Forall2 (rreadsU ge2 R2 sl X2 h2) ws2 vs2 ->
     (forall v, In v vs1 -> vready Σ sl k v) -> (forall v, In v vs2 -> vready Σ sl k v) ->
     conv_args_with Σ Am Em Bm Tm TCm CBm k vs1 vs2)
  (fun k h1 f1 h2 f2 _ => P_fix k h1 f1 h2 f2)
  (fun k h1 cf1 h2 cf2 _ => P_cofix k h1 cf1 h2 cf2)
  (fun k tys1 tys2 _ => P_tys k tys1 tys2)
  (fun k h1 bs1 h2 bs2 _ => P_funs k h1 bs1 h2 bs2)).
- (* c3_whd *)
  move=> pb k h1 w1 h2 w2 d1 d2 Hd1 Hd2 Hc IH sl X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 Hy1 Hy2.
  apply: cvw_whd; apply: (IH sl X1 X2) => //.
  + exact: whd_val3_reads_r Σ ge1 D sl R1 X1 h1 w1 v1 k d1 HR1 Hs1 Hr1 Hy1 Hd1
      (rreads_not_uinst ge1 _ _ _ _ _ _ Hr1).
  + exact: whd_val3_reads_r Σ ge2 D sl R2 X2 h2 w2 v2 k d2 HR2 Hs2 Hr2 Hy2 Hd2
      (rreads_not_uinst ge2 _ _ _ _ _ _ Hr2).
  + exact: whd_val3_cofix_ok Σ ge1 R1 sl X1 h1 w1 v1 d1 Hs1 Hr1 Hd1.
  + exact: whd_val3_cofix_ok Σ ge2 R2 sl X2 h2 w2 v2 d2 Hs2 Hr2 Hd2.
- (* cw3_prod *)
  move=> pb k h1 d1 c1 h2 d2 c2 _ IHd _ IHc sl X1 X2 v1 v2 Hs1 Hs2 [vd1 [vc1 [-> [Hd1 Hc1]]]]
    [vd2 [vc2 [-> [Hd2 Hc2]]]] _ _ Hy1 Hy2.
  have R1y := vready_block Σ _ _ _ _ Hy1; have R2y := vready_block Σ _ _ _ _ Hy2.
  apply: cww_prod.
  + by apply: (IHd sl X1 X2) => //; [apply: R1y|apply: R2y]; left.
  + by apply: (IHc sl X1 X2) => //; [apply: R1y|apply: R2y]; right; left.
- (* cw3_fun *)
  move=> pb k h1 f1 h2 f2 _ IH sl X1 X2 v1 v2 Hs1 Hs2 [Hr1 [ρ1 [n1 [b1 E1]]]] [Hr2 [ρ2 [n2 [b2 E2]]]]
    _ _ Hy1 Hy2.
  subst v1 v2; apply: cww_fun; exact: (IH sl X1 X2).
- (* cw3_const *)
  move=> pb k h1 h2 n sl X1 X2 v1 v2 _ _ [i1 [-> E1]] [i2 [-> E2]] *.
  have -> : i2 = i1 by rw -(PrimInt.int_of_immK i1) -(PrimInt.int_of_immK i2) -E1 -E2.
  exact: cww_int.
- (* cw3_block *)
  move=> pb k h1 h2 tag fs1 fs2 _ IH sl X1 X2 v1 v2 Hs1 Hs2 [t1 [vs1 [-> [Ht [Hb1 [Et1 /Forall2_rreads_U Hf1]]]]]]
    [t2 [vs2 [-> [_ [Hb2 [Et2 /Forall2_rreads_U Hf2]]]]]] _ _ Hy1 Hy2.
  apply: conv_whd_with_nest => //; first by apply: Nat2Z.inj; rw -Et1.
  apply: (IH sl X1 X2) => //; rw /nest_fields.
  + case: Nat.ltb => /=; first exact: (vready_block Σ _ _ _ _ Hy1).
    by move=> v [<-|Hv]; [exact: rd_int|exact: (vready_block Σ _ _ _ _ Hy1 v Hv)].
  + case: Nat.ltb => /=; first exact: (vready_block Σ _ _ _ _ Hy2).
    by move=> v [<-|Hv]; [exact: rd_int|exact: (vready_block Σ _ _ _ _ Hy2 v Hv)].
- (* cw3_accu *)
  move=> pb k h1 w1 a1 s1 h2 w2 a2 s2 Hca IH sl X1 X2 v1 v2 Hs1 Hs2
    [_ [la1 [args1 [lh1 [ls1 [E1 [Ew1 Hr1]]]]]]]
    [_ [la2 [args2 [lh2 [ls2 [E2 [Ew2 Hr2]]]]]]] _ _ Hy1 Hy2.
  subst v1 v2.
  have [/Hr1 [Ha1 Hz1] /Hr2 [Ha2 Hz2]] := conv_atom3_inst_ok D _ _ _ _ _ _ _ _ _ _ _ Hca.
  have Hz1' := accu_vready Σ sl _ _ _ _ _ Hy1 Ew1; have Hz2' := accu_vready Σ sl _ _ _ _ _ Hy2 Ew2.
  apply: cww_accu Ew1 Ew2 _.
  exact: (IH sl X1 X2).
- (* cw3_eta *)
  move=> pb k h1 d1 h2 d2 h1' r1 h2' r2 Hx Ha1 Ha2 Hc IH sl X1 X2 v1 v2 Hs1 Hs2 Hd1 Hd2 _ _ Hy1 Hy2.
  have Hx0 : xorb (is_clos v1) (is_clos v2).
    by move: (Hx); rw (apply_whd3_is_fun ge1 R1 sl X1 h1 k d1 h1' r1 v1 Hd1 Ha1)
      (apply_whd3_is_fun ge2 R2 sl X2 h2 k d2 h2' r2 v2 Hd2 Ha2).
  case: (eta_ok_or_sat v1) => [He1|Hs]; last by apply: cww_eta_cofix => //; left.
  case: (eta_ok_or_sat v2) => [He2|Hs]; last by apply: cww_eta_cofix => //; right.
  have [w1 [HA1 [[X1' [_ [Hs1' Hr1]]] [Hy1' E1]]]] :=
    eta_side_r Σ wfΣ Hmk HPT ge1 ge1 D Hgd1 R1 sl X1 h1 k d1 h1' r1 v1 HR1 Hs1 Hy1 Hd1 He1 Ha1.
  have [w2 [HA2 [[X2' [_ [Hs2' Hr2]]] [Hy2' E2]]]] :=
    eta_side_r Σ wfΣ Hmk HPT ge2 ge1 D Hgd1 R2 sl X2 h2 k d2 h2' r2 v2 HR2 Hs2 Hy2 Hd2 He2 Ha2.
  have Hx' : xorb (is_clos v1) (is_clos v2) by move: Hx; rw E1 E2.
  exact: (cww_eta _ _ _ _ _ _ _ _ _ _ _ w1 w2 Hx' HA1 HA2
    (IH sl X1' X2' _ _ Hs1' Hs2' Hr1 Hr2 Hy1' Hy2')).
- (* cw3_fix *)
  move=> pb k h1 w1 f1 h2 w2 f2 _ IHfix sl X1 X2 v1 v2 Hs1 Hs2
    [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]] [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]]
    _ _ Hy1 Hy2.
  subst v1 v2 args1 args2.
  inversion Hy1 as [| | | |? ? ? ? Hft1 _| | |]; inversion Hy2 as [| | | |? ? ? ? Hft2 _| | |]; subst.
  have [Ei Hcf] := IHfix sl X1 X2 ρ1 defs1 i1 [] ρ2 defs2 i2 [] Hs1 Hs2 Hf1 Hf2 Hft1 Hft2.
  subst i2; apply: cww_fix Hcf _; constructor.
- (* cw3_fix_app *)
  move=> pb k h1 w1 f1 a1 h2 w2 f2 a2 _ _ IHfix _ IHargs sl X1 X2 v1 v2 Hs1 Hs2
    [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]] [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]]
    _ _ Hy1 Hy2.
  subst v1 v2.
  inversion Hy1 as [| | | |? ? ? ? Hft1 Hya1| | |]; inversion Hy2 as [| | | |? ? ? ? Hft2 Hya2| | |]; subst.
  have [Ei Hcf] := IHfix sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hf1 Hf2 Hft1 Hft2.
  subst i2; apply: cww_fix Hcf _.
  exact: (IHargs sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_U ge1 _ _ _ _ _ _ Ea1) (Forall2_rreads_U ge2 _ _ _ _ _ _ Ea2) Hya1 Hya2).
- (* cw3_cofix *)
  move=> pb k h1 w1 cf1 h2 w2 cf2 _ IHcofix sl X1 X2 v1 v2 Hs1 Hs2
    [_ [ρ1 [defs1 [i1 [args1 [E1 Ea1]]]]]] [_ [ρ2 [defs2 [i2 [args2 [E2 Ea2]]]]]] Hc1 Hc2 Hy1 Hy2.
  subst v1 v2 args1 args2.
  inversion Hy1 as [| | | | |? ? ? ? Hct1 _| |]; inversion Hy2 as [| | | | |? ? ? ? Hct2 _| |]; subst.
  have [Ei Hcf] := IHcofix sl X1 X2 ρ1 defs1 i1 [] ρ2 defs2 i2 [] Hs1 Hs2
    (Hc1 _ _ _ _ erefl) (Hc2 _ _ _ _ erefl) Hct1 Hct2.
  subst i2; apply: cww_cofix Hcf _; constructor.
- (* cw3_cofix_app *)
  move=> pb k h1 w1 cf1 a1 h2 w2 cf2 a2 _ _ IHcofix _ IHargs sl X1 X2 v1 v2 Hs1 Hs2
    [_ [ρ1 [defs1 [i1 [args1 [E1 Ea1]]]]]] [_ [ρ2 [defs2 [i2 [args2 [E2 Ea2]]]]]] Hc1 Hc2 Hy1 Hy2.
  subst v1 v2.
  inversion Hy1 as [| | | | |? ? ? ? Hct1 Hya1| |]; inversion Hy2 as [| | | | |? ? ? ? Hct2 Hya2| |]; subst.
  have [Ei Hcf] := IHcofix sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2
    (Hc1 _ _ _ _ erefl) (Hc2 _ _ _ _ erefl) Hct1 Hct2.
  subst i2; apply: cww_cofix Hcf _.
  exact: (IHargs sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_U ge1 _ _ _ _ _ _ Ea1) (Forall2_rreads_U ge2 _ _ _ _ _ _ Ea2) Hya1 Hya2).
- (* cw3_array *)
  move=> pb k h1 es1 d1 h2 es2 d2 _ _ IHa _ IHd sl X1 X2 v1 v2 Hs1 Hs2 [vs1 [vd1 [-> [He1 Hd1]]]]
    [vs2 [vd2 [-> [He2 Hd2]]]] _ _ Hy1 Hy2.
  inversion Hy1 as [| | | | | | |? ? Hye1 Hyd1]; inversion Hy2 as [| | | | | | |? ? Hye2 Hyd2]; subst.
  apply: cww_array; last exact: (IHd sl X1 X2).
  by apply: (IHa sl X1 X2) => //; apply: Forall2_rreads_U.
- (* cf3 *)
  move=> pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 _ IH sl X1 X2 v1 v2
    Hs1 Hs2 Hr1 Hr2 Hy1 Hy2.
  have [_ [ρ1 [n1 [b1 E1]]]] := whd_val3_reads_r Σ ge1 D sl R1 X1 h1 f1 v1 k _ HR1 Hs1 Hr1 Hy1 Hw1
    (rreads_not_uinst ge1 _ _ _ _ _ _ Hr1).
  have [_ [ρ2 [n2 [b2 E2]]]] := whd_val3_reads_r Σ ge2 D sl R2 X2 h2 f2 v2 k _ HR2 Hs2 Hr2 Hy2 Hw2
    (rreads_not_uinst ge2 _ _ _ _ _ _ Hr2).
  subst v1 v2.
  have [Ea1 Hn1] := clos_arity_reads Σ ge1 D R1 sl X1 h1 f1 ρ1 n1 b1 a1 HR1 Hr1 Ha1.
  have [Ea2 Hn2] := clos_arity_reads Σ ge2 D R2 sl X2 h2 f2 ρ2 n2 b2 a2 HR2 Hr2 Ha2.
  have Em : Z.to_nat (Z.min a1 a2) = Nat.min n1 n2 by subst; lia.
  rw Em in Hap1 Hap2 IH.
  have [w1 [HA1 [[X1' [_ [Hs1' Hr1']]] Hy1']]] :=
    fun_side_r Σ wfΣ Hmk HPT ge1 ge1 D Hgd1 R1 sl X1 h1 k f1 ρ1 n1 b1 (Nat.min n1 n2)
    h1' r1 HR1 Hs1 Hy1 Hr1 ltac:(lia) ltac:(lia) Hap1.
  have [w2 [HA2 [[X2' [_ [Hs2' Hr2']]] Hy2']]] :=
    fun_side_r Σ wfΣ Hmk HPT ge2 ge1 D Hgd1 R2 sl X2 h2 k f2 ρ2 n2 b2 (Nat.min n1 n2)
    h2' r2 HR2 Hs2 Hy2 Hr2 ltac:(lia) ltac:(lia) Hap2.
  apply: (cfw_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2) HA1 HA2 _.
  exact: (IH sl X1' X2').
- (* ca3_ind *)
  move=> pb k h1 p1 s1 h2 p2 s2 ind Hp1 Hp2 Hc _ IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  case: la1 Ha1 => // ind1 /= E1; case: la2 Ha2 => // ind2 /= E2.
  subst p1 p2.
  have <- := so_ind ge1 D _ R1 HR1 _ _ Hp1; have <- := so_ind ge2 D _ R2 HR2 _ _ Hp2.
  apply: caw_ind; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl X1 X2).
- (* ca3_rel *)
  move=> pb k h1 p1 s1 h2 p2 s2 n Hp1 Hp2 Hc _ IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  case: la1 Ha1 => [l1|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn1] Ha1.
  2-6: by case: Hp1 Ha1 => [? ? _|?] [].
  (* a constant's payload does not decode as a [RelKey] *)
  2: case: Hp1 Ha1 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR1 _ _ _ Hd).
  case: la2 Ha2 => [l2|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn2] Ha2.
  2-6: by case: Hp2 Ha2 => [? ? _|?] [].
  2: case: Hp2 Ha2 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR2 _ _ _ Hd).
  have E1 := atom_reads_rel ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_rel ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2; subst l1 l2.
  apply: caw_rel; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl X1 X2).
- (* ca3_const *)
  move=> pb k h1 p1 s1 h2 p2 s2 kn Hp1 Hp2 Hc _ IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  (* a payload that decodes as a constant reads as that constant *)
  have -> := atom_reads_const ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have -> := atom_reads_const ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2.
  apply: caw_const; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl X1 X2).
- (* ca3_sort *)
  move=> pb k h1 p1 s1 h2 p2 s2 so1 so2 Hp1 Hp2 Hso sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  case: la1 Ha1 => // s1' /= E1; case: la2 Ha2 => // s2' /= E2; subst p1 p2.
  have E1 := so_sort ge1 D _ R1 HR1 _ _ Hp1; have E2 := so_sort ge2 D _ R2 HR2 _ _ Hp2; subst.
  exact: caw_sort.
- (* ca3_sort_inst *)
  move=> pb k h1 a1 s1 h2 a2 s2 so1 so2 Hp1 Hp2 Hso sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  rw (atom_reads_sort ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1).
  rw (atom_reads_sort ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2).
  exact: caw_sort.
- (* ca3_const_inst *)
  move=> pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa
    sl X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2 Hy1 Hy2.
  have -> := atom_reads_const ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have -> := atom_reads_const ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2.
  have Hc' : compare_stack lz1 lz2 by exact: compare_stack_reads Hc Hz1 Hz2.
  inversion Hz1 as [|? z1 ? lz1' Hza1 Hzs1]; subst; clear Hz1.
  inversion Hz2 as [|? z2 ? lz2' Hza2 Hzs2]; subst; clear Hz2.
  case: z1 Hza1 Hc' Hy1 => //= vs1 Hv1 Hc' Hy1; case: z2 Hza2 Hc' Hy2 => //= vs2 Hv2 Hc' Hy2.
  inversion Hv1 as [|? v1 ? vargs1 Hr1 Hrs1]; subst; clear Hv1.
  inversion Hv2 as [|? v2 ? vargs2 Hr2 Hrs2]; subst; clear Hv2.
  have E1 := rreads_dec_inst ge1 D (ccode Σ) R1 sl X1 h1 _ _ _ HR1 Hs1 Hr1 Hi1.
  have E2 := rreads_dec_inst ge2 D (ccode Σ) R2 sl X2 h2 _ _ _ HR2 Hs2 Hr2 Hi2; subst.
  inversion Hy1 as [|? ? Hya1 Hys1]; inversion Hy2 as [|? ? Hya2 Hys2]; subst.
  apply: caw_const_inst => //; first exact: inst_conv3_cmp.
  + exact: (IHs sl X1 X2).
  + by apply: (IHa sl X1 X2) => // v Hv; [apply: Hya1|apply: Hya2]; right.
- (* ca3_ind_inst *)
  move=> pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa
    sl X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2 Hy1 Hy2.
  case: la1 Ha1 => // ind1 /= E1; case: la2 Ha2 => // ind2 /= E2.
  subst p1 p2.
  have <- := so_ind ge1 D _ R1 HR1 _ _ Hp1; have <- := so_ind ge2 D _ R2 HR2 _ _ Hp2.
  have Hc' : compare_stack lz1 lz2 by exact: compare_stack_reads Hc Hz1 Hz2.
  inversion Hz1 as [|? z1 ? lz1' Hza1 Hzs1]; subst; clear Hz1.
  inversion Hz2 as [|? z2 ? lz2' Hza2 Hzs2]; subst; clear Hz2.
  case: z1 Hza1 Hc' Hy1 => //= vs1 Hv1 Hc' Hy1; case: z2 Hza2 Hc' Hy2 => //= vs2 Hv2 Hc' Hy2.
  inversion Hv1 as [|? v1 ? vargs1 Hr1 Hrs1]; subst; clear Hv1.
  inversion Hv2 as [|? v2 ? vargs2 Hr2 Hrs2]; subst; clear Hv2.
  have E1 := rreads_dec_inst ge1 D (ccode Σ) R1 sl X1 h1 _ _ _ HR1 Hs1 Hr1 Hi1.
  have E2 := rreads_dec_inst ge2 D (ccode Σ) R2 sl X2 h2 _ _ _ HR2 Hs2 Hr2 Hi2; subst.
  inversion Hy1 as [|? ? Hya1 Hys1]; inversion Hy2 as [|? ? Hya2 Hys2]; subst.
  apply: caw_ind_inst => //; first exact: inst_conv3_cmp.
  + exact: (IHs sl X1 X2).
  + by apply: (IHa sl X1 X2) => // v Hv; [apply: Hya1|apply: Hya2]; right.
- (* cs3_nil *)
  by move=> k h1 h2 sl X1 X2 ls1 ls2 _ _ H1 H2; inversion H1; inversion H2; subst => *; apply: csw_nil.
- (* cs3_app *)
  move=> k h1 a1 s1 h2 a2 s2 _ IHa _ IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // vs1 /= Hz1 /Forall_cons_iff [Hr1 Hy1].
  case: l2 Hz2 Hy2 => // vs2 /= Hz2 /Forall_cons_iff [Hr2 Hy2].
  by apply: csw_app; [apply: (IHa sl X1 X2)|apply: (IHs sl X1 X2)].
- (* cs3_switch *)
  move=> k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 Hsw1 Hsw2 Han1 Han2 Ert
    Ht1 Ht2 _ IHt _ IHb _ IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  subst rt2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // ci1 ρ1 pt1 brs1 /= [acc1 [xacc1 [xz1 [Har1 Hrz1]]]] /Forall_cons_iff [Hsr1 Hy1].
  case: l2 Hz2 Hy2 => // ci2 ρ2 pt2 brs2 /= [acc2 [xacc2 [xz2 [Har2 Hrz2]]]] /Forall_cons_iff [Hsr2 Hy2].
  have Hf1 := arel_rtbl_fits_typed Σ ge1 _ _ _ _ _ _ _ _ _ _ _ Har1 Hsr1.
  have Hf2 := arel_rtbl_fits_typed Σ ge2 _ _ _ _ _ _ _ _ _ _ _ Har2 Hsr2.
  have Er1 := read_annot_rtbl ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Han1
    ltac:(by rw Hrtbl1).
  have Er2 := read_annot_rtbl ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Han2
    ltac:(by rw Hrtbl2).
  rw Hrtbl1 in Er1; rw Hrtbl2 in Er2.
  have Ec : Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 by apply: rtbl_z_inj; rw -Er1 -Er2.
  have [Hnw1 Hvt1] := sw_type_reentry Σ wfΣ Hmk HPT sl k ci1 ρ1 pt1 brs1 Hsr1.
  have [Hnw2 Hvt2] := sw_type_reentry Σ wfΣ Hmk HPT sl k ci2 ρ2 pt2 brs2 Hsr2.
  have [vt1' Hev1] := back_type3 ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hs1
    Ht1 Hnw1.
  have [vt2' Hev2] := back_type3 ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hs2
    Ht2 Hnw2.
  have [X1' [_ [Hs1' Hrt1]]] := reentry_type ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1
    Hrz1 Hsw1 Hs1 Ht1 Hev1.
  have [X2' [_ [Hs2' Hrt2]]] := reentry_type ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2
    Hrz2 Hsw2 Hs2 Ht2 Hev2.
  have Hev1' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev1; have Hev2' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev2.
  apply: (csw_switch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vt1' vt2') => //.
  + by split => //; apply: (machine_type_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + by split => //; apply: (machine_type_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + apply: (IHt sl X1' X2') => //; apply: (vready_of_typed Σ wfΣ HPT).
    * by case: (Hvt1 _ Hev1') => [H|[n [b H]]]; [left|right; exists ρ1, n, b].
    * by case: (Hvt2 _ Hev2') => [H|[n [b H]]]; [left|right; exists ρ2, n, b].
  + apply: (IHb sl X1 X2 (Conv.rtbl Σ ci1) ci1 ρ1 pt1 brs1 z1 rt1 ci2 ρ2 pt2 brs2 z2 rt1 Hs1 Hs2 Er1
      (incl_refl _) Ec _ _ Hsr1 Hsr2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
  + exact: (IHs sl X1 X2).
- (* cs3_fix *)
  move=> k h1 f1 a1 s1 h2 f2 a2 s2 _ IHfix _ IHargs _ IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => [?|ρ1 defs1 i1 args1|? ? ? ?|?] /= Hz1 Hy1; try by case: Hz1.
  case: l2 Hz2 Hy2 => [?|ρ2 defs2 i2 args2|? ? ? ?|?] /= Hz2 Hy2; try by case: Hz2.
  move: Hz1 Hz2 Hy1 Hy2 => [Hf1 Ha1] [Hf2 Ha2] /Forall_cons_iff [[Hft1 Hya1] Hy1]
    /Forall_cons_iff [[Hft2 Hya2] Hy2].
  have [Ei Hcf] := IHfix sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hf1 Hf2 Hft1 Hft2.
  subst i2; apply: csw_fix Hcf _ _.
  + exact: (IHargs sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_U ge1 _ _ _ _ _ _ Ha1) (Forall2_rreads_U ge2 _ _ _ _ _ _ Ha2) Hya1 Hya2).
  + exact: (IHs sl X1 X2 _ _ Hs1 Hs2 H1' H2' Hy1 Hy2).
- (* cs3_proj: the same index *)
  move=> k h1 n s1 h2 s2 _ IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // m1 /= E1 /Forall_cons_iff [_ Hy1].
  case: l2 Hz2 Hy2 => // m2 /= E2 /Forall_cons_iff [_ Hy2].
  have Em : m1 = m2 by lia.
  by subst; apply: csw_proj; apply: (IHs sl X1 X2).
- (* cb3_nil *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 sl X1 X2 [|[? ?] ?] // *; apply: cbw_nil.
- (* cb3_cons *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 Hb1 Hb2 Has1 Has2 _ IHc _ IHb
    sl X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2 Elrt Hin Ec
    [acc1 [xacc1 [xz1 [Har1 [Hrz1 [Hsw1 Han1]]]]]] [acc2 [xacc2 [xz2 [Har2 [Hrz2 [Hsw2 Han2]]]]]]
    Hsr1 Hsr2.
  have [lt [la [lrt' [E [Et [Ea Ert]]]]]] := rtbl_z_cons _ _ _ _ Elrt; subst lrt tag ar.
  have Hin1 : In (lt, la) (Conv.rtbl Σ ci1) by apply: Hin; left.
  have Hin2 : In (lt, la) (Conv.rtbl Σ ci2) by rw -Ec.
  have Htg1 := rtbl_fits_tag _ _ _ (arel_rtbl_fits_typed Σ ge1 _ _ _ _ _ _ _ _ _ _ _ Har1 Hsr1) Hin1.
  have Htg2 := rtbl_fits_tag _ _ _ (arel_rtbl_fits_typed Σ ge2 _ _ _ _ _ _ _ _ _ _ _ Har2 Hsr2) Hin2.
  have [Hsafe1 [Htb1 Hres1]] := sw_branch_reentry Σ wfΣ Hmk HPT sl k ci1 ρ1 pt1 brs1 lt la Hsr1 Hin1.
  have [Hsafe2 [Htb2 Hres2]] := sw_branch_reentry Σ wfΣ Hmk HPT sl k ci2 ρ2 pt2 brs2 lt la Hsr2 Hin2.
  have [w1 Hw1] := back_branch3 ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1
    Hrz1 Hsw1 Han1 Hs1 Hb1 Has1 Hsafe1 Htg1.
  have [w2 Hw2] := back_branch3 ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2
    Hrz2 Hsw2 Han2 Hs2 Hb2 Has2 Hsafe2 Htg2.
  have [X1' [_ [Hs1' Hr1]]] := reentry_branch ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ HR1 Har1 Hrz1 Hsw1 Han1 Hs1 Hb1 Has1 Hw1 Htg1.
  have [X2' [_ [Hs2' Hr2]]] := reentry_branch ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ HR2 Har2 Hrz2 Hsw2 Han2 Hs2 Hb2 Has2 Hw2 Htg2.
  have Hw1' := run_switch_sl_ok _ _ _ _ _ _ Hw1; have Hw2' := run_switch_sl_ok _ _ _ _ _ _ Hw2.
  apply: (cbw_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2).
  + by split => //; apply: (machine_branch_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + by split => //; apply: (machine_branch_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + rw Nat2Z.id in IHc; apply: (IHc sl X1' X2') => //; apply: (vready_of_typed Σ wfΣ HPT); left;
      [exact: Hres1 Hw1'|exact: Hres2 Hw2'].
  + apply: (IHb sl X1 X2 lrt' ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2 Ert
      (fun x Hx => Hin x (or_intror Hx)) Ec _ _ Hsr1 Hsr2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
- (* ca3_nil *)
  by move=> k h1 h2 sl X1 X2 vs1 vs2 _ _ H1 H2; inversion H1; inversion H2; subst => *; apply: cargsw_nil.
- (* ca3_cons *)
  move=> k h1 w1 ws1 h2 w2 ws2 Hc IHw _ IHws sl X1 X2 vs1 vs2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? v1 ? vs1' Hr1 H1']; subst; clear H1.
  inversion H2 as [|? v2 ? vs2' Hr2 H2']; subst; clear H2.
  apply: cargsw_cons.
  + by apply: (IHw sl X1 X2 _ _ Hs1 Hs2 (conv3_reads_l ge1 D _ _ _ _ _ R1 _ _ _ _ _ _ _ Hr1 Hc)
             (conv3_reads_r ge2 D _ _ _ _ _ R2 _ _ _ _ _ _ _ Hr2 Hc)); [apply: Hy1|apply: Hy2]; left.
  + by apply: (IHws sl X1 X2) => // v Hv; [apply: Hy1|apply: Hy2]; right.
- (* cfix3 *)
  move=> k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2
    Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 _ IHt _ IHf.
  exact: cfix3_typed Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 IHt IHf.
- (* ccofix3 *)
  move=> k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 Hrc1 Hrc2 Hcur1 Hcur2 Hn
    Hty1 Hty2 Hbd1 Hbd2 _ IHt _ IHb.
  exact: ccofix3_typed Hrc1 Hrc2 Hcur1 Hcur2 Hn Hty1 Hty2 Hbd1 Hbd2 IHt IHb.
- (* ct3_nil *)
  by move=> k sl vts1 vts2 H1 H2; inversion H1; inversion H2; constructor.
- (* ct3_cons *)
  move=> k h1 w1 t1 h2 w2 t2 _ IHc _ IHt sl vts1 vts2 H1 H2.
  inversion H1 as [|? vt1 ? vts1' [X1 [Hs1 [Hr1 Hy1]]] H1']; subst.
  inversion H2 as [|? vt2 ? vts2' [X2 [Hs2 [Hr2 Hy2]]] H2']; subst.
  apply: cargsw_cons; first exact: (IHc sl X1 X2 _ _ Hs1 Hs2 Hr1 Hr2 Hy1 Hy2).
  exact: (IHt sl _ _ H1' H2').
- (* cfs3_nil *)
  by move=> k h1 h2 sl X1 X2 vs1 vs2 _ _ H1 H2; inversion H1; inversion H2; constructor.
- (* cfs3_cons *)
  move=> k h1 f1 fs1 h2 f2 fs2 Hcf IHcf _ IHfs sl X1 X2 vs1 vs2 Hs1 Hs2 H1 H2.
  inversion H1 as [|? v1 ? vs1' Hb1 H1']; subst.
  inversion H2 as [|? v2 ? vs2' Hb2 H2']; subst.
  case: Hb1 => [[Hr1 [Hy1 [ρ1 [n1 [b1 E1]]]]]|Hz1]; last first.
    by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha1; rw Hz1 => -[?]; lia.
  case: Hb2 => [[Hr2 [Hy2 [ρ2 [n2 [b2 E2]]]]]|Hz2]; last first.
    by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha2; rw Hz2 => -[?]; lia.
  subst v1 v2; apply: cargsw_cons.
  + by apply: cvw_whd; apply: cww_fun; exact: (IHcf sl X1 X2 _ _ Hs1 Hs2 Hr1 Hr2 Hy1 Hy2).
  + exact: (IHfs sl X1 X2 _ _ Hs1 Hs2 H1' H2').
Qed.

Theorem conv3_refines_typed pb k h1 w1 h2 w2 X1 X2 v1 v2 :
  conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
  rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
  rreads ge1 R1 noslot X1 h1 w1 v1 -> rreads ge2 R2 noslot X2 h2 w2 v2 ->
  vready Σ noslot k v1 -> vready Σ noslot k v2 -> conv_val_m ge1 Σ pb k v1 v2.
Proof. move=> H; exact: (conv3_refines_typed_all pb k h1 w1 h2 w2 H noslot). Qed.

End Sound.

End PrimTable.
