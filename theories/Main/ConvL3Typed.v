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
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICWeakeningTyp PCUICGeneration.
From VMC.Machine Require Values Machine.
From VMC.Machine Require Import Opcodes.
From VMC.Compile Require SimEmit.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack Progress.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvM ConvL3Read ConvL3Code ConvL3Whd
  ConvL3Reentry ConvL3Sound ReadyDefs ReadyClos ReadySwitch ConvL3Back ReadyFix ConvL3Fix.
From VMC.Lambda   Require Import Syntax Eval ConvLift Conv Denote OtrInst OptimizeCorrect Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.

(** ** Readiness is kept under more fresh variables *)

Scheme vready_mut := Induction for vready Sort Prop
  with aready_mut := Induction for aready Sort Prop.

Section Weaken.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Variable (sl : nat -> Prop).

Lemma typed_at_weaken K j v : typed_at Σ sl K v -> ok K v -> typed_at Σ sl (K + j) v.
Proof.
move=> [Ξ [t [HK [Hd [[T HT] Hsl]]]]] Ho.
have Hw : wf_local Σ (Ξ ,,, sprop_ctx j) by apply: wf_local_sprop; exact: typing_wf_local HT.
exists (Ξ ,,, sprop_ctx j), (lift j 0 t).
split; first by rw app_context_length sprop_ctx_length HK; lia.
split; first by have := den_liftk Σ K 0 j v t; rw !Nat.add_0_r; apply.
split; last exact: slots_ok_app Σ wfΣ sl _ _ Hw Hsl.
exists (lift0 j T).
by have := weakening Σ Ξ (sprop_ctx j) _ _ wfΣ Hw HT; rw sprop_ctx_length.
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
have H := vready_mut _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
have H' := aready_mut _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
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


(** ** The stack of an accumulator, and head normal forms *)

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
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
clear Hr Hargs; case: a Ha Hs' => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs|n acc|kn] Ha Hs' /=;
  try by [].
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''] Ha //=.
  have [Hr' [_ Hsw]] := aready_switch_inv _ _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''] Ha //=.
  have [Hr' [_ [Hft Hfa]]] := aready_fix_inv _ _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''] Ha //=.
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
move=> H; apply: (aready_mut _ Σ sl k (fun v _ => forall a args, v = Vaccu a args -> scrut_ok sl a)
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
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R sl X h d v.
Proof.
move=> Hok Hs Hrd Hr Hw; apply: (whd_val3_reads_gen ge D (ccode Σ) R sl X h w v d Hok Hs Hrd _ Hw).
by move=> la args Ev; subst v; apply: aready_scrut; exact: (vready_accu_inv _ _ _ Hr).1.
Qed.

End Whd.

(** ** The refinement *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ).
Variables (ge : glob_env) (D : odec).

#[local] Abbreviation apply_ok := (apply_ok (ccode Σ)).
#[local] Abbreviation eval_ok := (eval_ok (ccode Σ)).
#[local] Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).
#[local] Abbreviation fixok := (fixok (ccode Σ)).
#[local] Abbreviation swok := (swok (ccode Σ)).
#[local] Abbreviation apply_sl := (apply_sl (ccode Σ)).
#[local] Abbreviation eval_sl := (eval_sl (ccode Σ)).
#[local] Abbreviation run_switch_sl := (run_switch_sl (ccode Σ)).
#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply ge Σ f vs v).

Lemma vready_block sl k t vs : vready Σ sl k (Vblock t vs) -> forall v, In v vs -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

(** The values of the re-entries are ready. *)
Lemma vready_of_typed sl K v :
  (typed_at Σ sl K v /\ ok K v /\ fixok v /\ swok v) \/
  (exists ρ n b, v = Vclos ρ n b /\ clos_typed Σ sl K ρ n b) -> vready Σ sl K v.
Proof.
case=> [[Ht [Ho [Hf Hs]]]|[ρ [n [b [-> Hc]]]]]; last by constructor.
exact: typed_vready Σ wfΣ sl K v Ht Ho Hf Hs.
Qed.

(** [apply_whd3]: one fresh variable, the eta case. *)
Lemma eta_side_r (R : rside) sl X h k d h' r v :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> vready Σ sl k v ->
  whd_reads ge R sl X h d v -> apply_whd3 D (rs_side ge R) h k d h' r ->
  exists w, Am v [fresh_var k] w /\ rpost ge (ccode Σ) R sl X h' r w /\
    vready Σ sl (S k) w /\ is_fun3 d = is_clos v.
Proof.
(* TODO cofix Main: as [ConvL3Sound.eta_side]: the old proof (below) with snapshots,
   and eta on a cofixpoint (the run of the accumulator of a cell). *)
Admitted.
(* OLD PROOF:
move=> Hok Hg Hy Hd Ha.
have [f [Hf [Haf [E Hw]]]] : exists f, rreads ge R sl h f v /\
    apply_fresh3 D (rs_side ge R) h f k 1 h' r /\
    is_fun3 d = is_clos v /\ exists w, apply_sl sl v [fresh_var k] w /\ vready Σ sl (S k) w.
{ case: Ha Hd => [f h1 r1 Haf|w0 a stk h1 r1 Haf|w0 f0 o h1 r1 Haf] /=.
  - move=> [Hr [ρ [n [b Ev]]]]; subst v; exists f; do 3 (split => //).
    inversion Hy as [ρ' n' b' Hc| | | | |]; subst.
    have [Hnw Hres] := clos_reentry Σ wfΣ Hmk sl k ρ n b 1 Hc ltac:(lia) ltac:(case: Hc; lia).
    have [w Hw] := back_apply3 ge D (ccode Σ) R sl h f _ k 1 h1 r1 Hok Hr Hg Haf ltac:(lia) Hnw.
    exists w; split => //; rw -Nat.add_1_r; apply: Hres.
    exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
  - move=> [Hr [la [args [lh [lstk [Ev _]]]]]]; subst v; exists w0; do 3 (split => //).
    exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: sl_apply_accu.
    inversion Hy as [| | |a' args' Ha' Hargs| |]; subst.
    rw -Nat.add_1_r; apply: rd_accu; first exact: (vready_weaken_all Σ wfΣ sl k 1).2.
    move=> v; rw in_app_iff => -[Hv|[<-|//]]; first exact: vready_weaken Σ wfΣ sl _ _ _ (Hargs _ Hv).
    exact: vready_fresh.
  - (* a fixpoint ([apply_whd] on [Vfix]) *)
    move=> [Hr [ρ [defs [i [args [Ev _]]]]]]; rw Ev in Hy Hr *; exists w0.
    do 3 (split => //).
    inversion Hy as [| | | |? ? ? ? Hft _|]; subst.
    have [Hnw Hres] := fix_eta_reentry Σ wfΣ Hmk sl k ρ defs i args Hft.
    have [w Hw] := back_apply3 ge D (ccode Σ) R sl h w0 _ k 1 h1 r1 Hok Hr Hg Haf ltac:(lia) Hnw.
    exists w; split => //; apply: Hres.
    exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw. }
have [w [Hok1 Hy']] := Hw.
have [Hr' Hg'] := reentry_apply ge D (ccode Σ) R sl h f v k 1 h' r w Hok Hf Hg Haf Hok1.
exists w; split; last by [].
have Hok1' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hok1.
by split => //; apply: (machine_apply_of_ok ge Σ (so_const_gd _ _ _ _ Hok)).
Qed.
*)

(** [decompose_vfun2] on one side: [m] fresh variables. *)
Lemma fun_side_r (R : rside) sl X h k f ρ n b m h' r :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> vready Σ sl k (Vclos ρ n b) ->
  rreads ge R sl X h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rpost ge (ccode Σ) R sl X h' r w /\
    vready Σ sl (k + m) w.
Proof.
move=> Hok Hg Hy Hf Hm Hmn Haf.
inversion Hy as [ρ' n' b' Hc| | | | |]; subst.
have [Hnw Hres] := clos_reentry Σ wfΣ Hmk sl k ρ n b m Hc Hm Hmn.
have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h f _ k m h' r Hok Hf Hg Haf Hm Hnw.
have Hp := reentry_apply ge D (ccode Σ) R sl X h f _ k m h' r w Hok Hf Hg Haf Hw.
have Hw' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
exists w; split; first by split => //; apply: (machine_apply_of_ok ge Σ (so_const_gd _ _ _ _ Hok)).
by split => //; apply: Hres.
Qed.

#[local] Abbreviation Em := (fun ρ t v => eval_ok ρ t v /\ machine_type ge Σ ρ t v).
#[local] Abbreviation Bm :=
  (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ge Σ ρ brs a v).
#[local] Abbreviation Tm := (fun ρ t v => eval_ok ρ t v /\ machine_fixtype ge Σ ρ t v).

(** A body of [mk_fix_body]'s copy: read as the closure of [fix_bodies],
    or of arity 0 ([decompose_vfun2] asserts against it). *)
Definition body_ok (R : rside) sl X h K w v : Prop :=
  (rreads ge R sl X h w v /\ vready Σ sl K v /\ exists ρ n b, v = Vclos ρ n b) \/
  closure_arity3 (rs_side ge R) h w = Some 0%Z.

Lemma Forall2_of_nth {A B} (P : A -> B -> Prop) l1 l2 :
  #|l1| = #|l2| -> (forall j a b, nth_error l1 j = Some a -> nth_error l2 j = Some b -> P a b) ->
  Forall2 P l1 l2.
Proof.
elim: l1 l2 => [|a l1 IH] [|b l2] //= [Hl] H; constructor.
- exact: H 0 _ _ erefl erefl.
- by apply: IH => // j; exact: H (S j).
Qed.

Lemma Forall2_build2 {A B C} (Q1 : A -> C -> Prop) (Q2 : B -> C -> Prop) la lb :
  #|la| = #|lb| ->
  (forall j a b, nth_error la j = Some a -> nth_error lb j = Some b -> exists c, Q1 a c /\ Q2 b c) ->
  exists lc, Forall2 Q1 la lc /\ Forall2 Q2 lb lc.
Proof.
elim: la lb => [|a la IH] [|b lb] //=.
- by move=> _ _; exists [].
- move=> [Hl] H; have [c [H1 H2]] := H 0 _ _ erefl erefl.
  have [lc [F1 F2]] := IH lb Hl (fun j => H (S j)).
  by exists (c :: lc); split; constructor.
Qed.

Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge D (ccode Σ) R1) (HR2 : side_ok ge D (ccode Σ) R2)
  (Hrtbl : forall ci, ge_rtbl ge (ci_ind ci) = Conv.rtbl Σ ci).

#[local] Abbreviation sw_reads R sl X h ci ρ pt brs zw sw3 rt tc :=
  (exists acc xacc xz, rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs)
       (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
     rrepr R X h xz zw /\ read_switch h zw sw3 /\ read_annot h (s3_annot sw3) rt tc).

Theorem conv3_refines_typed_all :
  (forall pb k h1 w1 h2 w2, conv3 (compare_sort Σ) D (rs_side ge R1) (rs_side ge R2) pb k h1 w1 h2 w2 ->
   forall sl X1 X2 v1 v2,
     rsnap ge (ccode Σ) R1 sl X1 h1 -> rsnap ge (ccode Σ) R2 sl X2 h2 ->
     rreads ge R1 sl X1 h1 w1 v1 -> rreads ge R2 sl X2 h2 w2 v2 ->
     vready Σ sl k v1 -> vready Σ sl k v2 -> conv_val_m ge Σ pb k v1 v2).
Proof.
(* TODO cofix Main: the old proof (below), with a snapshot of each heap ([rsnap];
   each re-entry gives a new snapshot, [rpost]), and the cases of [conv3] on cofixpoints
   ([conv_cofix3] against [ConvM]'s comparison of [Vcofix]: [check_cofix], the types
   ([cofixtype_reentry] in [ReentryFix]) and the bodies applied to a fresh cofixpoint
   accumulator ([mk_cofix_body3], [ConvM.machine_cofix_body_of_ok], itself blocked on
   Compile/Sim.v), with [rd_cofix]). Memoisation: a run that forces a cofixpoint
   overwrites its cell in place; the siblings are compared in the heap from before the
   run, where the cell is not forced yet, which [whd_val3] reads as the same [Vcofix]
   (Refine/ConvL3.v). Hence no relation between the snapshots before and after a run is
   needed beyond [wle]. The slots [slots_fix sl k n] of the bodies of a block of
   fixpoints: [rsnap] at these slots needs [VrelMono.store_inv_mono], whose hypothesis
   is that the unfoldings of the cells ([Sim.cofix_unfold]) at [sl] are still
   unfoldings at the new slots. *)
Admitted.
(* OLD PROOF:
apply: (conv3_mut (compare_sort Σ) D (rs_side ge R1) (rs_side ge R2)
  (fun pb k h1 w1 h2 w2 _ => forall sl v1 v2, rreads ge R1 sl h1 w1 v1 -> rreads ge R2 sl h2 w2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_val_with Σ Am Em Bm Tm pb k v1 v2)
  (fun pb k h1 d1 h2 d2 _ => forall sl v1 v2, whd_reads ge R1 sl h1 d1 v1 -> whd_reads ge R2 sl h2 d2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_whd_with Σ Am Em Bm Tm pb k v1 v2)
  (fun pb k h1 f1 h2 f2 _ => forall sl v1 v2, rreads ge R1 sl h1 f1 v1 -> rreads ge R2 sl h2 f2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_fun_with Σ Am Em Bm Tm pb k v1 v2)
  (fun pb k h1 a1 s1 h2 a2 s2 _ => forall sl la1 ls1 la2 ls2,
     atom_reads ge R1 h1 a1 la1 -> Forall2 (zip_reads ge R1 sl h1) s1 ls1 ->
     atom_reads ge R2 h2 a2 la2 -> Forall2 (zip_reads ge R2 sl h2) s2 ls2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_atom_with Σ Am Em Bm Tm pb k la1 ls1 la2 ls2)
  (fun k h1 s1 h2 s2 _ => forall sl ls1 ls2,
     Forall2 (zip_reads ge R1 sl h1) s1 ls1 -> Forall2 (zip_reads ge R2 sl h2) s2 ls2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_stack_with Σ Am Em Bm Tm k ls1 ls2)
  (fun k h1 sw1 tc1 h2 sw2 tc2 rt _ => forall sl lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2,
     rt = rtbl_z lrt -> incl lrt (Conv.rtbl Σ ci1) -> Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 ->
     sw_reads R1 sl h1 ci1 ρ1 pt1 brs1 zw1 sw1 rt1 tc1 ->
     sw_reads R2 sl h2 ci2 ρ2 pt2 brs2 zw2 sw2 rt2 tc2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     sw_typed Σ sl k ci1 ρ1 pt1 brs1 -> sw_typed Σ sl k ci2 ρ2 pt2 brs2 ->
     conv_branches_with Σ Am Em Bm Tm k ρ1 brs1 ρ2 brs2 lrt)
  (fun k h1 ws1 h2 ws2 _ => forall sl vs1 vs2,
     Forall2 (rreads ge R1 sl h1) ws1 vs1 -> Forall2 (rreads ge R2 sl h2) ws2 vs2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     (forall v, In v vs1 -> vready Σ sl k v) -> (forall v, In v vs2 -> vready Σ sl k v) ->
     conv_args_with Σ Am Em Bm Tm k vs1 vs2)
  (fun k h1 f1 h2 f2 _ => forall sl ρ1 defs1 i1 args1 ρ2 defs2 i2 args2,
     rreads ge R1 sl h1 f1 (Vfix ρ1 defs1 i1 []) -> rreads ge R2 sl h2 f2 (Vfix ρ2 defs2 i2 []) ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     fix_typed Σ sl k ρ1 defs1 i1 args1 -> fix_typed Σ sl k ρ2 defs2 i2 args2 ->
     i1 = i2 /\ conv_fix_with Σ Am Em Bm Tm k ρ1 defs1 ρ2 defs2)
  (fun k tys1 tys2 _ => forall sl vts1 vts2,
     Forall2 (fun hr vt => rreads ge R1 sl hr.1 hr.2 vt /\ rgd ge R1 hr.1 /\ vready Σ sl k vt) tys1 vts1 ->
     Forall2 (fun hr vt => rreads ge R2 sl hr.1 hr.2 vt /\ rgd ge R2 hr.1 /\ vready Σ sl k vt) tys2 vts2 ->
     conv_args_with Σ Am Em Bm Tm k vts1 vts2)
  (fun k h1 bs1 h2 bs2 _ => forall sl vs1 vs2, rgd ge R1 h1 -> rgd ge R2 h2 ->
     Forall2 (body_ok R1 sl h1 k) bs1 vs1 -> Forall2 (body_ok R2 sl h2 k) bs2 vs2 ->
     conv_args_with Σ Am Em Bm Tm k vs1 vs2)).
- (* c3_whd *)
  move=> pb k h1 w1 h2 w2 d1 d2 Hd1 Hd2 _ IH sl v1 v2 Hr1 Hr2 Hg1 Hg2 Hy1 Hy2.
  apply: cvw_whd; apply: (IH sl) => //.
  + exact: whd_val3_reads_r Σ ge D sl R1 h1 w1 v1 k d1 HR1 Hr1 Hy1 Hd1.
  + exact: whd_val3_reads_r Σ ge D sl R2 h2 w2 v2 k d2 HR2 Hr2 Hy2 Hd2.
- (* cw3_prod *)
  move=> pb k h1 d1 c1 h2 d2 c2 _ IHd _ IHc sl v1 v2 [vd1 [vc1 [-> [Hd1 Hc1]]]]
    [vd2 [vc2 [-> [Hd2 Hc2]]]] Hg1 Hg2 Hy1 Hy2.
  have R1y := vready_block _ _ _ _ Hy1; have R2y := vready_block _ _ _ _ Hy2.
  apply: cww_prod.
  + by apply: (IHd sl) => //; [apply: R1y|apply: R2y]; left.
  + by apply: (IHc sl) => //; [apply: R1y|apply: R2y]; right; left.
- (* cw3_fun *)
  move=> pb k h1 f1 h2 f2 _ IH sl v1 v2 [Hr1 [ρ1 [n1 [b1 E1]]]] [Hr2 [ρ2 [n2 [b2 E2]]]] Hg1 Hg2 Hy1 Hy2.
  subst v1 v2; apply: cww_fun; exact: (IH sl).
- (* cw3_const *)
  by move=> pb k h1 h2 n sl v1 v2 [-> _] [-> _] *; apply: cww_const.
- (* cw3_block *)
  move=> pb k h1 h2 tag fs1 fs2 _ IH sl v1 v2 [t1 [vs1 [-> [Ht [Et1 Hf1]]]]]
    [t2 [vs2 [-> [_ [Et2 Hf2]]]]] Hg1 Hg2 Hy1 Hy2.
  apply: conv_whd_with_nest => //; first by apply: Nat2Z.inj; rw -Et1.
  apply: (IH sl) => //; rw /nest_fields.
  + case: Nat.ltb => /=; first exact: vready_block Hy1.
    by move=> v [<-|Hv]; [exact: rd_int|exact: vready_block Hy1 v Hv].
  + case: Nat.ltb => /=; first exact: vready_block Hy2.
    by move=> v [<-|Hv]; [exact: rd_int|exact: vready_block Hy2 v Hv].
- (* cw3_accu *)
  move=> pb k h1 w1 a1 s1 h2 w2 a2 s2 _ IH sl v1 v2
    [_ [la1 [args1 [lh1 [ls1 [E1 [Ew1 [Ha1 Hs1]]]]]]]]
    [_ [la2 [args2 [lh2 [ls2 [E2 [Ew2 [Ha2 Hs2]]]]]]]] Hg1 Hg2 Hy1 Hy2.
  subst v1 v2.
  have Hs1' := accu_vready Σ sl _ _ _ _ _ Hy1 Ew1; have Hs2' := accu_vready Σ sl _ _ _ _ _ Hy2 Ew2.
  apply: cww_accu Ew1 Ew2 _.
  exact: (IH sl).
- (* cw3_eta *)
  move=> pb k h1 d1 h2 d2 h1' r1 h2' r2 Hx Ha1 Ha2 _ IH sl v1 v2 Hd1 Hd2 Hg1 Hg2 Hy1 Hy2.
  have [w1 [HA1 [Hr1 [Hg1' [Hy1' E1]]]]] := eta_side_r R1 sl h1 k d1 h1' r1 v1 HR1 Hg1 Hy1 Hd1 Ha1.
  have [w2 [HA2 [Hr2 [Hg2' [Hy2' E2]]]]] := eta_side_r R2 sl h2 k d2 h2' r2 v2 HR2 Hg2 Hy2 Hd2 Ha2.
  have Hx' : xorb (is_clos v1) (is_clos v2) by move: Hx; rw E1 E2.
  exact: (cww_eta _ _ _ _ _ _ _ _ _ w1 w2 Hx' HA1 HA2 (IH sl _ _ Hr1 Hr2 Hg1' Hg2' Hy1' Hy2')).
- (* cw3_fix *)
  move=> pb k h1 w1 f1 h2 w2 f2 _ IHfix sl v1 v2 [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]]
    [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]] Hg1 Hg2 Hy1 Hy2.
  subst v1 v2 args1 args2.
  inversion Hy1 as [| | | |? ? ? ? Hft1 _|]; inversion Hy2 as [| | | |? ? ? ? Hft2 _|]; subst.
  have [Ei Hcf] := IHfix sl ρ1 defs1 i1 [] ρ2 defs2 i2 [] Hf1 Hf2 Hg1 Hg2 Hft1 Hft2.
  subst i2; apply: cww_fix Hcf _; constructor.
- (* cw3_fix_app *)
  move=> pb k h1 w1 f1 a1 h2 w2 f2 a2 _ _ IHfix _ IHargs sl v1 v2
    [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]] [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]]
    Hg1 Hg2 Hy1 Hy2.
  subst v1 v2.
  inversion Hy1 as [| | | |? ? ? ? Hft1 Hya1|]; inversion Hy2 as [| | | |? ? ? ? Hft2 Hya2|]; subst.
  have [Ei Hcf] := IHfix sl ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hf1 Hf2 Hg1 Hg2 Hft1 Hft2.
  subst i2; apply: cww_fix Hcf _.
  exact: (IHargs sl _ _ Ea1 Ea2 Hg1 Hg2 Hya1 Hya2).
- (* cf3 *)
  move=> pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 _ IH sl v1 v2 Hr1 Hr2 Hg1 Hg2
    Hy1 Hy2.
  have [_ [ρ1 [n1 [b1 E1]]]] := whd_val3_reads_r Σ ge D sl R1 h1 f1 v1 k _ HR1 Hr1 Hy1 Hw1.
  have [_ [ρ2 [n2 [b2 E2]]]] := whd_val3_reads_r Σ ge D sl R2 h2 f2 v2 k _ HR2 Hr2 Hy2 Hw2.
  subst v1 v2.
  have [Ea1 Hn1] := clos_arity_reads Σ ge D R1 sl h1 f1 ρ1 n1 b1 a1 HR1 Hr1 Ha1.
  have [Ea2 Hn2] := clos_arity_reads Σ ge D R2 sl h2 f2 ρ2 n2 b2 a2 HR2 Hr2 Ha2.
  have Em : Z.to_nat (Z.min a1 a2) = Nat.min n1 n2 by subst; lia.
  rw Em in Hap1 Hap2 IH.
  have [w1 [HA1 [Hr1' [Hg1' Hy1']]]] := fun_side_r R1 sl h1 k f1 ρ1 n1 b1 (Nat.min n1 n2) h1' r1 HR1
    Hg1 Hy1 Hr1 ltac:(lia) ltac:(lia) Hap1.
  have [w2 [HA2 [Hr2' [Hg2' Hy2']]]] := fun_side_r R2 sl h2 k f2 ρ2 n2 b2 (Nat.min n1 n2) h2' r2 HR2
    Hg2 Hy2 Hr2 ltac:(lia) ltac:(lia) Hap2.
  apply: (cfw_fun _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2) HA1 HA2 _.
  exact: (IH sl).
- (* ca3_ind *)
  move=> pb k h1 p1 s1 h2 p2 s2 ind Hp1 Hp2 Hc _ IH sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => // ind1 /= E1; case: la2 Ha2 => // ind2 /= E2.
  subst p1 p2.
  have <- := so_ind ge D _ R1 HR1 _ _ Hp1; have <- := so_ind ge D _ R2 HR2 _ _ Hp2.
  apply: caw_ind; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl).
- (* ca3_rel *)
  move=> pb k h1 p1 s1 h2 p2 s2 n Hp1 Hp2 Hc _ IH sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => [l1|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn1] Ha1; try by case: Hp1 Ha1 => [? ? _|?] [].
  (* a constant's payload does not decode as a [RelKey] *)
  2: case: Hp1 Ha1 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR1 _ _ _ Hd).
  case: la2 Ha2 => [l2|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn2] Ha2; try by case: Hp2 Ha2 => [? ? _|?] [].
  2: case: Hp2 Ha2 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR2 _ _ _ Hd).
  have E1 := atom_reads_rel ge D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_rel ge D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2; subst l1 l2.
  apply: caw_rel; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl).
- (* ca3_const *)
  move=> pb k h1 p1 s1 h2 p2 s2 kn Hp1 Hp2 Hc _ IH sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  (* a payload that decodes as a constant reads as that constant *)
  have -> := atom_reads_const ge D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have -> := atom_reads_const ge D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2.
  apply: caw_const; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl).
- (* ca3_sort *)
  move=> pb k h1 p1 s1 h2 p2 s2 so1 so2 Hp1 Hp2 Hs sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => // s1' /= E1; case: la2 Ha2 => // s2' /= E2; subst p1 p2.
  have E1 := so_sort ge D _ R1 HR1 _ _ Hp1; have E2 := so_sort ge D _ R2 HR2 _ _ Hp2; subst.
  exact: caw_sort.
- (* cs3_nil *)
  by move=> k h1 h2 sl ls1 ls2 H1 H2; inversion H1; inversion H2; subst => *; apply: csw_nil.
- (* cs3_app *)
  move=> k h1 a1 s1 h2 a2 s2 _ IHa _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // vs1 /= Hz1 /Forall_cons_iff [Hr1 Hy1].
  case: l2 Hz2 Hy2 => // vs2 /= Hz2 /Forall_cons_iff [Hr2 Hy2].
  by apply: csw_app; [apply: (IHa sl)|apply: (IHs sl)].
- (* cs3_switch *)
  move=> k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 Hsw1 Hsw2 Han1 Han2 Ert
    Ht1 Ht2 _ IHt _ IHb _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  subst rt2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // ci1 ρ1 pt1 brs1 /= [acc1 [xacc1 [xz1 [Har1 Hrz1]]]] /Forall_cons_iff [Hs1 Hy1].
  case: l2 Hz2 Hy2 => // ci2 ρ2 pt2 brs2 /= [acc2 [xacc2 [xz2 [Har2 Hrz2]]]] /Forall_cons_iff [Hs2 Hy2].
  have Er1 := read_annot_rtbl ge D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Han1.
  have Er2 := read_annot_rtbl ge D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Han2.
  rw Hrtbl in Er1; rw Hrtbl in Er2.
  have Ec : Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 by apply: rtbl_z_inj; rw -Er1 -Er2.
  have [Hnw1 Hvt1] := sw_type_reentry Σ wfΣ Hmk sl k ci1 ρ1 pt1 brs1 Hs1.
  have [Hnw2 Hvt2] := sw_type_reentry Σ wfΣ Hmk sl k ci2 ρ2 pt2 brs2 Hs2.
  have [vt1' Hev1] := back_type3 ge D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hg1 Ht1 Hnw1.
  have [vt2' Hev2] := back_type3 ge D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hg2 Ht2 Hnw2.
  have [Hrt1 Hgt1] := reentry_type ge D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hg1 Ht1 Hev1.
  have [Hrt2 Hgt2] := reentry_type ge D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hg2 Ht2 Hev2.
  have Hev1' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev1; have Hev2' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev2.
  apply: (csw_switch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vt1' vt2') => //.
  + by split => //; apply: (machine_type_of_ok ge Σ (so_const_gd _ _ _ _ HR1)).
  + by split => //; apply: (machine_type_of_ok ge Σ (so_const_gd _ _ _ _ HR1)).
  + apply: (IHt sl) => //; apply: vready_of_typed.
    * by case: (Hvt1 _ Hev1') => [H|[n [b H]]]; [left|right; exists ρ1, n, b].
    * by case: (Hvt2 _ Hev2') => [H|[n [b H]]]; [left|right; exists ρ2, n, b].
  + apply: (IHb sl (Conv.rtbl Σ ci1) ci1 ρ1 pt1 brs1 z1 rt1 ci2 ρ2 pt2 brs2 z2 rt1 Er1
      (incl_refl _) Ec _ _ Hg1 Hg2 Hs1 Hs2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
  + exact: (IHs sl).
- (* cs3_fix *)
  move=> k h1 f1 a1 s1 h2 f2 a2 s2 _ IHfix _ IHargs _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => [?|ρ1 defs1 i1 args1|? ? ? ?|?] /= Hz1 Hy1; try by case: Hz1.
  case: l2 Hz2 Hy2 => [?|ρ2 defs2 i2 args2|? ? ? ?|?] /= Hz2 Hy2; try by case: Hz2.
  move: Hz1 Hz2 Hy1 Hy2 => [Hf1 Ha1] [Hf2 Ha2] /Forall_cons_iff [[Hft1 Hya1] Hy1]
    /Forall_cons_iff [[Hft2 Hya2] Hy2].
  have [Ei Hcf] := IHfix sl ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hf1 Hf2 Hg1 Hg2 Hft1 Hft2.
  subst i2; apply: csw_fix Hcf _ _.
  + exact: (IHargs sl _ _ Ha1 Ha2 Hg1 Hg2 Hya1 Hya2).
  + exact: (IHs sl _ _ H1' H2' Hg1 Hg2 Hy1 Hy2).
- (* cs3_proj: the same index *)
  move=> k h1 n s1 h2 s2 _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // m1 /= E1 /Forall_cons_iff [_ Hy1].
  case: l2 Hz2 Hy2 => // m2 /= E2 /Forall_cons_iff [_ Hy2].
  have Em : m1 = m2 by lia.
  by subst; apply: csw_proj; apply: (IHs sl).
- (* cb3_nil *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 sl [|[? ?] ?] // *; apply: cbw_nil.
- (* cb3_cons *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 Hb1 Hb2 Has1 Has2 _ IHc _ IHb
    sl lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Elrt Hin Ec
    [acc1 [xacc1 [xz1 [Har1 [Hrz1 [Hsw1 Han1]]]]]] [acc2 [xacc2 [xz2 [Har2 [Hrz2 [Hsw2 Han2]]]]]]
    Hg1 Hg2 Hs1 Hs2.
  have [lt [la [lrt' [E [Et [Ea Ert]]]]]] := rtbl_z_cons _ _ _ _ Elrt; subst lrt tag ar.
  have Hin1 : In (lt, la) (Conv.rtbl Σ ci1) by apply: Hin; left.
  have Hin2 : In (lt, la) (Conv.rtbl Σ ci2) by rw -Ec.
  have [Hsafe1 [Htb1 Hres1]] := sw_branch_reentry Σ wfΣ Hmk sl k ci1 ρ1 pt1 brs1 lt la Hs1 Hin1.
  have [Hsafe2 [Htb2 Hres2]] := sw_branch_reentry Σ wfΣ Hmk sl k ci2 ρ2 pt2 brs2 lt la Hs2 Hin2.
  have [w1 Hw1] := back_branch3 ge D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1
    Hsw1 Han1 Hg1 Hb1 Has1 Hsafe1.
  have [w2 Hw2] := back_branch3 ge D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2
    Hsw2 Han2 Hg2 Hb2 Has2 Hsafe2.
  have [Hr1 Hg1'] := reentry_branch ge D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1
    Hsw1 Han1 Hg1 Hb1 Has1 Hw1.
  have [Hr2 Hg2'] := reentry_branch ge D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2
    Hsw2 Han2 Hg2 Hb2 Has2 Hw2.
  have Hw1' := run_switch_sl_ok _ _ _ _ _ _ Hw1; have Hw2' := run_switch_sl_ok _ _ _ _ _ _ Hw2.
  apply: (cbw_cons _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2).
  + by split => //; apply: (machine_branch_of_ok ge Σ (so_const_gd _ _ _ _ HR1)).
  + by split => //; apply: (machine_branch_of_ok ge Σ (so_const_gd _ _ _ _ HR1)).
  + rw Nat2Z.id in IHc; apply: (IHc sl) => //; apply: vready_of_typed; left;
      [exact: Hres1 Hw1'|exact: Hres2 Hw2'].
  + apply: (IHb sl lrt' ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Ert
      (fun x Hx => Hin x (or_intror Hx)) Ec _ _ Hg1 Hg2 Hs1 Hs2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
- (* ca3_nil *)
  by move=> k h1 h2 sl vs1 vs2 H1 H2; inversion H1; inversion H2; subst => *; apply: cargsw_nil.
- (* ca3_cons *)
  move=> k h1 w1 ws1 h2 w2 ws2 _ IHw _ IHws sl vs1 vs2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? v1 ? vs1' Hr1 H1']; subst; clear H1.
  inversion H2 as [|? v2 ? vs2' Hr2 H2']; subst; clear H2.
  apply: cargsw_cons.
  + by apply: (IHw sl) => //; [apply: Hy1|apply: Hy2]; left.
  + by apply: (IHws sl) => // v Hv; [apply: Hy1|apply: Hy2]; right.
- (* cfix3 *)
  move=> k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2
    Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 _ IHt _ IHf
    sl ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hr1 Hr2 Hg1 Hg2 Hft1 Hft2.
  have Hfw1 := so_fw_code _ _ _ _ HR1; have Hfw2 := so_fw_code _ _ _ _ HR2.
  have [Ei1 [Hl1 [Einf1 [lbls1 [FVT1 [fvs1 [ws1 [Hfc1 [Hwf1 [HFV1 [Ecs1 [Efs1 Hws1]]]]]]]]]]]] :=
    read_fix_reads ge R1 sl h1 f1 ρ1 defs1 i1 b1 i fs1 cs1 tcs1 inf1 Hfw1 Hr1 Hrf1.
  have [Ei2 [Hl2 [Einf2 [lbls2 [FVT2 [fvs2 [ws2 [Hfc2 [Hwf2 [HFV2 [Ecs2 [Efs2 Hws2]]]]]]]]]]]] :=
    read_fix_reads ge R2 sl h2 f2 ρ2 defs2 i2 b2 i fs2 cs2 tcs2 inf2 Hfw2 Hr2 Hrf2.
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
      have Ec1 : nth_error cs1 j = Some (prog_lpos ge (rs_lam R1) l1) by rw Ecs1 nth_error_map El1.
      have Ec2 : nth_error cs2 j = Some (prog_lpos ge (rs_lam R2) l2) by rw Ecs2 nth_error_map El2.
      have [c2 [Ec2' [r [Hop1 Hop2]]]] := Forall2_nth_error_Some _ _ Hra Ec1.
      rw Ec2 in Ec2'; case: Ec2' => ?; subst c2.
      have := fix_rarg_operand _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc1 E1 El1 Hwf1.
      have := fix_rarg_operand _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc2 E2 El2 Hwf2.
      rw /rs_side /= in Hop1 Hop2; rw Hop1 Hop2 => -[E2'] [E1'].
      by congr Some; lia.
    - by move/nth_error_None: E2; have := nth_error_Some_length E1; lia.
    - by move/nth_error_None: E1; have := nth_error_Some_length E2; lia. }
  (* the types *)
  have Htypes : forall R h f ρ defs i0 args b fs cs tcs inf tys (sl0 : nat -> Prop),
      side_ok ge D (ccode Σ) R -> rreads ge R sl0 h f (Vfix ρ defs i0 []) -> rgd ge R h ->
      read_fix h f b i fs cs tcs inf -> length tcs = #|defs| ->
      fix_typed Σ sl0 k ρ defs i0 args ->
      Forall2 (fun tc hr => run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2)
        tcs tys ->
      exists vts, Forall2 (fun d vt => Tm ρ (lf_type d) vt) defs vts /\
        Forall2 (fun hr vt => rreads ge R sl0 hr.1 hr.2 vt /\ rgd ge R hr.1 /\ vready Σ sl0 k vt) tys vts.
  { move=> R h f ρ defs i0 args b fs cs tcs inf tys sl0 HR Hr Hg Hrf Hl Hft Hty.
    apply: Forall2_build2; first by rw -(Forall2_length Hty) Hl.
    move=> j d hr Ed Ehr.
    have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
    have [Hnw Hvr] := fix_type_reentry Σ wfΣ Hmk sl0 k ρ defs i0 args j d Hft Ed.
    have [vt [Hev [Hrd Hgd]]] := fix_type_run ge D (ccode Σ) R sl0 h f ρ defs i0 b i fs cs tcs inf j d tc
      hr.1 hr.2 (so_fw_code _ _ _ _ HR) HR Hr Hg Hrf Ed Etc Hrun Hnw.
    have Hev' := (eval_sl_ok (ccode Σ) sl0).1 _ _ _ Hev.
    exists vt; split; first by split => //; apply: (machine_fixtype_of_ok ge Σ (so_const_gd _ _ _ _ HR)).
    by do 2 (split => //); apply: Hvr. }
  have [vts1 [Hvt1 Hrd1]] := Htypes R1 h1 f1 ρ1 defs1 i1 args1 b1 fs1 cs1 tcs1 inf1 tys1 sl HR1 Hr1 Hg1
    Hrf1 Hl1 Hft1 Hty1.
  have [vts2 [Hvt2 Hrd2]] := Htypes R2 h2 f2 ρ2 defs2 i2 args2 b2 fs2 cs2 tcs2 inf2 tys2 sl HR2 Hr2 Hg2
    Hrf2 Hl2 Hft2 Hty2.
  (* the bodies *)
  have Hbodies : forall R h f ρ defs i0 args b fs cs tcs inf h' bs,
      side_ok ge D (ccode Σ) R -> rreads ge R sl h f (Vfix ρ defs i0 []) -> rgd ge R h ->
      read_fix h f b i fs cs tcs inf -> fix_typed Σ sl k ρ defs i0 args ->
      mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
      rgd ge R h' /\
      Forall2 (body_ok R (slots_fix sl k #|defs|) h' (k + #|defs|)) bs (fix_bodies k ρ defs).
  { move=> R h f ρ defs i0 args b fs cs tcs inf h' bs HR Hr Hg Hrf Hft Hmb.
    have [Hg' [Hlb Hbd]] := fix_bodies_read ge D (ccode Σ) R sl h f ρ defs i0 b i fs cs tcs inf k h' bs
      (so_fw_code _ _ _ _ HR) HR Hr Hg Hrf Hmb.
    split => //; apply: Forall2_of_nth; first by rw /fix_bodies length_map Hlb.
    move=> j w v Ew; rw /fix_bodies nth_error_map.
    case Ed: (nth_error defs j) => [d|] //= [<-].
    case Edc: (decompose_Llam (lf_body d)) => [ids b0].
    have [H0 Hpos] := Hbd j d ids b0 w Ed Edc Ew.
    case: (Nat.eq_dec #|ids| 0) => Hz; first by right; exact: H0 Hz.
    left; split; first exact: Hpos ltac:(lia).
    rw /fix_body_val Edc; split; last by do 3 eexists.
    exact: fix_body_ready Σ wfΣ sl k ρ defs i0 args j d ids b0 Hft Ed Edc ltac:(lia). }
  have [Hg1' Hb1] := Hbodies R1 h1 f1 ρ1 defs1 i1 args1 b1 fs1 cs1 tcs1 inf1 h1' bs1 HR1 Hr1 Hg1 Hrf1
    Hft1 Hmb1.
  have [Hg2' Hb2] := Hbodies R2 h2 f2 ρ2 defs2 i2 args2 b2 fs2 cs2 tcs2 inf2 h2' bs2 HR2 Hr2 Hg2 Hrf2
    Hft2 Hmb2.
  rw -Hnd in Hb2.
  apply: (cfixw _ _ _ _ _ _ _ _ _ _ vts1 vts2 Hrarg Hvt1 Hvt2).
  + exact: (IHt sl _ _ Hrd1 Hrd2).
  + rw Hl1 in IHf; exact: (IHf _ _ _ Hg1' Hg2' Hb1 Hb2).
- (* ct3_nil *)
  by move=> k sl vts1 vts2 H1 H2; inversion H1; inversion H2; constructor.
- (* ct3_cons *)
  move=> k h1 w1 t1 h2 w2 t2 _ IHc _ IHt sl vts1 vts2 H1 H2.
  inversion H1 as [|? vt1 ? vts1' [Hr1 [Hg1 Hy1]] H1']; subst.
  inversion H2 as [|? vt2 ? vts2' [Hr2 [Hg2 Hy2]] H2']; subst.
  apply: cargsw_cons; first exact: (IHc sl _ _ Hr1 Hr2 Hg1 Hg2 Hy1 Hy2).
  exact: (IHt sl _ _ H1' H2').
- (* cfs3_nil *)
  by move=> k h1 h2 sl vs1 vs2 _ _ H1 H2; inversion H1; inversion H2; constructor.
- (* cfs3_cons *)
  move=> k h1 f1 fs1 h2 f2 fs2 Hcf IHcf _ IHfs sl vs1 vs2 Hg1 Hg2 H1 H2.
  inversion H1 as [|? v1 ? vs1' Hb1 H1']; subst.
  inversion H2 as [|? v2 ? vs2' Hb2 H2']; subst.
  have Harity : forall a, closure_arity3 (rs_side ge R1) h1 f1 = Some a ->
      forall a', closure_arity3 (rs_side ge R2) h2 f2 = Some a' -> (0 < Z.min a a')%Z.
    by inversion Hcf; subst => a Ha a' Ha'; congruence.
  case: Hb1 => [[Hr1 [Hy1 [ρ1 [n1 [b1 E1]]]]]|Hz1]; last first.
    by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha1; rw Hz1 => -[?]; lia.
  case: Hb2 => [[Hr2 [Hy2 [ρ2 [n2 [b2 E2]]]]]|Hz2]; last first.
    by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha2; rw Hz2 => -[?]; lia.
  subst v1 v2; apply: cargsw_cons.
  + by apply: cvw_whd; apply: cww_fun; exact: (IHcf sl _ _ Hr1 Hr2 Hg1 Hg2 Hy1 Hy2).
  + exact: (IHfs sl _ _ Hg1 Hg2 H1' H2').
Qed.
*)

Theorem conv3_refines_typed pb k h1 w1 h2 w2 X1 X2 v1 v2 :
  conv3 (compare_sort Σ) D (rs_side ge R1) (rs_side ge R2) pb k h1 w1 h2 w2 ->
  rsnap ge (ccode Σ) R1 noslot X1 h1 -> rsnap ge (ccode Σ) R2 noslot X2 h2 ->
  rreads ge R1 noslot X1 h1 w1 v1 -> rreads ge R2 noslot X2 h2 w2 v2 ->
  vready Σ noslot k v1 -> vready Σ noslot k v2 -> conv_val_m ge Σ pb k v1 v2.
Proof. move=> H; exact: (conv3_refines_typed_all pb k h1 w1 h2 w2 H noslot). Qed.

End Sound.
