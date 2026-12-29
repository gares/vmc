(** * The main theorem with the L3 conversion test, without readiness

    [MainL3.vm_conv_sound_l3] assumes [Hready1], [Hready2]
    ([ConvL3Read.conv_ready]: every re-entry of the comparison has an L1
    run, recursively) and L1 termination [Hterm1], [Hterm2].
    [vm_conv_sound_l3_rvm] drops all four, for two well-typed terms that
    the VM may compare ([R_vm]) and a conversion problem [pb]; its
    instances are [vm_conv_sound_l3_types] (two types; [Top.vm_conv_sound]
    restates it for review) and [vm_conv_sound_l3_typed'] (two terms with
    convertible types):
    - the re-entries: each one is an L3 run that reached [final], so it
      gives an L1 run where L1 does not go wrong, and typing says it does
      not ([ConvL3Typed.conv3_refines_typed], from [vready], which the
      values of well-typed terms satisfy: [vready_top]);
    - the top-level runs: as in [HaltingTyped.vm_conv_sound_m_halting_typed]
      (the C runs returned, so L2 stops, so L1 terminates, by L1 progress
      from typing).

    Each side [i] has its own compiler environment [gei] (Top.v says why).
    Remaining hypotheses besides typing and the loading of the two
    programs: [side_ok] on each side, with [gei] (vm.ml's [stop] / [popstop_code]
    fragments, the OCaml decoding of atoms (with [so_rel_blk]: [RelKey n]
    is read as [n]; [so_const_norel]: a constant's payload, OCaml's
    [ConstKey kn], is not read as a [RelKey]; [so_const], [so_const_key],
    [so_const_blk]: the decoder [dec_const] reads it as [kn], reads a
    constant only from the payload of that constant's key, and not from
    the [RelKey n] of the atom table) and [so_fw_code] (foreign
    words are not code pointers), [prog_acc], [prog_int32], the linking of
    the global constants [so_const_slots] ([const_slots] at [noslot])
    and [so_const_gd] ([Slice.const_gd_ok gei]: the global data of the
    constants have no OCaml data in field 1)), [Hmk] (section, [masks_ok Σ]:
    no compiled constant body has a mask, or [Σ] has a constant constructor
    of tag 0), [Hrtbl1], [Hrtbl2] (the reloc
    tables of [ge1] and [ge2] are [Σ]'s), [wf_lam] (the compiler's side conditions) and
    [Hconv3] (the L3 test accepts the two words). The L3 test covers
    fixpoints ([conv_fix3]) and constant atoms ([ca3_const]). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICSR
  PCUICClosedTyp PCUICOnFreeVars.
From VMC.Spec Require Import ConvEta CumulEta EtaInv.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram Progress.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch Main ConvM HaltingTyped ConvL3Read
  ConvL3Reentry ReadyDefs ReadyClos ReadySwitch ConvL3Typed.
From VMC.Lambda   Require Import Syntax Translate Optimize Denote OtrInst OptimizeCorrect Eval ConvLift Conv VmInv
  VmEtaCase Ctable CtableSound.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section VMConvL3Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
(** The eta inversions for the typing extended with the primitive rules
    (RewMeta.eta_inv_x). *)
Context (Hnc : noncumul_inds Σ) (Hinv : @eta_inv_x prim_rules _ Σ).

(** The value of a well-typed term is ready. *)
Lemma vready_top Γ t T l v :
  Σ ;;; Γ |- t : T -> vm_lambda_of_term Σ (ccode Σ) t = Some l -> eval (ccode Σ) (rel_env #|Γ|) l v ->
  vready Σ noslot #|Γ| v.
Proof.
move=> HT0 Htrans He.
pose proof (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ HT0) as HT.
have El := vm_lambda_otr _ _ (ccode_alias_ok Σ wfΣ) (fun _ _ _ H => H) _ _
  (typing_insts_ok _ wfΣ _ _ _ HT0) Htrans.
have Hwt : wt_in Σ Γ t by apply: wt_in_of; exists T; exact: HT.
have Ho : is_open_term Γ t := subject_is_open_term (wfΣ := wfΣ) HT0.
have [t' [[Hr] [Hd Hok]]] := eval_term Σ wfΣ (ccode_soundness Σ wfΣ) Hmk HPT Γ t l v El He Hwt Ho.
pose proof (eval_ok_rel_env Σ wfΣ Hmk HPT (MB := MB) (SR := SR) Γ t l v El He Hwt Ho) as Hok'.
have Hs : swok (ccode Σ) v.
  apply: ((eval_ok_swok _ (ccode_consts Σ wfΣ HPT)).1 _ _ _ Hok').
    by rw /rel_env forallb_rev swok_fresh.
  exact: vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Htrans.
apply: (typed_vready Σ wfΣ HPT (MB := MB) (SR := SR)) => //; last exact: swok_fixok.
exists Γ, t'; split => //; split => //; split; last by move=> m [].
by exists T; exact: (redp_typing_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ _ Hr HT).
Qed.

(** The general statement: the two terms are well typed in [Γ] and the VM
    may compare them ([R_vm]: their types are convertible, or both are
    sorts). *)
Theorem vm_conv_sound_l3_rvm pb Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HR12 : R_vm Σ Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hside1 : side_ok ge1 D (ccode Σ) R1) (Hside2 : side_ok ge2 D (ccode Σ) R2)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (Machine.clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (Machine.clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv3 : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact: (vm_conv_sound_m_halting_typed Σ wfΣ Hmk HPT ge1 ge2
  (so_const_gd _ _ _ _ Hside1) (so_const_gd _ _ _ _ Hside2) (R_vm Σ)
  (R_vm_vm_inv_of_inv_x Σ wfΣ Hnc Hinv HPT)
  pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hfv1 Hfv2
  (so_const_slots_sl ge1 D _ R1 noslot W1 Hside1) (so_const_slots_sl ge2 D _ R2 noslot W2 Hside2)
  Hsto1 Hsto2 (so_acc ge1 D _ R1 Hside1) (so_acc ge2 D _ R2 Hside2)
  (so_int32 ge1 D _ R1 Hside1) (so_int32 ge2 D _ R2 Hside2) Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 X1 X2 He1 He2 Hr1 Hr2 =>
     conv3_refines_typed Σ wfΣ Hmk HPT ge1 ge2 D R1 R2 Hside1 Hside2 Hrtbl1 Hrtbl2 _ _ _ _ _ _ X1 X2 v1 v2 Hconv3
       Hr1.1 Hr2.1 Hr1.2 Hr2.2 (vready_top Γ t1 T1 l1 v1 Hty1 Htrans1 He1)
       (vready_top Γ t2 T2 l2 v2 Hty2 Htrans2 He2))).
Qed.

(** Two terms with convertible types. *)
Theorem vm_conv_sound_l3_typed' pb Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hside1 : side_ok ge1 D (ccode Σ) R1) (Hside2 : side_ok ge2 D (ccode Σ) R2)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (Machine.clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (Machine.clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv3 : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact (vm_conv_sound_l3_rvm pb Γ t1 t2 T1 T2 l1 l2
  ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  Hty1 Hty2 (R_vm_same_type Σ Γ t1 t2 T1 T2 Hty1 Hty2 HT)
  Htrans1 Htrans2 Hwf1 Hwf2 Hfv1 Hfv2 Hside1 Hside2 Hrtbl1 Hrtbl2 Hsto1 Hsto2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv3).
Qed.

(** Two types, of any sorts: the kernel's call, [vm_conv CUMUL] on the
    inferred and the expected type (kernel/typeops.ml). *)
Theorem vm_conv_sound_l3_types pb Γ t1 t2 s1 s2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (Hty1 : Σ ;;; Γ |- t1 : tSort s1) (Hty2 : Σ ;;; Γ |- t2 : tSort s2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hside1 : side_ok ge1 D (ccode Σ) R1) (Hside2 : side_ok ge2 D (ccode Σ) R2)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (Machine.clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (Machine.clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv3 : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact (vm_conv_sound_l3_rvm pb Γ t1 t2 (tSort s1) (tSort s2) l1 l2
  ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  Hty1 Hty2 (R_vm_types Σ Γ t1 t2 s1 s2 Hty1 Hty2)
  Htrans1 Htrans2 Hwf1 Hwf2 Hfv1 Hfv2 Hside1 Hside2 Hrtbl1 Hrtbl2 Hsto1 Hsto2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv3).
Qed.

End VMConvL3Typed.

End PrimTable.
