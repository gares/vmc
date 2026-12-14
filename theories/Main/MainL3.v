(** * The main theorem with the conversion test on memory words

    [Main.vm_conv_sound] and [ConvM.vm_conv_sound_m] assume that the VM's
    conversion test accepts the L1 values the result words represent
    ([Hconv], on [conv_val] / [conv_val_m]). Here that hypothesis is
    replaced by: the L3 model of [vconv.ml] (Refine/ConvL3.v) accepts the
    two result words, each in the final heap of its run ([Hconv3]). The
    trusted base is then that Rocq's OCaml [vconv.ml] implements this
    model on the words (checked by the conversion differential test), no
    longer that it implements [conv_val] on L1 values.

    New hypotheses (Main/ConvL3Read.v, Main/ConvL3Sound.v):
    - [side_ok] on each side: vm.ml's code fragments [stop] and
      [popstop_code n] are in the code ([stop_at], [popstop_at], as for
      Main/Reentry.v's re-entry lemmas); the OCaml payloads of the atoms
      ([odec]) read as the atoms the foreign words stand for, and the
      payload of a constant's atom does not decode as a variable
      ([so_const_norel]) and decodes as that constant ([so_const],
      [so_const_key], [so_const_blk]); [prog_acc] and [prog_int32], as before; the
      linking of the global constants ([so_const_slots], the [Hcs] of
      [Main.vm_conv_sound]) and [Slice.const_gd_ok ge] ([so_const_gd],
      the [Hgdc] of the other main theorems);
    - [Hmk] (section, [masks_ok Σ], as in Main.v): no compiled constant
      body has a mask of unused parameters, or [Σ] has a constant
      constructor of tag 0 (the denotation of genlambda's dummy argument);
    - [Hrtbl]: [ge]'s reloc tables are those of [Σ]'s inductive types;
    - [Hready1], [Hready2] ([conv_ready]): the values of the two terms are
      in the fragment the model reads (no fixpoint value; inductive types
      with fewer than 245 non-constant constructors) and every re-entry of
      the comparison terminates in L1 with an [_ok] run, recursively: the
      counterpart, for the re-entries, of [Hterm].
    [Hconv] disappears; [Hprog_acc]/[Hprog_int32] are part of [side_ok].

    [vm_conv_sound_l3]: for any [R] with [vm_inv Σ R];
    [vm_conv_sound_l3_typed]: for two terms with convertible types, under
    [wf Σ], [mono_inds Σ] and [eta_inv Σ] (as
    [Main.vm_conv_sound_typed_inv'']). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From VMC.Spec Require Import ConvEta EtaInv.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch Main ConvM ConvL3Read ConvL3Reentry
  ConvL3Sound.
From VMC.Lambda   Require Import Syntax Translate Optimize Denote OtrInst OptimizeCorrect Eval Conv VmInv Ctable
  CtableSound.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section VMConvL3.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variables (ge : glob_env) (D : odec).
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound_l3 Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hside1 : side_ok ge D (ccode Σ) R1) (Hside2 : side_ok ge D (ccode Σ) R2)
    (Hrtbl : forall ci, ge_rtbl ge (ci_ind ci) = Conv.rtbl Σ ci)
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hready1 : forall v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> conv_ready Σ #|Γ| v1)
    (Hready2 : forall v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2 -> conv_ready Σ #|Γ| v2)
    (Hconv3 : conv3 (compare_sort Σ Conv) D (rs_side ge R1) (rs_side ge R2) #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
have Hg1 : rgd ge R1 (Model.st_heap σ11) := rgd_rtc ge R1 _ _ Hgd1 Hrun1.
have Hg2 : rgd ge R2 (Model.st_heap σ12) := rgd_rtc ge R2 _ _ Hgd2 Hrun2.
exact: (vm_conv_sound_m Σ wfΣ Hmk ge (so_const_gd _ _ _ _ Hside1) R HR Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2
  (so_const_slots ge D _ R1 Hside1) (so_const_slots ge D _ R2 Hside2)
  (so_acc ge D _ R1 Hside1) (so_acc ge D _ R2 Hside2)
  (so_int32 ge D _ R1 Hside1) (so_int32 ge D _ R2 Hside2) Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 He1 He2 Hr1 Hr2 =>
     conv3_refines Σ ge D R1 R2 Hside1 Hside2 Hrtbl _ _ _ _ _ v1 v2 Hconv3 Hr1 Hr2 Hg1 Hg2
       (Hready1 v1 He1) (Hready2 v2 He2))).
Qed.

End VMConvL3.

(** For two terms with convertible types ([Main.vm_conv_sound_typed_inv'']). *)
Section VMConvL3Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variables (ge : glob_env) (D : odec).
Context (Hmono : mono_inds Σ) (Hinv : eta_inv Σ).

Theorem vm_conv_sound_l3_typed Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hside1 : side_ok ge D (ccode Σ) R1) (Hside2 : side_ok ge D (ccode Σ) R2)
    (Hrtbl : forall ci, ge_rtbl ge (ci_ind ci) = Conv.rtbl Σ ci)
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hready1 : forall v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> conv_ready Σ #|Γ| v1)
    (Hready2 : forall v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2 -> conv_ready Σ #|Γ| v2)
    (Hconv3 : conv3 (compare_sort Σ Conv) D (rs_side ge R1) (rs_side ge R2) #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
have Hg1 : rgd ge R1 (Model.st_heap σ11) := rgd_rtc ge R1 _ _ Hgd1 Hrun1.
have Hg2 : rgd ge R2 (Model.st_heap σ12) := rgd_rtc ge R2 _ _ Hgd2 Hrun2.
exact: (vm_conv_sound_typed_inv'' Σ wfΣ Hmk ge (so_const_gd _ _ _ _ Hside1) Hmono Hinv Γ t1 t2 T1 T2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  Hty1 Hty2 HT Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2
  (so_const_slots ge D _ R1 Hside1) (so_const_slots ge D _ R2 Hside2)
  (so_acc ge D _ R1 Hside1) (so_acc ge D _ R2 Hside2)
  (so_int32 ge D _ R1 Hside1) (so_int32 ge D _ R2 Hside2) Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 He1 He2 Hr1 Hr2 => conv_m_conv ge Σ _ _ _
     (conv3_refines Σ ge D R1 R2 Hside1 Hside2 Hrtbl _ _ _ _ _ v1 v2 Hconv3 Hr1 Hr2 Hg1 Hg2
       (Hready1 v1 He1) (Hready2 v2 He2)))).
Qed.

End VMConvL3Typed.

