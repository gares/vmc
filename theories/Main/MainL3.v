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
      [Main.vm_conv_sound]) and [Slice.const_gd_ok] of the side's
      environment ([so_const_gd], the [Hgdc1] and [Hgdc2] of the other main
      theorems);
    - [Hmk] (section, [masks_ok Σ], as in Main.v): no compiled constant
      body has a mask of unused parameters, or [Σ] has a constant
      constructor of tag 0 (the denotation of genlambda's dummy argument);
    - [Hrtbl1], [Hrtbl2]: the reloc tables of the compiler environments
      [ge1] and [ge2] of the two sides are those of [Σ]'s inductive types;
    - [Hready1], [Hready2] ([conv_ready]): the values of the two terms are
      in the fragment the model reads (no fixpoint value) and every re-entry of
      the comparison terminates in L1 with an [_ok] run, recursively: the
      counterpart, for the re-entries, of [Hterm].
    [Hconv] disappears; [Hprog_acc]/[Hprog_int32] are part of [side_ok].

    The runs are runs of the machine with primitive arrays
    ([ModelParrayStep.vm_step_pa]), from any initial store [stoi] of cofixpoint
    cells in a world [Wi] ([store_invW]) at the blocks [mi]; [Hconv3]'s
    words are read in snapshots of the final heaps ([ConvL3Read.rsnap]).

    [vm_conv_sound_l3]: for any [R] with [vm_inv Σ R]. MainL3Typed.v
    states it for two terms with convertible types, without [Hready1],
    [Hready2]. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From VMC.Spec Require Import ConvEta CumulEta EtaInv.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch Main ConvM ConvL3Read ConvL3Reentry
  ConvL3Sound.
From VMC.Lambda   Require Import Syntax Translate Optimize Denote OtrInst OptimizeCorrect Eval Conv VmInv Ctable
  CtableSound.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section VMConvL3.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound_l3 pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (R1 := mk_rside l1 ak1 acc1 fw1 gdp1 stop1 popstop1)
    (R2 := mk_rside l2 ak2 acc2 fw2 gdp2 stop2 popstop2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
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
    (Hready1 : forall v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> conv_ready Σ #|Γ| v1)
    (Hready2 : forall v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2 -> conv_ready Σ #|Γ| v2)
    (Hconv3 : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
                (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact: (vm_conv_sound_m Σ wfΣ Hmk HPT ge1 ge2
  (so_const_gd _ _ _ _ Hside1) (so_const_gd _ _ _ _ Hside2) R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2
  (so_const_slots_sl ge1 D _ R1 noslot W1 Hside1) (so_const_slots_sl ge2 D _ R2 noslot W2 Hside2)
  Hsto1 Hsto2 (so_acc ge1 D _ R1 Hside1) (so_acc ge2 D _ R2 Hside2)
  (so_int32 ge1 D _ R1 Hside1) (so_int32 ge2 D _ R2 Hside2) Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 X1 X2 He1 He2 Hr1 Hr2 =>
     conv3_refines Σ ge1 ge2 D R1 R2 Hside1 Hside2 Hrtbl1 Hrtbl2 _ _ _ _ _ _ X1 X2 v1 v2 Hconv3
       Hr1.1 Hr2.1 Hr1.2 Hr2.2 (Hready1 v1 He1) (Hready2 v2 He2))).
Qed.

End VMConvL3.

End PrimTable.
