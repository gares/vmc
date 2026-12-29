(** * The slice and main theorems without the L1 termination hypothesis

    [Slice.slice_theorem_full], [Main.vm_conv_sound] and
    [ConvM.vm_conv_sound_m] assume that the L1 code evaluates ([Hterm]:
    [eval ρ lam v]), because the L1 → L2 simulation goes forward. Their
    [_halting] versions here replace it by what the C run itself shows:
    the loop returned, so L2 stops, so L1 terminates
    ([SimBack.compile_program_terminates]), provided L1 does not go wrong
    ([~ wrong ρ lam], L1 progress: the VM's typing assumption, see the
    header of Compile/SimBack.v).

    Composition, per side:
    - L3 → L2 without L2 safety ([vm_run_co_final]): an L3 run of
      [vm_step_pa] from a state representing an L2 state [s] that reaches
      [final] is matched by an L2 run from [s] that reaches a state where L2
      cannot continue (STOP, or a stuck state). This is the induction of
      [SimParray.vm_star_pa_refine], which assumes L2 safety to take a
      step at every state; here a state where L2 has no step ends the run.
    - L2 → L1 ([compile_program_terminates]): the L2 run of the program is
      finite, so the term evaluates ([eval_ok], hence [eval]).
    - Then the theorem with [Hterm].

    The conversion theorems take the conversion problem [pb] of the
    originals and conclude [pbηp pb] ([=η] for [Conv], [≤η] for [Cumul]).
    The theorems are stated with the same hypotheses as the originals, with
    [Hterm] replaced by [Hsafe1 : ~ wrong ρ lam], and conclude, besides the
    original conclusion, that L1 evaluates. [SimBack.eval_ok_not_wrong]:
    [Hsafe1] follows from [eval_ok] (so from [Hterm] and typing, by
    [SimTyped.eval_ok_of_typed]), so these theorems generalise the
    originals. [Hsafe1] also follows from typing alone
    ([Progress.vm_not_wrong]): Main/HaltingTyped.v states these theorems
    without it. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICReduction
  PCUICTyping.
From VMC.Spec Require Import ConvEta CumulEta.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect Conv
  Ctable.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Refine Require Sim SimSwitch SimCofix SimInt63 SimParray.
From VMC.Main Require Import Slice Main ConvM.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** L3 runs to [final] give finite L2 runs

    For the machine with primitive arrays ([ModelParrayStep.vm_step_pa]),
    from a state with any store and location map. Without L2 safety, every
    ACCUMULATE of the L2 run must still meet [Dyn.accu_env_ok]
    ([Sim.accu_ok]: [Slice.compile_program_accu_ok_nw] for compiled code). *)

Section Final.
Context (prog : code) (gd : list Values.value) (acc_pc : Z) (fw : nat -> Model.word)
  (gdp : Model.iroots).
Hypothesis Hacc : prog_acc acc_pc prog.
Hypothesis H32 : prog_int32 prog.
Hypothesis Htc : forall i a k, nth_error gd i = Some a -> field a 1 <> Some (Vforeign k).

Lemma vm_run_co_final m σ σ' s r :
  Repr.repr_state acc_pc fw m σ s -> SimSwitch.repr_gd gd acc_pc fw gdp m (Model.st_heap σ) ->
  relations.rtc (ModelParrayStep.vm_step_pa prog (clit prog) acc_pc gdp) σ σ' -> Model.final prog σ' r ->
  VMC.Refine.Sim.accu_ok prog gd s ->
  exists s', star prog gd s s' /\ final prog gd s'.
Proof.
move=> Hr Hgd Hrun; elim: Hrun m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hfin Hok.
- have [Hh _] := VMC.Refine.Sim.final_refine prog gd acc_pc fw Hacc _ _ _ Hr Hfin.
  by exists s; split; [apply: star_refl|apply: final_halt].
- case Es: (step prog gd s) => [o|]; last first.
    by exists s; split; [apply: star_refl|apply: final_stuck].
  have [s2 [m2 [Hs2 [Hr2 Hgd2]]]] := SimParray.step_pa_refine_rel prog gd acc_pc fw gdp Hacc H32 Htc
    _ _ _ Hr Hgd H12 (ex_intro _ o (step_complete _ _ _ _ Es)) (Hok s (star_refl _ _ _)).
  have [s' [Hs' Hf']] := IH m2 s2 Hr2 Hgd2 Hfin (VMC.Refine.Sim.accu_ok_step _ _ _ _ Hok Hs2).
  by exists s'; split => //; apply: star_step Hs2 Hs'.
- have [m2 [_ [Hr2 Hgd2]]] := SimSwitch.gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12.
  exact: IH m2 s Hr2 Hgd2 Hfin Hok.
Qed.

End Final.

(** ** One side: the C run gives the L1 evaluation *)

Section Side.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Context {GG : ge_global ge}.
(** The table of compiled constant bodies, and the global data of the
    constants ([Slice.const_gd_ok]). *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Hypothesis (Hgdc : const_gd_ok ge).

Lemma side_eval_ok gdp lam ρ sp a envv x W sto m σ0 σ1 r
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hsafe1 : ~ wrong G noslot ρ lam)
    (Hρ : Sim.L.cur_inst ρ = None)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v, eval_ok G ρ lam v.
Proof.
have Hok := compile_program_accu_ok_nw (UB := UB) (GG := GG) ge lam ak G ρ sp a envv x W sto Hwf_lam Hsafe1 Hρ Hcs Hsto Hfv.
have [s' [Hs' Hf']] := vm_run_co_final (pg_code P) (pg_globals P) acc_pc fw gdp Hprog_acc
  Hprog_int32 (compile_program_tailcall ge Hgdc lam) _ _ _ _ _ Hload Hgd Hrun Hfinal Hok.
exact: (compile_program_terminates ge lam ak G ρ sp a envv x s' W sto Hwf_lam Hsafe1 Hρ Hcs Hsto Hfv
  Hs' Hf').
Qed.

Lemma side_eval gdp lam ρ sp a envv x W sto m σ0 σ1 r
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hsafe1 : ~ wrong G noslot ρ lam)
    (Hρ : Sim.L.cur_inst ρ = None)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v, eval G ρ lam v.
Proof.
have [v Hok] := side_eval_ok gdp lam ρ sp a envv x W sto m σ0 σ1 r Hwf_lam Hsafe1 Hρ Hfv Hcs Hsto
  Hprog_acc Hprog_int32 Hload Hgd Hrun Hfinal.
by exists v; apply: (proj1 (eval_ok_eval G)).
Qed.

End Side.

(** ** The slice theorem *)

Section SliceHalting.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).

(** [slice_theorem_co] with L1 progress ([Hsafe1]) in place of L1
    termination: the C run that returned shows that the term evaluates. *)
Theorem slice_theorem_co_halting gdp t σ T lam ρ sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hsafe1 : ~ wrong (ccode Σ) noslot ρ lam)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) ρ lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have [v He] := side_eval ge ak acc_pc fw (ccode Σ) Hgdc gdp lam ρ sp a envv x W sto m σ0 σ1 r
  Hwf_lam Hsafe1 (denote_cur_inst Σ _ _ Hsubst) Hfv Hcs Hsto Hprog_acc Hprog_int32 Hload Hgd Hrun Hfinal.
have [W' [m' [s' [w [t' H]]]]] := slice_theorem_co Σ wfΣ Γ Hmk HPT ge ak acc_pc fw Hgdc gdp t σ T lam
  ρ v sp a envv x W sto m σ0 σ1 r Htrans Hsubst Htyped Hwf_lam He Hfv Hcs Hsto Hprog_acc
  Hprog_int32 Hload Hgd Hrun Hfinal.
by exists v, W', m', s', w, t'.
Qed.

(** The same for the runs of [vm_step_full] that never reach the adoption
    of a literal ([Hadopt]). *)
Theorem slice_theorem_full_halting gdp t σ T lam ρ sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hsafe1 : ~ wrong (ccode Σ) noslot ρ lam)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hadopt : VMC.Refine.Sim.adopt_free (pg_code P) (Model.vm_step_full (pg_code P) acc_pc gdp) σ0)
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) ρ lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
exact: (slice_theorem_co_halting gdp t σ T lam ρ sp a envv x W sto m σ0 σ1 r Htrans Hsubst Htyped
  Hwf_lam Hsafe1 Hfv Hcs Hsto Hprog_acc Hprog_int32 Hload Hgd
  (rtc_vm_step_full_pa acc_pc _ _ _ _ Hadopt Hrun) Hfinal).
Qed.

Corollary slice_closed_co_halting gdp t T lam sp a envv x W sto m σ0 σ1 r
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Htyped : Σ ;;; Γ |- t : T)
    (Hwf_lam : wf_lam 0 lam)
    (Hsafe1 : ~ wrong (ccode Σ) noslot [] lam)
    (P := compile_program ge lam)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists v W' m' s' w t',
    eval (ccode Σ) [] lam v /\
    wle W W' /\
    star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ st_accu s' = w /\
    Repr.repr_state acc_pc fw m' σ1 s' /\ repr_gd acc_pc fw (pg_globals P) gdp m' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw m' (Model.st_heap σ1) w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W'
      (st_store s') /\
    ∥ Σ ;;; Γ |- t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
have Htyped' : Σ ;;; Γ |- subst [] 0 t : T by rw subst_empty.
have := slice_theorem_co_halting gdp t [] T lam [] sp a envv x W sto m σ0 σ1 r Htrans
  (Forall2_nil _) Htyped' Hwf_lam Hsafe1 (fv_loaded_closed (GG := GG) ge ak W lam envv Hwf_lam) Hcs Hsto
  Hprog_acc Hprog_int32 Hload Hgd Hrun Hfinal.
by rw subst_empty.
Qed.

End SliceHalting.

(** ** The main theorems

    Stated for the machine of the C loop ([ModelParrayStep.vm_step_pa]),
    like [Main.vm_conv_sound]. *)

Section VMConvHalting.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Hypotheses (Hgdc1 : const_gd_ok ge1) (Hgdc2 : const_gd_ok ge2).
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

(** [vm_conv_sound] with L1 progress ([Hsafe1], [Hsafe2]) in place of L1
    termination ([Hterm1], [Hterm2]). *)
Theorem vm_conv_sound_halting pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 progress *)
    (Hsafe1 : ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l1)
    (Hsafe2 : ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2,
       eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
have Hwf1' : wf_lam #|rel_env #|Γ| | l1 by rw length_rel_env.
have Hwf2' : wf_lam #|rel_env #|Γ| | l2 by rw length_rel_env.
exact: (vm_conv_sound Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2
  (side_eval ge1 ak1 acc1 fw1 (ccode Σ) Hgdc1 gdp1 l1 _ sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 Hwf1'
     Hsafe1 (cur_inst_rel_env _) Hfv1 Hcs1 Hsto1 Hprog_acc1 Hprog_int32_1 Hload1 Hgd1 Hrun1 Hfinal1)
  (side_eval ge2 ak2 acc2 fw2 (ccode Σ) Hgdc2 gdp2 l2 _ sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2 Hwf2'
     Hsafe2 (cur_inst_rel_env _) Hfv2 Hcs2 Hsto2 Hprog_acc2 Hprog_int32_2 Hload2 Hgd2 Hrun2 Hfinal2)
  Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2
  Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

Corollary vm_conv_sound_closed_halting pb t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R [] t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam 0 l1) (Hwf2 : wf_lam 0 l2)
    (Hsafe1 : ~ wrong (ccode Σ) noslot [] l1)
    (Hsafe2 : ~ wrong (ccode Σ) noslot [] l2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2, eval (ccode Σ) [] l1 v1 -> eval (ccode Σ) [] l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val Σ pb 0 v1 v2) :
  ∥ pbηp pb Σ [] t1 t2 ∥.
Proof.
exact: (vm_conv_sound_halting pb [] t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hsafe1 Hsafe2
  (fv_loaded_closed (GG := GG1) ge1 ak1 W1 l1 envv1 Hwf1) (fv_loaded_closed (GG := GG2) ge2 ak2 W2 l2 envv2 Hwf2) Hcs1 Hcs2
  Hsto1 Hsto2 Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

(** [vm_conv_sound_m] (re-entries backed by machine runs) with L1 progress
    in place of L1 termination. *)
Theorem vm_conv_sound_m_halting pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hsafe1 : ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l1)
    (Hsafe2 : ~ wrong (ccode Σ) noslot (rel_env #|Γ|) l2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2,
       eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val_m ge1 Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
have Hwf1' : wf_lam #|rel_env #|Γ| | l1 by rw length_rel_env.
have Hwf2' : wf_lam #|rel_env #|Γ| | l2 by rw length_rel_env.
exact: (vm_conv_sound_m Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2
  (side_eval ge1 ak1 acc1 fw1 (ccode Σ) Hgdc1 gdp1 l1 _ sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 Hwf1'
     Hsafe1 (cur_inst_rel_env _) Hfv1 Hcs1 Hsto1 Hprog_acc1 Hprog_int32_1 Hload1 Hgd1 Hrun1 Hfinal1)
  (side_eval ge2 ak2 acc2 fw2 (ccode Σ) Hgdc2 gdp2 l2 _ sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2 Hwf2'
     Hsafe2 (cur_inst_rel_env _) Hfv2 Hcs2 Hsto2 Hprog_acc2 Hprog_int32_2 Hload2 Hgd2 Hrun2 Hfinal2)
  Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2
  Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End VMConvHalting.

End PrimTable.
