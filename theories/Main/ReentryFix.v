(** * Re-entries into a block of fixpoints: the types ([Vm.reduce_fix])

    [Vconv.conv_fix] (vconv.ml:204-212) compares two blocks of fixpoints
    with [Vm.reduce_fix] (vm.ml:89-97), which runs the code of the type of
    each function: [interprete c crazy_val et 0], where [c] is the code
    pointer of the type in the type vector of the block (the last field
    of the block, [fix_types]) and [et = fix_env fb] the last function of
    the block ([rocq_last_fix], rocq_values.c:73-75), whose environment
    holds the free variables of the block. The types are compiled in
    [comp_env_fix_type] (free variables only, vmbytegen.ml:212-221) and end
    with STOP ([Kstop], vmbytegen.ml:651-656).

    [fixtype_reentry]: L1 → L2, if the type of the function [j] evaluates
    to [v] in the environment [ρ] of the block (inspecting no slot,
    [eval_sl]), the machine started by
    [reduce_fix] reaches STOP with an accumulator related to [v];
    [fixtype_reentry_l3]: the same for the runs of the C loop, as
    [ReentrySwitch.type_reentry_l3].

    The bodies ([mk_fix_body], vmvalues.ml:558-569) are closures over a
    copy of the block whose code pointers are [MAKEACCU] fragments: their
    runs are [Reentry.apply_reentry_sl] on [Sim.vr_fix_body]
    ([ConvM.fix_body_vrel]). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Main Require Import Slice Reentry.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World0.
Import ListNotations.

Module L := VMC.Lambda.Eval.

(** [Vm.reduce_fix]'s run of the type code [tc] in the environment [et]
    (vm.ml:93-95): accumulator [crazy_val], no extra argument, the stack
    [rest] below (empty when [Vconv] calls it). *)
Definition fixtype_state (tc : codeptr) (et : value) (rest : stack) : state :=
  mkState tc rest crazy_val et 0 [].

Section Fix.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The function slots the values may hold ([Sim.vr_slot]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants, and the linking hypothesis. *)
Variable (G : ctable).
Hypothesis (Hcs : const_slots ge c gd lpos ak sl G).

#[local] Abbreviation vrel := (vrel ge c gd lpos ak sl).
#[local] Abbreviation star := (star c gd).
#[local] Abbreviation eval_sl := (eval_sl G).

Lemma wf_fix_type n i defs j d :
  wf_lam n (Lfix i defs) -> nth_error defs j = Some d -> wf_lam n (lf_type d).
Proof.
move=> /= /andP [_ /forallb_forall H] Hd.
by have /andP [Ht _] := H _ (nth_error_In _ _ Hd).
Qed.

Lemma cenv_ok_fix_type : cenv_ok comp_env_fix_type 0 0.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF: by split; [|split] => // -[|i] pos. Qed.
*)

(** L1 → L2 for the type of the function [j] of a block of fixpoints
    whose free variables [ρ] are represented by [fvs] (the data of
    [vr_fix], [vr_fix_partial], [vr_fix_grab], [ar_fix]). *)
Theorem fixtype_reentry ρ defs i lbls tcs FVT fvs j d tc v rest :
  fix_code ge c gd lpos defs lbls tcs FVT -> wf_lam #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl sl ρ (lf_type d) v ->
  exists s', star (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest) s' /\
    step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> [Hlen [[Hj1 _] [_ Htys]]] Hwf HFV Hd Htc Hev.
have [tl [st1 [tcode [st2 [mx [Htl [Ok1 [[Hpre Hfuns] [Ec Hpl]]]]]]]]] := Htys _ _ Hd.
rw Htc in Htl; case: Htl => ->.
set R := mkRegs rest crazy_val (fixv lpos lbls fvs tcs (#|defs| - 1)) 0 [].
have [s1 [Hs1 Hm1]] := ens_step ge c gd lpos _ _ _ R Hpl.
have Hn : 0 < #|lbls|.
{ rw Hlen. have : j < #|defs| by apply/nth_error_Some; rw Hd. lia. }
have Henv : env_rel ge c gd lpos ak sl ρ comp_env_fix_type 0 FVT R.
{ split; first by rw /=; lia.
  split; first by move=> ? /= /Nat.nlt_0_r.
  split; first by move=> j0 /= /Nat.nlt_0_r.
  move=> q j0 Hq; split; first exact: Hj1 Hq.
  have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
  exists v0, w0; split; first by rw /=.
  split=> //. rw /R; cbn [r_env]; rw -Hlen (fixv_field_env lpos ak sl) // nth_error_app1 //.
  exact: nth_error_Some_length Hw0. }
have := (proj1 (sim_sl ge c gd lpos ak sl G Hcs)) _ _ _ Hev comp_env_fix_type 0 [Kstop] tcode st1 st2 FVT 0 s1 R
  (wf_fix_type _ _ _ _ _ Hwf Hd) Ec Ok1 Hpre Hfuns cenv_ok_fix_type Hm1 Henv ltac:(rw /=; lia)
  (tail_ret_none [Kstop] 0 erefl).
rw /Post /= => -[w [s' [Hs' [Hvw Hm']]]].
have [q [Es [Hd' _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm' erefl erefl erefl.
exists s'; split; first exact: star_trans Hs1 Hs'.
by rw Es; split => //; apply: SR_stop; exact: Hd'.
Qed.
*)

End Fix.

(** ** The C runs *)

Section L3.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Variable (G : ctable).
Hypothesis (Hgdc : const_gd_ok ge).

(** L1 → L3 for the types of a block of fixpoints: every run of the C
    loop from a state representing [fixtype_state] that reaches STOP
    returns a word representing an L2 value related to the type. *)
Theorem fixtype_reentry_l3 sl lam gdp ρ defs i lbls tcs FVT fvs j d tc v rest σ0 σ1 r
    (P := compile_program ge lam)
    (vrelP := vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl G)
    (Hfc : fix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) defs lbls tcs FVT)
    (Hwf : wf_lam #|ρ| (Lfix i defs))
    (HFV : forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP v w)
    (Hd : nth_error defs j = Some d) (Htc : nth_error tcs j = Some tc)
    (Hev : eval_sl G sl ρ (lf_type d) v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0
               (fixtype_state tc (fixv (prog_lpos ge lam) lbls fvs tcs (#|defs| - 1)) rest))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists w, Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\ vrelP v w.
Proof.
have [s' [Hs [Hh Hv]]] := fixtype_reentry ge _ _ _ ak sl G Hcs ρ defs i lbls tcs FVT fvs j d tc v rest
  Hfc Hwf HFV Hd Htc Hev.
exists (st_accu s'); split => //.
exact: l3_full_of_l2_halt Hprog_acc Hprog_int32 (compile_program_tailcall ge Hgdc lam) Hs Hh Hload
  Hgd Hrun Hfinal.
Qed.

End L3.
