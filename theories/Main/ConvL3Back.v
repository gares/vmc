(** * The re-entries of the L3 conversion test give L1 runs

    [ConvL3Reentry.reentry_apply], [reentry_type], [reentry_branch] read
    the result of an L3 re-entry as the L1 result of the re-entry, when
    that L1 run exists. Here the L1 run is obtained from the L3 run
    itself: the L3 run reached [final], so the L2 run from the state it
    represents stops ([Halting.vm_run_full_final]), so the L1 re-entry
    evaluates unless it goes wrong (Main/ReentryBack.v: [apply_back],
    [type_back], [branch_back]). The L1 progress hypotheses ([~ wrong_apply],
    [~ wrong], [switch_safe]) come from typing (Main/ReadyClos.v,
    Main/ReadySwitch.v). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Refine Require SimFull SimSwitch.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read ConvL3Reentry Halting
  ReadyDefs ReentryBack.
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World0.
Import ListNotations.

Section Back.
Variables (ge : glob_env) (D : odec).
(** The table of compiled constant bodies. *)
Variable (G : ctable).
#[local] Abbreviation apply_sl := (apply_sl G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation run_switch_sl := (run_switch_sl G).
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation wrong_apply := (wrong_apply G).
#[local] Abbreviation switch_safe := (switch_safe G).

(** An L3 run of the program of [R] from a state representing [s0] that
    reaches [final] gives an L2 run from [s0] that stops. *)
Lemma run_final (R : rside) σ0 σ1 r s0 :
  side_ok ge D G R -> Repr.repr_state (rs_acc R) (rs_fw R) Repr.no_cells σ0 s0 ->
  rgd ge R (Model.st_heap σ0) ->
  relations.rtc (Model.vm_step_full (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  Model.final (rs_prog ge R) σ1 r ->
  exists s', Machine.star (rs_prog ge R) (pg_globals (rs_P ge R)) s0 s' /\
    SimBack.final (rs_prog ge R) (pg_globals (rs_P ge R)) s'.
Proof.
move=> Hok Hload Hgd Hrun Hfin.
exact: (vm_run_full_final (rs_prog ge R) (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R)
  (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) (compile_program_tailcall ge (so_const_gd _ _ _ _ Hok) (rs_lam R)) _ _ _ _
  Hload Hgd Hrun Hfin).
Qed.

(** ** Applying a closure to fresh variables *)

Lemma back_apply3 (R : rside) sl h f vf k m h1 r :
  side_ok ge D G R -> rreads ge R sl h f vf -> rgd ge R h ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> 0 < m -> ~ wrong_apply sl vf (fresh k m) ->
  exists w, apply_sl sl vf (fresh k m) w.
Proof.
(* TODO cofix L3: to be redone at the empty location map [Repr.no_cells] and on the conversion test with cofixpoints (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hok [x [Hx Hvx]] Hgd Haf Hm Hnw.
destruct Haf as [h0 ws c h1 r Hsub Hfr Hlen Hm' Hcl [σ1 [Hrun [Hfin Eh]]]].
subst h1 m.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [xs [Hxs Hvs]] := fresh_repr ge D G _ sl _ _ _ Hok Hfr.
have Exs := Forall2_length Hxs.
have [cp [Ecp Hcp]] := code_of_repr R h0 x f c Hx0
  (fun t fs E => vrel_block_tag ge R sl vf t fs ltac:(by rw -E)) Hcl.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) Repr.no_cells
    (apply_st (rs_side ge R) c f ws h0) (apply_state (rs_stop R) x xs []).
{ constructor => /=.
  - by rw /fun_code_of Ecp.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - exact: Hx0.
  - exact: Hx0.
  - by rw Exs; lia. }
have [s' [Hs Hf]] := run_final R _ _ _ _ Hok Hload (rgd_weaken ge R _ _ Hsub Hgd) Hrun Hfin.
apply: (apply_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R)
  sl G (so_const_slots_sl ge D G R sl Hok) vf (fresh k #|ws|) _ xs (rs_stop R) [] s' Hvx Hvs _ Hnw Hs Hf).
by move/(f_equal (@length _)); rw length_fresh /=; lia.
Qed.
*)

(** ** The return type of a stuck match *)

Lemma back_type3 (R : rside) sl h zw sw3 acc ci ρ pt brs xacc xz h1 r :
  side_ok ge D G R ->
  rs_arel ge R sl (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> rgd ge R h ->
  type_of_switch3 (rs_side ge R) h sw3 h1 r -> ~ wrong sl ρ pt ->
  exists vt, eval_sl sl ρ pt vt.
Proof.
(* TODO cofix L3: to be redone at the empty location map [Repr.no_cells] and on the conversion test with cofixpoints (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hok Har Hz Hrs Hgd [σ1 [Hrun [Hfin Eh]]] Hnw; subst h1.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ Hz Hrs.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) Repr.no_cells (type_st sw3 h)
    (type_state (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) []).
  split => //=; first by rw app_nil_r; apply/Repr.repr_stack_vals.
  exact: Repr.RInt.
have [s' [Hs Hf]] := run_final R _ _ _ _ Hok Hload Hgd Hrun Hfin.
exact: (type_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R)
  sl G (so_const_slots_sl ge D G R sl Hok) acc ci ρ pt brs xacc _ _ [] s' Har erefl Hnw Hs Hf).
Qed.
*)

(** ** The branches of a stuck match *)

Lemma back_branch3 (R : rside) sl h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r :
  side_ok ge D G R ->
  rs_arel ge R sl (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc -> rgd ge R h ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  switch_safe sl ρ brs (branch_arg k tag ar) ->
  exists w, run_switch_sl sl ρ brs (branch_arg k tag ar) w.
Proof.
(* TODO cofix L3: to be redone at the empty location map [Repr.no_cells] and on the conversion test with cofixpoints (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hok Har Hz Hrs Hra Hgd Hba Has Hsafe.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ Hz Hrs.
have [_ Etc'] := annot_repr _ _ _ _ _ _ Hann Hra.
have [warg [Hsub [Harg Hvarg]]] := branch_arg_repr ge D G _ sl _ _ _ _ _ _ Hok Hba.
have [ps [σ1 [Hrun3 [Hfin Eh]]]] : exists ps,
    run3 (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) h1 r.
  inversion Has as [h1' r' Etrue Hr3|ps h1' r' Efalse Hps Hr3]; subst.
    by exists 0%Z; move: Hr3; rw -Etrue.
  by exists ps; move: Hr3; rw -Efalse.
subst h1.
have Hsv' := Repr.repr_vals_weaken Hsub Hsv.
have He' := Repr.repr_val_weaken Hsub He.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) Repr.no_cells (branch_st (rs_side ge R) sw3 tc ps a ha)
    (branch_state (rs_stop R) (fun _ => ps)
       (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) tc warg []).
{ rw /branch_st /branch_state; case: (tc); split => //=.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - constructor; first by [].
    do 2 (constructor; first exact: Repr.RInt).
    by rw app_nil_r; apply/Repr.repr_stack_vals. }
have Htc : Machine.is_tailrec_switch (value_of_annot an) = Some tc by rw Etc'; exact: tailrec_annot.
have Hgd' : rgd ge R (Model.st_heap (branch_st (rs_side ge R) sw3 tc ps a ha)).
  by rw /branch_st; case: (tc); exact: rgd_weaken Hsub Hgd.
have [s' [Hs Hf]] := run_final R _ _ _ _ Hok Hload Hgd' Hrun3 Hfin.
exact: (branch_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R)
  sl G (so_const_slots_sl ge D G R sl Hok) acc ci ρ pt brs xacc _ _ tc (rs_stop R) (fun _ => ps) (branch_arg k tag ar) warg [] s'
  Har erefl Htc Hsafe Hvarg Hs Hf).
Qed.
*)

End Back.
