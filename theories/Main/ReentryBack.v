(** * Re-entries into the machine, backward: from a finite L2 run to L1

    Main/Reentry.v and Main/ReentrySwitch.v relate the re-entries of
    [vm.ml] to L1 forward: an L1 evaluation of the closure application
    ([apply_reentry]), of the return type of a stuck match
    ([type_reentry]) or of one of its branches ([branch_reentry],
    [ConvL3Reentry.BranchGen.branch_reentry_gen]) is matched by the run of
    the machine started in the re-entry state ([apply_state],
    [type_state], [branch_state]). This file shows the converse for
    termination: if that run reaches a state where the machine cannot
    continue ([SimBack.final]), and the L1 re-entry does not go wrong,
    then it evaluates ([apply_back], [type_back], [branch_back]).

    ** Approach

    As [SimBack.compile_program_terminates]: the finite run gives
    [fin n s] for the re-entry state ([fin_of_star]); the forward proofs
    are followed step by step up to the state matching the code of the
    term (or the normalised entry state of the application), where the
    converse simulation [SimBack.back] is used instead of [sim]
    ([B_apply], [B_eval]), with [fin] carried along the steps
    ([fin_star]).

    [B_eval] needs, besides the preconditions of [P_eval], the shape of
    the stack below the current frame ([shape_ok]) for a continuation that
    returns. The return-type code ends with [POP sz; STOP], which does not
    return. A branch ends with [RETURN sz] in tail position, to the frame
    [ra_frame stop] below the saved stack, and with [RETURN 0] ([Kjump])
    otherwise, to the frame [ra_frame (popstop #|saved|)] above it. Only
    the frames are needed, not the code at [stop] / [popstop] (the run
    may stop anywhere): [stop_at] and [popstop_at], hypotheses of the
    forward lemmas, are not hypotheses here. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine PrimInt.
From VMC.Machine Require Dyn.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram SimBack.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Main Require Import Reentry ReentrySwitch ReadyDefs.
From VMC.Main Require Slice.
From VMC.Refine Require Sim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

Module L := VMC.Lambda.Eval.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.


Section Back.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The function slots the values may hold ([Sim.vr_slot]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants, the world of the store the
    runs start with, and the linking hypothesis in that world. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl W).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation wrong_apply := (wrong_apply G).
#[local] Abbreviation apply_sl := (apply_sl G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation switch_safe := (switch_safe G).
#[local] Abbreviation run_switch_sl := (run_switch_sl G).
#[local] Abbreviation arel := (arelW ge c gd lpos ak sl W).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation matchk := (matchk (off:=0) ge c gd lpos).

(** ** Applying a closure: [apply_varray] / [apply_arguments] *)

(** L2 → L1: if the machine started by [apply_varray wf ws] on L2 values
    related to [f] and [vs] reaches a state where it cannot continue, and
    the application of [f] to [vs] does not go wrong, then it evaluates. *)
Theorem apply_back f vs wf ws stop rest σ s' :
  vrel f wf -> Forall2 vrel vs ws -> store_inv W σ -> vs <> [] -> ~ wrong_apply sl f vs ->
  star c gd (apply_state stop wf ws rest σ) s' -> SimBack.final c gd s' ->
  exists v, apply_sl sl f vs v.
Proof.
move=> Hf Hvs Hσ Hne Hnw Hs Hfin.
have [n Hn] := fin_of_star _ _ _ _ Hs Hfin.
have Hwne : ws ++ [] <> [].
  rw app_nil_r => E; subst ws; apply: Hne; apply/length_zero_iff_nil.
  exact: Forall2_length Hvs.
have [s Hnorm] := norm_entry ge c gd lpos ak sl G W f wf wf (ws ++ []) (Cpos stop) val_unit 0 rest σ
  Hf (not_wrong_fun _ _ Hnw) Hwne Hσ.
move: Hn; rw apply_state_entry => Hn.
have Hb := (proj2 (proj2 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n))) f vs Hnw Hne.
exact: (Hb W wf ws [] (Cpos stop) val_unit 0 rest wf σ s (wle_refl W) (or_introl Hf) Hvs Hσ Hnorm
  (fin_star _ _ _ _ _ Hn (norm_gstar (off:=0) ge c gd lpos ak sl W _ _ _ _ _ _ _ Hf Hnorm))).
Qed.

(** ** The return type: [Vm.type_of_switch] *)

(** L2 → L1: if the machine started by [type_of_switch] on the zipper of
    the accumulator of a stuck match reaches a state where it cannot
    continue, and the return-type term does not go wrong in the
    environment of the match, then it evaluates. *)
Theorem type_back acc ci ρ pt brs wacc z sw rest σ s' :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> store_inv W σ -> ~ wrong sl ρ pt ->
  star c gd (type_state sw rest σ) s' -> SimBack.final c gd s' ->
  exists vt, eval_sl sl ρ pt vt.
Proof.
move=> Har Hz Hσ Hnw Hs Hfin.
have [n Hn] := fin_of_star _ _ _ _ Hs Hfin.
have [md [typ [p [r [sz [FV [lc [lb [rest' [Etc [_ [Hst [Hrec [Hfv [_ [_ [_ [Hsz [Hsc [Hmo [Hu1 Hu2]]]]]]]]]]]]]]]]]]]]] :=
  arel_switch ge c gd lpos ak sl W _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [_ [_ [Htyp _]]]]]]]]]] := Hsc.
have [st1 [tcode [st2 [mx [Ok1 [[Hpre Hfuns] [Ecomp Hpl]]]]]]] := Htyp.
move: Hwf => /andP [/andP [_ Hwpt] _].
set R := mkRegs (map SVal (sw_stk sw) ++ rest) crazy_val (sw_env sw) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Henv : env_relW (off:=0) ge c gd lpos ak sl W ρ r sz FV R :=
  env_rel_saved ge c gd lpos ak sl W _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2.
move: Hn; rw /type_state Etc => Hn.
exact: (proj1 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) ρ pt Hnw W md r sz [Kpop sz; Kstop] tcode st1 st2
  FV 0 s1 R (wle_refl W) Hmo
  Hwpt Ecomp Ok1 Hpre Hfuns Hcenv Hm1 Henv Hσ ltac:(rw /=; lia)
  (tail_ret_none [Kpop sz; Kstop] sz erefl) (shape_none [Kpop sz; Kstop] R erefl)
  (fin_star _ _ _ _ _ Hn Hs1).
Qed.

(** ** The branches: [Vm.apply_switch] *)

(** L2 → L1: if the machine started by [apply_switch] on the zipper of
    the accumulator of a stuck match and an argument related to [a]
    reaches a state where it cannot continue, and the branch [a] selects
    exists, has the arity of [a] and does not go wrong ([switch_safe]),
    then the branch evaluates. *)
Theorem branch_back acc ci ρ pt brs wacc z sw tc stop popstop a warg rest σ s' :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  switch_safe sl ρ brs a -> vrel a warg -> store_inv W σ ->
  star c gd (branch_state stop popstop sw tc warg rest σ) s' -> SimBack.final c gd s' ->
  exists v, run_switch_sl sl ρ brs a v.
Proof.
move=> Har Hz Htc Hsafe Ha Hσ Hs Hfin.
have [n Hn] := fin_of_star _ _ _ _ Hs Hfin.
have [md [typ [p [r [sz [FV [lc [lb [rest' [_ [Ecp [Hst [Hrec [Hfv [Hpl [Hlc [Hlb [Hsz [Hsc [Hmo [Hu1 Hu2]]]]]]]]]]]]]]]]]]]]] :=
  arel_switch ge c gd lpos ak sl W _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [Ean [Hmode [_ [Hcb [Hbb _]]]]]]]]]]]] := Hsc.
move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [_ /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] Hwcb] Hwnb] _] _].
have Etc : tc = tailcall an by move: Htc; rw Ean tailrec_annot => -[<-].
have [Hd [Htcs [Htbs _]]] := decode_switch ge c gd lpos lc lb _ _
  ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed ge c gd lpos _ _ _ _ Hpl).
(* the registers the branch starts with, and the stack below its frame *)
set saved := sw_stk sw.
have Henv0 := env_rel_saved ge c gd lpos ak sl W _ _ _ _ _ (sw_env sw) rest warg σ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2.
have [Rb [Es0 [Hrb [Hxb [Ecb [Heb [Hstb [Hbr Hend]]]]]]]] : exists Rb,
    branch_state stop popstop sw tc warg rest σ = at_pc (sw_code sw) Rb /\
    r_accu Rb = warg /\ r_extra Rb = 0 /\ cenv_ok r szb 0 /\
    env_relW (off:=0) ge c gd lpos ak sl W ρ r szb FV Rb /\
    r_store Rb = σ /\
    (branch = Kreturn sz \/ branch = Kjump) /\
    forall R L ct, r_sp R = L ++ r_sp Rb -> r_extra R = 0 ->
      shape_ok (add_pop #|L| (branch :: ct)) R.
{ case: Hmode => [[Ht [-> ->]]|[Ht [-> ->]]]; rw Ht in Etc; subst tc.
  - exists (mkRegs (map SVal saved ++ ra_frame stop ++ rest) warg (sw_env sw) 0 σ).
    split => //; do 2 (split => //); split => //.
    split; first exact: (env_rel_saved ge c gd lpos ak sl W _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2).
    split => //. split; first by left.
    move=> R L ct E1 E2 k; rw ret_drop_add_pop /= => -[<-].
    exists [], (Cpos stop), val_unit, 0, rest, (L ++ map SVal saved).
    rw E1 /= -app_assoc; split => //; split; last by rw E2.
    by rw length_app length_map Hsz.
  - exists (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 σ).
    split => //; do 2 (split => //).
    split; first exact: (cenv_ok_le lpos ak sl _ _ _ _ (Nat.le_0_l _) (cenv_ok_push lpos ak sl _ _ _ 3 Hcenv)).
    split.
      exact: (env_rel_push ge c gd lpos ak sl W _ _ _ _ (mkRegs (map SVal saved ++ rest) warg (sw_env sw) 0 σ)
        (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 σ)
        (ra_frame (popstop #|saved|)) _ Hcenv erefl erefl (Nat.le_refl 0) Henv0).
    split => //. split; first by right.
    move=> R L ct E1 E2 k; rw ret_drop_add_pop /= => -[<-].
    exists [], (Cpos (popstop #|saved|)), val_unit, 0, (map SVal saved ++ rest), L.
    by rw E1 E2 /=; split => //; split => //; lia. }
have Htr : forall ct k, tail_ret (branch :: ct) = Some k -> k = szb.
  move=> ct k; case: Hmode => [[_ [-> ->]]|[_ [-> _]]] //= [<-] //.
have Hnp : forall ct, npops (branch :: ct) = 0 by case: Hbr => -> ct.
have Ha0 : forall ct, add_pop 0 (branch :: ct) = branch :: ct by case: Hbr => -> ct.
move: Hn; rw Es0 Ecp => Hn.
case: a Hsafe Ha => [ρa m ba|n0|tag vs|a0 args0|ρa defs i args0|ρa defs i args0|?|? ?] Hsafe Ha //=.
- (* a constant constructor: its tag is below the number of constant
     branches, its immediate is the tag *)
  have [b [Hb Hnwb]] := Hsafe.
  set tag := L.int_tag n0 in Hb.
  have Etag : imm_of_int n0 = Z.of_nat tag.
    by apply: imm_of_int_int_tag; have := nth_error_Some_length Hb; move: Hnc; lia.
  have Ew : warg = Vint n0 by inversion Ha.
  have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [[Hpre Hfuns] [Hcomp [HA HX]]]]]]]]]]]] := Hcb _ _ Hb.
  have Hlt : tag < #|lc| by rw Hlc; apply: nth_error_Some_length Hb.
  have Hjump : Dyn.gstar (off:=0) c gd (at_pc (Cpos p) Rb) (at_pc (Cpos (lpos l)) Rb).
    apply: Dyn.gstar_one; last by eapply Dyn.gdyn_at; [exact: Hd|move=> t /=; rw Hrb Ew|rw /Dyn.pending /= Hxb; lia].
    have -> : Rb = mkRegs (r_sp Rb) (Vint n0) (r_env Rb) (r_extra Rb) σ.
      by case: (Rb) Hrb Ew Hstb => ? ? ? ? ? /= -> -> ->.
    have -> : lpos l = (p + 2 + (lpos l - (p + 2)))%Z by lia.
    rw /at_pc /=.
    apply: SR_switch_int Hd _ _; first by rw Etag; lia.
    rw Etag. exact: Htcs _ _ Hl.
  have Hm2 : matchk aux (at_pc (Cpos (lpos l)) Rb) Rb.
    by apply: (branch_at (off:=0) ge c gd lpos (Kswitch lc lb :: A) l X aux p Rb _ HX); [rw /= -HA|rw /rpend Hxb; lia].
  have Hwb : wf_lamM md #|ρ| b by move: Hwcb => /forallb_forall; apply; apply: nth_error_In Hb.
  have Hsh := Hend Rb [] ct erefl Hxb.
  rw Ha0 in Hsh.
  have [v Hv] := (proj1 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) ρ b Hnwb W md r szb (branch :: ct) aux st1 st2 FV 0
    _ Rb (wle_refl W) Hmo Hwb Hcomp Ok1 Hpre Hfuns Ecb Hm2 Heb ltac:(by rw Hstb) ltac:(rw Hnp; lia) (Htr ct) Hsh
    (fin_star _ _ _ _ _ Hn Hjump).
  by exists v; apply: rss_int Hb Hv.
- (* a block *)
  have [Htag0 [ids [b [Hb [Hids Hnwb]]]]] := Hsafe.
  have [ws [Ew [Hvsne Hf]]] := vrel_block_inv _ _ _ _ _ _ _ _ _ _ Ha.
  have Hwsne : ws <> [] by move=> Ew'; move: Hf; rw Ew'; inversion 1; subst; exact: Hvsne.
  have [le [Hle [Hnest Hbb']]] := Hbb.
  have [ct [st1 [aux [st2 [Ok1 [[Hpre Hfuns] [Hcomp Hent]]]]]]] := Hbb' _ _ _ Hb.
  have Htag : S (tag - 1) = tag by move: Htag0; clear; lia.
  rw Htag in Hent.
  have Hlen : #|ids| = #|ws| by rw Hids (Forall2_length Hf).
  have H1 : (Z.of_nat #|lc| < 2 ^ 24)%Z by rw Hlc; exact: Hnc.
  have H2 : (Z.of_nat #|lb| < 256)%Z by rw Hlb /last_non_constant_constructor_tag; lia.
  have H3 : (Z.of_nat #|le| < 2 ^ 24)%Z by rw Hle; exact: Hnb.
  have [s3 [Hs3 Hm3]] := switch_block_run (off:=0) ge c gd lpos ak sl _ _ _ _ _ _ _ _ ws Rb Hpl H1 H2 H3
    Hnest Hent ltac:(by rw Hrb Ew) (esym Hlen) Hwsne ltac:(rw /rpend Hxb; lia).
  have Hwb : wf_lamM md #|List.rev vs ++ ρ| b.
    rw length_app List.length_rev -Hids.
    by move: Hwnb => /forallb_forall /(_ _ (nth_error_In _ _ Hb)).
  have Henv' := env_rel_param ge c gd lpos ak sl W _ _ _ _ Rb (set_sp Rb (map SVal ws ++ r_sp Rb)) _ _
    Ecb Heb Hf erefl erefl erefl.
  rw -Hids in Henv'.
  have Htr' : forall k, tail_ret (add_pop #|ids| (branch :: ct)) = Some k -> k = szb + #|ids|.
    move=> k; rw tail_ret_add_pop; case E: (tail_ret (branch :: ct)) => [k'|] //= [<-].
    by rw (Htr _ _ E); lia.
  have Hnp' : npops (add_pop #|ids| (branch :: ct)) <= szb + #|ids|.
    by case: Hbr => -> /=; [lia|case: (_ =? 0) => /=; lia].
  have Hsh := Hend (set_sp Rb (map SVal ws ++ r_sp Rb)) (map SVal ws) ct erefl Hxb.
  rw length_map -Hlen in Hsh.
  have [v Hv] := (proj1 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) (List.rev vs ++ ρ) b Hnwb W md
    (push_param #|ids| szb r) (szb + #|ids|) _ aux st1 st2 FV 0 _ _ (wle_refl W) (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf Hmo) Hwb Hcomp Ok1 Hpre Hfuns
    (cenv_ok_param lpos ak sl _ _ _ Ecb) Hm3 Henv' ltac:(by rw /= Hstb) Hnp' Htr' Hsh
    (fin_star _ _ _ _ _ Hn Hs3).
  by exists v; apply: rss_block Htag0 Hb Hids Hv.
Qed.

(** ** ACCUMULATE in the runs above

    The L2–L3 refinement of a run assumes [Sim.accu_ok] of its start
    (see [Slice.compile_program_accu_ok]); without L1 termination, from
    the L1 progress hypotheses of the lemmas above, as
    [Slice.compile_program_accu_ok_nw]: a run to an ACCUMULATE that fails
    [Dyn.accu_env_ok] is finished for the lemmas above ([SimBack.final]),
    so L1 evaluates, and the run of the forward simulation, which passes
    through the same state, meets [Dyn.dyn] there. That run halts at the
    code of [stop] and [popstop] ([stop_at], [popstop_at]: the run of the
    machine goes on there, so they are hypotheses here). *)

Lemma apply_back_accu_ok f vs wf ws stop rest σ :
  vrel f wf -> Forall2 vrel vs ws -> store_inv W σ -> vs <> [] -> ~ wrong_apply sl f vs ->
  stop_at c stop ->
  VMC.Refine.Sim.accu_ok c gd (apply_state stop wf ws rest σ).
Proof.
move=> Hf Hvs Hσ Hne Hnw Hstop.
apply: Slice.accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := apply_back f vs wf ws stop rest σ s Hf Hvs Hσ Hne Hnw Hs (SimBack.final_bad _ _ _ Hb).
have [s' [Hs' Hh]] := apply_reentry_gs (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs f vs v wf ws stop rest σ Hv Hf Hvs
  Hσ Hstop.
exact: Slice.not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

Lemma type_back_accu_ok acc ci ρ pt brs wacc z sw rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> store_inv W σ -> ~ wrong sl ρ pt ->
  VMC.Refine.Sim.accu_ok c gd (type_state sw rest σ).
Proof.
move=> Har Hz Hσ Hnw.
apply: Slice.accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := type_back acc ci ρ pt brs wacc z sw rest σ s Har Hz Hσ Hnw Hs
  (SimBack.final_bad _ _ _ Hb).
have [W' [s' [_ [Hs' [Hh _]]]]] := type_reentry_gs (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs acc ci ρ pt brs wacc z
  sw v rest σ Har Hz Hv Hσ.
exact: Slice.not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

(** The run returns to the frame of [stop], or of [popstop] (not in tail
    position): the code there is STOP, or [POP; STOP]. *)
Lemma branch_back_accu_ok acc ci ρ pt brs wacc z sw tc stop popstop a warg rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  switch_safe sl ρ brs a -> vrel a warg -> store_inv W σ ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  VMC.Refine.Sim.accu_ok c gd (branch_state stop popstop sw tc warg rest σ).
Proof.
move=> Har Hz Htc Hsafe Ha Hσ Hstop Hps.
apply: Slice.accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := branch_back acc ci ρ pt brs wacc z sw tc stop popstop a warg rest σ s Har Hz Htc
  Hsafe Ha Hσ Hs (SimBack.final_bad _ _ _ Hb).
have [W' [s' [_ [Hs' [Hh _]]]]] := branch_reentry_gs (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs acc ci ρ pt brs
  wacc z sw tc stop popstop a v warg rest σ Har Hz Htc Hstop Hps Hv Ha Hσ.
exact: Slice.not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

End Back.

End PrimTable.
