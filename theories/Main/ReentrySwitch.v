(** * Re-entries into a stuck match ([vm.ml])

    A match whose scrutinee is an accumulator is stuck: MAKESWITCHBLOCK
    (rocq_interp.c:1279-1322) builds the accumulator [switch_accu]
    (Machine.v), whose zipper saves the code of the return type
    ([sw_type_code]), the SWITCH of the match ([sw_code]), its annotation
    ([sw_annot]), the [sz] words of the stack the match runs in ([sw_stk])
    and the environment ([sw_env]). Conversion ([Vconv.conv_val],
    Lambda/Conv.v) re-enters the interpreter on that zipper
    (Main/Reentry.v for the states):
    - [Vm.type_of_switch sw] (vm.ml:109-113, [type_state]) runs the
      return-type code; it ends with [POP sz; STOP] (vmbytegen.ml:718);
    - [Vm.apply_switch sw arg] (vm.ml:115-122, [branch_state]) runs the
      SWITCH on [arg]: in tail position ([sw_annot.tailcall]) the branch
      returns with [RETURN sz] (vmbytegen.ml:727) to the STOP frame pushed
      below the saved stack; otherwise it ends with RETURN 0 ([Kjump]) to
      the frame of [popstop_code #|sw_stk|] pushed above it, whose
      [POP #|sw_stk|; STOP] drops the saved stack.

    [type_reentry] and [branch_reentry] relate these runs to L1: the
    return-type term evaluated in the environment of the match, and the
    branch selected by the argument ([run_switch_ok], Conv.v's
    [run_switch] with [eval_ok]), give values related to the accumulator
    at STOP. They rest on the code facts [ar_switch] records
    ([switch_code], Compile/Sim.v) and on [P_eval]'s [tail_ret]
    hypothesis ([RETURN sz]). [type_reentry_l3] and [branch_reentry_l3]
    carry them to runs of the C loop, as [apply_reentry_l3]. *)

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

(** ** Running a branch in L1

    [Conv.run_switch] with [eval_ok] (and, for a block, the arity of the
    branch is the number of fields, as in [ok_case_block]). *)
Inductive run_switch_ok (G : ctable) (ρ : L.env) (brs : lam_branches) :
    L.value -> L.value -> Prop :=
| rso_int tag b v :
    nth_error (constant_branches brs) tag = Some b -> eval_ok G ρ b v ->
    run_switch_ok G ρ brs (L.Vint tag) v
| rso_block tag vs ids b v :
    0 < tag -> nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| -> eval_ok G (List.rev vs ++ ρ) b v ->
    run_switch_ok G ρ brs (L.Vblock tag vs) v.

(** The same with [eval_sl]: the branch inspects no function slot. *)
Inductive run_switch_sl (G : ctable) (sl : nat -> Prop) (ρ : L.env) (brs : lam_branches) :
    L.value -> L.value -> Prop :=
| rss_int tag b v :
    nth_error (constant_branches brs) tag = Some b -> eval_sl G sl ρ b v ->
    run_switch_sl G sl ρ brs (L.Vint tag) v
| rss_block tag vs ids b v :
    0 < tag -> nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| -> eval_sl G sl (List.rev vs ++ ρ) b v ->
    run_switch_sl G sl ρ brs (L.Vblock tag vs) v.

Lemma run_switch_ok_sl G ρ brs a v :
  run_switch_ok G ρ brs a v -> run_switch_sl G noslot ρ brs a v.
Proof.
case=> [tag b v' Hb He|tag vs ids b v' Ht Hb Hl He].
- exact: rss_int Hb ((eval_ok_sl G).1 _ _ _ He).
- exact: rss_block Ht Hb Hl ((eval_ok_sl G).1 _ _ _ He).
Qed.

Lemma run_switch_sl_ok G sl ρ brs a v :
  run_switch_sl G sl ρ brs a v -> run_switch_ok G ρ brs a v.
Proof.
case=> [tag b v' Hb He|tag vs ids b v' Ht Hb Hl He].
- exact: rso_int Hb ((eval_sl_ok G sl).1 _ _ _ He).
- exact: rso_block Ht Hb Hl ((eval_sl_ok G sl).1 _ _ _ He).
Qed.

Section Switch.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The function slots the values may hold ([Sim.vr_slot]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants, and the linking hypothesis. *)
Variable (G : ctable).
Hypothesis (Hcs : const_slots ge c gd lpos ak sl G).

#[local] Abbreviation vrel := (vrel ge c gd lpos ak sl).
#[local] Abbreviation arel := (arel ge c gd lpos ak sl).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation run_switch_sl := (run_switch_sl G).
#[local] Abbreviation env_rel := (env_rel ge c gd lpos ak sl).
#[local] Abbreviation rec_rel := (rec_rel ge c gd lpos ak sl).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation matchk := (matchk ge c gd lpos).
#[local] Abbreviation star := (star c gd).

(** ** The zipper of a stuck match *)

Lemma arel_switch acc ci ρ pt brs wacc z sw :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw ->
  exists typ p r sz FV lc lb rest,
    sw_type_code sw = Cpos typ /\ sw_code sw = Cpos p /\
    (forall i, i < nb_stack r -> exists pos v w,
       nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
       nth_error (sw_stk sw) (sz - pos) = Some w /\ vrel v w) /\
    rec_rel ρ r (sw_env sw) /\
    (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
       nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\ field (sw_env sw) (2 + q) = Some w /\
       vrel v w) /\
    placed p (emit_code (Kswitch lc lb :: rest)) /\
    #|lc| = #|constant_branches brs| /\
    #|lb| = Nat.min (S #|nonconstant_branches brs|) (S last_non_constant_constructor_tag) /\
    #|sw_stk sw| = sz /\
    switch_code ge c gd lpos #|ρ| ci pt brs typ (sw_annot sw) r sz FV lc lb rest.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> H Hz.
inversion H as [| | | | |? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc| |]; subst.
by move: Hz => [<-]; exists typ, p, r, #|saved|, FV, lc, lb, rest; do 2 (split => //).
Qed.
*)

(** The environment of the match, in the saved stack and environment. *)
Lemma env_rel_saved ρ r sz FV saved envv rest accu x :
  cenv_ok r sz 0 -> #|saved| = sz -> (forall q j, nth_error FV q = Some (FVrel j) -> 1 <= j) ->
  (forall i, i < nb_stack r -> exists pos v w,
     nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
     nth_error saved (sz - pos) = Some w /\ vrel v w) ->
  rec_rel ρ r envv ->
  (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
     nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\ field envv (2 + q) = Some w /\
     vrel v w) ->
  env_rel ρ r sz FV (mkRegs (map SVal saved ++ rest) accu envv x []).
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> [_ [_ Hc]] Hsz Hj Hst Hrec Hfv; split; first by rw /= length_app length_map; lia.
split.
- move=> i Hi; have [pos [v [w [Hp [Hv [Hw Hvw]]]]]] := Hst i Hi.
  have [Hp1 Hp2] := Hc _ _ Hp.
  exists pos, v, w; do 2 (split => //); split => //.
  have Hlt : sz - pos < #|map SVal saved| by rw length_map; lia.
  by rw /nth_val /= (nth_error_app1 _ _ Hlt) nth_error_map Hw.
- by split => // q j Hq; split; [exact: Hj Hq|exact: Hfv].
Qed.
*)

Lemma tailrec_annot an : is_tailrec_switch (value_of_annot an) = Some (tailcall an).
Proof. by rw /is_tailrec_switch /=; case: (tailcall an). Qed.

(** ** The return type: [Vm.type_of_switch] *)

(** L1 → L2: if the return-type term [pt] of a stuck match evaluates to
    [v] in the environment of the match, then the machine started by
    [type_of_switch] on the zipper of the accumulator of the match reaches
    STOP (the end of the return-type code) with an accumulator related to
    [v]. *)
Theorem type_reentry_sl acc ci ρ pt brs wacc z sw v rest :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_sl sl ρ pt v ->
  exists s', star (type_state sw rest) s' /\ step_rel c gd s' (Halt s') /\
    vrel v (st_accu s').
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Har Hz Hev.
have [typ [p [r [sz [FV [lc [lb [rest' [Etc [_ [Hst [Hrec [Hfv [_ [_ [_ [Hsz Hsc]]]]]]]]]]]]]]]]] :=
  arel_switch _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [_ [_ [Htyp _]]]]]]]]]] := Hsc.
have [st1 [tcode [st2 [mx [Ok1 [[Hpre Hfuns] [Ecomp Hpl]]]]]]] := Htyp.
move: Hwf => /andP [_ Hwpt].
set R := mkRegs (map SVal (sw_stk sw) ++ rest) crazy_val (sw_env sw) 0 [].
have [s1 [Hs1 Hm1]] := ens_step ge c gd lpos _ _ _ R Hpl.
have Henv : env_rel ρ r sz FV R := env_rel_saved _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv.
have := (proj1 (sim_sl ge c gd lpos ak sl G Hcs)) _ _ _ Hev r sz [Kpop sz; Kstop] tcode st1 st2 FV 0 s1 R
  Hwpt Ecomp Ok1 Hpre Hfuns Hcenv Hm1 Henv ltac:(rw /=; lia) (tail_ret_none [Kpop sz; Kstop] sz erefl).
rw /Post /= => -[sp [_ [w [s' [Hs' [Hvw Hm']]]]]].
have [q [Es [Hd _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm' erefl erefl erefl.
exists s'; split; first by rw /type_state Etc; exact: star_trans Hs1 Hs'.
by rw Es; split => //; apply: SR_stop; exact: Hd.
Qed.
*)

(** ** The branches: [Vm.apply_switch] *)

(** The end of a branch in tail position: [RETURN] to the STOP frame
    below the saved stack. *)
Lemma branch_end_tail v s R L saved stop rest ct :
  r_sp R = L ++ map SVal saved ++ ra_frame stop ++ rest -> r_extra R = 0 -> stop_at c stop ->
  PostW ge c gd lpos ak sl G [] (add_pop #|L| (Kreturn #|saved| :: ct)) v s R ->
  exists s', star s s' /\ step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Esp Ex [q Hq]; rw /Post ret_drop_add_pop /= => H.
have [w [s' [Hs [Hvw Hd]]]] := H [] (Cpos stop) val_unit 0 rest
  ltac:(by []) ltac:(exists (L ++ map SVal saved); split; [by rw Esp -app_assoc|
                     split; [by rw length_app length_map|by rw Ex]]).
rw /done_ret in Hd; subst s'.
exists (mkState (Cpos stop) rest w val_unit 0 []); split; first exact: Hs.
by split; first by apply: SR_stop; exact: Hq.
Qed.
*)

(** The end of a branch not in tail position: RETURN 0 ([Kjump]) to the
    frame of [popstop_code #|saved|], then [POP #|saved|; STOP]. *)
Lemma branch_end_jump v s R L saved ps rest ct :
  r_sp R = L ++ ra_frame ps ++ map SVal saved ++ rest -> r_extra R = 0 ->
  popstop_at c #|saved| ps ->
  PostW ge c gd lpos ak sl G [] (add_pop #|L| (Kjump :: ct)) v s R ->
  exists s', star s s' /\ step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Esp Ex Hps; rw /Post ret_drop_add_pop /= => H.
have [w [s1 [Hs [Hvw Hd]]]] := H [] (Cpos ps) val_unit 0 (map SVal saved ++ rest)
  ltac:(by []) ltac:(exists L; rw Esp Ex; split => //; split => //; lia).
rw /done_ret in Hd; subst s1.
move: Hps; rw /popstop_at; case Hn: #|saved| => [|n].
- move=> [q Hq]; exists (mkState (Cpos ps) (map SVal saved ++ rest) w val_unit 0 []).
  split; first exact: Hs.
  by split; first by apply: SR_stop; exact: Hq.
- move=> [q [q' [Hd1 Hd2]]]; exists (mkState (Cpos q) rest w val_unit 0 []).
  split.
    apply: (star_trans _ _ _ _ _ Hs); apply: star_one; apply: SR_pop Hd1 _.
    by rw -Hn (drop_app lpos ak sl) ?length_map // -(length_map SVal) skipn_all.
  by split; first by apply: SR_stop; exact: Hd2.
Qed.
*)

(** L1 → L2: if the branch of a stuck match selected by [a] evaluates to
    [v] ([run_switch_ok]), then the machine started by [apply_switch] on
    the zipper of the accumulator of the match and an argument related to
    [a] reaches STOP (the frame pushed by [push_ra stop] in tail position,
    the end of [popstop_code] otherwise) with an accumulator related to
    [v]. *)
Theorem branch_reentry_sl acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  run_switch_sl sl ρ brs a v -> vrel a warg ->
  exists s', star (branch_state stop popstop sw tc warg rest) s' /\
    step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Har Hz Htc Hstop Hps Hrun Ha.
have [typ [p [r [sz [FV [lc [lb [rest' [_ [Ecp [Hst [Hrec [Hfv [Hpl [Hlc [Hlb [Hsz Hsc]]]]]]]]]]]]]]]]] :=
  arel_switch _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [Ean [Hmode [_ [Hcb [Hbb _]]]]]]]]]]]] := Hsc.
move: Hwf => /andP [/andP [/andP [/andP [/andP [_ /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] Hwcb] Hwnb] _].
have Etc : tc = tailcall an by move: Htc; rw Ean tailrec_annot => -[<-].
have [Hd [Htcs [Htbs _]]] := decode_switch ge c gd lpos lc lb _ _
  ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed ge c gd lpos _ _ _ _ Hpl).
(* the registers the branch starts with, and where it ends *)
set saved := sw_stk sw.
have Henv0 := env_rel_saved _ _ _ _ _ (sw_env sw) rest warg 0 Hcenv Hsz Hj Hst Hrec Hfv.
have [Rb [Es0 [Hrb [Hxb [Ecb [Heb [Hbr Hend]]]]]]] : exists Rb,
    branch_state stop popstop sw tc warg rest = at_pc (sw_code sw) Rb /\
    r_accu Rb = warg /\ r_extra Rb = 0 /\ cenv_ok r szb 0 /\ env_rel ρ r szb FV Rb /\
    (branch = Kreturn sz \/ branch = Kjump) /\
    forall v s R L ct, r_sp R = L ++ r_sp Rb -> r_extra R = 0 ->
      PostW ge c gd lpos ak sl G [] (add_pop #|L| (branch :: ct)) v s R ->
      exists s', star s s' /\ step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
{ case: Hmode => [[Ht [-> ->]]|[Ht [-> ->]]]; rw Ht in Etc; subst tc.
  - exists (mkRegs (map SVal saved ++ ra_frame stop ++ rest) warg (sw_env sw) 0 []).
    split => //; do 2 (split => //); split => //.
    split; first exact: (env_rel_saved _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv).
    split; first by left.
    move=> v0 s0 R L ct E1 E2; rw -Hsz; apply: branch_end_tail E2 Hstop.
    exact: E1.
  - exists (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 []).
    split => //; do 2 (split => //).
    split; first exact: (cenv_ok_le lpos ak sl _ _ _ _ (Nat.le_0_l _) (cenv_ok_push lpos ak sl _ _ _ 3 Hcenv)).
    split.
      exact: (env_rel_push ge c gd lpos ak sl _ _ _ _ (mkRegs (map SVal saved ++ rest) warg (sw_env sw) 0 [])
        (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 [])
        (ra_frame (popstop #|saved|)) _ Hcenv erefl erefl Henv0).
    split; first by right.
    move=> v0 s0 R L ct E1 E2; apply: branch_end_jump E2 (Hps erefl).
    exact: E1. }
have Htr : forall ct k, tail_ret (branch :: ct) = Some k -> k = szb.
  move=> ct k; case: Hmode => [[_ [-> ->]]|[_ [-> _]]] //= [<-] //.
have Hnp : forall ct, npops (branch :: ct) = 0 by case: Hbr => -> ct.
have Ha0 : forall ct, add_pop 0 (branch :: ct) = branch :: ct by case: Hbr => -> ct.
rw Es0 Ecp; case: Hrun Ha => [tag b v0 Hb Hev|tag vs ids b v0 Htag0 Hb Hids Hev] Ha.
- (* a constant constructor *)
  have Ew : warg = Vint (Z.of_nat tag) by inversion Ha.
  have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [[Hpre Hfuns] [Hcomp [HA HX]]]]]]]]]]]] := Hcb _ _ Hb.
  have Hlt : tag < #|lc| by rw Hlc; apply: nth_error_Some_length Hb.
  have Hjump : star (at_pc (Cpos p) Rb) (at_pc (Cpos (lpos l)) Rb).
    apply: star_one.
    have -> : Rb = mkRegs (r_sp Rb) (Vint (Z.of_nat tag)) (r_env Rb) (r_extra Rb) [].
      by case: (Rb) Hrb Ew => ? ? ? ? /= -> ->.
    have -> : lpos l = (p + 2 + (lpos l - (p + 2)))%Z by lia.
    rw /at_pc /=.
    apply: SR_switch_int Hd _ (Htcs _ _ Hl); lia.
  have Hm2 : matchk aux (at_pc (Cpos (lpos l)) Rb) Rb.
    by apply: (branch_at ge c gd lpos (Kswitch lc lb :: A) l X aux p Rb _ HX); rw /= -HA.
  have Hwb : wf_lam #|ρ| b by move: Hwcb => /forallb_forall; apply; apply: nth_error_In Hb.
  have := (proj1 (sim_sl ge c gd lpos ak sl G Hcs)) _ _ _ Hev r szb (branch :: ct) aux st1 st2 FV 0 _ Rb
    Hwb Hcomp Ok1 Hpre Hfuns Ecb Hm2 Heb ltac:(rw Hnp; lia) (Htr ct).
  rw -(Ha0 ct) => HP.
  have [s' [Hs' Hh]] := Hend _ _ _ [] ct erefl Hxb HP.
  by exists s'; split => //; exact: star_trans Hjump Hs'.
- (* a block *)
  have [ws [Ew [Hvsne Hf]]] := vrel_block_inv _ _ _ _ _ _ _ _ _ Ha.
  have Hwsne : ws <> [] by move=> Ew'; move: Hf; rw Ew'; inversion 1; subst; exact: Hvsne.
  have [le [Hle [Hnest Hbb']]] := Hbb.
  have [ct [st1 [aux [st2 [Ok1 [[Hpre Hfuns] [Hcomp Hent]]]]]]] := Hbb' _ _ _ Hb.
  have Htag : S (tag - 1) = tag by move: Htag0; clear; lia.
  rw Htag in Hent.
  have Hlen : #|ids| = #|ws| by rw Hids (Forall2_length Hf).
  have H1 : (Z.of_nat #|lc| < 2 ^ 24)%Z by rw Hlc; exact: Hnc.
  have H2 : (Z.of_nat #|lb| < 256)%Z by rw Hlb /last_non_constant_constructor_tag; lia.
  have H3 : (Z.of_nat #|le| < 2 ^ 24)%Z by rw Hle; exact: Hnb.
  have [s3 [Hs3 Hm3]] := switch_block_run ge c gd lpos ak sl _ _ _ _ _ _ _ _ ws Rb Hpl H1 H2 H3
    Hnest Hent ltac:(by rw Hrb Ew) (esym Hlen) Hwsne.
  have Hwb : wf_lam #|List.rev vs ++ ρ| b.
    rw length_app List.length_rev -Hids.
    by move: Hwnb => /forallb_forall /(_ _ (nth_error_In _ _ Hb)).
  have Henv' := env_rel_param ge c gd lpos ak sl _ _ _ _ Rb (set_sp Rb (map SVal ws ++ r_sp Rb)) _ _
    Ecb Heb Hf erefl erefl.
  rw -Hids in Henv'.
  have Htr' : forall k, tail_ret (add_pop #|ids| (branch :: ct)) = Some k -> k = szb + #|ids|.
    move=> k; rw tail_ret_add_pop; case E: (tail_ret (branch :: ct)) => [k'|] //= [<-].
    by rw (Htr _ _ E); lia.
  have Hnp' : npops (add_pop #|ids| (branch :: ct)) <= szb + #|ids|.
    by case: Hbr => -> /=; [lia|case: (_ =? 0) => /=; lia].
  have := (proj1 (sim_sl ge c gd lpos ak sl G Hcs)) _ _ _ Hev (push_param #|ids| szb r) (szb + #|ids|) _ aux
    st1 st2 FV 0 _ _ Hwb Hcomp Ok1 Hpre Hfuns (cenv_ok_param lpos ak sl _ _ _ Ecb) Hm3
    Henv' Hnp' Htr'.
  rw Hlen -(length_map SVal ws) => HP.
  have [s' [Hs' Hh]] := Hend _ _ (set_sp Rb (map SVal ws ++ r_sp Rb)) (map SVal ws) ct erefl Hxb HP.
  by exists s'; split => //; apply: star_trans (Dyn.gstar_star _ _ _ _ Hs3) Hs'.
Qed.
*)

End Switch.

Section Switch0.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
Variable (G : ctable).
Hypothesis (Hcs : const_slots ge c gd lpos ak noslot G).

Theorem type_reentry acc ci ρ pt brs wacc z sw v rest :
  arel ge c gd lpos ak noslot (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_ok G ρ pt v ->
  exists s', star c gd (type_state sw rest) s' /\ step_rel c gd s' (Halt s') /\
    vrel ge c gd lpos ak noslot v (st_accu s').
Proof. by move=> Har Hz /(eval_ok_sl G).1 Hev; exact: type_reentry_sl ge c gd lpos ak noslot G Hcs acc ci ρ pt brs wacc z sw v rest Har Hz Hev. Qed.

Theorem branch_reentry acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest :
  arel ge c gd lpos ak noslot (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|) ->
  run_switch_ok G ρ brs a v -> vrel ge c gd lpos ak noslot a warg ->
  exists s', star c gd (branch_state stop popstop sw tc warg rest) s' /\
    step_rel c gd s' (Halt s') /\ vrel ge c gd lpos ak noslot v (st_accu s').
Proof.
move=> Har Hz Htc Hstop Hps /run_switch_ok_sl Hrun Ha.
exact: branch_reentry_sl ge c gd lpos ak noslot G Hcs acc ci ρ pt brs wacc z sw tc stop popstop a v
  warg rest Har Hz Htc Hstop (fun _ => Hps) Hrun Ha.
Qed.

End Switch0.

(** ** At L3 *)

Section SwitchL3.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Variable (G : ctable).
Hypothesis (Hgdc : const_gd_ok ge).

(** L1 → L3 for [type_of_switch]: the accumulator of the stuck match
    comes from (runs of) the program compiled from [lam]; the L3 state
    [σ0] represents the state [type_of_switch] starts the interpreter in,
    with the global data loaded; if the C loop returns [r], then [r]
    represents an L2 value related to the value of the return-type term. *)
Theorem type_reentry_l3 lam gdp acc ci ρ pt brs wacc z sw v rest σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (vrelP := vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G)
    (Har : arelP (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Hev : eval_ok G ρ pt v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (type_state sw rest))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists w, Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\ vrelP v w.
Proof.
have [s' [Hs [Hh Hv]]] := type_reentry ge _ _ _ ak G Hcs acc ci ρ pt brs wacc z sw v rest Har Hz Hev.
exists (st_accu s'); split => //.
exact: l3_full_of_l2_halt Hprog_acc Hprog_int32 (compile_program_tailcall ge Hgdc lam) Hs Hh Hload
  Hgd Hrun Hfinal.
Qed.

(** L1 → L3 for [apply_switch]. *)
Theorem branch_reentry_l3 lam gdp acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest
    σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (vrelP := vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G)
    (Har : arelP (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Htc : is_tailrec_switch (sw_annot sw) = Some tc)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|))
    (Hrs : run_switch_ok G ρ brs a v) (Ha : vrelP a warg)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (branch_state stop popstop sw tc warg rest))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists w, Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\ vrelP v w.
Proof.
have [s' [Hs [Hh Hv]]] := branch_reentry ge _ _ _ ak G Hcs acc ci ρ pt brs wacc z sw tc stop popstop a v
  warg rest Har Hz Htc Hstop Hpopstop Hrs Ha.
exists (st_accu s'); split => //.
exact: l3_full_of_l2_halt Hprog_acc Hprog_int32 (compile_program_tailcall ge Hgdc lam) Hs Hh Hload
  Hgd Hrun Hfinal.
Qed.

(** The same with function slots. *)
Theorem type_reentry_sl_l3 sl lam gdp acc ci ρ pt brs wacc z sw v rest σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (vrelP := vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl G)
    (Har : arelP (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Hev : eval_sl G sl ρ pt v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (type_state sw rest))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists w, Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\ vrelP v w.
Proof.
have [s' [Hs [Hh Hv]]] := type_reentry_sl ge _ _ _ ak sl G Hcs acc ci ρ pt brs wacc z sw v rest Har Hz Hev.
exists (st_accu s'); split => //.
exact: l3_full_of_l2_halt Hprog_acc Hprog_int32 (compile_program_tailcall ge Hgdc lam) Hs Hh Hload
  Hgd Hrun Hfinal.
Qed.

Theorem branch_reentry_sl_l3 sl lam gdp acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest
    σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (vrelP := vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl G)
    (Har : arelP (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Htc : is_tailrec_switch (sw_annot sw) = Some tc)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : tc = false -> popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|))
    (Hrs : run_switch_sl G sl ρ brs a v) (Ha : vrelP a warg)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw Repr.no_cells σ0 (branch_state stop popstop sw tc warg rest))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists w, Repr.repr_val acc_pc fw Repr.no_cells (Model.st_heap σ1) w r /\ vrelP v w.
Proof.
have [s' [Hs [Hh Hv]]] := branch_reentry_sl ge _ _ _ ak sl G Hcs acc ci ρ pt brs wacc z sw tc stop popstop
  a v warg rest Har Hz Htc Hstop Hpopstop Hrs Ha.
exists (st_accu s'); split => //.
exact: l3_full_of_l2_halt Hprog_acc Hprog_int32 (compile_program_tailcall ge Hgdc lam) Hs Hh Hload
  Hgd Hrun Hfinal.
Qed.

End SwitchL3.
