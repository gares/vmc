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
From VMC.Machine Require Import Opcodes Values Machine PrimInt.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Main Require Import Slice VrelMono Reentry.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

Module L := VMC.Lambda.Eval.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.


(** ** Running a branch in L1

    [Conv.run_switch] with [eval_ok] (and, for a block, the arity of the
    branch is the number of fields, as in [ok_case_block]). *)
Inductive run_switch_ok (G : ctable) (ρ : L.env) (brs : lam_branches) :
    L.value -> L.value -> Prop :=
| rso_int n b v :
    nth_error (constant_branches brs) (L.int_tag n) = Some b -> eval_ok G ρ b v ->
    run_switch_ok G ρ brs (L.Vint n) v
| rso_block tag vs ids b v :
    0 < tag -> nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| -> eval_ok G (List.rev vs ++ ρ) b v ->
    run_switch_ok G ρ brs (L.Vblock tag vs) v.

(** The same with [eval_sl]: the branch inspects no function slot. *)
Inductive run_switch_sl (G : ctable) (sl : nat -> Prop) (ρ : L.env) (brs : lam_branches) :
    L.value -> L.value -> Prop :=
| rss_int n b v :
    nth_error (constant_branches brs) (L.int_tag n) = Some b -> eval_sl G sl ρ b v ->
    run_switch_sl G sl ρ brs (L.Vint n) v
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
(** The compiled bodies of the constants, the world of the store the
    runs start with, and the linking hypothesis in that world. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl W).
#[local] Abbreviation arel := (arelW ge c gd lpos ak sl W).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation run_switch_sl := (run_switch_sl G).
#[local] Abbreviation env_rel := (env_relW (off:=0) ge c gd lpos ak sl W).
#[local] Abbreviation rec_rel := (rec_relW ge c gd lpos ak sl W).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation matchk := (matchk (off:=0) ge c gd lpos).
#[local] Abbreviation star := (star c gd).

(** ** The zipper of a stuck match *)

Lemma arel_switch acc ci ρ pt brs wacc z sw :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw ->
  exists md typ p r sz FV lc lb rest,
    sw_type_code sw = Cpos typ /\ sw_code sw = Cpos p /\
    (forall i, i < nb_stack r -> exists pos v w,
       nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
       nth_error (sw_stk sw) (sz - pos) = Some w /\ vrel v w) /\
    rec_rel ρ r (sw_env sw) /\
    (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
       nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\ field (sw_env sw) (2 + offset r + q) = Some w /\
       vrel v w) /\
    placed p (emit_code (Kswitch lc lb :: rest)) /\
    #|lc| = #|constant_branches brs| /\
    #|lb| = Nat.min (S #|nonconstant_branches brs|) (S last_non_constant_constructor_tag) /\
    #|sw_stk sw| = sz /\
    switch_code ge c gd lpos md #|ρ| ci pt brs typ (sw_annot sw) r sz FV lc lb rest /\
    mode_ok md ρ /\
    (toplevel_univs r -> arity r < sz /\ exists ι, L.cur_inst ρ = Some ι /\
       nth_error (sw_stk sw) (sz - arity r - 1) = Some (inst_val ge ι)) /\
    (forall q, nth_error FV q = Some FVuniv -> exists ι, L.cur_inst ρ = Some ι /\
       field (sw_env sw) (2 + offset r + q) = Some (inst_val ge ι)).
Proof.
move=> H Hz.
inversion H as [| | | | |md ? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc Hmo Hu1 Hu2| |]; subst.
by move: Hz => [<-]; exists md, typ, p, r, #|saved|, FV, lc, lb, rest; do 2 (split => //).
Qed.

(** The environment of the match, in the saved stack and environment. *)
Lemma env_rel_saved ρ r sz FV saved envv rest accu σ :
  cenv_ok r sz 0 -> #|saved| = sz -> (forall q j, nth_error FV q = Some (FVrel j) -> 1 <= j) ->
  (forall i, i < nb_stack r -> exists pos v w,
     nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
     nth_error saved (sz - pos) = Some w /\ vrel v w) ->
  rec_rel ρ r envv ->
  (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
     nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\ field envv (2 + offset r + q) = Some w /\
     vrel v w) ->
  (toplevel_univs r -> arity r < sz /\ exists ι, L.cur_inst ρ = Some ι /\
     nth_error saved (sz - arity r - 1) = Some (inst_val ge ι)) ->
  (forall q, nth_error FV q = Some FVuniv -> exists ι, L.cur_inst ρ = Some ι /\
     field envv (2 + offset r + q) = Some (inst_val ge ι)) ->
  env_rel ρ r sz FV (mkRegs (map SVal saved ++ rest) accu envv 0 σ).
Proof.
move=> [_ Hc] Hsz Hj Hst Hrec Hfv Hu1 Hu2; split; first by rw /= length_app length_map; lia.
split.
- move=> i Hi; have [pos [v [w [Hp [Hv [Hw Hvw]]]]]] := Hst i Hi.
  have [Hp1 Hp2] := Hc _ _ Hp.
  exists pos, v, w; do 2 (split => //); split => //.
  have Hlt : sz - pos < #|map SVal saved| by rw length_map; lia.
  by rw /nth_val /= (nth_error_app1 _ _ Hlt) nth_error_map Hw.
- split => //; split; first by move=> q j Hq; split; [exact: Hj Hq|exact: Hfv].
  split => // /Hu1 [Ha [ι [Ei Hw]]]; split => //; exists ι; split => //.
  have Hlt : sz - arity r - 1 < #|map SVal saved| by rw length_map; lia.
  by rw /nth_val /= (nth_error_app1 _ _ Hlt) nth_error_map Hw.
Qed.

Lemma tailrec_annot an : is_tailrec_switch (value_of_annot an) = Some (tailcall an).
Proof. by rw /is_tailrec_switch /=; case: (tailcall an). Qed.

(** ** The return type: [Vm.type_of_switch] *)

(** L1 → L2: if the return-type term [pt] of a stuck match evaluates to
    [v] in the environment of the match, then the machine started by
    [type_of_switch] on the zipper of the accumulator of the match reaches
    STOP (the end of the return-type code) with an accumulator related to
    [v]. *)
(** The run is a run of the simulation ([Dyn.gstar]). *)
Lemma type_reentry_gs acc ci ρ pt brs wacc z sw v rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_sl sl ρ pt v -> store_inv W σ ->
  exists W' s', wle W W' /\ Dyn.gstar (off:=0) c gd (type_state sw rest σ) s' /\ step_rel c gd s' (Halt s') /\
    vrelW ge c gd lpos ak sl W' v (st_accu s') /\ store_inv W' (st_store s').
Proof.
move=> Har Hz Hev Hσ.
have [md [typ [p [r [sz [FV [lc [lb [rest' [Etc [_ [Hst [Hrec [Hfv [_ [_ [_ [Hsz [Hsc [Hmo [Hu1 Hu2]]]]]]]]]]]]]]]]]]]]] :=
  arel_switch _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [_ [_ [Htyp _]]]]]]]]]] := Hsc.
have [st1 [tcode [st2 [mx [Ok1 [[Hpre Hfuns] [Ecomp Hpl]]]]]]] := Htyp.
move: Hwf => /andP [/andP [_ Hwpt] _].
set R := mkRegs (map SVal (sw_stk sw) ++ rest) crazy_val (sw_env sw) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Henv : env_rel ρ r sz FV R := env_rel_saved _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2.
have := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W (wle_refl W) md r sz [Kpop sz; Kstop]
  tcode st1 st2 FV 0 s1 R
  Hmo Hwpt Ecomp Ok1 Hpre Hfuns Hcenv Hm1 Henv Hσ ltac:(rw /=; lia) (tail_ret_none [Kpop sz; Kstop] sz erefl).
rw /PostW /= => -[sp [_ [W' [w [s' [HW [Hs' [Hvw [Hσ' Hm']]]]]]]]].
have [q [Es [Hd _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm' erefl erefl erefl.
exists W', s'; split => //.
split; first by rw /type_state Etc; exact: Dyn.gstar_trans Hs1 Hs'.
by rw Es; split; first by apply: SR_stop; exact: Hd.
Qed.

Theorem type_reentry_sl acc ci ρ pt brs wacc z sw v rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_sl sl ρ pt v -> store_inv W σ ->
  exists W' s', wle W W' /\ star (type_state sw rest σ) s' /\ step_rel c gd s' (Halt s') /\
    vrelW ge c gd lpos ak sl W' v (st_accu s') /\ store_inv W' (st_store s').
Proof.
move=> Har Hz Hev Hσ.
have [W' [s' [HW [Hs H]]]] := type_reentry_gs acc ci ρ pt brs wacc z sw v rest σ Har Hz Hev Hσ.
by exists W', s'; split => //; split; first exact: Dyn.gstar_star Hs.
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]
    ([Slice.compile_program_accu_ok]). *)
Lemma type_reentry_accu_ok acc ci ρ pt brs wacc z sw v rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_sl sl ρ pt v -> store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (type_state sw rest σ).
Proof.
move=> Har Hz Hev Hσ.
have [W' [s' [_ [Hs [Hh _]]]]] := type_reentry_gs acc ci ρ pt brs wacc z sw v rest σ Har Hz Hev Hσ.
exact: accu_ok_of_halt Hs Hh.
Qed.

(** ** The branches: [Vm.apply_switch] *)

(** The end of a branch in tail position: [RETURN] to the STOP frame
    below the saved stack. *)
Lemma branch_end_tail v s R L saved stop rest ct :
  r_sp R = L ++ map SVal saved ++ ra_frame stop ++ rest -> r_extra R = 0 -> stop_at c stop ->
  PostW (off:=0) ge c gd lpos ak sl G W (add_pop #|L| (Kreturn #|saved| :: ct)) v s R ->
  exists W' s', wle W W' /\ Dyn.gstar (off:=0) c gd s s' /\ step_rel c gd s' (Halt s') /\
    vrelW ge c gd lpos ak sl W' v (st_accu s') /\ store_inv W' (st_store s').
Proof.
move=> Esp Ex [q Hq]; rw /PostW ret_drop_add_pop /= => H.
have [W' [w [s' [HW [Hs [Hvw Hd]]]]]] := H [] (Cpos stop) val_unit 0 rest
  ltac:(by []) ltac:(exists (L ++ map SVal saved); split; [by rw Esp -app_assoc|
                     split; [by rw length_app length_map|by rw Ex]]).
case: Hd => Es' Hσ'.
exists W', s'; split => //. split; first exact: Hs.
by rw Es'; split; first by apply: SR_stop; exact: Hq.
Qed.

(** The end of a branch not in tail position: RETURN 0 ([Kjump]) to the
    frame of [popstop_code #|saved|], then [POP #|saved|; STOP]. *)
Lemma branch_end_jump v s R L saved ps rest ct :
  r_sp R = L ++ ra_frame ps ++ map SVal saved ++ rest -> r_extra R = 0 ->
  popstop_at c #|saved| ps ->
  PostW (off:=0) ge c gd lpos ak sl G W (add_pop #|L| (Kjump :: ct)) v s R ->
  exists W' s', wle W W' /\ Dyn.gstar (off:=0) c gd s s' /\ step_rel c gd s' (Halt s') /\
    vrelW ge c gd lpos ak sl W' v (st_accu s') /\ store_inv W' (st_store s').
Proof.
move=> Esp Ex Hps; rw /PostW ret_drop_add_pop /= => H.
have [W' [w [s1 [HW [Hs [Hvw Hd]]]]]] := H [] (Cpos ps) val_unit 0 (map SVal saved ++ rest)
  ltac:(by []) ltac:(exists L; rw Esp Ex; split => //; split => //; lia).
case: Hd => Es1 Hσ1.
move: Hps; rw /popstop_at; case Hn: #|saved| => [|n].
- move=> [q Hq]; exists W', s1; split => //. split; first exact: Hs.
  by rw Es1; split; first by apply: SR_stop; exact: Hq.
- move=> [q [q' [Hd1 Hd2]]]; exists W', (mkState (Cpos q) rest w val_unit 0 (st_store s1)).
  split => //. split.
    apply: (Dyn.gstar_trans _ _ _ _ _ Hs); rw Es1; apply: Dyn.gstar_one.
      apply: SR_pop Hd1 _.
      by rw -Hn (drop_app lpos ak sl) ?length_map // -(length_map SVal) skipn_all.
    by eapply Dyn.gdyn_safe; [exact: Hd1| |exact: Nat.le_0_l].
  by split; first by apply: SR_stop; exact: Hd2.
Qed.

(** L1 → L2: if the branch of a stuck match selected by [a] evaluates to
    [v] ([run_switch_ok]), then the machine started by [apply_switch] on
    the zipper of the accumulator of the match and an argument related to
    [a] reaches STOP (the frame pushed by [push_ra stop] in tail position,
    the end of [popstop_code] otherwise) with an accumulator related to
    [v]. *)
Lemma branch_reentry_gs acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  run_switch_sl sl ρ brs a v -> vrel a warg -> store_inv W σ ->
  exists W' s', wle W W' /\ Dyn.gstar (off:=0) c gd (branch_state stop popstop sw tc warg rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> Har Hz Htc Hstop Hps Hrun Ha Hσ.
have [md [typ [p [r [sz [FV [lc [lb [rest' [_ [Ecp [Hst [Hrec [Hfv [Hpl [Hlc [Hlb [Hsz [Hsc [Hmo [Hu1 Hu2]]]]]]]]]]]]]]]]]]]]] :=
  arel_switch _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [Ean [Hmode [_ [Hcb [Hbb _]]]]]]]]]]]] := Hsc.
move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [_ /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] Hwcb] Hwnb] _] _].
have Etc : tc = tailcall an by move: Htc; rw Ean tailrec_annot => -[<-].
have [Hd [Htcs [Htbs _]]] := decode_switch ge c gd lpos lc lb _ _
  ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed ge c gd lpos _ _ _ _ Hpl).
(* the registers the branch starts with, and where it ends *)
set saved := sw_stk sw.
have Henv0 := env_rel_saved _ _ _ _ _ (sw_env sw) rest warg σ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2.
have [Rb [Es0 [Hrb [Hxb [Ecb [Heb [Hstb [Hbr Hend]]]]]]]] : exists Rb,
    branch_state stop popstop sw tc warg rest σ = at_pc (sw_code sw) Rb /\
    r_accu Rb = warg /\ r_extra Rb = 0 /\ cenv_ok r szb 0 /\ env_rel ρ r szb FV Rb /\
    r_store Rb = σ /\
    (branch = Kreturn sz \/ branch = Kjump) /\
    forall v s R L ct, r_sp R = L ++ r_sp Rb -> r_extra R = 0 ->
      PostW (off:=0) ge c gd lpos ak sl G W (add_pop #|L| (branch :: ct)) v s R ->
      exists W' s', wle W W' /\ Dyn.gstar (off:=0) c gd s s' /\ step_rel c gd s' (Halt s') /\
        vrelW ge c gd lpos ak sl W' v (st_accu s') /\ store_inv W' (st_store s').
{ case: Hmode => [[Ht [-> ->]]|[Ht [-> ->]]]; rw Ht in Etc; subst tc.
  - exists (mkRegs (map SVal saved ++ ra_frame stop ++ rest) warg (sw_env sw) 0 σ).
    split => //; do 2 (split => //); split => //.
    split; first exact: (env_rel_saved _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv Hu1 Hu2).
    split => //. split; first by left.
    move=> v0 s0 R L ct E1 E2; rw -Hsz; apply: branch_end_tail E2 Hstop.
    exact: E1.
  - exists (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 σ).
    split => //; do 2 (split => //).
    split; first exact: (cenv_ok_le lpos ak sl _ _ _ _ (Nat.le_0_l _) (cenv_ok_push lpos ak sl _ _ _ 3 Hcenv)).
    split.
      exact: (env_rel_push ge c gd lpos ak sl W _ _ _ _ (mkRegs (map SVal saved ++ rest) warg (sw_env sw) 0 σ)
        (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0 σ)
        (ra_frame (popstop #|saved|)) _ Hcenv erefl erefl (Nat.le_refl 0) Henv0).
    split => //. split; first by right.
    move=> v0 s0 R L ct E1 E2; apply: branch_end_jump E2 (Hps erefl).
    exact: E1. }
have Htr : forall ct k, tail_ret (branch :: ct) = Some k -> k = szb.
  move=> ct k; case: Hmode => [[_ [-> ->]]|[_ [-> _]]] //= [<-] //.
have Hnp : forall ct, npops (branch :: ct) = 0 by case: Hbr => -> ct.
have Ha0 : forall ct, add_pop 0 (branch :: ct) = branch :: ct by case: Hbr => -> ct.
rw Es0 Ecp; case: Hrun Ha => [n0 b v0 Hb Hev|tag vs ids b v0 Htag0 Hb Hids Hev] Ha.
- (* a constant constructor: its tag is below the number of constant
     branches, its immediate is the tag *)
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
  have := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W (wle_refl W) md r szb (branch :: ct) aux st1 st2 FV 0 _ Rb
    Hmo Hwb Hcomp Ok1 Hpre Hfuns Ecb Hm2 Heb ltac:(by rw Hstb) ltac:(rw Hnp; lia) (Htr ct).
  rw -(Ha0 ct) => HP.
  have [W' [s' [HW [Hs' Hh]]]] := Hend _ _ _ [] ct erefl Hxb HP.
  by exists W', s'; split => //; split => //; exact: Dyn.gstar_trans Hjump Hs'.
- (* a block *)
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
  have := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W (wle_refl W) md (push_param #|ids| szb r) (szb + #|ids|) _ aux
    st1 st2 FV 0 _ _ (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf Hmo) Hwb Hcomp Ok1 Hpre Hfuns (cenv_ok_param lpos ak sl _ _ _ Ecb) Hm3
    Henv' ltac:(by rw /= Hstb) Hnp' Htr'.
  rw Hlen -(length_map SVal ws) => HP.
  have [W' [s' [HW [Hs' Hh]]]] := Hend _ _ (set_sp Rb (map SVal ws ++ r_sp Rb)) (map SVal ws) ct erefl Hxb HP.
  by exists W', s'; split => //; split => //; apply: Dyn.gstar_trans Hs3 Hs'.
Qed.

Theorem branch_reentry_sl acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  run_switch_sl sl ρ brs a v -> vrel a warg -> store_inv W σ ->
  exists W' s', wle W W' /\ star (branch_state stop popstop sw tc warg rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak sl W' v (st_accu s') /\
    store_inv W' (st_store s').
Proof.
move=> Har Hz Htc Hstop Hps Hrun Ha Hσ.
have [W' [s' [HW [Hs H]]]] := branch_reentry_gs acc ci ρ pt brs wacc z sw tc stop popstop a v warg
  rest σ Har Hz Htc Hstop Hps Hrun Ha Hσ.
by exists W', s'; split => //; split; first exact: Dyn.gstar_star Hs.
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]
    ([Slice.compile_program_accu_ok]). *)
Lemma branch_reentry_accu_ok acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest σ :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  run_switch_sl sl ρ brs a v -> vrel a warg -> store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (branch_state stop popstop sw tc warg rest σ).
Proof.
move=> Har Hz Htc Hstop Hps Hrun Ha Hσ.
have [W' [s' [_ [Hs [Hh _]]]]] := branch_reentry_gs acc ci ρ pt brs wacc z sw tc stop popstop a v
  warg rest σ Har Hz Htc Hstop Hps Hrun Ha Hσ.
exact: accu_ok_of_halt Hs Hh.
Qed.

End Switch.

Section Switch0.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak noslot G W).

Theorem type_reentry acc ci ρ pt brs wacc z sw v rest σ :
  arelW ge c gd lpos ak noslot W (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> eval_ok G ρ pt v -> store_invW ge c gd lpos ak noslot G W σ ->
  exists W' s', wle W W' /\ star c gd (type_state sw rest σ) s' /\ step_rel c gd s' (Halt s') /\
    vrelW ge c gd lpos ak noslot W' v (st_accu s') /\
    store_invW ge c gd lpos ak noslot G W' (st_store s').
Proof. by move=> Har Hz /(eval_ok_sl G).1 Hev; exact: (type_reentry_sl (UB := UB) ge c gd lpos ak noslot G W Hcs acc ci ρ pt brs wacc z sw v rest σ Har Hz Hev). Qed.

Theorem branch_reentry acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest σ :
  arelW ge c gd lpos ak noslot W (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|) ->
  run_switch_ok G ρ brs a v -> vrelW ge c gd lpos ak noslot W a warg ->
  store_invW ge c gd lpos ak noslot G W σ ->
  exists W' s', wle W W' /\ star c gd (branch_state stop popstop sw tc warg rest σ) s' /\
    step_rel c gd s' (Halt s') /\ vrelW ge c gd lpos ak noslot W' v (st_accu s') /\
    store_invW ge c gd lpos ak noslot G W' (st_store s').
Proof.
move=> Har Hz Htc Hstop Hps /run_switch_ok_sl Hrun Ha.
exact: (branch_reentry_sl (UB := UB) ge c gd lpos ak noslot G W Hcs acc ci ρ pt brs wacc z sw tc stop popstop a v
  warg rest σ Har Hz Htc Hstop (fun _ => Hps) Hrun Ha).
Qed.

End Switch0.

(** ** At L3 *)

Section SwitchL3.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).

(** L1 → L3 for [type_of_switch]: the accumulator of the stuck match
    comes from (runs of) the program compiled from [lam], and is read in
    the snapshot [X] ([Slice.snap_inv]); the L3 state [σ0] represents the
    state [type_of_switch] starts the interpreter in, with the store of
    [X]; if the loop returns [r], then [r] represents, in a snapshot of
    the final heap, an L2 value related to the value of the return-type
    term. With function slots [sl] (see [Reentry.apply_reentry_sl_l3]). *)
Theorem type_reentry_sl_l3 sl lam gdp X acc ci ρ pt brs wacc z sw v rest σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp sl X (Model.st_heap σ0))
    (Har : arelP (sn_W X) (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Hev : eval_sl G sl ρ pt v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0 (type_state sw rest (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp sl X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ G
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  type_reentry_sl (UB := UB) ge _ _ _ ak sl G (sn_W X) Hcs acc ci ρ pt brs wacc z sw v rest (sn_sto X) Har Hz
    Hev Hsto.
have Hok := type_reentry_accu_ok (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs acc ci ρ pt brs wacc z sw v rest
  (sn_sto X) Har Hz Hev Hsto.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hprog_acc Hprog_int32
  (compile_program_tailcall ge Hgdc lam) Hs Hh Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hsnap) Hrun Hfinal.
exists (mk_snap W' (st_store s') m'), (st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw G lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

(** L1 → L3 for [apply_switch], with function slots. *)
Theorem branch_reentry_sl_l3 sl lam gdp X acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest
    σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp sl X (Model.st_heap σ0))
    (Har : arelP (sn_W X) (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Htc : is_tailrec_switch (sw_annot sw) = Some tc)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : tc = false -> popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|))
    (Hrs : run_switch_sl G sl ρ brs a v) (Ha : vrelP (sn_W X) a warg)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0
               (branch_state stop popstop sw tc warg rest (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp sl X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ G
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  branch_reentry_sl (UB := UB) ge _ _ _ ak sl G (sn_W X) Hcs acc ci ρ pt brs wacc z sw tc stop popstop
    a v warg rest (sn_sto X) Har Hz Htc Hstop Hpopstop Hrs Ha Hsto.
have Hok := branch_reentry_accu_ok (UB := UB) (GG := GG) ge _ _ _ ak sl G (sn_W X) Hcs acc ci ρ pt brs wacc z sw tc stop
  popstop a v warg rest (sn_sto X) Har Hz Htc Hstop Hpopstop Hrs Ha Hsto.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hprog_acc Hprog_int32
  (compile_program_tailcall ge Hgdc lam) Hs Hh Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hsnap) Hrun Hfinal.
exists (mk_snap W' (st_store s') m'), (st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw G lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

(** The same without function slots. *)
Theorem type_reentry_l3 lam gdp X acc ci ρ pt brs wacc z sw v rest σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp noslot X (Model.st_heap σ0))
    (Har : arelP (sn_W X) (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Hev : eval_ok G ρ pt v)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0 (type_state sw rest (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp noslot X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
exact: (type_reentry_sl_l3 noslot lam gdp X acc ci ρ pt brs wacc z sw v rest σ0 σ1 r Hsnap Har Hz
  ((eval_ok_sl G).1 _ _ _ Hev) Hprog_acc Hprog_int32 Hload Hrun Hfinal).
Qed.

Theorem branch_reentry_l3 lam gdp X acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest
    σ0 σ1 r
    (P := compile_program ge lam)
    (arelP := arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot)
    (Hsnap : snap_inv ge ak acc_pc fw G lam gdp noslot X (Model.st_heap σ0))
    (Har : arelP (sn_W X) (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]))
    (Hz : vswitch_of z = Some sw) (Htc : is_tailrec_switch (sw_annot sw) = Some tc)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|))
    (Hrs : run_switch_ok G ρ brs a v) (Ha : vrelP (sn_W X) a warg)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw (sn_m X) σ0
               (branch_state stop popstop sw tc warg rest (sn_sto X)))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw G lam gdp noslot X' (Model.st_heap σ1) /\
    Repr.repr_val acc_pc fw (sn_m X') (Model.st_heap σ1) w r /\ vrelP (sn_W X') v w.
Proof.
exact: (branch_reentry_sl_l3 noslot lam gdp X acc ci ρ pt brs wacc z sw tc stop popstop a v warg
  rest σ0 σ1 r Hsnap Har Hz Htc Hstop (fun _ => Hpopstop) (run_switch_ok_sl _ _ _ _ _ Hrs) Ha
  Hprog_acc Hprog_int32 Hload Hrun Hfinal).
Qed.

End SwitchL3.

End PrimTable.
