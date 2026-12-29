(** * The precondition of the C loop at every re-entry of the conversion test

    The conversion test re-enters the C loop: it applies closures to fresh
    variables, runs the type and the branches of a stuck match, the types
    and the bodies of fixpoints (through the fragments [MAKEACCU n]) and of
    cofixpoints. [vm_conv_safe_check_open] proves that, for the two loaded
    programs of VmCheck.v, any comparison [conv3] of the two words that
    the runs returned is a comparison whose every re-entry starts from a
    state satisfying the precondition of the loop ([ConvL3Pre.run3_pre]):
    [conv3_with run3_safe]. [vm_conv_safe_check] is the same for closed
    terms. Besides the hypotheses of [VmSafe.vm_safe_check_open] on each
    side, it needs one computed check per side,
    [ProgCheck.reentry_check] on the instruction boundaries of the image
    ([Static.image_bounds]) and the positions of its MAKEACCU fragments
    ([Emit.makeaccu_bounds]) for an atom table of [na] entries, where [na]
    is at most the length [N] of the atom table that the loader lays out,
    and two on its array literals: [ProgCheck.lit_check], and
    [ProgCheck.reentry_lit_check] on the positions where the test enters
    the code without reading them in a value ([reentry_lit_pos]): they
    are good entries for the literals. The heap that the loader builds has no dangling pointer
    ([AdoptInv.load_mem_wf_ptrs]).

    [vm_conv_safe_open] is the same for any OCaml side, from [Top.vm_ran],
    the checks of the code [ConvL3Pre.pre_ok] and inert payloads of the
    fresh variables ([ReprGood.pay_inert]). [main_post] gives, for the
    result of the run of one side, the premises of
    [ConvL3PreInd.conv3_pre_typed]. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From Stdlib Require Import List ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosedTyp PCUICOnFreeVars.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound Dyn.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram Link Progress.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Load ProgCheck SimSwitch AdoptInv.
From VMC.Refine Require Import ConvL3 ReprGood ForeignKeep.
From VMC.Lambda Require Import Syntax Translate Optimize OptimizeCorrect Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice Main Halting ConvL3Read World Top VmRan VmCheck VmCheckGood
  ReadyDefs ReadySwitch MainL3Typed ConvL3Pre ConvL3PreRun ConvL3PreInd Popstop VmSafe.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations.

Section PrimTable.
Context `{PT : prim_table}.

(** ** The boundaries of a compiled image *)

Section Bounds.
Variables (ge : glob_env) (lam : lambda).
Let P := compile_program ge lam.

Lemma pos_static :
  pg_popstop P = Static.prog_saved ge lam /\ pg_makeaccu P = ge_makeaccu ge /\
  stop_pos P = SimEmit.isize (prog_items ge lam) /\
  accumulate_pos P = (SimEmit.isize (prog_items ge lam) + popstop_ofs (S (Static.prog_saved ge lam)) +
    2 * Z.of_nat (ge_makeaccu ge))%Z.
Proof.
have [Hp Hm] : pg_popstop P = Static.prog_saved ge lam /\ pg_makeaccu P = ge_makeaccu ge.
  by rw /P /compile_program; case: to_memory.
have Hl := Static.code_length ge lam.
by rw /stop_pos /accumulate_pos -/P Hl Hp Hm /popstop_ofs; split => //; split => //; split; lia.
Qed.

Lemma bset_stop : Static.bset ge lam (stop_pos P).
Proof.
have [_ [_ [-> _]]] := pos_static; apply/Static.bset_spec; left; rw Static.prog_items_wins.
have H q W : In (q + SimEmit.isize (concat W))%Z (Static.starts q W).
  elim: W q => [|w W IH] q /=; first by left; lia.
  right; rw SimEmit.isize_app Z.add_assoc; exact: IH.
exact: H 0%Z (Static.prog_wins ge lam).
Qed.

Lemma bset_acc : Static.bset ge lam (accumulate_pos P).
Proof.
have [_ [_ [_ ->]]] := pos_static; apply/Static.bset_spec; right.
by rw /Static.static_starts in_app_iff; right; left.
Qed.

Lemma bset_popstop n p : popstop_pos P n = Some p -> Static.bset ge lam p.
Proof.
have [Hp [_ [Es _]]] := pos_static.
rw /popstop_pos; case: Nat.leb_spec => // Hn [<-].
case: n Hn => [|n] Hn; first by rw Z.add_0_r; exact: bset_stop.
apply/Static.bset_spec; right; rw /Static.static_starts in_app_iff; left.
apply/in_flat_map; exists (S n); split; first by apply/in_seq; rw -Hp; lia.
by left; rw Es.
Qed.
End Bounds.

(** A value laid out by the loader has inert foreign words. *)
Lemma plain_fgn_inert fw h x : Load.plain fw x = true -> fgn_inert fw h x.
Proof.
move=> Hx; apply: fgn_inert_int.
have Hl fs : Values.list_all Values.value
    (fun v => Load.plain fw v = true -> forall k, In k (fkeys v) -> exists n, fw k = Model.WInt n) fs ->
    forallb (Load.plain fw) fs = true -> forall k, In k (flat_map fkeys fs) -> exists n, fw k = Model.WInt n.
  elim=> {fs} [|v Hv fs _ IH] //= /andP [Hp Hps] k /in_app_iff [/(Hv Hp)|/(IH Hps)] //.
elim/Values.value_ind: x Hx => //=.
all: try (by move=> t fs IH; apply: Hl).
all: try (by move=> t fs IH /andP [_ H]; apply: Hl).
all: try (by move=> k; case E: (fw k) => // [n] _ k' [<-|//]; exists n).
all: try (by move=> es IHes d IHd /andP [He Hd] k /in_app_iff [/(Hl _ IHes He k)|/(IHd Hd k)]).
all: by move=> cps fs IH i /andP [_ H]; apply: Hl.
Qed.

Section SafeConv.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Hmk : masks_ok Σ).
Context (HPT : prim_table_wf Σ) {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

(** The result of the run of one side, from the state that the loader
    builds, meets the premises of [conv3_pre_typed]. *)
Lemma main_post ge D Γ t T R N na envv σ0 σ1 r
    (P := compile_program ge (rs_lam R))
    (Hty : Σ ;;; Γ |- t : T)
    (Hran : vm_ran Σ ge D Γ t R σ0 σ1 r)
    (Hfv : fv_loaded ge (rs_ak R) [] (rs_lam R) (rel_env #|Γ|) envv)
    (Henv : CodeBound.vb (fun _ => false) envv = true)
    (Hplain : forallb (Load.plain (rs_fw R)) (pg_globals P) = true)
    (Hplaine : Load.plain (rs_fw R) envv = true)
    (Hmem : Load.load_mem (rs_acc R) (rs_fw R) (pg_globals P) N envv = (rs_gdp R, σ0))
    (Hpre : pre_ok ge R na) (Hna : na <= N) :
  exists X v, rsnap ge (ccode Σ) R noslot X (Model.st_heap σ1) /\
    rreads_fgn ge R noslot X (Model.st_heap σ1) r v /\ vready Σ noslot #|Γ| v /\
    rgood ge R na X (Model.st_heap σ1) /\ wok (rs_B ge R) (sn_m X) (Model.st_heap σ1) r.
Proof.
case: Hran => Htr Hwf _ Hside Hrun Hfin Hmd.
have GG : ge_global ge := Build_ge_global _ Hmd.
have [Hload [Hgd Hat]] := Load.load_state _ _ _ N envv _ _ Hplain Hplaine Hmem.
have Hcs := so_const_slots _ _ _ _ Hside.
have Hgdc := so_const_gd _ _ _ _ Hside.
have Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge (rs_lam R)) (rs_ak R) noslot
    (ccode Σ) [] [] by exact: store_invW_snap0.
have [v He] : exists v, Eval.eval (ccode Σ) (rel_env #|Γ|) (rs_lam R) v.
  have Hnw := vm_not_wrong_x Σ wfΣ HPT (ccode_soundness Σ wfΣ) (ccode_consts Σ wfΣ HPT)
    (ccode_alias_ok Σ wfΣ) Hmk Γ t T _ Htr (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Hty)
    (vm_lambda_consts _ (@prim_const_ok_ccode _ _ Σ wfΣ HPT) (@arr_const_ok_ccode _ _ Σ wfΣ HPT) _ _ _ Htr).
  have {}Hnw := Hnw MB SR CB.
  apply: (side_eval ge (rs_ak R) _ (rs_fw R) (ccode Σ) Hgdc _ _ _ [] (Vint 0) envv 0 [] [] _ σ0 σ1 r
    _ Hnw (cur_inst_rel_env _) Hfv Hcs Hsto (so_acc _ _ _ _ Hside) (so_int32 _ _ _ _ Hside) Hload Hgd Hrun Hfin).
  by rw length_rel_env.
have Hwt : wt_in Σ Γ t.
  by apply: wt_in_of; exists T; exact: (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Hty).
have Ho : is_open_term Γ t := subject_is_open_term (wfΣ := wfΣ) Hty.
have Hok := eval_ok_rel_env Σ wfΣ Hmk HPT (MB := MB) (SR := SR) Γ t _ v
  (vm_lambda_otr _ _ (ccode_alias_ok Σ wfΣ) (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ wfΣ _ _ Hwt) Htr)
  He Hwt Ho.
have {}Hok := Hok CB.
have Hwf' : wf_lam #|rel_env #|Γ| | (rs_lam R) by rw length_rel_env.
have [W' [w [sf [HW [Hgs [Hvw [Hsto' [Ew [Hh _]]]]]]]]] :=
  compile_program_run (UB := ccode_univs_bounded Σ UB) (GG := GG) ge (rs_lam R) (rs_ak R) (ccode Σ) 0 _ v
    [] (Vint 0) envv 0 [] [] (le_n _) Hwf' Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have HB0 : rs_B ge R 0.
  by rw /rs_B /rs_Bc /CodeBound.with_frags Static.bset_0 (LitBound.lit_goodB_0 _ _ (po_lit _ _ _ Hpre)).
have Hb : CodeBound.binv (rs_B ge R) (mkState (Cpos 0) [] (Vint 0) envv 0 []).
  by apply: (CodeBound.binv_nocode _ _ 0) HB0.
have Hfgd : Forall (fgn_inert (rs_fw R) (Model.st_heap σ0)) (pg_globals P).
  by apply/Forall_forall => x /(proj1 (forallb_forall _ _) Hplain); exact: plain_fgn_inert.
have Hgdn : SimSwitch.repr_gd_n (pg_globals P) (rs_acc R) (rs_fw R) (rs_gdp R) na Repr.no_cells
    (Model.st_heap σ0) by split; [exact: Hgd.1 | exists N; split].
have Hfl : fgn_live (rs_fw R) (pg_globals P) (Model.st_heap σ0) (mkState (Cpos 0) [] (Vint 0) envv 0 []).
  split; last by move=> l c _; case: l.
  move=> x /= [<-|[<-|//]]; first by move=> k.
  exact: plain_fgn_inert.
have [_ Hhp] := AdoptInv.load_mem_wf_ptrs _ _ _ _ _ _ _ Hplain Hplaine Hmem.
have [X [_ [Hs [Hr [Hg Hw]]]]] := reentry_post_fgn_m ge D (ccode Σ) R na Hside Hpre noslot [] Repr.no_cells
  σ0 _ sf W' v (Model.st_heap σ1) r Hcs Hfgd Hgdn Hhp Hload Hfl Hb Hgs Hh HW ltac:(by rw Ew) Hsto'
  ltac:(by exists σ1).
exists X, v; split => //; split => //; split => //.
exact: (vready_top Σ wfΣ Hmk HPT Γ t T _ v Hty Htr He).
Qed.

(** For any OCaml side: both runs start from the states that the loader
    builds, the code of each side passes the checks [pre_ok] for an atom
    table of [na] entries, at most the [N] entries laid out, and the
    payloads of the fresh variables are inert. *)
Theorem vm_conv_safe_open ge1 ge2 D pb Γ t1 t2 T1 T2 R1 R2 N1 N2 na1 na2 envv1 envv2
    σ01 σ11 r1 σ02 σ12 r2
    (P1 := compile_program ge1 (rs_lam R1)) (P2 := compile_program ge2 (rs_lam R2))
    (Hpay : pay_inert D)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2)
    (Hran1 : vm_ran Σ ge1 D Γ t1 R1 σ01 σ11 r1) (Hran2 : vm_ran Σ ge2 D Γ t2 R2 σ02 σ12 r2)
    (Hfv1 : fv_loaded ge1 (rs_ak R1) [] (rs_lam R1) (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 (rs_ak R2) [] (rs_lam R2) (rel_env #|Γ|) envv2)
    (Henv1 : CodeBound.vb (fun _ => false) envv1 = true)
    (Henv2 : CodeBound.vb (fun _ => false) envv2 = true)
    (Hplain1 : forallb (Load.plain (rs_fw R1)) (pg_globals P1) = true)
    (Hplain2 : forallb (Load.plain (rs_fw R2)) (pg_globals P2) = true)
    (Hplaine1 : Load.plain (rs_fw R1) envv1 = true) (Hplaine2 : Load.plain (rs_fw R2) envv2 = true)
    (Hmem1 : Load.load_mem (rs_acc R1) (rs_fw R1) (pg_globals P1) N1 envv1 = (rs_gdp R1, σ01))
    (Hmem2 : Load.load_mem (rs_acc R2) (rs_fw R2) (pg_globals P2) N2 envv2 = (rs_gdp R2, σ02))
    (Hpre1 : pre_ok ge1 R1 na1) (Hpre2 : pre_ok ge2 R2 na2) (Hna1 : na1 <= N1) (Hna2 : na2 <= N2)
    (Hconv : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  conv3_with run3_safe (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
    (Model.st_heap σ11) r1 (Model.st_heap σ12) r2.
Proof.
have [X1 [v1 [Hs1 [Hr1 [Hy1 [Hg1 Hw1]]]]]] :=
  main_post ge1 D Γ t1 T1 R1 N1 na1 envv1 σ01 σ11 r1 Hty1 Hran1 Hfv1 Henv1 Hplain1 Hplaine1 Hmem1 Hpre1 Hna1.
have [X2 [v2 [Hs2 [Hr2 [Hy2 [Hg2 Hw2]]]]]] :=
  main_post ge2 D Γ t2 T2 R2 N2 na2 envv2 σ02 σ12 r2 Hty2 Hran2 Hfv2 Henv2 Hplain2 Hplaine2 Hmem2 Hpre2 Hna2.
have GG1 : ge_global ge1 := Build_ge_global _ (vr_mode _ _ _ _ _ _ _ _ _ Hran1).
have GG2 : ge_global ge2 := Build_ge_global _ (vr_mode _ _ _ _ _ _ _ _ _ Hran2).
exact: (conv3_pre_typed Σ wfΣ Hmk HPT ge1 ge2 D R1 R2 (vr_side _ _ _ _ _ _ _ _ _ Hran1)
  (vr_side _ _ _ _ _ _ _ _ _ Hran2) Hrtbl1 Hrtbl2 Hpay na1 na2 Hpre1 Hpre2 pb #|Γ| _ r1 _ r2 X1 X2 v1 v2
  Hconv Hs1 Hs2 Hr1 Hr2 Hy1 Hy2 Hg1 Hg2 Hw1 Hw2).
Qed.

(** The positions where the conversion test re-enters the code of [P],
    the image of [lam], that it does not read in a value: the labels
    (the bodies of cofixpoints), the MAKEACCU fragments, [accumulate],
    and the fragments [stop] and [popstop_code n]. *)
Definition reentry_lit_pos ge lam (P : program) : list Z :=
  label_starts ge lam ++ makeaccu_bounds P ++
  accumulate_pos P :: map (fun n => stop_pos P + popstop_ofs n)%Z (seq 0 (S (pg_popstop P))).

(** The checks [pre_ok] for a side of VmCheck.v, from those of the linker
    and of the code, and [ProgCheck.reentry_check]. *)
Lemma pre_ok_check cs ids ss us M ge P lam tab vals efuel fuel k gdp na
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv cs ids ss us M Σ) tab vals) (HP : P = compile_program ge lam)
    (Hlink : link_check_on P efuel fuel (genv cs ids ss us M Σ) tab vals k lam = true)
    (Hwfb : StaticSyn.wf_branches lam = true)
    (Hcode : ProgCheck.code_check (pg_code P) (pg_globals P) = true)
    (Hre : ProgCheck.reentry_check (pg_code P) (Static.image_bounds ge lam) (makeaccu_bounds P) na = true)
    (Hlit : ProgCheck.lit_check (pg_code P) (pg_globals P) = true)
    (Hrl : ProgCheck.reentry_lit_check (pg_code P) (reentry_lit_pos ge lam P) = true) :
  pre_ok ge R na.
Proof.
have Hwf := link_check_on_wf _ _ _ _ _ _ _ _ Hlink.
have HB q : Static.bset ge lam q -> In q (reentry_lit_pos ge lam P) -> rs_B ge R q.
{ move=> Hq Hin; rw /rs_B /rs_Bc /CodeBound.with_frags Hq /=; subst P.
  exact: ProgCheck.reentry_lit_check_ok Hrl _ Hin. }
have Hst0 q : In q (map (fun n => stop_pos P + popstop_ofs n)%Z (seq 0 (S (pg_popstop P)))) ->
    In q (reentry_lit_pos ge lam P).
  by move=> Hq; rw /reentry_lit_pos !in_app_iff /=; tauto.
have Hrl' : ProgCheck.reentry_lit_check (pg_code P) (label_starts ge lam ++ makeaccu_bounds P) = true.
  by move: Hrl; rw /ProgCheck.reentry_lit_check /reentry_lit_pos !forallb_app => /andP [-> /andP [-> _]].
subst ge; move: Hlink; rw (link_check_on_ok _ _ _ _ _ _ _ _ HP) => Hlink; subst P.
have [Hsm Hst] := ProgCheck.code_check_ok _ _ Hcode.
split => //.
- by exists k.
- exact: link_check_link_wf _ _ _ _ _ _ _ Hlink.
- exact: link_check_vb _ _ _ _ _ _ _ Hlink.
- apply: HB; first exact: bset_acc.
  by rw /reentry_lit_pos !in_app_iff /=; tauto.
- apply: HB; first exact: bset_stop.
  apply: Hst0; apply/in_map_iff; exists 0%nat; split; [by rw /= Z.add_0_r|apply/in_seq; lia].
- move=> n p Hp; apply: HB; first exact: bset_popstop Hp.
  move: Hp; rw /= /popstop_pos; case: ifP => // /Nat.leb_le Hn [<-].
  apply: Hst0; apply/in_map_iff; exists n; split => //; apply/in_seq; lia.
Qed.

(** The theorem for the OCaml side of VmCheck.v. As in
    [VmSafe.vm_safe_check_open], [ge1], [P1], ... are variables with an
    equation. *)
Theorem vm_conv_safe_check_open cs ids ss us pb Γ
    M1 ge1 P1 t1 T1 lam1 tab1 vals1 efuel1 fuel1 N1 na1 envv1 gdp1 σ01 σ11 r1
    M2 ge2 P2 t2 T2 lam2 tab2 vals2 efuel2 fuel2 N2 na2 envv2 gdp2 σ02 σ12 r2
    (R1 := mk_rside lam1 ak (accumulate_pos P1) fw gdp1 (stop_pos P1) (popstop_pos P1))
    (R2 := mk_rside lam2 ak (accumulate_pos P2) fw gdp2 (stop_pos P2) (popstop_pos P2))
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2)
    (Hge1 : ge1 = link_env (genv cs ids ss us M1 Σ) tab1 vals1) (HP1 : P1 = compile_program ge1 lam1)
    (Hge2 : ge2 = link_env (genv cs ids ss us M2 Σ) tab2 vals2) (HP2 : P2 = compile_program ge2 lam2)
    (Hlink1 : link_check_on P1 efuel1 fuel1 (genv cs ids ss us M1 Σ) tab1 vals1 #|Γ| lam1 = true)
    (Hlink2 : link_check_on P2 efuel2 fuel2 (genv cs ids ss us M2 Σ) tab2 vals2 #|Γ| lam2 = true)
    (Hfv1 : fv_loaded ge1 ak [] lam1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak [] lam2 (rel_env #|Γ|) envv2)
    (Henv1 : CodeBound.vb (fun _ => false) envv1 = true)
    (Henv2 : CodeBound.vb (fun _ => false) envv2 = true)
    (Hload1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) envv1 = true)
    (Hload2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) envv2 = true)
    (Hmem1 : Load.load_mem (accumulate_pos P1) fw (pg_globals P1) N1 envv1 = (gdp1, σ01))
    (Hmem2 : Load.load_mem (accumulate_pos P2) fw (pg_globals P2) N2 envv2 = (gdp2, σ02))
    (Hwfb1 : StaticSyn.wf_branches lam1 = true) (Hwfb2 : StaticSyn.wf_branches lam2 = true)
    (Hcode1 : ProgCheck.code_check (pg_code P1) (pg_globals P1) = true)
    (Hcode2 : ProgCheck.code_check (pg_code P2) (pg_globals P2) = true)
    (Hre1 : ProgCheck.reentry_check (pg_code P1) (Static.image_bounds ge1 lam1) (makeaccu_bounds P1)
      na1 = true)
    (Hlit1 : ProgCheck.lit_check (pg_code P1) (pg_globals P1) = true)
    (Hrl1 : ProgCheck.reentry_lit_check (pg_code P1) (reentry_lit_pos ge1 lam1 P1) = true)
    (Hre2 : ProgCheck.reentry_check (pg_code P2) (Static.image_bounds ge2 lam2) (makeaccu_bounds P2)
      na2 = true)
    (Hlit2 : ProgCheck.lit_check (pg_code P2) (pg_globals P2) = true)
    (Hrl2 : ProgCheck.reentry_lit_check (pg_code P2) (reentry_lit_pos ge2 lam2 P2) = true)
    (Hna1 : na1 <= N1) (Hna2 : na2 <= N2)
    (Hran1 : vm_ran Σ ge1 (dec cs ids ss us) Γ t1 R1 σ01 σ11 r1)
    (Hran2 : vm_ran Σ ge2 (dec cs ids ss us) Γ t2 R2 σ02 σ12 r2)
    (Hconv : conv3 (compare_sort Σ) (dec cs ids ss us) (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  conv3_with run3_safe (compare_sort Σ) (dec cs ids ss us) (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
    (Model.st_heap σ11) r1 (Model.st_heap σ12) r2.
Proof.
have Hpre1 := pre_ok_check cs ids ss us M1 ge1 P1 lam1 tab1 vals1 efuel1 fuel1 #|Γ| gdp1 na1 Hge1 HP1
  Hlink1 Hwfb1 Hcode1 Hre1 Hlit1 Hrl1.
have Hpre2 := pre_ok_check cs ids ss us M2 ge2 P2 lam2 tab2 vals2 efuel2 fuel2 #|Γ| gdp2 na2 Hge2 HP2
  Hlink2 Hwfb2 Hcode2 Hre2 Hlit2 Hrl2.
have [_ [_ [_ [Hplain1 Hplaine1]]]] := Load.load_check_ok _ _ _ _ _ Hload1.
have [_ [_ [_ [Hplain2 Hplaine2]]]] := Load.load_check_ok _ _ _ _ _ Hload2.
subst P1 P2.
apply: (vm_conv_safe_open ge1 ge2 (dec cs ids ss us) pb Γ t1 t2 T1 T2 R1 R2 N1 N2 na1 na2 envv1 envv2
  σ01 σ11 r1 σ02 σ12 r2 (vm_pay_inert cs ids ss us)) => //.
- by subst ge1.
- by subst ge2.
Qed.

(** The same for two closed terms: the machine environment is the integer
    0. *)
Corollary vm_conv_safe_check cs ids ss us pb
    M1 ge1 P1 t1 T1 lam1 tab1 vals1 efuel1 fuel1 N1 na1 gdp1 σ01 σ11 r1
    M2 ge2 P2 t2 T2 lam2 tab2 vals2 efuel2 fuel2 N2 na2 gdp2 σ02 σ12 r2
    (R1 := mk_rside lam1 ak (accumulate_pos P1) fw gdp1 (stop_pos P1) (popstop_pos P1))
    (R2 := mk_rside lam2 ak (accumulate_pos P2) fw gdp2 (stop_pos P2) (popstop_pos P2))
    (Hty1 : Σ ;;; [] |- t1 : T1) (Hty2 : Σ ;;; [] |- t2 : T2)
    (Hge1 : ge1 = link_env (genv cs ids ss us M1 Σ) tab1 vals1) (HP1 : P1 = compile_program ge1 lam1)
    (Hge2 : ge2 = link_env (genv cs ids ss us M2 Σ) tab2 vals2) (HP2 : P2 = compile_program ge2 lam2)
    (Hlink1 : link_check_on P1 efuel1 fuel1 (genv cs ids ss us M1 Σ) tab1 vals1 0 lam1 = true)
    (Hlink2 : link_check_on P2 efuel2 fuel2 (genv cs ids ss us M2 Σ) tab2 vals2 0 lam2 = true)
    (Hload1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) (Vint 0) = true)
    (Hload2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) (Vint 0) = true)
    (Hmem1 : Load.load_mem (accumulate_pos P1) fw (pg_globals P1) N1 (Vint 0) = (gdp1, σ01))
    (Hmem2 : Load.load_mem (accumulate_pos P2) fw (pg_globals P2) N2 (Vint 0) = (gdp2, σ02))
    (Hwfb1 : StaticSyn.wf_branches lam1 = true) (Hwfb2 : StaticSyn.wf_branches lam2 = true)
    (Hcode1 : ProgCheck.code_check (pg_code P1) (pg_globals P1) = true)
    (Hcode2 : ProgCheck.code_check (pg_code P2) (pg_globals P2) = true)
    (Hre1 : ProgCheck.reentry_check (pg_code P1) (Static.image_bounds ge1 lam1) (makeaccu_bounds P1)
      na1 = true)
    (Hlit1 : ProgCheck.lit_check (pg_code P1) (pg_globals P1) = true)
    (Hrl1 : ProgCheck.reentry_lit_check (pg_code P1) (reentry_lit_pos ge1 lam1 P1) = true)
    (Hre2 : ProgCheck.reentry_check (pg_code P2) (Static.image_bounds ge2 lam2) (makeaccu_bounds P2)
      na2 = true)
    (Hlit2 : ProgCheck.lit_check (pg_code P2) (pg_globals P2) = true)
    (Hrl2 : ProgCheck.reentry_lit_check (pg_code P2) (reentry_lit_pos ge2 lam2 P2) = true)
    (Hna1 : na1 <= N1) (Hna2 : na2 <= N2)
    (Hran1 : vm_ran Σ ge1 (dec cs ids ss us) [] t1 R1 σ01 σ11 r1)
    (Hran2 : vm_ran Σ ge2 (dec cs ids ss us) [] t2 R2 σ02 σ12 r2)
    (Hconv : conv3 (compare_sort Σ) (dec cs ids ss us) (rs_side ge1 R1) (rs_side ge2 R2) pb 0
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  conv3_with run3_safe (compare_sort Σ) (dec cs ids ss us) (rs_side ge1 R1) (rs_side ge2 R2) pb 0
    (Model.st_heap σ11) r1 (Model.st_heap σ12) r2.
Proof.
have GG1 : ge_global ge1 := Build_ge_global _ (vr_mode _ _ _ _ _ _ _ _ _ Hran1).
have GG2 : ge_global ge2 := Build_ge_global _ (vr_mode _ _ _ _ _ _ _ _ _ Hran2).
exact: (vm_conv_safe_check_open cs ids ss us pb []
  M1 ge1 P1 t1 T1 lam1 tab1 vals1 efuel1 fuel1 N1 na1 (Vint 0) gdp1 σ01 σ11 r1
  M2 ge2 P2 t2 T2 lam2 tab2 vals2 efuel2 fuel2 N2 na2 (Vint 0) gdp2 σ02 σ12 r2
  Hty1 Hty2 Hge1 HP1 Hge2 HP2 Hlink1 Hlink2
  (fv_loaded_closed _ _ _ _ _ (link_check_on_wf _ _ _ _ _ _ _ _ Hlink1))
  (fv_loaded_closed _ _ _ _ _ (link_check_on_wf _ _ _ _ _ _ _ _ Hlink2))
  erefl erefl Hload1 Hload2 Hmem1 Hmem2 Hwfb1 Hwfb2 Hcode1 Hcode2 Hre1 Hlit1 Hrl1 Hre2 Hlit2 Hrl2 Hna1 Hna2 Hran1 Hran2 Hconv).
Qed.

End SafeConv.
End PrimTable.
