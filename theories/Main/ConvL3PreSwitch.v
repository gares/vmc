From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Main Require Import Slice Reentry ReentrySwitch ReentryFix ConvM ConvL3Read ConvL3Reentry
  ConvL3Back ConvL3Fix ReadyDefs ConvL3Typed ConvL3Pre ReentryPre.
From VMC.Lambda Require Import Syntax Eval Conv Denote Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From stdpp Require list.
From VMC.Util Require StdppLists.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.


(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Lemma vb_monoB (B B' : Z -> bool) v :
  (forall q, B q -> B' q) -> CodeBound.vb B v -> CodeBound.vb B' v.
Proof.
move=> HB.
have Hcp cp : CodeBound.cp_ok B cp -> CodeBound.cp_ok B' cp by case: cp => //= q /HB.
have Hcps cps : forallb (CodeBound.cp_ok B) cps -> forallb (CodeBound.cp_ok B') cps.
  by elim: cps => [|cp cps IH] //= /andP [/Hcp -> /IH].
have Hl fs : Values.list_all Values.value (fun v => CodeBound.vb B v -> CodeBound.vb B' v) fs ->
    forallb (CodeBound.vb B) fs -> forallb (CodeBound.vb B') fs.
  by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->].
elim/Values.value_ind: v => //=.
all: try (by move=> t fs IH; apply: Hl).
all: try (by move=> cp info fs IH /andP [/Hcp -> /(Hl _ IH)]).
all: by move=> cps fs IH i /andP [/Hcps -> /(Hl _ IH)].
Qed.

Lemma repr_gd_n_0 gd acc fw gdp na m h :
  SimSwitch.repr_gd_n gd acc fw gdp na m h -> SimSwitch.repr_gd gd acc fw gdp m h.
Proof. by move=> [H1 [N [_ H2]]]; split => //; exists N; split => //; lia. Qed.

Section Generic.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.

(** The foreign words of a re-entry run: the keys [K] stay inert, and the
    result and the cells of the final store are [fgn_inert] in the final
    heap. *)
Hypothesis (Hfgn_run : forall (R : rside) K m σ0 s0 σ1 sf m',
  keys_inert (rs_fw R) K (Model.st_heap σ0) -> Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 ->
  Machine.star (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
  relations.rtc (ModelInt63.vm_step_pi (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  Repr.repr_state (rs_acc R) (rs_fw R) m' σ1 sf ->
  keys_inert (rs_fw R) K (Model.st_heap σ1) /\
  fgn_inert (rs_fw R) (Model.st_heap σ1) (Machine.st_accu sf) /\
  Forall (fgn_cell (rs_fw R) (Model.st_heap σ1)) (Machine.st_store sf)).

(** The checks of [pre_ok] give the hypotheses of the local check. *)
Lemma pre_lcheck (R : rside) na : pre_ok ge R na ->
  forall q, rs_B ge R q -> CodeBound.lcheck (rs_B ge R) na (pg_globals (rs_P ge R)) (rs_prog ge R) q.
Proof.
move=> Hp; have [[n Hwf] Hbr Hlk _ _ _ Hre _ _ _] := Hp.
apply: CodeBound.lcheck_with_makeaccu; first exact: (ProgCheck.reentry_check_ok _ _ _ Hre).1.
exact: Static.compiled_lcheck Hwf Hbr Hlk.
Qed.

Lemma pre_gd_vb (R : rside) na : pre_ok ge R na ->
  forallb (CodeBound.vb (rs_B ge R)) (pg_globals (rs_P ge R)).
Proof.
move=> Hp; apply: Static.globals_vb => kn.
apply: (vb_monoB (Static.bset ge (rs_lam R))); last by case: Hp.
by move=> q Hq; rw /rs_B /CodeBound.with_makeaccu Hq.
Qed.

(** A start state with its code pointers at boundaries, from which the
    simulation halts: the precondition of the C loop. *)
Lemma reentry_pre (R : rside) na m σ0 s0 sf :
  side_ok ge D G R -> pre_ok ge R na ->
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na m (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 -> CodeBound.binv (rs_B ge R) s0 ->
  Dyn.gstar (off:=0) (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
  Machine.step_rel (rs_prog ge R) (pg_globals (rs_P ge R)) sf (Machine.Halt sf) ->
  run3_pre (rs_side ge R) σ0.
Proof.
move=> Hok Hp Hgd Hr Hb Hs Hh cap Hcap.
have [_ _ _ _ Hsm Hst Hre _ _ _] := Hp.
apply: (vm_safe_pi_reentry (rs_acc R) (rs_fw R) (rs_B ge R) (na := na)) Hgd Hs Hh _ => //.
- exact: so_acc Hok.
- exact: (compile_program_tailcall ge (so_const_gd _ _ _ _ Hok) (rs_lam R)).
- exact: (pre_lcheck R na Hp).
- apply: CodeBound.with_makeaccu_range; exact: Static.bset_range.
- exact: (ProgCheck.reentry_check_ok _ _ _ Hre).2.
- exact: (pre_gd_vb R na Hp).
- by rw (Forall2_length (Repr.rs_stack _ _ _ _ Hr)).
Qed.

(** The result of such a run, in the final heap: a snapshot that reads it,
    with good cells and the atom table, and the result is [wok]. *)
Lemma reentry_post (R : rside) na K sl W m σ0 s0 sf W' v h1 r :
  side_ok ge D G R -> pre_ok ge R na ->
  const_slotsW ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) noslot G W ->
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na m (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 -> CodeBound.binv (rs_B ge R) s0 ->
  Dyn.gstar (off:=0) (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
  Machine.step_rel (rs_prog ge R) (pg_globals (rs_P ge R)) sf (Machine.Halt sf) ->
  wle W W' -> rs_vrel ge R sl W' v (Machine.st_accu sf) ->
  store_invW ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W'
    (Machine.st_store sf) ->
  run3 (rs_side ge R) σ0 h1 r -> keys_inert (rs_fw R) K (Model.st_heap σ0) ->
  exists X', wle W (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r v /\
    rgood ge R na K X' h1 /\ wok (rs_B ge R) (sn_m X') h1 r.
Proof.
move=> Hok Hp Hcs Hgd Hr Hb Hs Hh HW Hv Hsto [σ1 [Hrun [Hfin <-]]] HK.
have Hst := Dyn.gstar_star _ _ _ _ Hs.
have [s1 [m' [Hs1 [Hr1 Hgd1]]]] := SimInt63.vm_star_pi_refine _ _ _ _ _ (so_acc _ _ _ _ Hok)
  (so_int32 _ _ _ _ Hok) (compile_program_tailcall ge (so_const_gd _ _ _ _ Hok) (rs_lam R)) _ _ _ Hr Hgd Hrun
  (halt_safe _ _ _ _ Hst Hh) (accu_ok_of_halt _ _ _ _ Hs Hh).
have [Hh1 Hv1] := Sim.final_refine _ (pg_globals (rs_P ge R)) _ _ (so_acc _ _ _ _ Hok) _ _ _ Hr1 Hfin.
have E := star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ Hs1 Hst Hh) Hh1; subst s1.
have Hbf := CodeBound.binv_star _ _ _ _ (pre_lcheck R na Hp) (pre_gd_vb R na Hp) _ _ Hb Hst.
have HB : rs_B ge R (rs_acc R) by exact: po_acc Hp.
have [HK1 [Hfa Hfc]] := Hfgn_run R K _ _ _ _ _ _ HK Hr Hst Hrun Hr1.
exists (mk_snap W' (Machine.st_store sf) m'); split => //=.
split; first exact: (snap_inv_final ge (rs_ak R) (rs_acc R) (rs_fw R) G (rs_lam R) (rs_gdp R) sl W W' m' σ1 sf
  HW Hcs Hsto Hr1 (repr_gd_n_0 _ _ _ _ _ _ _ Hgd1)).
split; first by exists (Machine.st_accu sf).
split; last exact: wok_of_repr Hfa HB Hv1 (CodeBound.bi_accu _ _ Hbf).
have Hcb := CodeBound.bi_store _ _ Hbf.
split; last by do 2 (split => //).
exact: cells_ok_of_store Hfc HB (Repr.rs_store _ _ _ _ Hr1) Hcb.
Qed.

End Generic.

(** ** The re-entries of a stuck match and of a block of cofixpoints *)

Section Kinds.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.
Hypothesis (Hpay : pay_inert D).
Hypothesis (Hfgn_run : forall (R : rside) K m σ0 s0 σ1 sf m',
  keys_inert (rs_fw R) K (Model.st_heap σ0) -> Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 ->
  Machine.star (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
  relations.rtc (ModelInt63.vm_step_pi (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  Repr.repr_state (rs_acc R) (rs_fw R) m' σ1 sf ->
  keys_inert (rs_fw R) K (Model.st_heap σ1) /\
  fgn_inert (rs_fw R) (Model.st_heap σ1) (Machine.st_accu sf) /\
  Forall (fgn_cell (rs_fw R) (Model.st_heap σ1)) (Machine.st_store sf)).
#[local] Abbreviation reentry_post := (reentry_post ge D G Hfgn_run).

Lemma vbs_of_wok (R : rside) X h xs ws :
  Forall2 (rrepr R X h) xs ws -> (forall w, base.elem_of w ws -> wok (rs_B ge R) (sn_m X) h w) ->
  forallb (CodeBound.vb (rs_B ge R)) xs.
Proof.
elim=> [|x w xs' ws' Hx _ IH] //= Hw; apply/andP; split.
- exact: wok_wgood (Hw _ (stdpp.base.list_elem_of_here _ _)) _ Hx.
- by apply: IH => w' Hw'; apply: Hw; apply: stdpp.base.list_elem_of_further.
Qed.

Lemma type_pre (R : rside) na K sl X h zw sw3 acc ci ρ pt brs xacc xz h1 r vt :
  side_ok ge D G R -> pre_ok ge R na ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw -> read_switch h zw sw3 -> rsnap ge G R sl X h ->
  rgood ge R na K X h -> wok (rs_B ge R) (sn_m X) h zw ->
  eval_sl G sl ρ pt vt -> type_of_switch3 (rs_side ge R) h sw3 h1 r ->
  type_of_switch3_with run3_safe (rs_side ge R) h sw3 h1 r /\
  exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r vt /\
    rgood ge R na K X' h1 /\ wok (rs_B ge R) (sn_m X') h1 r.
Proof.
move=> Hok Hp Har Hz Hrs Hs [Hco [Hcb [Hfw Hgd]]] Hwz Hev Ht.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [HBt [_ [_ [Hwe Hws]]]] := read_switch_wok _ _ _ _ _ Hco Hwz Hrs.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (type_st sw3 h)
    (type_state (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) []
       (sn_sto X)).
{ constructor => /=.
  - by [].
  - by rw app_nil_r; apply/Repr.repr_stack_vals.
  - exact: Repr.RInt.
  - exact: He.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have [W' [s' [HW [Hgs [Hh [Hv Hsto']]]]]] := type_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G
  (sn_W X) Hcs acc ci ρ pt brs xacc _ _ vt [] (sn_sto X) Har erefl Hev Hsto.
have Hb : CodeBound.binv (rs_B ge R)
    (type_state (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) []
       (sn_sto X)).
{ apply: binv_type_state => //=; first by rw -Etc.
  - exact: vbs_of_wok Hsv Hws.
  - exact: wok_wgood Hwe _ He. }
split; first split => //.
  by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ Hload Hb Hgs Hh).
apply: (reentry_post R na K sl (sn_W X) (sn_m X) _ _ _ W' vt h1 r Hok Hp
  (si_consts _ _ _ _ _ _ _ _ _ _ Hs) _ Hload Hb Hgs Hh HW Hv Hsto' Ht Hfw).
exact: Hgd.
Qed.

Lemma branch_pre (R : rside) na K sl X h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r w :
  side_ok ge D G R -> pre_ok ge R na ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rsnap ge G R sl X h -> rgood ge R na K X h -> wok (rs_B ge R) (sn_m X) h zw ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  run_switch_sl G sl ρ brs (branch_arg k tag ar) w ->
  (Z.of_nat tag < 2 ^ 62)%Z ->
  apply_switch3_with run3_safe (rs_side ge R) ha sw3 tc a h1 r /\
  exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r w /\
    rgood ge R na K X' h1 /\ wok (rs_B ge R) (sn_m X') h1 r.
Proof.
move=> Hok Hp Har Hz Hrs Hra Hs [Hco [Hcb [Hfw Hgd]]] Hwz Hba Has Hrun Htag.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [_ Etc'] := annot_repr _ _ _ _ _ _ _ Hann Hra.
have [warg [Hsub [Harg Hvarg]]] := branch_arg_repr ge D G _ sl X _ _ _ _ _ _ Hok Hs Hba Htag.
have [_ [HBc [_ [Hwe Hws]]]] := read_switch_wok _ _ _ _ _ Hco Hwz Hrs.
have HBa : rs_B ge R (rs_acc R) by exact: po_acc Hp.
have [_ Hwa] := branch_arg_wok (rs_B ge R) D (rs_side ge R) (sn_m X) _ _ _ _ _ _ Hpay HBa Hba.
have Esz := Forall2_length Hsv.
have Hsa := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
have Hsv' := Repr.repr_vals_weaken Hsub Hsv.
have He' := Repr.repr_val_weaken Hsub He.
have Hgda := SimSwitch.repr_gd_weaken _ _ _ _ _ _ Hsub Hgd.
have Hfwa := keys_inert_weaken _ _ _ _ Hsub Hfw.
have Htc : Machine.is_tailrec_switch (value_of_annot an) = Some tc by rw Etc'; exact: tailrec_annot.
have Hcs := rsnap_consts ge G R sl X ha Hsa.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsa.
have Hmain : forall ps, (tc = false -> rs_popstop R (length (s3_stk sw3)) = Some ps) ->
    run3 (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) h1 r ->
    run3_pre (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) /\
    exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r w /\
      rgood ge R na K X' h1 /\ wok (rs_B ge R) (sn_m X') h1 r.
{ move=> ps Hps0 Hr3.
  have Hps : tc = false -> popstop_at (rs_prog ge R) #|saved| ps.
    by move=> E; rw Esz; exact: so_popstop _ _ _ _ Hok _ _ (Hps0 E).
  set s0 := branch_state (rs_stop R) (fun _ => ps)
    (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) tc warg [] (sn_sto X).
  have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (branch_st (rs_side ge R) sw3 tc ps a ha) s0.
  { rw /s0 /branch_st /branch_state; case: (tc); constructor => //=.
    - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
      by repeat constructor.
    - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hsa.
    - constructor => //.
      do 2 (constructor; first (exact: Repr.RInt || done)).
      by rw app_nil_r; apply/Repr.repr_stack_vals.
    - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hsa. }
  have [W' [s' [HW [Hgs [Hh [Hv Hsto']]]]]] := branch_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G
    (sn_W X) Hcs acc ci ρ pt brs xacc _ _ tc (rs_stop R) (fun _ => ps) (branch_arg k tag ar) w warg []
    (sn_sto X) Har erefl Htc (so_stop _ _ _ _ Hok) Hps Hrun Hvarg Hsto.
  have Hb : CodeBound.binv (rs_B ge R) s0.
  { apply: binv_branch_state => //=; first by rw -Ec.
    - exact: vbs_of_wok Hsv Hws.
    - exact: wok_wgood Hwe _ He.
    - exact: wok_wgood Hwa _ Harg.
    - case: (tc) Hps0 => [_|Hps0]; first exact: po_stop Hp.
      exact: po_popstop Hp _ _ (Hps0 erefl). }
  split; first by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ Hload Hb Hgs Hh);
    rw /branch_st; case: (tc).
  apply: (reentry_post R na K sl (sn_W X) (sn_m X) _ _ _ W' w h1 r Hok Hp
    (si_consts _ _ _ _ _ _ _ _ _ _ Hs) _ Hload Hb Hgs Hh HW Hv Hsto' Hr3).
  all: by rw /branch_st; case: (tc). }
case: Has Hmain => [h1' r' Etrue Hr3|ps h1' r' Efalse Hps Hr3] Hmain.
- move: Hr3; rw -Etrue => Hr3.
  have [H1 H2] := Hmain 0%Z (fun E => ltac:(congruence)) Hr3.
  split => //; apply: as_tail => //; by rw -Etrue.
- move: Hr3; rw -Efalse => Hr3.
  have [H1 H2] := Hmain ps (fun _ => Hps) Hr3.
  split => //; apply: as_pop Hps _ => //; by rw -Efalse.
Qed.

Lemma cofix_type_pre (R : rside) na K sl X h cf md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs j ty bd tc
    h1 r :
  side_ok ge D G R -> pre_ok ge R na -> rsnap ge G R sl X h -> rgood ge R na K X h ->
  wok (rs_B ge R) (sn_m X) h cf ->
  cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
     nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) ->
  univ_fv ge ρ FVT fvs ->
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cf ->
  read_cofix (rs_side ge R) h cf fs tcs3 cfs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs3 j = Some tc ->
  run3 (rs_side ge R) (fixtype_st tc cf h) h1 r -> ~ SimBack.wrong G sl ρ ty ->
  run3_safe (rs_side ge R) (fixtype_st tc cf h) h1 r /\
  exists vt, eval_sl G sl ρ ty vt /\
    exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r vt /\
      rgood ge R na K X' h1 /\ wok (rs_B ge R) (sn_m X') h1 r.
Proof.
move=> Hok Hp Hs [Hco [Hcb [Hfw Hgd]]] Hwc Hcc Hmo Hwf HFV Huf Hx Hrc Hd Htc Hrun Hnw.
have [vt [Hev _]] := cofix_type_run ge D G R sl X h cf md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs j ty bd
  tc h1 r Hok Hs Hcc Hmo Hwf HFV Huf Hx Hrc Hd Htc Hrun Hnw.
have [Htcs _] := read_cofix_types ge R X h cf #|defs| l0 fvs tcs lb fs tcs3 cfs Hx Hrc.
have Htc' : nth_error tcs j = Some (Values.Cpos tc).
{ have [_ [_ [_ Htys]]] := Hcc.
  have [tl [_ [_ [_ [_ [Etl _]]]]]] := Htys _ _ _ Hd.
  have [c3 [Ec3 Hrc3]] := Forall2_nth_error_Some _ _ Htcs Etl.
  by move: Hrc3 => /=; rw Htc in Ec3; case: Ec3 => -> ->. }
set s0 := fixtype_state (Values.Cpos tc) (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) []
  (sn_sto X).
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (fixtype_st tc cf h) s0.
{ constructor => /=.
  - by [].
  - by [].
  - exact: Repr.RInt.
  - exact: Hx.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have [W' [s' [HW [Hgs [Hh [Hv Hsto']]]]]] := cofixtype_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G
  (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd _ vt [] (sn_sto X) Hcc Hmo Hwf HFV Huf Hd Htc' Hev
  Hsto.
have [_ [_ [HBt _]]] := read_cofix_wok _ _ _ _ _ _ _ _ Hco Hwc Hrc.
have Hb : CodeBound.binv (rs_B ge R) s0.
{ apply: binv_fixtype_state => //=.
  - by apply: HBt; apply: list_basics.list.list_elem_of_lookup_2; rw -StdppLists.nth_error_lookup; exact: Htc.
  - exact: wok_wgood Hwc _ Hx. }
split; first split => //.
  by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ Hload Hb Hgs Hh).
exists vt; split => //.
apply: (reentry_post R na K sl (sn_W X) (sn_m X) _ _ _ W' vt h1 r Hok Hp
  (si_consts _ _ _ _ _ _ _ _ _ _ Hs) _ Hload Hb Hgs Hh HW Hv Hsto' Hrun Hfw).
exact: Hgd.
Qed.

End Kinds.

End PrimTable.
