(** * The runs of the re-entries of the conversion test

    [reentry_pre]: a start state with its code pointers at boundaries
    ([CodeBound.binv]) from which the L2 machine halts satisfies
    [run3_pre]. [reentry_post_fgn]: the result of the run reads, with its
    foreign words inert, in a snapshot of the final heap that satisfies
    [rgood], and is [wok] there ([rpost_good]); [reentry_post_fgn_m] from
    a start state loaded in any location map. *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelParrayStep GC.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck AdoptInv.
From VMC.Refine Require Import ConvL3 ReprGood ForeignKeep.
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
all: try (by move=> es IH d IHd /andP [/(Hl _ IH) -> /IHd]).
all: by move=> cps fs IH i /andP [/Hcps -> /(Hl _ IH)].
Qed.

Lemma repr_gd_n_0 gd acc fw gdp na m h :
  SimSwitch.repr_gd_n gd acc fw gdp na m h -> SimSwitch.repr_gd gd acc fw gdp m h.
Proof. by move=> [H1 [N [_ H2]]]; split => //; exists N; split => //; lia. Qed.

Lemma halt_unique c gd s0 s1 s2 :
  Machine.star c gd s0 s1 -> Machine.step_rel c gd s1 (Machine.Halt s1) ->
  Machine.star c gd s0 s2 -> Machine.step_rel c gd s2 (Machine.Halt s2) -> s1 = s2.
Proof.
move=> H1 Hh1 H2 Hh2.
exact: (star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ H2 H1 Hh1) Hh2).
Qed.

Section Generic.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.

(** The checks of [pre_ok] give the hypotheses of the local check. *)
Lemma pre_lcheck (R : rside) na : pre_ok ge R na ->
  forall q, rs_Bc ge R q -> CodeBound.lcheck (rs_Bc ge R) na (pg_globals (rs_P ge R)) (rs_prog ge R) q.
Proof.
move=> Hp; have [[n Hwf] Hbr Hlk _ _ _ Hre _ _ _ _ _] := Hp.
apply: CodeBound.lcheck_with_frags; first exact: (ProgCheck.reentry_check_ok _ _ _ _ Hre).1.
exact: Static.compiled_lcheck Hwf Hbr Hlk.
Qed.

Lemma pre_gd_vbc (R : rside) na : pre_ok ge R na ->
  forallb (CodeBound.vb (rs_Bc ge R)) (pg_globals (rs_P ge R)).
Proof.
move=> Hp; apply: Static.globals_vb => kn.
apply: (vb_monoB (Static.bset ge (rs_lam R))); last by case: Hp.
by move=> q Hq; rw /rs_Bc /CodeBound.with_frags Hq.
Qed.

Lemma pre_gd_vb (R : rside) na : pre_ok ge R na ->
  forallb (CodeBound.vb (rs_B ge R)) (pg_globals (rs_P ge R)).
Proof.
move=> Hp; apply: LitBound.gd_and; [exact: po_lit Hp|exact: pre_gd_vbc Hp].
Qed.

Lemma binv_Bc (R : rside) s : CodeBound.binv (rs_B ge R) s -> CodeBound.binv (rs_Bc ge R) s.
Proof. by apply: LitBound.binv_sub => q /andP []. Qed.

Lemma binv_lit (R : rside) s :
  CodeBound.binv (rs_B ge R) s -> CodeBound.binv (ProgCheck.lit_goodB (rs_prog ge R)) s.
Proof. by apply: LitBound.binv_sub => q /andP []. Qed.

(** A boundary where the test re-enters the code is good. *)
Lemma pre_entry (R : rside) na : pre_ok ge R na -> forall q, rs_Bc ge R q ->
  In q (label_starts ge (rs_lam R) ++ makeaccu_bounds (rs_P ge R)) -> rs_B ge R q.
Proof.
move=> Hp q Hq Hin; rw /rs_B Hq /=.
exact: ProgCheck.reentry_lit_check_ok (po_reentry_lit _ _ _ Hp) _ Hin.
Qed.

(** A start state with its code pointers at boundaries, from which the
    simulation halts: the precondition of the C loop. *)
Lemma reentry_pre (R : rside) na m σ0 s0 sf :
  side_ok ge D G R -> pre_ok ge R na ->
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na m (Model.st_heap σ0) ->
  GC.heap_ptrs (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 -> CodeBound.binv (rs_B ge R) s0 ->
  Dyn.gstar (off:=0) (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
  Machine.step_rel (rs_prog ge R) (pg_globals (rs_P ge R)) sf (Machine.Halt sf) ->
  run3_pre (rs_side ge R) σ0.
Proof.
move=> Hok Hp Hgd Hhp Hr Hb Hs Hh cap Hcap.
have [_ _ _ _ Hsm Hst Hre Hlit _ _ _ _] := Hp.
apply: (vm_safe_pa_reentry (rs_acc R) (rs_fw R) (rs_Bc ge R) (na := na)) Hgd Hhp Hs Hh _ => //.
- exact: so_acc Hok.
- exact: (compile_program_tailcall ge (so_const_gd _ _ _ _ Hok) (rs_lam R)).
- exact: (pre_lcheck R na Hp).
- apply: CodeBound.with_frags_range; [exact: (ProgCheck.reentry_check_ok _ _ _ _ Hre).1|exact: Static.bset_range].
- exact: (ProgCheck.reentry_check_ok _ _ _ _ Hre).2.
- exact: (pre_gd_vbc R na Hp).
- exact: binv_lit Hb.
- exact: binv_Bc Hb.
- by rw (Forall2_length (Repr.rs_stack _ _ _ _ Hr)).
Qed.

Section Post.
Variables (R : rside) (na : nat).
Hypotheses (HR : side_ok ge D G R) (Hpre : pre_ok ge R na).

#[local] Abbreviation B := (rs_B ge R).
#[local] Abbreviation prog := (rs_prog ge R).
#[local] Abbreviation gd := (pg_globals (rs_P ge R)).
#[local] Abbreviation fw := (rs_fw R).

(** The result [r] of a re-entry reads as [v] in a snapshot of the final
    heap [h1] that satisfies [rgood], and is [wok] there. *)
Definition rpost_good sl X h1 r v : Prop :=
  exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads_fgn ge R sl X' h1 r v /\
    rgood ge R na X' h1 /\ wok B (sn_m X') h1 r.

(** The post-condition of a re-entry from the L2 run that halts and the
    run of the C loop, from a start state loaded in the map [m]. *)
Lemma reentry_post_fgn_m sl W m σ0 s0 sf W' v h1 r :
  const_slotsW ge prog gd (prog_lpos ge (rs_lam R)) (rs_ak R) noslot G W ->
  Forall (fgn_inert fw (Model.st_heap σ0)) gd ->
  SimSwitch.repr_gd_n gd (rs_acc R) fw (rs_gdp R) na m (Model.st_heap σ0) ->
  GC.heap_ptrs (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) fw m σ0 s0 -> fgn_live fw gd (Model.st_heap σ0) s0 ->
  CodeBound.binv B s0 ->
  Dyn.gstar (off:=0) prog gd s0 sf -> Machine.step_rel prog gd sf (Machine.Halt sf) ->
  wle W W' -> rs_vrel ge R sl W' v (Machine.st_accu sf) ->
  store_invW ge prog gd (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W' (Machine.st_store sf) ->
  run3 (rs_side ge R) σ0 h1 r ->
  exists X', wle W (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads_fgn ge R sl X' h1 r v /\
    rgood ge R na X' h1 /\ wok B (sn_m X') h1 r.
Proof.
move=> Hcs Hfgd Hgd Hhp Hload Hfs Hb Hgs Hh HW Hv Hsto [σ1 [Hrun [Hfin <-]]].
have [_ Hhp1] := AdoptInv.wf_ptrs_run _ _ _ _ _ _
  (repr_state_wf_ptrs (rs_acc R) fw gd (rs_gdp R) m σ0 s0 Hload Hgd Hhp) Hrun.
have Hst := Dyn.gstar_star _ _ _ _ Hgs.
have [s' [m' [Hs' [Hr' [Hgd' [Hdom [Hlive Hfg]]]]]]] := fgn_star prog gd (rs_acc R) fw (rs_gdp R)
  (so_acc _ _ _ _ HR) (so_int32 _ _ _ _ HR) (compile_program_tailcall ge (so_const_gd _ _ _ _ HR) _)
  (na := na) m σ0 σ1 s0 Hload Hgd (halt_safe _ _ _ _ Hst Hh) (accu_ok_of_halt _ _ _ _ Hgs Hh)
  Hfs Hfgd Hrun.
have [Hh' Hv1] := VMC.Refine.Sim.final_refine prog gd (rs_acc R) fw (so_acc _ _ _ _ HR)
  _ _ _ Hr' Hfin.
have E := halt_unique _ _ _ _ _ Hs' Hh' Hst Hh; subst s'.
have Hbc := CodeBound.binv_star _ _ _ _ (pre_lcheck R na Hpre) (pre_gd_vbc R na Hpre) _ _ (binv_Bc R _ Hb) Hst.
have Hb' : CodeBound.binv B (LitBound.vals_of sf).
  apply: (LitBound.lit_vals_star _ _ _ s0) (po_lit _ _ _ Hpre) (binv_lit R _ Hb) Hst _.
  by case: Hbc => *; constructor.
have Hfa : fgn_inert fw (Model.st_heap σ1) (Machine.st_accu sf) by apply: (proj1 Hlive); left.
have Hfc : fgn_store fw m' (Model.st_heap σ1) (Machine.st_store sf).
  by move=> l c Hl Hc; exact: (proj2 Hlive) l c (Hdom l Hl) Hc.
have HB := po_acc _ _ _ Hpre.
have Hsi : Repr.store_inv (rs_acc R) fw m' (Model.st_heap σ1) (Machine.st_store sf)
  by case: Hr'.
exists (mk_snap W' (Machine.st_store sf) m'); split=> //.
split.
  exact: (snap_inv_final ge (rs_ak R) (rs_acc R) fw G (rs_lam R) (rs_gdp R) sl W W'
    m' σ1 sf HW Hcs Hsto Hr' (repr_gd_n_0 _ _ _ _ _ _ _ Hgd')).
split; first by exists (Machine.st_accu sf).
split; last exact: wok_of_repr Hfa HB Hv1 (CodeBound.bi_accu _ _ Hb').
split; first exact: cells_ok_of_store Hfc HB Hsi (CodeBound.bi_store _ _ Hb').
by split; [exact: (CodeBound.bi_store _ _ Hb')|split; [|split; [|split]]].
Qed.

(** The same from a snapshot of the start heap. *)
Lemma reentry_post_fgn sl X σ0 s0 sf W' v h1 r :
  rsnap ge G R sl X (Model.st_heap σ0) -> rgood ge R na X (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) fw (sn_m X) σ0 s0 -> fgn_live fw gd (Model.st_heap σ0) s0 ->
  CodeBound.binv B s0 ->
  Dyn.gstar (off:=0) prog gd s0 sf -> Machine.step_rel prog gd sf (Machine.Halt sf) ->
  wle (sn_W X) W' -> rs_vrel ge R sl W' v (Machine.st_accu sf) ->
  store_invW ge prog gd (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W' (Machine.st_store sf) ->
  run3 (rs_side ge R) σ0 h1 r -> rpost_good sl X h1 r v.
Proof.
move=> Hs [_ [_ [_ [Hfgd [Hgd Hhp]]]]].
exact: reentry_post_fgn_m (si_consts _ _ _ _ _ _ _ _ _ _ Hs) Hfgd Hgd Hhp.
Qed.

End Post.

End Generic.

End PrimTable.
