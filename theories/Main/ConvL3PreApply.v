(** * The precondition of the C loop at the re-entries that apply a closure

    The runs of [apply_fresh3] (a function or an η-expansion applied to
    fresh variables: [fun_side_pre], [eta_side_pre], from [apply_pre]) and
    of the types of a block of fixpoints ([fix_types_pre], from
    [fixtype_pre]) start from a state satisfying [run3_pre] when the words
    they start from are [wok] in a heap satisfying [rgood]; their results
    are [wok] in a snapshot of their final heap satisfying [rgood]
    ([rpost_good]). The copies of a block of fixpoints ([mk_fix_body3]),
    whose closures run the MAKEACCU fragments when applied, are [wok]
    ([fix_bodies_good]).

    [run_pre_of], [run_post]: a re-entry whose L2 start state has [binv]
    and halts by a run of the simulation satisfies [run3_pre], and its
    result is [wok] in a snapshot satisfying [rgood].

    Hypothesis [Hfw_run]: the foreign words stay inert ([fw_ok]) along a
    run of the side. *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Main Require Import Slice Reentry ReentryFix ConvM ConvL3Read ConvL3Reentry ReadyDefs
  ReadyClos ReadyFix ConvL3Back ConvL3Fix ConvL3Typed ConvL3Pre ReentryPre.
From VMC.Lambda Require Import Syntax Eval Conv Denote Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From VMC.Util Require Import Lists.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

Section PrimTable.
Context `{PT : prim_table}.

Lemma vb_mono_B (B B' : Z -> bool) v :
  (forall q, B q -> B' q) -> CodeBound.vb B v -> CodeBound.vb B' v.
Proof.
move=> HB.
have Hcp cp : CodeBound.cp_ok B cp -> CodeBound.cp_ok B' cp by case: cp => //= q /HB.
have Hcps cps : forallb (CodeBound.cp_ok B) cps -> forallb (CodeBound.cp_ok B') cps.
  by elim: cps => //= cp cps IH /andP [/Hcp -> /IH].
have Hl fs : Values.list_all Values.value (fun v => CodeBound.vb B v -> CodeBound.vb B' v) fs ->
    forallb (CodeBound.vb B) fs -> forallb (CodeBound.vb B') fs.
  by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->].
elim/Values.value_ind: v => //=.
- move=> cp info fs IH /andP [/Hcp -> H]. exact: Hl.
- move=> cps fs IH i /andP [/Hcps -> H]. exact: Hl.
Qed.

Lemma halt_unique c gd s0 s1 s2 :
  Machine.star c gd s0 s1 -> Machine.step_rel c gd s1 (Machine.Halt s1) ->
  Machine.star c gd s0 s2 -> Machine.step_rel c gd s2 (Machine.Halt s2) -> s1 = s2.
Proof.
move=> H1 Hh1 H2 Hh2.
exact: (star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ H2 H1 Hh1) Hh2).
Qed.

Section Run.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.
Variables (R : rside) (na : nat).
Hypotheses (HR : side_ok ge D G R) (Hpre : pre_ok ge R na).

#[local] Abbreviation B := (rs_B ge R).
#[local] Abbreviation prog := (rs_prog ge R).
#[local] Abbreviation gd := (pg_globals (rs_P ge R)).

(** [fw_ok] holds after a run of the side that starts in a heap where it
    holds. *)
Hypothesis (Hfw_run : forall σ0 σ1,
  relations.rtc (ModelInt63.vm_step_pi prog (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  fw_ok (rs_fw R) (Model.st_heap σ0) -> fw_ok (rs_fw R) (Model.st_heap σ1)).

Lemma B_lcheck q : B q -> CodeBound.lcheck B na gd prog q.
Proof.
have [n Hn] := po_wf _ _ _ Hpre.
have [Hm _] := ProgCheck.reentry_check_ok _ _ _ (po_reentry _ _ _ Hpre).
apply: CodeBound.lcheck_with_makeaccu => // q' Hq'.
exact: Static.compiled_lcheck Hn (po_branches _ _ _ Hpre) (po_link _ _ _ Hpre) q' Hq'.
Qed.

Lemma B_range q : B q -> (0 <= q <= Z.of_nat (length prog))%Z.
Proof. apply: CodeBound.with_makeaccu_range => q'. exact: Static.bset_range. Qed.

Lemma B_entry q : B q -> StackCheck.entry_ok (StackCheck.need_table prog) q = true.
Proof. have [_ H] := ProgCheck.reentry_check_ok _ _ _ (po_reentry _ _ _ Hpre). exact: H. Qed.

Lemma gd_vb : forallb (CodeBound.vb B) gd.
Proof.
apply: Static.globals_vb => kn. apply: (vb_mono_B (Static.bset ge (rs_lam R))).
  by move=> q Hq; rw /rs_B /CodeBound.with_makeaccu Hq.
exact: (po_vb _ _ _ Hpre).
Qed.

Lemma rgood_weaken X h h' : stdpp.base.subseteq h h' -> rgood ge R na X h -> rgood ge R na X h'.
Proof.
move=> Hs [Hc [Hst [Hfw Hgd]]]; split; first exact: cells_ok_weaken Hs Hc.
split=> //; split; first by move=> k; apply: inert_weaken Hs _; exact: Hfw.
exact: SimSwitch.repr_gd_weaken Hs Hgd.
Qed.

Lemma repr_gd_n_0 X h :
  SimSwitch.repr_gd_n gd (rs_acc R) (rs_fw R) (rs_gdp R) na (sn_m X) h ->
  rgd ge R X h.
Proof. by move=> [H1 [N [_ H2]]]; split=> //; exists N; split=> //; lia. Qed.

(** A re-entry whose L2 start state has its code pointers at boundaries
    and halts by a run of the simulation satisfies [run3_pre]. *)
Lemma run_pre_of X σ0 s0 sf :
  rgood ge R na X (Model.st_heap σ0) -> Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) σ0 s0 ->
  CodeBound.binv B s0 -> Dyn.gstar (off:=0) prog gd s0 sf ->
  Machine.step_rel prog gd sf (Machine.Halt sf) -> run3_pre (rs_side ge R) σ0.
Proof.
move=> [_ [_ [_ Hgd]]] Hload Hb Hs Hh cap Hcap.
apply: (vm_safe_pi_reentry (rs_acc R) (rs_fw R) B (na := na) prog gd (rs_gdp R) (sn_m X) cap σ0 s0 sf
  (so_acc _ _ _ _ HR) (po_small _ _ _ Hpre) (compile_program_tailcall ge (so_const_gd _ _ _ _ HR) _)
  B_lcheck B_range B_entry (po_stack _ _ _ Hpre) gd_vb Hb Hload Hgd Hs Hh).
by case: Hload => _ Hst _ _ _ _; rw (Forall2_length Hst).
Qed.

(** The result of such a re-entry, in the snapshot of the state the L2
    run halts in. *)
Lemma run_post sl X σ0 s0 sf W' h1 r :
  rsnap ge G R sl X (Model.st_heap σ0) -> rgood ge R na X (Model.st_heap σ0) ->
  Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) σ0 s0 -> CodeBound.binv B s0 ->
  Dyn.gstar (off:=0) prog gd s0 sf -> Machine.step_rel prog gd sf (Machine.Halt sf) ->
  wle (sn_W X) W' ->
  store_invW ge prog gd (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W' (Machine.st_store sf) ->
  run3 (rs_side ge R) σ0 h1 r ->
  exists m', rsnap ge G R sl (mk_snap W' (Machine.st_store sf) m') h1 /\
    Repr.repr_val (rs_acc R) (rs_fw R) m' h1 (Machine.st_accu sf) r /\
    rgood ge R na (mk_snap W' (Machine.st_store sf) m') h1 /\ wok B m' h1 r.
Proof.
move=> Hs Hg Hload Hb Hgs Hh HW Hsto [σ1 [Hrun [Hfin <-]]].
have [_ [_ [Hfw Hgd]]] := Hg.
have Hst := Dyn.gstar_star _ _ _ _ Hgs.
have [s' [m' [Hs' [Hr' Hgd']]]] := SimInt63.vm_star_pi_refine prog gd (rs_acc R) (rs_fw R)
  (rs_gdp R) (so_acc _ _ _ _ HR) (so_int32 _ _ _ _ HR)
  (compile_program_tailcall ge (so_const_gd _ _ _ _ HR) _) σ0 σ1 s0 Hload Hgd Hrun
  (halt_safe _ _ _ _ Hst Hh) (accu_ok_of_halt _ _ _ _ Hgs Hh).
have [Hh' Hv] := VMC.Refine.Sim.final_refine prog gd (rs_acc R) (rs_fw R) (so_acc _ _ _ _ HR)
  _ _ _ Hr' Hfin.
have E := halt_unique _ _ _ _ _ Hs' Hh' Hst Hh; subst s'.
have Hb' := CodeBound.binv_star _ _ _ _ B_lcheck gd_vb _ _ Hb Hst.
have Hfw' := Hfw_run _ _ Hrun Hfw.
have HB := po_acc _ _ _ Hpre.
have Hsi : Repr.store_inv (rs_acc R) (rs_fw R) m' (Model.st_heap σ1) (Machine.st_store sf)
  by case: Hr'.
exists m'; split.
  exact: (snap_inv_final ge (rs_ak R) (rs_acc R) (rs_fw R) G (rs_lam R) (rs_gdp R) sl (sn_W X) W'
    m' σ1 sf HW (si_consts _ _ _ _ _ _ _ _ _ _ Hs) Hsto Hr'
    (repr_gd_n_0 (mk_snap W' (Machine.st_store sf) m') _ Hgd')).
split=> //.
split; last exact: wok_of_repr Hfw' HB Hv (CodeBound.bi_accu _ _ Hb').
split; first exact: cells_ok_of_store Hfw' HB Hsi (CodeBound.bi_store _ _ Hb').
by split; [exact: (CodeBound.bi_store _ _ Hb')|split].
Qed.

(** The result [r] of a re-entry reads as [v] in a snapshot of the final
    heap [h1] that satisfies [rgood], and is [wok] there. *)
Definition rpost_good sl X h1 r v : Prop :=
  exists X', wle (sn_W X) (sn_W X') /\ rsnap ge G R sl X' h1 /\ rreads ge R sl X' h1 r v /\
    rgood ge R na X' h1 /\ wok B (sn_m X') h1 r.

Hypothesis (Hpay : pay_inert D).

(** A closure applied to fresh variables. *)
Lemma apply_pre sl X h f vf k m h1 r w :
  rreads ge R sl X h f vf -> rsnap ge G R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> apply_sl G sl vf (fresh k m) w ->
  apply_fresh3_with run3_safe D (rs_side ge R) h f k m h1 r /\ rpost_good sl X h1 r w.
Proof.
move=> [x [Hx Hvx]] Hs Hg Hf Haf Happ.
destruct Haf as [h0 ws c h1 r Hsub Hfr Hlen Hm Hcl Hrun]; subst m.
have Hs0 := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
have Hg0 := rgood_weaken _ _ _ Hsub Hg.
have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs0.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [xs [Hxs Hvs]] := fresh_repr ge D G _ sl X _ _ _ HR Hs0 Hfr.
have Exs := Forall2_length Hxs.
have [cp [Ecp Hcp]] := code_of_repr R X h0 x f c Hsi Hx0
  (fun t fs E => vrel_block_tag ge R sl (sn_W X) vf t fs ltac:(by rw -E)) Hcl.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (apply_st (rs_side ge R) c f ws h0) (apply_state (rs_stop R) x xs [] (sn_sto X)).
{ constructor => /=.
  - by rw /fun_code_of Ecp.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - exact: Hx0.
  - exact: Hx0.
  - by rw Exs; lia.
  - exact: Hsi. }
have Hcs := rsnap_consts ge G R sl X h0 Hs0.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs0.
have [W' [s' [HW [Hst [Hh [Hvw Hsto']]]]]] := apply_reentry_sl (UB := UB) (GG := GG) ge _ _ _
  (rs_ak R) sl G (sn_W X) Hcs vf _ w x xs (rs_stop R) [] (sn_sto X) Happ Hvx Hvs Hsto
  (so_stop _ _ _ _ HR).
have [sf [Hgs Hhf]] := apply_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G (sn_W X)
  Hcs vf _ w x xs (rs_stop R) [] (sn_sto X) Happ Hvx Hvs Hsto (so_stop _ _ _ _ HR).
have E := halt_unique _ _ _ _ _ Hst Hh (Dyn.gstar_star _ _ _ _ Hgs) Hhf; subst sf.
have Hxsv : forallb (CodeBound.vb B) xs.
{ apply: (forall2_vb B (sn_m X) h0 _ ws);
    last exact: fresh_wok Hpay (po_acc _ _ _ Hpre) (RelationClasses.reflexivity _) Hfr.
  have Hxs' := Hxs.
  elim: Hxs' => [|y wy ys wys Hy _ IH]; constructor=> // Hw.
  exact: wok_wgood Hw _ Hy. }
have Hb := binv_apply_state B (rs_stop R) x xs [] (sn_sto X)
  (wok_wgood _ _ _ _ _ _ (wok_weaken _ _ _ _ _ Hsub Hf) _ Hx0) Hxsv (po_stop _ _ _ Hpre) erefl
  (proj1 (proj2 Hg0)).
have Hpre0 := run_pre_of X (apply_st (rs_side ge R) c f ws h0) _ _ Hg0 Hload Hb Hgs Hhf.
have [m' [Hs1 [Hv1 [Hg1 Hw1]]]] := run_post sl X (apply_st (rs_side ge R) c f ws h0) _ _ W' h1 r
  Hs0 Hg0 Hload Hb Hgs Hhf HW Hsto' Hrun.
split; first by econstructor; eauto; split.
exists (mk_snap W' (Machine.st_store s') m'); do 2 (split => //).
split=> //. by exists (Machine.st_accu s').
Qed.

(** The type of the function [j] of a block of fixpoints
    ([Vm.reduce_fix]). *)
Lemma fixtype_pre sl X h f ρ defs i b i' fs cs tcs inf j d tc h1 r vt :
  rreads ge R sl X h f (Vfix ρ defs i []) -> rsnap ge G R sl X h -> rgood ge R na X h ->
  wok B (sn_m X) h f -> read_fix h f b i' fs cs tcs inf ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl G sl ρ (lf_type d) vt ->
  run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) h1 r ->
  run3_pre (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) /\
  rpost_good sl X h1 r vt.
Proof.
move=> Hrd Hs Hg Hwf Hrf Hd Htc Hev Hrun.
have [md [lbls [FVT [fvs [Hfc [Hmo [Hwf' [HFV [Huf He]]]]]]]]] :=
  read_fix_env ge R sl X h f ρ defs i b i' fs cs tcs inf (so_fw_code _ _ _ _ HR) Hrd Hrf.
have Htc' : nth_error (map Values.Cpos tcs) j = Some (Values.Cpos tc) by rw nth_error_map Htc.
set et := fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1).
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (fixtype_st tc (Model.ptr_word b (inf - 2)) h)
    (fixtype_state (Values.Cpos tc) et [] (sn_sto X)).
{ constructor => /=.
  - by [].
  - by [].
  - exact: Repr.RInt.
  - exact: He.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have [W' [s' [HW [Hgs [Hh [Hvw Hsto']]]]]] := fixtype_reentry_gs ge _ _ _ (rs_ak R) sl G
  (sn_W X) Hcs md ρ defs i lbls _ FVT fvs j d _ vt [] (sn_sto X) Hfc Hmo Hwf' HFV Huf Hd Htc'
  Hev Hsto.
have [Hfs [Hcfs [_ Htcs]]] := read_fix_wok B (sn_m X) h f b i' fs cs tcs inf (proj1 Hg) Hwf Hrf.
have Hb : CodeBound.binv B (fixtype_state (Values.Cpos tc) et [] (sn_sto X)).
{ apply: binv_fixtype_state => //.
  - apply: Htcs. apply/base.list_elem_of_In. exact: nth_error_In Htc.
  - have Hb0 : base.lookup b h = Some (Model.Block Model.Closure_tag fs) by case: Hrf.
    exact: (wok_wgood _ _ _ _ _ _ (wok_ptr B (sn_m X) h b (inf - 2) _ _ Hb0 Hfs Hcfs) _ He).
  - exact: (proj1 (proj2 Hg)). }
have Hpre0 := run_pre_of X (fixtype_st tc (Model.ptr_word b (inf - 2)) h) _ _ Hg Hload Hb Hgs Hh.
have [m' [Hs1 [Hv1 [Hg1 Hw1]]]] := run_post sl X (fixtype_st tc (Model.ptr_word b (inf - 2)) h)
  _ _ W' h1 r Hs Hg Hload Hb Hgs Hh HW Hsto' Hrun.
split=> //.
exists (mk_snap W' (Machine.st_store s') m'); do 2 (split => //).
split=> //. by exists (Machine.st_accu s').
Qed.

(** The copy of a block of fixpoints and the closures of its functions
    ([mk_fix_body3]): their code is the RESTART after the GRABREC of each
    function, and the code of the copy the MAKEACCU fragments. *)
Lemma fix_bodies_good sl X h f ρ defs i b i' fs cs tcs inf k h' bs :
  rreads ge R sl X h f (Vfix ρ defs i []) -> rgood ge R na X h -> wok B (sn_m X) h f ->
  read_fix h f b i' fs cs tcs inf -> mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
  rgood ge R na X h' /\ forall w, base.elem_of w bs -> wok B (sn_m X) h' w.
Proof.
move=> Hrd Hg Hwf Hrf Hmb.
have [_ [_ [_ [md [lbls [FVT [fvs [ws [Hfc [_ [Hwfl [_ [_ [Ecs _]]]]]]]]]]]]]] :=
  read_fix_reads ge R sl X h f ρ defs i b i' fs cs tcs inf (so_fw_code _ _ _ _ HR) Hrd Hrf.
have [Hfs [Hcfs [Hcs _]]] := read_fix_wok B (sn_m X) h f b i' fs cs tcs inf (proj1 Hg) Hwf Hrf.
have HM : forall p n, makeaccu_at (rs_side ge R) p n -> B p.
  move=> p n Hp.
  by rw /rs_B /CodeBound.with_makeaccu /CodeBound.is_makeaccu (makeaccu_decode _ _ _ Hp) orbT.
have Hc2 : forall c, base.elem_of c cs -> B (c + 2).
{ move=> c Hc; have HBc := Hcs _ Hc.
  move: Hc; rw Ecs => /base.list_elem_of_In /in_map_iff [l [El Hl]]; subst c.
  have [j Hj] := In_nth_error _ _ Hl.
  have Hjd : j < #|defs| by rw -(proj1 Hfc); apply/nth_error_Some; rw Hj.
  have [d Hd] : exists d, nth_error defs j = Some d.
    by case E: (nth_error defs j) => [d|]; [exists d|move/nth_error_None: E; lia].
  have [ids [b0 [l' [_ [Hl' [Hdec _]]]]]] := fix_layout ge prog gd (prog_lpos ge (rs_lam R)) id
    (fun _ => False) _ _ _ _ _ _ Hfc Hd _ (wf_fix_other _ _ _ _ Hwfl Hjd).
  rw Hj in Hl'; case: Hl' => ?; subst l'.
  have := B_lcheck _ HBc; rw /CodeBound.lcheck Hdec.
  by case=> _ []. }
have [Hsub Hbs] := mk_fix_body_wok B _ (sn_m X) h k fs cs inf h' bs HM Hc2 Hfs Hcfs Hmb.
split; [exact: rgood_weaken Hsub Hg|exact: Hbs].
Qed.

End Run.

Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** As in [ConvL3Typed.fun_side_r]: the side runs in [ge], the [machine_*]
    facts are about programs compiled in [gem]. *)
Variables (ge gem : glob_env) (D : odec).
Context {GG : ge_global ge} {GGm : ge_global gem}.
Hypotheses (Hgem : const_gd_ok gem) (Hpay : pay_inert D).
Variables (R : rside) (na : nat).
Hypotheses (HR : side_ok ge D (ccode Σ) R) (Hpre : pre_ok ge R na).
Hypothesis (Hfw_run : forall σ0 σ1,
  relations.rtc (ModelInt63.vm_step_pi (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  fw_ok (rs_fw R) (Model.st_heap σ0) -> fw_ok (rs_fw R) (Model.st_heap σ1)).

#[local] Abbreviation B := (rs_B ge R).
#[local] Abbreviation Am :=
  (fun f vs v => apply_ok (ccode Σ) f vs v /\ machine_apply gem Σ f vs v).
#[local] Abbreviation rpost_good := (rpost_good ge (ccode Σ) R na).
#[local] Abbreviation apply_pre :=
  (apply_pre (UB := ccode_univs_bounded Σ UB) ge D (ccode Σ) R na HR Hpre Hfw_run Hpay).

(** [ConvL3Typed.fun_side_r] with the precondition of the run. *)
Lemma fun_side_pre sl X h k f ρ n b m h' r :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  vready Σ sl k (Vclos ρ n b) -> rreads ge R sl X h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  apply_fresh3_with run3_safe D (rs_side ge R) h f k m h' r /\
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rpost_good sl X h' r w /\
    vready Σ sl (k + m) w.
Proof.
move=> Hs Hg Hwf Hy Hf Hm Hmn Haf.
inversion Hy as [ρ' n' b' Hc| | | | | |]; subst.
have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b m Hc Hm Hmn.
have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h f _ k m h' r HR Hf Hs Haf Hm Hnw.
have [Ha Hp] := apply_pre sl X h f _ k m h' r w Hf Hs Hg Hwf Haf Hw.
have Hw' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
split=> //; exists w; split.
  by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
by split => //; apply: Hres.
Qed.

(** [ConvL3Typed.eta_side_r] with the precondition of the run. *)
Lemma eta_side_pre sl X h k d h' r v :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> whd_wok B (sn_m X) h d ->
  vready Σ sl k v -> whd_reads ge R sl X h d v -> eta_ok v ->
  apply_whd3 D (rs_side ge R) h k d h' r ->
  apply_whd3_with run3_safe D (rs_side ge R) h k d h' r /\
  exists w, Am v [fresh_var k] w /\ rpost_good sl X h' r w /\
    vready Σ sl (S k) w /\ is_fun3 d = is_clos v.
Proof.
move=> Hs Hg Hwd Hy Hd Heta Ha.
have Hgen : forall f h1 r1, rreads ge R sl X h f v -> wok B (sn_m X) h f ->
    apply_fresh3 D (rs_side ge R) h f k 1 h1 r1 ->
    (exists w, apply_sl (ccode Σ) sl v [fresh_var k] w /\ vready Σ sl (S k) w) ->
    apply_fresh3_with run3_safe D (rs_side ge R) h f k 1 h1 r1 /\
    exists w, Am v [fresh_var k] w /\ rpost_good sl X h1 r1 w /\ vready Σ sl (S k) w.
{ move=> f h1 r1 Hf Hw Haf [w [Hok Hy']].
  have [Ha' Hp] := apply_pre sl X h f v k 1 h1 r1 w Hf Hs Hg Hw Haf Hok.
  split=> //; exists w; split; last by [].
  have Hok' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hok.
  by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)). }
case: Ha Hd Hwd => [f h1 r1 Haf|w0 a stk h1 r1 Haf|w0 f0 o h1 r1 Haf|w0 cf0 o h1 r1 Haf] /=.
- move=> [Hr [ρ [n [b Ev]]]] Hw; subst v.
  inversion Hy as [ρ' n' b' Hc| | | | | |]; subst.
  have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b 1 Hc ltac:(lia) ltac:(case: Hc; lia).
  have [w Hw'] := back_apply3 ge D (ccode Σ) R sl X h f _ k 1 h1 r1 HR Hr Hs Haf ltac:(lia) Hnw.
  have Hy1 : vready Σ sl (S k) w.
    by rw -Nat.add_1_r; apply: Hres; exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw'.
  have [Ha' Hp] := Hgen f h1 r1 Hr Hw Haf (ex_intro _ w (conj Hw' Hy1)).
  split; first exact: aw_fun.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [la [args [lh [lstk [Ev _]]]]]] [Hw _]; subst v.
  have Hex : exists w, apply_sl (ccode Σ) sl (Vaccu la args) [fresh_var k] w /\
      vready Σ sl (S k) w.
  { exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: sl_apply_accu.
    inversion Hy as [| | |a' args' Ha' Hargs| | |]; subst.
    rw -Nat.add_1_r; apply: rd_accu; first exact: (vready_weaken_all Σ wfΣ HPT sl k 1).2.
    move=> v; rw in_app_iff => -[Hv|[<-|//]].
      exact: (vready_weaken Σ wfΣ HPT sl _ _ _ (Hargs _ Hv)).
    exact: vready_fresh. }
  have [Ha' Hp] := Hgen w0 h1 r1 Hr Hw Haf Hex.
  split; first exact: aw_accu.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [ρ [defs [i [args [Ev _]]]]]] [Hw _]; rw Ev in Hy Hr Hgen *.
  inversion Hy as [| | | |? ? ? ? Hft _| |]; subst.
  have [Hnw Hres] := fix_eta_reentry Σ wfΣ Hmk HPT sl k ρ defs i args Hft.
  have [w Hw'] := back_apply3 ge D (ccode Σ) R sl X h w0 _ k 1 h1 r1 HR Hr Hs Haf ltac:(lia) Hnw.
  have [Ha' Hp] := Hgen w0 h1 r1 Hr Hw Haf
    (ex_intro _ w (conj Hw' (Hres w ((eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw')))).
  split; first exact: aw_fix.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [ρ [defs [i [args [Ev _]]]]]] [Hw _]; rw Ev in Hy Hr Heta Hgen *.
  inversion Hy as [| | | | |? ? ? ? Hct Hya|]; subst.
  have Hcp := Heta _ _ _ _ erefl.
  have [ty [bd [ids [b [Hd [Hb Hlt]]]]]] := Hcp.
  have Hex : exists w, apply_sl (ccode Σ) sl (Vcofix ρ defs i args) [fresh_var k] w /\
      vready Σ sl (S k) w.
  { exists (Vcofix ρ defs i (args ++ [fresh_var k])); split.
    + apply: sl_apply_cofix Hd Hb _ => //; rw length_app /=; lia.
    + exact: cofix_fresh_vready. }
  have [Ha' Hp] := Hgen w0 h1 r1 Hr Hw Haf Hex.
  split; first exact: aw_cofix.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
Qed.

#[local] Abbreviation Tm :=
  (fun ρ t v => eval_ok (ccode Σ) ρ t v /\ machine_fixtype gem Σ ρ t v).

(** The types of a block of fixpoints ([ConvL3Typed.cfix3_typed]) with
    the precondition of their runs. *)
Lemma fix_types_pre sl X h k f ρ defs i0 args b i fs cs tcs inf tys :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  rreads ge R sl X h f (Vfix ρ defs i0 []) -> read_fix h f b i fs cs tcs inf ->
  fix_typed Σ sl k ρ defs i0 args ->
  Forall2 (fun tc hr =>
    run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2) tcs tys ->
  Forall2 (fun tc hr =>
    run3_safe (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2) tcs tys /\
  exists vts, Forall2 (fun d vt => Tm ρ (lf_type d) vt) defs vts /\
    Forall2 (fun hr vt => rpost_good sl X hr.1 hr.2 vt /\ vready Σ sl k vt) tys vts.
Proof.
move=> Hs Hg Hwf Hr Hrf Hft Hty.
have [_ [Hl _]] := read_fix_reads ge R sl X h f ρ defs i0 b i fs cs tcs inf
  (so_fw_code _ _ _ _ HR) Hr Hrf.
have Hone : forall j tc hr, nth_error tcs j = Some tc ->
    run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2 ->
    exists d, nth_error defs j = Some d /\
      run3_pre (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) /\
      exists vt, Tm ρ (lf_type d) vt /\ rpost_good sl X hr.1 hr.2 vt /\ vready Σ sl k vt.
{ move=> j tc hr Etc Hrun.
  have [d Ed] : exists d, nth_error defs j = Some d.
    case E: (nth_error defs j) => [d|]; first by exists d.
    by move/nth_error_None: E; have := nth_error_Some_length Etc; lia.
  have [Hnw Hvr] := fix_type_reentry Σ wfΣ Hmk HPT sl k ρ defs i0 args j d Hft Ed.
  have [vt [Hev _]] := fix_type_run ge D (ccode Σ) R sl X h f ρ defs i0 b i fs cs tcs inf
    j d tc hr.1 hr.2 (so_fw_code _ _ _ _ HR) HR Hr Hs Hrf Ed Etc Hrun Hnw.
  have [Hp Hpost] := fixtype_pre (UB := ccode_univs_bounded Σ UB) ge D (ccode Σ) R na HR Hpre
    Hfw_run sl X h f ρ defs i0 b i fs cs tcs inf j d tc hr.1 hr.2 vt Hr Hs Hg Hwf Hrf Ed Etc Hev
    Hrun.
  have Hev' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev.
  exists d; do 2 (split => //); exists vt; split.
    by split => //; apply: (machine_fixtype_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  by split => //; apply: Hvr. }
split.
- apply: Forall2_of_nth; first exact: Forall2_length Hty.
  move=> j tc hr Etc Ehr.
  have [tc' [Etc' Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  rw Etc in Etc'; case: Etc' => E; subst tc'.
  have [d [_ [Hp _]]] := Hone j tc hr Etc Hrun.
  by split.
- apply: Forall2_build2; first by rw -(Forall2_length Hty) Hl.
  move=> j d hr Ed Ehr.
  have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  have [d' [Ed' [_ [vt H]]]] := Hone j tc hr Etc Hrun.
  rw Ed in Ed'; case: Ed' => E; subst d'.
  by exists vt.
Qed.

End Typed.

End PrimTable.
