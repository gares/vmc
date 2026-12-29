(** * The precondition of the C loop at the re-entries of a stuck match
    and of a block of cofixpoints

    For each re-entry, the L2 start state has its code pointers at
    boundaries and its live foreign words inert, so the run satisfies
    [run3_pre] and its result is [rpost_good]. *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model GC.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck AdoptInv.
From VMC.Refine Require Import ConvL3 ReprGood ForeignKeep.
From VMC.Main Require Import Slice Reentry ReentrySwitch ReentryFix ConvM ConvL3Read ConvL3Reentry
  ConvL3Back ConvL3Fix ReadyDefs ConvL3Typed ConvL3Pre ReentryPre ConvL3PreRun.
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

Lemma vbs_of_wok_gen B acc fw m h xs ws :
  Forall2 (Repr.repr_val acc fw m h) xs ws -> (forall w, base.elem_of w ws -> wok B m h w) ->
  forallb (CodeBound.vb B) xs.
Proof.
elim=> [|x w xs' ws' Hx _ IH] //= Hw; apply/andP; split.
- exact: wok_wgood (Hw _ (stdpp.base.list_elem_of_here _ _)) _ Hx.
- by apply: IH => w' Hw'; apply: Hw; apply: stdpp.base.list_elem_of_further.
Qed.

Lemma fgn_int fw h n : fgn_inert fw h (Values.Vint n).
Proof. by move=> k []. Qed.

Lemma fgn_block fw h t fs y : fgn_inert fw h (Values.Vblock t fs) -> base.elem_of y fs -> fgn_inert fw h y.
Proof. by move=> /fgn_inert_list H; apply: H. Qed.

Lemma fgn_clos fw h cp info fs y : fgn_inert fw h (Values.Vclos cp info fs) -> base.elem_of y fs ->
  fgn_inert fw h y.
Proof. by move=> /fgn_inert_list H; apply: H. Qed.

Lemma fgn_roots fw h s : fgn_inert fw h (Machine.st_accu s) -> fgn_inert fw h (Machine.st_env s) ->
  (forall v, In (Values.SVal v) (Machine.st_sp s) -> fgn_inert fw h v) ->
  forall v, In v (root_vals s) -> fgn_inert fw h v.
Proof.
move=> Ha He Hs v /= [<-|[<-|]] //.
move=> /in_flat_map [it [Hi Hv]]; case: it Hi Hv => [w| |] Hi //= [E|[]]; subst w; exact: Hs Hi.
Qed.

Lemma in_sval_app vs st v : In (Values.SVal v) (map Values.SVal vs ++ st) ->
  base.elem_of v vs \/ In (Values.SVal v) st.
Proof.
rw in_app_iff in_map_iff => -[[w [[<-] Hw]]|H]; last by right.
by left; apply/stdpp.base.list_elem_of_In.
Qed.

Lemma in_sval_frame ra st v : In (Values.SVal v) (ra_frame ra ++ st) -> v = val_unit \/ In (Values.SVal v) st.
Proof.
move=> /= [//|[E|[//|H]]]; last by right.
by left; case: E.
Qed.

Lemma fgn_list_weaken fw h h' l : base.subseteq h h' -> Forall (fgn_inert fw h) l -> Forall (fgn_inert fw h') l.
Proof. by move=> Hs; elim=> [|x l' Hx _ IH]; constructor => //; exact: fgn_inert_weaken Hs Hx. Qed.

Lemma fgn_store_weaken fw m h h' st : base.subseteq h h' -> fgn_store fw m h st -> fgn_store fw m h' st.
Proof.
move=> Hs H l c Hl Hc; have [H1 H2] := H l c Hl Hc; split; first exact: fgn_inert_weaken Hs H1.
by move=> y Hy; apply: fgn_inert_weaken Hs (H2 _ Hy).
Qed.

Section Kinds.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.
Hypothesis (Hpay : pay_inert D).

Lemma live_of_store (R : rside) {na0} m σ s : side_ok ge D G R ->
  Repr.repr_state (rs_acc R) (rs_fw R) m σ s ->
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na0 m (Model.st_heap σ) ->
  (forall v, In v (root_vals s) -> fgn_inert (rs_fw R) (Model.st_heap σ) v) ->
  fgn_store (rs_fw R) m (Model.st_heap σ) (Machine.st_store s) ->
  fgn_live (rs_fw R) (pg_globals (rs_P ge R)) (Model.st_heap σ) s.
Proof.
move=> Hok; exact: (fgn_live_of_store _ _ _ _ (rs_gdp R) (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok)
  (compile_program_tailcall ge (so_const_gd _ _ _ _ Hok) (rs_lam R)) (na := na0)).
Qed.

Lemma vbs_of_wok (R : rside) X h xs ws :
  Forall2 (rrepr R X h) xs ws -> (forall w, base.elem_of w ws -> wok (rs_B ge R) (sn_m X) h w) ->
  forallb (CodeBound.vb (rs_B ge R)) xs.
Proof.
elim=> [|x w xs' ws' Hx _ IH] //= Hw; apply/andP; split.
- exact: wok_wgood (Hw _ (stdpp.base.list_elem_of_here _ _)) _ Hx.
- by apply: IH => w' Hw'; apply: Hw; apply: stdpp.base.list_elem_of_further.
Qed.

(** [ConvL3Reentry.fresh_repr], with the foreign words of the readings:
    the payloads of the fresh variables are inert ([pay_inert]). *)
Lemma fresh_repr_fgn (R : rside) sl X h k ws :
  side_ok ge D G R -> rsnap ge G R sl X h -> fresh_ok D (rs_side ge R) h k ws ->
  exists xs, Forall2 (rrepr R X h) xs ws /\ Forall2 (rs_vrel ge R sl (sn_W X)) (fresh k #|ws|) xs /\
    forall y, base.elem_of y xs -> fgn_inert (rs_fw R) h y.
Proof.
move=> Hok Hs; elim: ws k => [|w ws IH] k /=.
  by move=> _; exists []; split => //; split => // y /list_basics.list.elem_of_nil.
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs [Hvs Hfx]]]].
have Hin := Hpay _ _ _ Hp Hpok.
have [key [Ep Ek]] := so_rel_fw _ _ _ _ Hok _ _ _ Hp; subst p.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; [|split].
- constructor => //.
  have Hnb := rel_accu_not_cell _ _ _ _ _ _ _ _ _ Hs Hb Hba.
  have Hnba := rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hba ltac:(by []).
  apply: Repr.repr_clos Hb _ _ _ Hnb => //.
  constructor => //.
  apply: Repr.RBlock Hba _ _ Hnba; first by vm_compute.
  constructor => //; apply: Repr.RForeign.
  move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
  case: (rs_fw R key) => //= bp [bl [Hbl Ht]]; split; first by exists bl.
  by case: bl Hbl Ht => t fs /= Hbl Ht; exact: rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hbl Ht.
- constructor => //.
  apply: Sim.vr_accu => //; apply: Sim.ar_rel => // kn Ekn; subst key.
  exact: so_const_norel _ _ _ _ Hok _ _ _ Hp.
- move=> y /list_basics.list.elem_of_cons [->|Hy]; last exact: Hfx.
  by move=> k' /= [<-|[]].
Qed.

(** [ConvL3Reentry.branch_arg_repr], with the foreign words of the
    reading. *)
Lemma branch_arg_fgn (R : rside) sl X h k tag ar ha a :
  side_ok ge D G R -> rsnap ge G R sl X h ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  (Z.of_nat tag < 2 ^ 62)%Z ->
  exists warg, stdpp.base.subseteq h ha /\ rrepr R X ha warg a /\
    rs_vrel ge R sl (sn_W X) (branch_arg k tag ar) warg /\ fgn_inert (rs_fw R) ha warg.
Proof.
move=> Hok Hs Hba Htag.
inversion Hba as [Har|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb]; subst.
- have -> : ar = 0 by lia.
  exists (Values.Vint (PrimInt.int_of_nat tag)); split; first by reflexivity.
  split; first by apply: Repr.repr_val_nat; lia.
  split; [exact: Sim.vr_int|exact: fgn_int].
- have Hs0 := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
  have Hnc := Repr.store_inv_fresh _ _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs0) Hb.
  have [xs [Hxs [Hvs Hfx]]] := fresh_repr_fgn _ sl X _ _ _ Hok Hs0 Hfr.
  rw Hlen Nat2Z.id in Hvs.
  have Hsb : stdpp.base.subseteq h0 (base.insert b (Model.Block (Z.of_nat tag) ws) h0).
    by apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
  exists (Values.Vblock (Z.of_nat tag) xs); split; first by transitivity h0.
  split.
    apply: Repr.RBlock; [exact: stdpp.fin_maps.lookup_insert_eq|rw /Model.parray_tag; lia|..].
      by apply: Repr.repr_vals_weaken Hxs; apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
    exact: Hnc.
  split; last by apply/fgn_inert_list => y Hy; exact: fgn_inert_weaken Hsb (Hfx _ Hy).
  have -> : branch_arg k tag ar = Vblock tag (fresh k ar).
    by rw /branch_arg; case: Nat.eqb_spec => //; lia.
  have Hfne : fresh k ar <> [] by case E: (ar) => [|ar'] //=; lia.
  have Ebv : block_val tag xs = Values.Vblock (Z.of_nat tag) xs.
    by rw /block_val; case: Nat.ltb_spec => //; rw /last_non_constant_constructor_tag; lia.
  by rw -Ebv; apply: Sim.vr_block.
- have Hs0 := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
  have Hnc := Repr.store_inv_fresh _ _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs0) Hb.
  have [xs [Hxs [Hvs Hfx]]] := fresh_repr_fgn _ sl X _ _ _ Hok Hs0 Hfr.
  rw Hlen Nat2Z.id in Hvs.
  have Hsb : stdpp.base.subseteq h0
      (base.insert b (Model.Block 245 (Model.WInt (Z.of_nat tag - 245) :: ws)) h0).
    by apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
  exists (Values.Vblock 245 (Values.Vint (PrimInt.int_of_nat (tag - 245)) :: xs)); split.
    by transitivity h0.
  split.
    apply: Repr.RBlock; [exact: stdpp.fin_maps.lookup_insert_eq|rw /Model.parray_tag; lia|..].
      have -> : (Z.of_nat tag - 245 = Z.of_nat (tag - 245))%Z by lia.
      constructor; first by apply: Repr.repr_val_nat; lia.
      by apply: Repr.repr_vals_weaken Hxs; apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
    exact: Hnc.
  split; last first.
    apply/fgn_inert_list => y /list_basics.list.elem_of_cons [->|Hy]; first exact: fgn_int.
    exact: fgn_inert_weaken Hsb (Hfx _ Hy).
  have -> : branch_arg k tag ar = Vblock tag (fresh k ar).
    by rw /branch_arg; case: Nat.eqb_spec => //; lia.
  have Hfne : fresh k ar <> [] by case E: (ar) => [|ar'] //=; lia.
  have Ebv : block_val tag xs = Values.Vblock 245 (Values.Vint (PrimInt.int_of_nat (tag - 245)) :: xs).
    by rw /block_val; case: Nat.ltb_spec => //; rw /last_non_constant_constructor_tag; lia.
  by rw -Ebv; apply: Sim.vr_block.
Qed.

Lemma fgn_switch fw h t t' a b c saved envv :
  fgn_inert fw h (Values.Vblock t [a; b; c; Values.Vblock t' saved; envv]) ->
  fgn_inert fw h envv /\ forall y, base.elem_of y saved -> fgn_inert fw h y.
Proof.
move=> H; split.
  by apply: fgn_block H _; do 4 apply: stdpp.base.list_elem_of_further; apply: stdpp.base.list_elem_of_here.
move=> y; apply: fgn_block; apply: fgn_block H _.
by do 3 apply: stdpp.base.list_elem_of_further; apply: stdpp.base.list_elem_of_here.
Qed.

Lemma rgood_mono (R : rside) na X h h' : stdpp.base.subseteq h h' -> GC.heap_ptrs h' ->
  rgood ge R na X h -> rgood ge R na X h'.
Proof.
move=> Hs Hhp [Hc [Hcb [Hfc [Hfg [Hgd _]]]]]; split; first exact: cells_ok_weaken Hs Hc.
split=> //; split; first exact: fgn_store_weaken Hs Hfc.
split; first exact: fgn_list_weaken Hs Hfg.
split; [exact: SimSwitch.repr_gd_weaken Hs Hgd|exact: Hhp].
Qed.

(** The fresh variables and the argument of a branch point into the heap. *)
Lemma fresh_ok_ptrs (R : rside) h k ws : fresh_ok D (rs_side ge R) h k ws -> GC.ptrs_in h ws.
Proof.
elim: ws k => [|w ws IH] k /=; first by move=> _ w b /list_basics.list.elem_of_nil.
move=> [[b [ba [p [-> [Hb _]]]]] /IH Hws] w' b' /list_basics.list.elem_of_cons [->|Hw].
- by move=> /= [<-]; rw Hb.
- exact: Hws.
Qed.

Lemma branch_arg_ptrs (R : rside) h k tag ar ha a :
  GC.heap_ptrs h -> branch_arg3 D (rs_side ge R) h k tag ar ha a -> GC.heap_ptrs ha.
Proof.
move=> Hh Hba.
inversion Hba as [Har|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb]; subst => //.
all: apply: (AdoptInv.heap_ptrs_insert _ _ _ Hhp Hb).
all: move=> w b' Hw Hwb.
2: case/list_basics.list.elem_of_cons: Hw Hwb => [->|Hw Hwb] //.
all: have [bl0 Hbl0] := fresh_ok_ptrs R _ _ _ Hfr w b' Hw Hwb.
all: exists bl0; exact: stdpp.fin_maps.lookup_weaken Hbl0 (stdpp.fin_maps.insert_subseteq _ _ _ Hb).
Qed.

(** The type of a stuck match ([type_of_switch3]). *)
Lemma type_pre (R : rside) na sl X h zw sw3 acc ci ρ pt brs xacc xz h1 r vt :
  side_ok ge D G R -> pre_ok ge R na ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw ->
  fgn_inert (rs_fw R) h (Values.Vblock Values.atom_switch_tag [xacc; xz]) -> read_switch h zw sw3 -> rsnap ge G R sl X h ->
  rgood ge R na X h -> wok (rs_B ge R) (sn_m X) h zw ->
  eval_sl G sl ρ pt vt -> type_of_switch3 (rs_side ge R) h sw3 h1 r ->
  type_of_switch3_with run3_safe (rs_side ge R) h sw3 h1 r /\ rpost_good ge G R na sl X h1 r vt.
Proof.
move=> Hok Hp Har Hz Hfz Hrs Hs Hg Hwz Hev Ht.
have [Hco [Hcb [Hfc [Hfg [Hgd Hhp]]]]] := Hg.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Hfe Hfsv] := fgn_switch _ _ _ _ _ _ _ _ _
  (fgn_block _ _ _ _ _ Hfz (stdpp.base.list_elem_of_further _ _ _ (stdpp.base.list_elem_of_here _ _))).
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [HBt [_ [_ [Hwe Hws]]]] := read_switch_wok _ _ _ _ _ Hco Hwz Hrs.
set s0 := type_state (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) []
  (sn_sto X).
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (type_st sw3 h) s0.
{ constructor => /=.
  - by [].
  - by rw app_nil_r; apply/Repr.repr_stack_vals.
  - exact: Repr.RInt.
  - exact: He.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hfs : fgn_live (rs_fw R) (pg_globals (rs_P ge R)) h s0.
{ apply: (live_of_store R _ _ _ Hok Hload Hgd) => //.
  apply: fgn_roots => //=; try exact: fgn_int.
  by move=> v /in_sval_app [/Hfsv|[]]. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have [W' [s' [HW [Hgs [Hh [Hv Hsto']]]]]] := type_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G
  (sn_W X) Hcs acc ci ρ pt brs xacc _ _ vt [] (sn_sto X) Har erefl Hev Hsto.
have Hb : CodeBound.binv (rs_B ge R) s0.
{ apply: binv_type_state => //=; first by rw -Etc.
  - exact: vbs_of_wok Hsv Hws.
  - exact: wok_wgood Hwe _ He. }
split; first split => //.
  by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ _ Hload Hb Hgs Hh).
apply: (reentry_post_fgn ge D G R na Hok Hp sl X _ _ _ W' vt h1 r _ _ Hload Hfs Hb Hgs Hh HW Hv
  Hsto' Ht); [exact: Hs|exact: Hg].
Qed.

(** A branch of a stuck match ([apply_switch3] on [branch_arg3]). *)
Lemma branch_pre (R : rside) na sl X h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r w :
  side_ok ge D G R -> pre_ok ge R na ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw ->
  fgn_inert (rs_fw R) h (Values.Vblock Values.atom_switch_tag [xacc; xz]) -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rsnap ge G R sl X h -> rgood ge R na X h -> wok (rs_B ge R) (sn_m X) h zw ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  run_switch_sl G sl ρ brs (branch_arg k tag ar) w ->
  (Z.of_nat tag < 2 ^ 62)%Z ->
  apply_switch3_with run3_safe (rs_side ge R) ha sw3 tc a h1 r /\ rpost_good ge G R na sl X h1 r w.
Proof.
move=> Hok Hp Har Hz Hfz Hrs Hra Hs Hg Hwz Hba Has Hrun Htag.
have [Hco [Hcb [Hfc [Hfg [Hgd Hhp]]]]] := Hg.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape ge _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Hfe Hfsv] := fgn_switch _ _ _ _ _ _ _ _ _
  (fgn_block _ _ _ _ _ Hfz (stdpp.base.list_elem_of_further _ _ _ (stdpp.base.list_elem_of_here _ _))).
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [_ Etc'] := annot_repr _ _ _ _ _ _ _ Hann Hra.
have [warg [Hsub [Harg [Hvarg Hfarg]]]] := branch_arg_fgn R sl X _ _ _ _ _ _ Hok Hs Hba Htag.
have [_ [HBc [_ [Hwe Hws]]]] := read_switch_wok _ _ _ _ _ Hco Hwz Hrs.
have HBa : rs_B ge R (rs_acc R) by exact: po_acc Hp.
have [_ Hwa] := branch_arg_wok (rs_B ge R) D (rs_side ge R) (sn_m X) _ _ _ _ _ _ Hpay HBa Hba.
have Esz := Forall2_length Hsv.
have Hsa := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
have Hhpa := branch_arg_ptrs R _ _ _ _ _ _ Hhp Hba.
have Hga := rgood_mono R na X _ _ Hsub Hhpa Hg.
have Hgda := SimSwitch.repr_gd_weaken _ _ _ _ _ _ Hsub Hgd.
have Hsv' := Repr.repr_vals_weaken Hsub Hsv.
have He' := Repr.repr_val_weaken Hsub He.
have Hfe' := fgn_inert_weaken _ _ _ _ Hsub Hfe.
have Hfsv' : forall y, base.elem_of y saved -> fgn_inert (rs_fw R) ha y.
  by move=> y Hy; apply: fgn_inert_weaken Hsub (Hfsv _ Hy).
have Hfca := fgn_store_weaken _ _ _ _ _ Hsub Hfc.
have Htc : Machine.is_tailrec_switch (value_of_annot an) = Some tc by rw Etc'; exact: tailrec_annot.
have Hcs := rsnap_consts ge G R sl X ha Hsa.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsa.
have Hmain : forall ps, (tc = false -> rs_popstop R (length (s3_stk sw3)) = Some ps) ->
    run3 (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) h1 r ->
    run3_pre (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) /\ rpost_good ge G R na sl X h1 r w.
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
  have Eh : Model.st_heap (branch_st (rs_side ge R) sw3 tc ps a ha) = ha by rw /branch_st; case: (tc).
  have Hfs : fgn_live (rs_fw R) (pg_globals (rs_P ge R)) ha s0.
  { have := live_of_store R (na0 := na) _ _ _ Hok Hload; rw Eh => /(_ Hgda); apply; last by rw /s0 /branch_state; case: (tc).
    rw /s0 /branch_state; case: (tc); apply: fgn_roots => //= v.
    - by move=> /in_sval_app [/Hfsv'|/in_sval_frame [->|[]]] //; exact: fgn_int.
    - by move=> /in_sval_frame [->|/in_sval_app [/Hfsv'|[]]] //; exact: fgn_int. }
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
  split; first by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ _ Hload Hb Hgs Hh); rw Eh.
  apply: (reentry_post_fgn ge D G R na Hok Hp sl X _ _ _ W' w h1 r _ _ Hload _ Hb Hgs Hh HW Hv Hsto' Hr3).
  all: by rw Eh. }
case: Has Hmain => [h1' r' Etrue Hr3|ps h1' r' Efalse Hps Hr3] Hmain.
- move: Hr3; rw -Etrue => Hr3.
  have [H1 H2] := Hmain 0%Z (fun E => ltac:(congruence)) Hr3.
  split => //; apply: as_tail => //; by rw -Etrue.
- move: Hr3; rw -Efalse => Hr3.
  have [H1 H2] := Hmain ps (fun _ => Hps) Hr3.
  split => //; apply: as_pop Hps _ => //; by rw -Efalse.
Qed.

Lemma cofix_type_pre (R : rside) na sl X h cf md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs j ty bd tc
    h1 r :
  side_ok ge D G R -> pre_ok ge R na -> rsnap ge G R sl X h -> rgood ge R na X h ->
  wok (rs_B ge R) (sn_m X) h cf ->
  cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
     nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) ->
  univ_fv ge ρ FVT fvs ->
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cf ->
  fgn_inert (rs_fw R) h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) ->
  read_cofix (rs_side ge R) h cf fs tcs3 cfs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs3 j = Some tc ->
  run3 (rs_side ge R) (fixtype_st tc cf h) h1 r -> ~ SimBack.wrong G sl ρ ty ->
  run3_safe (rs_side ge R) (fixtype_st tc cf h) h1 r /\
  exists vt, eval_sl G sl ρ ty vt /\ rpost_good ge G R na sl X h1 r vt.
Proof.
move=> Hok Hp Hs Hg Hwc Hcc Hmo Hwf HFV Huf Hx Hfx Hrc Hd Htc Hrun Hnw.
have [Hco [Hcb [Hfc [Hfg [Hgd Hhp]]]]] := Hg.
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
have Hfs : fgn_live (rs_fw R) (pg_globals (rs_P ge R)) h s0.
{ apply: (live_of_store R _ _ _ Hok Hload Hgd) => //.
  by apply: fgn_roots => //=; try exact: fgn_int. }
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
  by apply: (reentry_pre ge D G R na (sn_m X) _ _ _ Hok Hp _ _ Hload Hb Hgs Hh).
exists vt; split => //.
apply: (reentry_post_fgn ge D G R na Hok Hp sl X _ _ _ W' vt h1 r _ _ Hload Hfs Hb Hgs Hh HW Hv
  Hsto' Hrun); [exact: Hs|exact: Hg].
Qed.

End Kinds.

(** ** The bodies of a block of cofixpoints *)

Section CofixBody.
Context {cf : checker_flags} (Σ : global_env_ext) {UB : univs_bounded Σ}.
Variables (ge : glob_env) (D : odec).
Context {GG : ge_global ge}.
Hypothesis (Hpay : pay_inert D).
(** [ConvL3Typed.fresh_repr_self], with the foreign words of the
    readings. *)
Lemma fresh_repr_self_fgn (R : rside) sl X h0 k ws l bs bat :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h0 -> fresh_ok D (rs_side ge R) h0 k ws ->
  base.lookup bs h0 = Some (Model.Block Model.Closure_tag [Model.WCode (rs_acc R); Model.WInt 2; Model.WPtr bat]) ->
  base.lookup bat h0 = Some (Model.Block Model.Atom_cofix_tag [Model.WInt 0]) ->
  exists xs, Forall2 (Repr.repr_val (rs_acc R) (rs_fw R) (base.insert l bs (sn_m X)) h0) xs ws /\
    Forall2 (rs_vrel ge R sl (sn_W X)) (fresh k #|ws|) xs /\
    forall y, base.elem_of y xs -> fgn_inert (rs_fw R) h0 y.
Proof.
move=> Hok Hs + Hbs Hbat; elim: ws k => [|w ws IH] k /=.
  by move=> _; exists []; split => //; split => // y /list_basics.list.elem_of_nil.
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs [Hvs Hfx]]]].
have Hin := Hpay _ _ _ Hp Hpok.
have [key [Ep Ek]] := so_rel_fw _ _ _ _ Hok _ _ _ Hp; subst p.
have Hbb : b <> bs.
  by move=> E; subst b; move: Hb; rw Hbs => -[E]; subst ba; rw Hbat in Hba.
have Hbab : ba <> bs by move=> E; subst ba; rw Hbs in Hba.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; [|split].
- constructor => //.
  have Hnb := rel_accu_not_cell _ _ _ _ _ _ _ _ _ Hs Hb Hba.
  have Hnba := rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hba ltac:(by []).
  apply: Repr.repr_clos Hb _ _ _ (not_cell_ins _ _ _ _ Hnb Hbb) => //.
  constructor => //.
  apply: Repr.RBlock Hba _ _ (not_cell_ins _ _ _ _ Hnba Hbab); first by vm_compute.
  constructor => //; apply: Repr.RForeign.
  move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
  case: (rs_fw R key) => //= bp [bl [Hbl Ht]]; split; first by exists bl.
  case: bl Hbl Ht => t fs /= Hbl Ht.
  apply: not_cell_ins (rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hbl Ht) _.
  by move=> E; subst bp; move: Hbl; rw Hbs => -[E _]; apply: Ht.
- constructor => //.
  apply: Sim.vr_accu => //; apply: Sim.ar_rel => // kn Ekn; subst key.
  exact: so_const_norel _ _ _ _ Hok _ _ _ Hp.
- move=> y /list_basics.list.elem_of_cons [->|Hy]; last exact: Hfx.
  by move=> k' /= [<-|[]].
Qed.

Lemma fgn_store_snoc fw m h st b c :
  fgn_store fw m h st -> fgn_cell fw h c -> fgn_store fw (base.insert (length st) b m) h (st ++ [c]).
Proof.
move=> Hs Hc l c' Hl Hn.
case: (Nat.eq_dec l (length st)) => [E|Ne].
- by subst l; move: Hn; rw nth_error_app2 // Nat.sub_diag => -[<-].
- have Hlt : l < length st.
    by have := nth_error_Some_length Hn; rw length_app /=; lia.
  move: Hn; rw nth_error_app1 // => Hn; apply: Hs _ _ _ Hn.
  have E : base.lookup l (base.insert (length st) b m) = base.lookup l m.
    by apply: stdpp.fin_maps.lookup_insert_ne; congruence.
  by rw -E.
Qed.

(** The body [j] of a block of cofixpoints that [mk_cofix_body3] runs
    ([ConvL3Typed.cofix_body_run]). *)
Lemma cofix_body_pre (R : rside) na sl X h cw md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs k j ty bd
    lbj h1 r :
  side_ok ge D (ccode Σ) R -> pre_ok ge R na -> rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h ->
  wok (rs_B ge R) (sn_m X) h cw ->
  cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
     nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) ->
  univ_fv ge ρ FVT fvs ->
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cw ->
  fgn_inert (rs_fw R) h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) ->
  read_cofix (rs_side ge R) h cw fs tcs3 cfs ->
  nth_error defs j = Some (ty, bd) -> nth_error lbls j = Some lbj ->
  mk_cofix_body3 D (rs_side ge R) h k fs #|defs| (prog_lpos ge (rs_lam R) lbj) h1 r ->
  (forall b, decompose_Llam bd = ([], b) ->
     ~ SimBack.wrong (ccode Σ) sl (List.rev (fresh k #|defs|) ++ ρ) b) ->
  mk_cofix_body3_with run3_safe D (rs_side ge R) h k fs #|defs| (prog_lpos ge (rs_lam R) lbj) h1 r /\
  exists vb, cofix_body_ok Σ (List.rev (fresh k #|defs|) ++ ρ) (ty, bd) vb /\
    rpost_good ge (ccode Σ) R na sl X h1 r vb.
Proof.
move=> Hok Hp Hs [Hco [Hcb [Hfc [Hfg [Hgd _]]]]] Hwc Hcc Hmo Hwf HFV Huf Hx Hfx Hrc Hd Hl Hmcb Hnw.
have [_ [b [ws [Ecw [Efs Hws]]]]] := read_cofix_types ge R X h cw #|defs| l0 fvs tcs lb fs tcs3 cfs Hx Hrc.
have [Hwfs _] := read_cofix_wok _ _ _ _ _ _ _ _ Hco Hwc Hrc.
subst fs.
case: Hmcb => h0 rels be bat bs h1' r' Hsub Hhp Hbe Hbat Hbs Hne Hfr Hlr Hbe0 Hbat0 Hbs0 Hrun.
set n := #|defs| in Hlr Hbe0 Hws *.
set lpos := prog_lpos ge (rs_lam R) in Hx Hbe0 Hws *.
set σ := sn_sto X.
set m := sn_m X.
have Hsi : Repr.store_inv (rs_acc R) (rs_fw R) m h σ := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
set hA := base.delete bs h0.
have HsubA : base.subseteq h hA.
  apply/stdpp.fin_maps.map_subseteq_spec => b' x Hb'.
  rw /hA stdpp.fin_maps.lookup_delete_ne; first exact: stdpp.fin_maps.lookup_weaken Hb' Hsub.
  by move=> E; subst b'; rw Hbs in Hb'.
have Hbat_bs : bat <> bs by move=> E; subst bat; rw Hbs0 in Hbat0.
have HsiA := Repr.store_inv_weaken _ _ _ _ _ _ HsubA Hsi.
have Hatom : Repr.repr_val (rs_acc R) (rs_fw R) m hA
    (Values.Vblock Values.atom_cofix_tag [val_unit]) (Model.WPtr bat).
{ apply: (Repr.RBlock _ _ _ _ _ _ _ [Model.WInt 0]).
  - by rw /hA stdpp.fin_maps.lookup_delete_ne; [exact: Hbat0|congruence].
  - by vm_compute.
  - by constructor; [exact: Repr.RInt|constructor].
  - exact: Repr.store_inv_fresh _ _ _ _ _ _ Hsi Hbat. }
have [Hsi0 [Hext Hmm]] := Repr.store_inv_alloc_cell (rs_acc R) (rs_fw R) m hA σ bs
  (Values.Vblock Values.atom_cofix_tag [val_unit]) [] (Model.WPtr bat) [] HsiA
  (stdpp.fin_maps.lookup_delete_eq _ _) Hatom (Forall2_nil _).
have Eh0 : base.insert bs (Model.Block Model.Closure_tag
    [Model.WCode (rs_acc R); Model.WInt Values.closure_info; Model.WPtr bat]) hA = h0.
  exact: stdpp.fin_maps.insert_delete_id Hbs0.
rw Eh0 in Hsi0 Hext.
set m0 := base.insert (length σ) bs m in Hsi0 Hext Hmm.
have Hext0 : forall v w, rrepr R X h v w -> Repr.repr_val (rs_acc R) (rs_fw R) m0 h0 v w.
  by move=> v w H; apply: Hext; exact: Repr.repr_val_weaken HsubA H.
have [xs [Hxs [Hvs Hfxs]]] := fresh_repr_self_fgn R sl X h0 k rels (length σ) bs bat Hok
  (rsnap_weaken ge (ccode Σ) _ _ _ _ _ Hsub Hs) Hfr Hbs0 Hbat0.
rw Hlr in Hvs.
have [ws1 [ws2 [Hws1 [Hws2 Ews]]]] := Forall2_app_inv_l _ _ Hws; subst ws.
have Hl1 : #|ws1| = n by rw -(Forall2_length Hws1) length_map length_seq.
have Hws2' : Forall2 (Repr.repr_val (rs_acc R) (rs_fw R) m0 h0) (fvs ++ [Values.Vcodes tcs]) ws2.
  by elim: Hws2 => [|v w vs ws' Hvw _ IH]; constructor => //; exact: Hext0.
have Ebe : base.lookup be h0 = Some (Model.Block Model.Closure_tag
    (Model.WCode (lpos lbj) :: Model.WInt Values.closure_info :: rels ++ ws2)).
  by rw Hbe0 -Hl1 /= !List.skipn_cons List.skipn_app Nat.sub_diag List.skipn_all /=.
have Hclos : Repr.repr_val (rs_acc R) (rs_fw R) m0 h0
    (Values.Vclos (Values.Cpos (lpos lbj)) Values.closure_info (xs ++ fvs ++ [Values.Vcodes tcs]))
    (Model.WPtr be).
{ apply: (Repr.repr_clos _ _ _ _ _ _ _ _ _ (rels ++ ws2) Ebe) => //.
  - exact: (@Forall2_app _ _ _ xs (fvs ++ [Values.Vcodes tcs]) rels ws2 Hxs Hws2').
  - exact: not_cell_ins _ _ _ _ (Repr.store_inv_fresh _ _ _ _ _ _ Hsi Hbe) Hne. }
set s0 := cofix_body_state lpos (rs_stop R) lbj xs fvs tcs [] σ.
set σ0 := apply_st (rs_side ge R) (lpos lbj) (Model.WPtr be) [Model.WPtr bs] h0.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) m0 σ0 s0.
{ constructor => /=.
  - by [].
  - constructor.
    + by apply: Repr.RRef; rw /m0 stdpp.fin_maps.lookup_insert_eq.
    + by rw ?app_nil_r; repeat constructor.
  - exact: Hclos.
  - exact: Hclos.
  - by [].
  - exact: Hsi0. }
have Hgd0 : SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na m0 h0.
  apply: (SimSwitch.repr_gd_ext _ _ _ _ _ _ _ (fun v w _ H => Hext v w H)).
  exact: SimSwitch.repr_gd_weaken _ _ _ _ _ _ HsubA Hgd.
have Hcs := rsnap_consts ge (ccode Σ) R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have Hacc := cofix_body_back_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge (rs_prog ge R)
  (pg_globals (rs_P ge R)) lpos (rs_ak R) sl (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls tcs FVT fvs j ty bd
  lbj xs (rs_stop R) [] σ Hcc Hmo Hwf HFV Huf Hd Hl Hvs Hnw (so_stop _ _ _ _ Hok) Hsto.
have [σ1 [Hrun3 [Hfin Eh]]] := Hrun.
have [s' [Hstar Hfinal]] := run_final ge D (ccode Σ) R (mk_snap (sn_W X) σ m0) _ _ _ _ Hok Hload
  (repr_gd_n_0 _ _ _ _ _ _ _ Hgd0) Hrun3 Hfin Hacc.
have [vb [Hcbs Hcbo]] : exists vb,
    cofix_body_sl (ccode Σ) sl (List.rev (fresh k n) ++ ρ) (ty, bd) vb /\
    cofix_body_ok Σ (List.rev (fresh k n) ++ ρ) (ty, bd) vb.
{ case Eb: (decompose_Llam bd) => [[|id ids] b0].
  - have [v Hv] := cofix_body_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) lpos (rs_ak R) sl
      (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls tcs FVT fvs j ty bd b0 lbj xs (rs_stop R) [] σ s' Hcc
      Hmo Hwf HFV Huf Hd Hl Eb Hvs (Hnw _ Eb) Hsto Hstar Hfinal.
    exists v; split; first exact: cbs_val Eb Hv.
    exact: cbo_val Eb ((eval_sl_ok (ccode Σ) sl).1 _ _ _ Hv).
  - by eexists; split; [apply: cbs_fun Eb _|apply: cbo_fun Eb _]. }
have [W' [sf [HW [Hgs [Hh [Hv Hsto']]]]]] := cofix_body_reentry_gs (UB := ccode_univs_bounded Σ UB) (GG := GG)
  ge (rs_prog ge R) (pg_globals (rs_P ge R)) lpos (rs_ak R) sl (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls
  tcs FVT fvs j ty bd lbj xs vb (rs_stop R) [] σ Hcc Hmo Hwf HFV Huf Hd Hl Hvs Hcbs (so_stop _ _ _ _ Hok)
  Hsto.
(* the boundaries of the start state *)
have HBa : rs_B ge R (rs_acc R) by exact: po_acc Hp.
have Hwfs' : forall w, base.elem_of w ws2 -> wok (rs_B ge R) (sn_m X) h w.
  move=> w Hw; apply: Hwfs; do 2 apply: stdpp.base.list_elem_of_further.
  by apply/list_basics.list.elem_of_app; right.
have Hvf : forallb (CodeBound.vb (rs_B ge R)) (fvs ++ [Values.Vcodes tcs]) := vbs_of_wok ge R X h _ _ Hws2 Hwfs'.
move: Hvf; rw forallb_app => /andP [Hvf /= /andP [Htcs _]].
have Hvr := vbs_of_wok_gen (rs_B ge R) (rs_acc R) (rs_fw R) m0 h0 xs rels Hxs
  (fresh_wok (rs_B ge R) D (rs_side ge R) m0 h0 h0 k rels Hpay HBa ltac:(reflexivity) Hfr).
have Hb : CodeBound.binv (rs_B ge R) s0.
{ apply: binv_cofix_body_state => //.
  all: try exact: (po_stop _ _ _ Hp).
  all: apply: (pre_entry ge R na Hp); last by apply/in_app_iff; left; exact: label_starts_lpos.
  all: by rw /rs_Bc /CodeBound.with_frags Static.bset_lpos. }
have Hfcl : fgn_inert (rs_fw R) h0
    (Values.Vclos (Values.Cpos (lpos lbj)) Values.closure_info (xs ++ fvs ++ [Values.Vcodes tcs])).
{ apply/fgn_inert_list => y /list_basics.list.elem_of_app [/Hfxs //|/list_basics.list.elem_of_app [Hy|]].
  - apply: fgn_inert_weaken Hsub _; apply: fgn_clos Hfx _.
    by apply/list_basics.list.elem_of_app; right; apply/list_basics.list.elem_of_app; left.
  - by move=> /list_basics.list.elem_of_cons [->|/list_basics.list.elem_of_nil]. }
have Hfs : fgn_live (rs_fw R) (pg_globals (rs_P ge R)) h0 s0.
{ apply: (live_of_store ge D (ccode Σ) R _ _ _ Hok Hload Hgd0).
  - apply: fgn_roots => //= v.
    by move=> [[<-]|[//|[[<-]|[//|[]]]]] ? [].
  - apply: fgn_store_snoc; first exact: fgn_store_weaken Hsub Hfc.
    by split => /=; [move=> ? []|move=> y /list_basics.list.elem_of_nil]. }
have Hrun_safe : run3_safe (rs_side ge R) σ0 h1' r'.
  split => //; apply: (reentry_pre ge D (ccode Σ) R na m0 _ _ _ Hok Hp _ _ Hload Hb Hgs Hh);
    first [exact: Hgd0|exact: Hhp].
split; first exact: (mcb _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsub Hhp Hbe Hbat Hbs Hne Hfr Hlr Hbe0 Hbat0 Hbs0 Hrun_safe).
exists vb; split => //.
apply: (reentry_post_fgn_m ge D (ccode Σ) R na Hok Hp sl (sn_W X) m0 _ _ _ W' vb h1' r'
  (si_consts _ _ _ _ _ _ _ _ _ _ Hs) _ _ _ Hload _ Hb Hgs Hh HW Hv Hsto' Hrun) => //.
exact: fgn_list_weaken Hsub Hfg.
Qed.

End CofixBody.

(** ** One side of [ccofix3] *)

Section CofixSide.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge gem : glob_env) (D : odec).
Context {GG : ge_global ge} {GGm : ge_global gem}.
Hypothesis (Hgem : const_gd_ok gem).
Hypothesis (Hpay : pay_inert D).

#[local] Abbreviation TCm := (fun ρ t v => eval_ok (ccode Σ) ρ t v /\ machine_cofixtype gem Σ ρ t v).
#[local] Abbreviation CBm := (fun ρ d v => cofix_body_ok Σ ρ d v /\ machine_cofix_body gem Σ ρ d v).

(** [ConvL3Typed.cofix_cf_reads], with the foreign words of the closure
    inert. *)
Definition cofix_cf_reads_fgn (R : rside) sl X h (cw : Model.word) ρ defs i : Prop :=
  exists md lbls tcs FVT fvs l0 lb,
    cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT /\
    mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
       nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) /\
    univ_fv ge ρ FVT fvs /\
    (forall j, j < #|defs| -> nth_error (sn_W X) (l0 + j) = Some (Vcofix ρ defs j [])) /\
    nth_error lbls i = Some lb /\
    rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cw /\
    cofix_block (prog_lpos ge (rs_lam R)) (sn_sto X) #|defs| l0 fvs tcs lbls /\
    fgn_inert (rs_fw R) h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb).

(** [ConvL3Typed.cofix_side] with [run3_safe]: the runs of the types and
    of the bodies satisfy [run3_pre], and their results are good. *)
Lemma cofix_side_pre (R : rside) na sl X h cw ρ defs i1 args k fs tcs3 cfs i tys bds :
  side_ok ge D (ccode Σ) R -> pre_ok ge R na -> rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h ->
  wok (rs_B ge R) (sn_m X) h cw ->
  cofix_cf_reads_fgn R sl X h cw ρ defs i1 -> cofix_typed Σ sl k ρ defs i1 args ->
  read_cofix (rs_side ge R) h cw fs tcs3 cfs -> current_cofix3 cw cfs i ->
  Forall2 (fun tc hr => run3 (rs_side ge R) (fixtype_st tc cw h) hr.1 hr.2) tcs3 tys ->
  Forall2 (fun cfj hr => exists c, code_of h cfj = Some c /\
             mk_cofix_body3 D (rs_side ge R) h k fs (length tcs3) c hr.1 hr.2) cfs bds ->
  length tcs3 = #|defs| /\ i = i1 /\
  Forall2 (fun tc hr => run3_safe (rs_side ge R) (fixtype_st tc cw h) hr.1 hr.2) tcs3 tys /\
  Forall2 (fun cfj hr => exists c, code_of h cfj = Some c /\
             mk_cofix_body3_with run3_safe D (rs_side ge R) h k fs (length tcs3) c hr.1 hr.2) cfs bds /\
  (exists vts, Forall2 (fun d vt => TCm ρ d.1 vt) defs vts /\
     Forall2 (fun hr vt => exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\ rreads_fgn ge R sl X' hr.1 hr.2 vt /\
                vready Σ sl k vt /\ rgood ge R na X' hr.1 /\ wok (rs_B ge R) (sn_m X') hr.1 hr.2) tys vts) /\
  (exists vbs, Forall2 (CBm (List.rev (fresh k #|defs|) ++ ρ)) defs vbs /\
     Forall2 (fun hr vb => exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\ rreads_fgn ge R sl X' hr.1 hr.2 vb /\
                vready Σ sl (k + #|defs|) vb /\ rgood ge R na X' hr.1 /\ wok (rs_B ge R) (sn_m X') hr.1 hr.2)
       bds vbs).
Proof.
move=> Hok Hp Hs Hg Hwc [md [lbls [tcs [FVT [fvs [l0 [lb [Hcc [Hmo [Hwf [HFV [Huf [_ [Hlb [Hx [Hblk Hfx]]]]]]]]]]]]]]]]
  Hct Hrc Hcur Hty Hbd.
have [Htcs [b [ws [Ecw [Efs Hws]]]]] := read_cofix_types ge R X h cw #|defs| l0 fvs tcs lb fs tcs3 cfs
  Hx Hrc.
have [Hlt _] := Hblk.
have Hll : #|lbls| = #|defs| by case: Hcc.
have Hl3 : length tcs3 = #|defs| by rw -(Forall2_length Htcs).
have Hlc : length cfs = length tcs3 by case: Hrc.
have Ei := current_cofix_index Σ ge R sl X h cw fs tcs3 cfs #|defs| l0 fvs tcs lbls ws i i1 lb Hs Hrc Efs Hws
  Hblk Hll Hlb Hcur ltac:(by rw Hlc).
have Htype : forall j ty bd tc hr, nth_error defs j = Some (ty, bd) -> nth_error tcs3 j = Some tc ->
    run3 (rs_side ge R) (fixtype_st tc cw h) hr.1 hr.2 ->
    run3_safe (rs_side ge R) (fixtype_st tc cw h) hr.1 hr.2 /\
    exists vt, TCm ρ ty vt /\ exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\
      rreads_fgn ge R sl X' hr.1 hr.2 vt /\ vready Σ sl k vt /\ rgood ge R na X' hr.1 /\
      wok (rs_B ge R) (sn_m X') hr.1 hr.2.
{ move=> j ty bd tc hr Ed Etc Hrun.
  have [Hnw Hvr] := cofix_type_reentry Σ wfΣ Hmk HPT sl k ρ defs i1 args j ty bd Hct Ed.
  have [Hsafe [vt [Hev [X' [_ [Hs' [Hrd [Hg' Hw']]]]]]]] := cofix_type_pre (UB := ccode_univs_bounded Σ UB)
    (GG := GG) ge D (ccode Σ) R na sl X h cw md ρ defs i1 lbls tcs FVT fvs l0 lb fs tcs3 cfs j ty bd tc
    hr.1 hr.2 Hok Hp Hs Hg Hwc Hcc Hmo Hwf HFV Huf Hx Hfx Hrc Ed Etc Hrun Hnw.
  have Hev' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev.
  split => //; exists vt; split.
    by split => //; apply: (machine_cofixtype_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  by exists X'; do 2 (split => //); split; [exact: Hvr|split]. }
have Hbody : forall j ty bd cfj hr, nth_error defs j = Some (ty, bd) -> nth_error cfs j = Some cfj ->
    (exists c, code_of h cfj = Some c /\ mk_cofix_body3 D (rs_side ge R) h k fs (length tcs3) c hr.1 hr.2) ->
    (exists c, code_of h cfj = Some c /\
       mk_cofix_body3_with run3_safe D (rs_side ge R) h k fs (length tcs3) c hr.1 hr.2) /\
    exists vb, CBm (List.rev (fresh k #|defs|) ++ ρ) (ty, bd) vb /\ exists X', rsnap ge (ccode Σ) R sl X' hr.1 /\
      rreads_fgn ge R sl X' hr.1 hr.2 vb /\ vready Σ sl (k + #|defs|) vb /\ rgood ge R na X' hr.1 /\
      wok (rs_B ge R) (sn_m X') hr.1 hr.2.
{ move=> j ty bd cfj hr Ed Ecfj [c [Hc Hmcb]].
  have Hj : j < #|defs| by apply: nth_error_Some_length Ed.
  have [lbj [Hlbj Hxj]] := cofix_cfs_reads Σ ge R sl X h cw fs tcs3 cfs #|defs| l0 fvs tcs lbls _ _ ws j cfj
    Hs Hrc Efs Hws Hblk Hll ltac:(by rw -StdppLists.nth_error_lookup) Hj.
  have Ec := code_of_clos _ _ _ _ _ _ _ _ Hxj Hc; subst c.
  rw Hl3 in Hmcb *.
  have [Hnw Hready] := cofix_body_reentry Σ wfΣ Hmk HPT sl k ρ defs i1 args j ty bd Hct Ed.
  have [Hsafe [vb [Hcbo [X' [_ [Hs' [Hrd [Hg' Hw']]]]]]]] := cofix_body_pre Σ (UB := UB) ge D (GG := GG) Hpay
    R na sl X h cw md ρ defs i1 lbls tcs FVT fvs l0 lb fs tcs3 cfs k j ty bd lbj hr.1 hr.2 Hok Hp Hs Hg Hwc Hcc
    Hmo Hwf HFV Huf Hx Hfx Hrc Ed Hlbj Hmcb Hnw.
  split; first by exists (prog_lpos ge (rs_lam R) lbj).
  exists vb; split.
    by split => //; apply: (machine_cofix_body_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  by exists X'; do 2 (split => //); split; [exact: Hready|split]. }
split => //; split => //; split; [|split; [|split]].
- apply: Forall2_of_nth; first exact: Forall2_length Hty.
  move=> j tc hr Etc Ehr.
  have Hj : j < #|defs| by rw -Hl3; apply: nth_error_Some_length Etc.
  case Ed: (nth_error defs j) => [[ty bd]|]; last by move: Ed => /nth_error_None; lia.
  have [tc' [Etc' Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  rw Etc in Etc'; case: Etc' => E; subst tc'.
  exact: (Htype _ _ _ _ _ Ed Etc Hrun).1.
- apply: Forall2_of_nth; first exact: Forall2_length Hbd.
  move=> j cfj hr Ecfj Ehr.
  have Hj : j < #|defs| by rw -Hl3 -Hlc; apply: nth_error_Some_length Ecfj.
  case Ed: (nth_error defs j) => [[ty bd]|]; last by move: Ed => /nth_error_None; lia.
  have [cfj' [Ecfj' Hb]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hbd.
  rw Ecfj in Ecfj'; case: Ecfj' => E; subst cfj'.
  exact: (Hbody _ _ _ _ _ Ed Ecfj Hb).1.
- apply: Forall2_build2; first by rw -(Forall2_length Hty).
  move=> j [ty bd] hr Ed Ehr.
  have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  exact: (Htype _ _ _ _ _ Ed Etc Hrun).2.
- apply: Forall2_build2; first by rw -(Forall2_length Hbd) Hlc.
  move=> j [ty bd] hr Ed Ehr.
  have [cfj [Ecfj Hb]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hbd.
  exact: (Hbody _ _ _ _ _ Ed Ecfj Hb).2.
Qed.

End CofixSide.

End PrimTable.
