(** * The re-entries of the L3 conversion test, read as L1 runs

    The L3 states the model of Refine/ConvL3.v builds from words
    ([apply_st], [type_st], [branch_st], with fresh variables
    [rel_accu] and branch arguments [branch_arg3]) represent the L2 states
    of Main/Reentry.v ([apply_state], [type_state], [branch_state]) built
    from the L2 values the words represent ([Repr.repr_state]: the
    hypothesis [Hload] of the re-entry lemmas). So a run of the C loop
    from them returns a word that reads as the L1 result of the
    re-entry, when that L1 run exists ([apply_reentry_l3],
    [type_reentry_l3], [branch_reentry_l3]); the final heap still loads
    the global data. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require SimEmit.
From VMC.Refine Require SimFull SimSwitch.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read.
From VMC.Lambda Require Import Syntax Eval Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** [apply_switch] without the [popstop] fragment of a tail switch

    [ReentrySwitch.branch_reentry] assumes [popstop_at] for every switch,
    but its proof uses it only for a switch not in tail position: the
    re-entry of a tail switch pushes [stop], and vm.ml need not have a
    [popstop_code #|sw_stk|] fragment (the L3 model, [apply_switch3],
    asks for one only when [tc = false]). [branch_reentry_gen] is
    [branch_reentry] with that hypothesis restricted to [tc = false]; its
    proof is the one of [branch_reentry]. *)

Module BranchGen.
Import VMC.Machine.Opcodes VMC.Machine.Values VMC.Machine.Machine VMC.Compile.SimEmit.

Section Gen.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).

#[local] Abbreviation vrel := (vrel ge c gd lpos ak noslot).
#[local] Abbreviation arel := (arel ge c gd lpos ak noslot).
#[local] Abbreviation env_rel := (env_rel ge c gd lpos ak noslot).
#[local] Abbreviation rec_rel := (rec_rel ge c gd lpos ak noslot).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation matchk := (matchk ge c gd lpos).
#[local] Abbreviation star := (star c gd).

Theorem branch_reentry_gen acc ci ρ pt brs wacc z sw tc stop popstop a v warg rest :
  arel (L.Aswitch acc ci ρ pt brs) (Vblock atom_switch_tag [wacc; z]) ->
  vswitch_of z = Some sw -> is_tailrec_switch (sw_annot sw) = Some tc ->
  stop_at c stop -> (tc = false -> popstop_at c #|sw_stk sw| (popstop #|sw_stk sw|)) ->
  run_switch_ok ρ brs a v -> vrel a warg ->
  exists s', star (branch_state stop popstop sw tc warg rest) s' /\
    step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
Proof.
move=> Har Hz Htc Hstop Hps Hrun Ha.
have [typ [p [r [sz [FV [lc [lb [rest' [_ [Ecp [Hst [Hrec [Hfv [Hpl [Hlc [Hlb [Hsz Hsc]]]]]]]]]]]]]]]]] :=
  arel_switch ge c gd lpos ak _ _ _ _ _ _ _ _ Har Hz.
have [sc [an [branch [szb [Hwf [Hcenv [Hj [Ean [Hmode [_ [Hcb [Hbb _]]]]]]]]]]]] := Hsc.
move: Hwf => /andP [/andP [/andP [/andP [/andP [_ /Z.ltb_lt Hnc] /Nat.ltb_lt Hnb] Hwcb] Hwnb] _].
rw /last_non_constant_constructor_tag in Hnb.
have Etc : tc = tailcall an by move: Htc; rw Ean tailrec_annot => -[<-].
have [Hd [Htcs [Htbs _]]] := decode_switch ge c gd lpos lc lb _ _ ltac:(rw Hlb; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed ge c gd lpos _ _ _ _ Hpl).
(* the registers the branch starts with, and where it ends *)
set saved := sw_stk sw.
have Henv0 := env_rel_saved ge c gd lpos ak _ _ _ _ _ (sw_env sw) rest warg 0 Hcenv Hsz Hj Hst Hrec Hfv.
have [Rb [Es0 [Hrb [Hxb [Ecb [Heb [Hbr Hend]]]]]]] : exists Rb,
    branch_state stop popstop sw tc warg rest = at_pc (sw_code sw) Rb /\
    r_accu Rb = warg /\ r_extra Rb = 0 /\ cenv_ok r szb 0 /\ env_rel ρ r szb FV Rb /\
    (branch = Kreturn sz \/ branch = Kjump) /\
    forall v s R L ct, r_sp R = L ++ r_sp Rb -> r_extra R = 0 ->
      Post ge c gd lpos ak noslot (add_pop #|L| (branch :: ct)) v s R ->
      exists s', star s s' /\ step_rel c gd s' (Halt s') /\ vrel v (st_accu s').
{ case: Hmode => [[Ht [-> ->]]|[Ht [-> ->]]]; rw Ht in Etc; subst tc.
  - exists (mkRegs (map SVal saved ++ ra_frame stop ++ rest) warg (sw_env sw) 0).
    split => //; do 2 (split => //); split => //.
    split; first exact: (env_rel_saved ge c gd lpos ak _ _ _ _ _ _ _ _ _ Hcenv Hsz Hj Hst Hrec Hfv).
    split; first by left.
    move=> v0 s0 R L ct E1 E2; rw -Hsz; apply: (branch_end_tail ge c gd lpos ak) E2 Hstop.
    exact: E1.
  - exists (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0).
    split => //; do 2 (split => //).
    split; first exact: (cenv_ok_le lpos ak noslot _ _ _ _ (Nat.le_0_l _) (cenv_ok_push lpos ak noslot _ _ _ 3 Hcenv)).
    split.
      exact: (env_rel_push ge c gd lpos ak noslot _ _ _ _ (mkRegs (map SVal saved ++ rest) warg (sw_env sw) 0)
        (mkRegs (ra_frame (popstop #|saved|) ++ map SVal saved ++ rest) warg (sw_env sw) 0)
        (ra_frame (popstop #|saved|)) _ Hcenv erefl erefl Henv0).
    split; first by right.
    move=> v0 s0 R L ct E1 E2; apply: (branch_end_jump ge c gd lpos ak) E2 (Hps erefl).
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
    have -> : Rb = mkRegs (r_sp Rb) (Vint (Z.of_nat tag)) (r_env Rb) (r_extra Rb).
      by case: (Rb) Hrb Ew => ? ? ? ? /= -> ->.
    have -> : lpos l = (p + 2 + (lpos l - (p + 2)))%Z by lia.
    rw /at_pc /=.
    apply: SR_switch_int Hd _ (Htcs _ _ Hl); lia.
  have Hm2 : matchk aux (at_pc (Cpos (lpos l)) Rb) Rb.
    by apply: (branch_at ge c gd lpos (Kswitch lc lb :: A) l X aux p Rb _ HX); rw /= -HA.
  have Hwb : wf_lam #|ρ| b by move: Hwcb => /forallb_forall; apply; apply: nth_error_In Hb.
  have := (proj1 (sim ge c gd lpos ak)) _ _ _ Hev r szb (branch :: ct) aux st1 st2 FV 0 _ Rb
    Hwb Hcomp Ok1 Hpre Hfuns Ecb Hm2 Heb ltac:(rw Hnp; lia) (Htr ct).
  rw -(Ha0 ct) => HP.
  have [s' [Hs' Hh]] := Hend _ _ _ [] ct erefl Hxb HP.
  by exists s'; split => //; exact: star_trans Hjump Hs'.
- (* a block *)
  have [ws [Ht [Hf Ew]]] : exists ws, tag < last_non_constant_constructor_tag /\
      Forall2 vrel vs ws /\ warg = Vblock (Z.of_nat tag) ws by inversion Ha; eexists; eauto.
  rw /last_non_constant_constructor_tag in Ht.
  have [l [A [ct [st1 [aux [st2 [Hl [Ok1 [[Hpre Hfuns] [Hcomp HA]]]]]]]]]] := Hbb _ _ _ Hb.
  have Htag : S (tag - 1) = tag by lia.
  have Htlt := nth_error_Some_length Hb.
  rw Htag in Hl.
  have Hjump : star (at_pc (Cpos p) Rb) (at_pc (Cpos (lpos l)) Rb).
    apply: star_one.
    have -> : Rb = mkRegs (r_sp Rb) (Vblock (Z.of_nat tag) ws) (r_env Rb) (r_extra Rb).
      by case: (Rb) Hrb Ew => ? ? ? ? /= -> ->.
    have Hbi : block_index (Z.of_nat tag) = Z.of_nat tag.
      by rw /block_index /closure_tag; case: Z.eqb_spec => //; lia.
    have -> : lpos l = (p + 2 + (lpos l - (p + 2)))%Z by lia.
    rw /at_pc /=.
    apply: SR_switch_block Hd _ _; first by rw Hbi Hlb; lia.
    by rw Hbi -(Htbs _ _ Hl) Nat2Z.inj_add Z.add_assoc.
  have Hpll : placed (lpos l) (emit_code (Klabel l :: Kpushfields #|ids| :: aux)).
    by apply: (placed_label ge c gd lpos (Kswitch lc lb :: A) _ _ p); rw /= -HA.
  have [? [_ [_ Hm2]]] := matchk_label ge c gd lpos _ _ _ _ (matchk_at ge c gd lpos _ _ Rb Hpll).
  have Hlen : #|ids| = #|ws| by rw Hids (Forall2_length Hf).
  have [s3 [Hs3 Hm3]] := matchk_pushfields ge c gd lpos _ _ _ _ ws Hm2
    ltac:(by rw Hrb Ew Hlen (fields_from_all lpos ak noslot)).
  have Hwb : wf_lam #|List.rev vs ++ ρ| b.
    rw length_app List.length_rev -Hids.
    by move: Hwnb => /forallb_forall /(_ _ (nth_error_In _ _ Hb)).
  have Henv' := env_rel_param ge c gd lpos ak noslot _ _ _ _ Rb (set_sp Rb (map SVal ws ++ r_sp Rb)) _ _
    Ecb Heb Hf erefl erefl.
  rw -Hids in Henv'.
  have Htr' : forall k, tail_ret (add_pop #|ids| (branch :: ct)) = Some k -> k = szb + #|ids|.
    move=> k; rw tail_ret_add_pop; case E: (tail_ret (branch :: ct)) => [k'|] //= [<-].
    by rw (Htr _ _ E); lia.
  have Hnp' : npops (add_pop #|ids| (branch :: ct)) <= szb + #|ids|.
    by case: Hbr => -> /=; [lia|case: (_ =? 0) => /=; lia].
  have := (proj1 (sim ge c gd lpos ak)) _ _ _ Hev (push_param #|ids| szb r) (szb + #|ids|) _ aux
    st1 st2 FV 0 _ _ Hwb Hcomp Ok1 Hpre Hfuns (cenv_ok_param lpos ak noslot _ _ _ Ecb) Hm3
    Henv' Hnp' Htr'.
  rw Hlen -(length_map SVal ws) => HP.
  have [s' [Hs' Hh]] := Hend _ _ (set_sp Rb (map SVal ws ++ r_sp Rb)) (map SVal ws) ct erefl Hxb HP.
  by exists s'; split => //; apply: star_trans Hjump (star_trans _ _ _ _ _ Hs3 Hs').
Qed.


End Gen.
End BranchGen.

Section Reentry.
Variables (ge : glob_env) (D : odec).

(** ** The global data *)

Lemma rgd_weaken (R : rside) h h' : stdpp.base.subseteq h h' -> rgd ge R h -> rgd ge R h'.
Proof. exact: SimSwitch.repr_gd_weaken. Qed.

Lemma rgd_rtc (R : rside) σ0 σ1 :
  rgd ge R (Model.st_heap σ0) ->
  relations.rtc (Model.vm_step_full (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
  rgd ge R (Model.st_heap σ1).
Proof.
move=> + H; elim: H => [σ //|σa σb σc Hab _ IH] Hgd.
exact: IH (SimFull.repr_gd_vm_step_full _ _ _ _ _ _ _ Hgd Hab).
Qed.

(** ** Fresh variables *)

(** The fresh variable of level [n] whose payload is the foreign word of
    [key]: the L2 accumulator [accu_of (atom_id key) []]. *)
Lemma fresh_repr (R : rside) h k ws :
  side_ok ge D R -> fresh_ok D (rs_side ge R) h k ws ->
  exists xs, Forall2 (rrepr R h) xs ws /\ Forall2 (rs_vrel ge R) (fresh k #|ws|) xs.
Proof.
move=> Hok; elim: ws k => [|w ws IH] k /=; first by exists [].
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs Hvs]]].
have [key [Ep Ek]] := so_rel_fw _ _ _ Hok _ _ Hp; subst p.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; constructor => //.
- apply: Repr.RClos Hb _ _ => //; constructor => //.
  apply: Repr.RBlock Hba _; constructor => //; apply: Repr.RForeign.
  by move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
- by apply: Sim.vr_accu => //; apply: Sim.ar_rel.
Qed.

(** ** Applying a closure to fresh variables *)

Lemma reentry_apply (R : rside) h f vf k m h1 r w :
  side_ok ge D R -> rreads ge R h f vf -> rgd ge R h ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> apply_ok vf (fresh k m) w ->
  (forall ρ defs i args, vf <> Vfix ρ defs i args) ->
  rreads ge R h1 r w /\ rgd ge R h1.
Proof.
move=> Hok [x [Hx Hvx]] Hgd Haf Happ Hnf.
destruct Haf as [h0 ws c sz h1 r Hsub Hfr Hlen Hm Hcl [σ1 [Hrun [Hfin Eh]]]].
subst h1 m.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [cp Ecp] := vrel_code_val _ _ _ _ _ noslot _ _ Hvx (apply_ok_fun _ _ _ Happ).
have [xs [Hxs Hvs]] := fresh_repr _ _ _ _ Hok Hfr.
have Exs := Forall2_length Hxs.
case: x Hx Hx0 Hvx Ecp => //= [cp0 info env|cps env i] _ Hx0 Hvx;
  last by inversion Hvx; subst;
    first [by match goal with H : noslot _ |- _ => case: H end | exfalso; apply: Hnf].
move=> [Ecp]; subst cp0.
inversion Hx0 as [| | |cp' info' env' b c0 ws0 Hb Hc Henv| | | | |]; subst.
move: Hcl; rw /closure_of Hb stdpp.decidable.bool_decide_eq_true_2 // => -[Ec _]; subst c0.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R)
    (apply_st (rs_side ge R) c (Model.WPtr b) ws h0) (apply_state (rs_stop R) (Values.Vclos cp info env) xs []).
  split => //=; last by rw Exs; lia.
  apply: Forall2_app; first by apply/Repr.repr_stack_vals.
  by repeat constructor.
have [w' [Hw' Hvw']] := apply_reentry_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) (rs_lam R) (rs_gdp R)
  _ _ _ _ _ _ _ _ _ _ Happ Hvx Hvs (so_stop _ _ _ Hok) (so_acc _ _ _ Hok) (so_int32 _ _ _ Hok)
  Hload (rgd_weaken _ _ _ Hsub Hgd) Hrun Hfin.
split; first by exists w'.
apply: (rgd_rtc _ _ _ _ Hrun); exact: rgd_weaken Hsub Hgd.
Qed.

(** ** The zipper of a stuck match *)

(** The zipper MAKESWITCHBLOCK builds for a match of the program. *)
Lemma arel_switch_shape (R : rside) acc ci ρ pt brs xacc xz :
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  exists typ swp an saved envv,
    xz = Values.Vblock Values.default_tag
           [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); value_of_annot an;
            Values.Vblock Values.default_tag saved; envv].
Proof.
move=> H.
inversion H as [| | | |? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc|]; subst.
have [sc [an [branch [szb [_ [_ [_ [Ean _]]]]]]]] := Hsc.
by exists typ, p, an, saved, envv; rw Ean.
Qed.

(** The reloc table of the annotation of a stuck match is the one of its
    inductive type in [ge] (recorded by [Sim.switch_code]). *)
Lemma value_of_reloc_table_inj rt1 rt2 :
  value_of_reloc_table rt1 = value_of_reloc_table rt2 -> rt1 = rt2.
Proof.
rw /value_of_reloc_table => -[]; elim: rt1 rt2 => [|[t1 a1] rt1 IH] [|[t2 a2] rt2] //= [Et Ea /IH ->].
by rw (Nat2Z.inj _ _ Et) (Nat2Z.inj _ _ Ea).
Qed.

Lemma arel_switch_rtbl (R : rside) acc ci ρ pt brs xacc typ swp an saved envv :
  rs_arel ge R (Aswitch acc ci ρ pt brs)
    (Values.Vblock Values.atom_switch_tag
       [xacc; Values.Vblock Values.default_tag
                [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); value_of_annot an;
                 Values.Vblock Values.default_tag saved; envv]]) ->
  Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci).
Proof.
move=> H.
inversion H as [| | | |? ? ? ? ? ? typ' p annot saved' envv' r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc|]; subst.
have [sc [an' [branch [szb [_ [_ [_ [Ean [_ [_ [_ [_ Hrt]]]]]]]]]]]] := Hsc.
have E : value_of_reloc_table (Bytecodes.rtbl an) = value_of_reloc_table (Bytecodes.rtbl an').
  by move: Ean => /(f_equal (fun v => match v with Values.Vblock _ (x :: _) => x | _ => v end)).
by rw (value_of_reloc_table_inj _ _ E).
Qed.

(** The fields of a block, as [block_fields] reads them. *)
Lemma block_fields_repr (R : rside) h t fs w ws :
  rrepr R h (Values.Vblock t fs) w -> block_fields h w ws -> Forall2 (rrepr R h) fs ws.
Proof.
move=> Hr Hbf; inversion Hr as [| |? ? b ws0 Hb Hfs| | | | | |]; subst.
- by inversion Hbf; subst; constructor.
- inversion Hbf as [|b' t' fs' Hb']; subst.
  by move: Hb'; rw Hb => -[_ <-].
Qed.

(** [read_switch] reads the fields of the zipper. *)
Lemma read_switch_repr (R : rside) h zw sw3 typ swp annot saved envv :
  rrepr R h (Values.Vblock Values.default_tag
               [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); annot;
                Values.Vblock Values.default_tag saved; envv]) zw ->
  read_switch h zw sw3 ->
  s3_type_code sw3 = typ /\ s3_code sw3 = swp /\ rrepr R h annot (s3_annot sw3) /\
  Forall2 (rrepr R h) saved (s3_stk sw3) /\ rrepr R h envv (s3_env sw3).
Proof.
move=> Hr Hrs.
inversion Hrs as [bz wt wc tc c an sv env stk Hbz [bt [Ewt Hbt]] [bc [Ewc Hbc]] Hsv]; subst => /=.
inversion Hr as [| |t fs b ws Hb Hfs| | | | | |]; subst.
move: Hb; rw Hbz => -[Ews]; subst ws.
inversion_clear Hfs as [|? ? ? ? Ht Hfs1].
inversion_clear Hfs1 as [|? ? ? ? Hc Hfs2].
inversion_clear Hfs2 as [|? ? ? ? Ha Hfs3].
inversion_clear Hfs3 as [|? ? ? ? Hs Hfs4].
inversion_clear Hfs4 as [|? ? ? ? He _].
inversion Ht as [| | | | |? b1 c1 Hb1 Hc1| | |]; subst.
inversion Hc as [| | | | |? b2 c2 Hb2 Hc2| | |]; subst.
move: Hb1; rw Hbt => -[->]; move: Hb2; rw Hbc => -[->].
do 4 (split => //).
exact: block_fields_repr Hs Hsv.
Qed.

(** ** Annotations *)

Lemma pairs_repr (R : rside) h (t : reloc_table) ws rt :
  Forall2 (rrepr R h)
    (map (fun '(tag, ar) => Values.Vblock 0 [Values.Vint (Z.of_nat tag); Values.Vint (Z.of_nat ar)]) t)
    ws ->
  read_pairs h ws rt -> rt = rtbl_z t.
Proof.
elim: t ws rt => [|[tag ar] t IH] ws rt /= Hf Hp.
- by inversion Hf; subst; inversion Hp.
- inversion Hf as [|? ? w ws' Hw Hf']; subst.
  inversion Hp as [|bp t' a ws'' ps Hbp Hp']; subst.
  inversion Hw as [| |? ? b ws1 Hb Hfs| | | | | |]; subst.
  move: Hb; rw Hbp => -[Ews]; subst ws1.
  inversion_clear Hfs as [|? ? ? ? H1 Hfs1].
  inversion_clear Hfs1 as [|? ? ? ? H2 _].
  inversion H1; inversion H2; subst.
  by rw (IH _ _ Hf' Hp').
Qed.

(** [read_annot] decodes the annotation [value_of_annot an]. *)
Lemma annot_repr (R : rside) h an wa rt tc :
  rrepr R h (value_of_annot an) wa -> read_annot h wa rt tc ->
  rt = rtbl_z (Bytecodes.rtbl an) /\ tc = tailcall an.
Proof.
move=> Hr Hra.
inversion Hra as [ba wr tcw mss ws rt' tc' Hba Hwr Hws Etcw]; subst.
inversion Hr as [| |? ? b ws0 Hb Hfs| | | | | |]; subst.
move: Hb; rw Hba => -[Ews]; subst ws0.
inversion_clear Hfs as [|? ? ? ? Hrt Hfs1].
inversion_clear Hfs1 as [|? ? ? ? Htc _].
split.
- exact: pairs_repr (block_fields_repr _ _ _ _ _ _ Hrt Hwr) Hws.
- by destruct tc; destruct (tailcall an); inversion Htc.
Qed.

(** ** The return type of a stuck match *)

Lemma reentry_type (R : rside) h zw sw3 acc ci ρ pt brs xacc xz h1 r vt :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> rgd ge R h ->
  type_of_switch3 (rs_side ge R) h sw3 h1 r -> eval_ok ρ pt vt ->
  rreads ge R h1 r vt /\ rgd ge R h1.
Proof.
move=> Hok Har Hz Hrs Hgd [σ1 [Hrun [Hfin Eh]]] Hev; subst h1.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ Hz Hrs.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (type_st sw3 h)
    (type_state (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) []).
  split => //=; first by rw app_nil_r; apply/Repr.repr_stack_vals.
  exact: Repr.RInt.
have [w' [Hw' Hvw']] := type_reentry_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) (rs_lam R) (rs_gdp R)
  _ _ _ _ _ _ _ _ _ _ _ _ _ Har erefl Hev (so_acc _ _ _ Hok) (so_int32 _ _ _ Hok)
  Hload Hgd Hrun Hfin.
split; first by exists w'.
by apply: (rgd_rtc _ _ _ _ Hrun).
Qed.

(** ** The reloc table of a stuck match *)

Lemma read_annot_rtbl (R : rside) h zw sw3 acc ci ρ pt brs xacc xz rt tc :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rt = rtbl_z (ge_rtbl ge (ci_ind ci)).
Proof.
move=> Hok Har Hz Hrs Hra.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape _ _ _ _ _ _ _ _ Har; subst xz.
have [_ [_ [Hann _]]] := read_switch_repr _ _ _ _ _ _ _ _ _ Hz Hrs.
have [-> _] := annot_repr _ _ _ _ _ _ Hann Hra.
by rw (arel_switch_rtbl _ _ _ _ _ _ _ _ _ _ _ _ Har).
Qed.

(** ** The branches of a stuck match *)

(** The argument [branch_arg3] builds represents [branch_arg]. *)
Lemma branch_arg_repr (R : rside) h k tag ar ha a :
  side_ok ge D R -> (0 < ar -> tag < last_non_constant_constructor_tag) ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  exists warg, stdpp.base.subseteq h ha /\ rrepr R ha warg a /\
    rs_vrel ge R (branch_arg k tag ar) warg.
Proof.
move=> Hok Htag Hba.
rw /last_non_constant_constructor_tag in Htag.
inversion Hba as [Har|h0 ws b Har Ht Hsub Hfr Hlen Hb|h0 ws b Har Ht Hsub Hfr Hlen Hb]; subst.
- have -> : ar = 0 by lia.
  exists (Values.Vint (Z.of_nat tag)); split; first by reflexivity.
  by split; [exact: Repr.RInt|exact: Sim.vr_int].
- have [xs [Hxs Hvs]] := fresh_repr _ _ _ _ Hok Hfr.
  rw Hlen Nat2Z.id in Hvs.
  exists (Values.Vblock (Z.of_nat tag) xs); split.
    by transitivity h0 => //; apply: SimSwitch.insert_fresh_sub Hb; reflexivity.
  split.
    apply: Repr.RBlock; first exact: stdpp.fin_maps.lookup_insert_eq.
    apply: Repr.repr_vals_weaken Hxs.
    by apply: SimSwitch.insert_fresh_sub Hb; reflexivity.
  have -> : branch_arg k tag ar = Vblock tag (fresh k ar).
    by rw /branch_arg; case: Nat.eqb_spec => //; lia.
  have Hfne : fresh k ar <> [] by case E: (ar) => [|ar'] //=; lia.
  by apply: Sim.vr_block => //; apply: Htag; lia.
- by have := Htag ltac:(lia); lia.
Qed.

Lemma reentry_branch (R : rside) h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r w :
  side_ok ge D R ->
  rs_arel ge R (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc -> rgd ge R h ->
  (0 < ar -> tag < last_non_constant_constructor_tag) ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  run_switch_ok ρ brs (branch_arg k tag ar) w ->
  rreads ge R h1 r w /\ rgd ge R h1.
Proof.
move=> Hok Har Hz Hrs Hra Hgd Htag Hba Has Hrun.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ Hz Hrs.
have [_ Etc'] := annot_repr _ _ _ _ _ _ Hann Hra.
have [warg [Hsub [Harg Hvarg]]] := branch_arg_repr _ _ _ _ _ _ _ Hok Htag Hba.
have Esz := Forall2_length Hsv.
have [ps [[σ1 [Hrun3 [Hfin Eh]]] Hps]] : exists ps,
    run3 (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) h1 r /\
    (tc = false -> popstop_at (rs_prog ge R) #|saved| ps).
  inversion Has as [h1' r' Etrue Hr3|ps h1' r' Efalse Hps Hr3]; subst.
    by exists 0%Z; split; [move: Hr3; rw -Etrue|move=> E; congruence].
  exists ps; split; first by move: Hr3; rw -Efalse.
  by move=> _; rw Esz; exact: so_popstop _ _ _ Hok _ _ Hps.
subst h1.
have Hsv' := Repr.repr_vals_weaken Hsub Hsv.
have He' := Repr.repr_val_weaken Hsub He.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (branch_st (rs_side ge R) sw3 tc ps a ha)
    (branch_state (rs_stop R) (fun _ => ps)
       (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) tc warg []).
{ rw /branch_st /branch_state; case: (tc); split => //=.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - constructor; first by [].
    do 2 (constructor; first exact: Repr.RInt).
    by rw app_nil_r; apply/Repr.repr_stack_vals. }
have Htc : Machine.is_tailrec_switch (value_of_annot an) = Some tc by rw Etc'; exact: tailrec_annot.
have [s' [Hs [Hh Hv]]] := BranchGen.branch_reentry_gen ge (rs_prog ge R) (pg_globals (rs_P ge R))
  (prog_lpos ge (rs_lam R)) (rs_ak R) acc ci ρ pt brs xacc _ _ tc (rs_stop R) (fun _ => ps)
  (branch_arg k tag ar) w warg [] Har erefl Htc (so_stop _ _ _ Hok) Hps Hrun Hvarg.
have Hgd' : rgd ge R (Model.st_heap (branch_st (rs_side ge R) sw3 tc ps a ha)).
  by rw /branch_st; case: (tc); exact: rgd_weaken Hsub Hgd.
split.
  exists (Machine.st_accu s'); split => //.
  exact: (l3_full_of_l2_halt (rs_acc R) (rs_fw R) (rs_prog ge R) (pg_globals (rs_P ge R))
    (rs_gdp R) _ _ (branch_st (rs_side ge R) sw3 tc ps a ha) σ1 r (so_acc _ _ _ Hok)
    (so_int32 _ _ _ Hok) (compile_program_tailcall ge (rs_lam R)) Hs Hh Hload Hgd' Hrun3 Hfin).
by apply: (rgd_rtc _ _ _ _ Hrun3).
Qed.

End Reentry.
