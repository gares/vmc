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
From VMC.Util Require StdppLists.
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
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.


Section Reentry.
Variables (ge : glob_env) (D : odec).
(** The table of compiled constant bodies. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
#[local] Abbreviation apply_sl := (apply_sl G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation run_switch_sl := (run_switch_sl G).

(** ** The global data *)

Lemma rgd_weaken (R : rside) X h h' : stdpp.base.subseteq h h' -> rgd ge R X h -> rgd ge R X h'.
Proof. exact: SimSwitch.repr_gd_weaken. Qed.

Lemma rsnap_weaken (R : rside) sl X h h' :
  stdpp.base.subseteq h h' -> rsnap ge G R sl X h -> rsnap ge G R sl X h'.
Proof. exact: snap_inv_weaken. Qed.

(** ** Blocks that are not cells

    The cells of the store of a snapshot are accumulator blocks whose atom
    is a cofixpoint atom ([Repr.store_inv], [Sim.cell_okW]): a block of
    another tag, or an accumulator whose atom block has tag 0 (a fresh
    variable), is not a cell. *)

Lemma rsnap_not_cell_tag (R : rside) sl X h b t ws :
  rsnap ge G R sl X h -> base.lookup b h = Some (Model.Block t ws) -> t <> Model.Closure_tag ->
  Repr.not_cell (sn_m X) b.
Proof.
move=> Hs Hb Ht l Hl; case: (si_cells _ _ _ _ _ _ _ _ _ _ Hs) => _ Hcell.
have [c [wa [ws' [_ [Hb' _]]]]] := Hcell l b Hl.
by move: Hb'; rw Hb => -[].
Qed.

Lemma rel_accu_not_cell (R : rside) sl X h b ba p :
  rsnap ge G R sl X h ->
  base.lookup b h = Some (Model.Block Model.Closure_tag [Model.WCode (rs_acc R); Model.WInt 2; Model.WPtr ba]) ->
  base.lookup ba h = Some (Model.Block 0 [p]) ->
  Repr.not_cell (sn_m X) b.
Proof.
move=> Hs Hb Hba l Hl; case: (si_cells _ _ _ _ _ _ _ _ _ _ Hs) => _ Hcell.
have [c [wa [ws [Hc [Hb' [Ha _]]]]]] := Hcell l b Hl.
move: Hb'; rw Hb => -[*]; subst.
have [v [_ Hok]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hc (si_sto _ _ _ _ _ _ _ _ _ _ Hs).
case: Hok => [Hok|[_ [_ Hat]]].
- move: Hok => [md [ρ [defs [i [args [lbls [FVT [fvs [tcs [l0 [lb [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hat _]]]]]]]]]]]]]]]]]]]]].
  case: Hat => [Ea|[r [w [Ea _]]]]; rw Ea in Ha; inversion Ha; subst;
    unfold Values.atom_cofix_tag, Values.atom_cofixevaluated_tag in *; congruence.
- case: Hat => [Ea|[r Ea]]; rw Ea in Ha; inversion Ha; subst;
    unfold Values.atom_cofix_tag, Values.atom_cofixevaluated_tag in *; congruence.
Qed.

(** ** Fresh variables *)

(** The fresh variable of level [n] whose payload is the foreign word of
    [key]: the L2 accumulator [accu_of (atom_id key) []]. *)
Lemma fresh_repr (R : rside) sl X h k ws :
  side_ok ge D G R -> rsnap ge G R sl X h -> fresh_ok D (rs_side ge R) h k ws ->
  exists xs, Forall2 (rrepr R X h) xs ws /\ Forall2 (rs_vrel ge R sl (sn_W X)) (fresh k #|ws|) xs.
Proof.
move=> Hok Hs; elim: ws k => [|w ws IH] k /=; first by exists [].
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs Hvs]]].
have [key [Ep Ek]] := so_rel_fw _ _ _ _ Hok _ _ _ Hp; subst p.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; constructor => //.
- have Hnb := rel_accu_not_cell _ _ _ _ _ _ _ Hs Hb Hba.
  have Hnba := rsnap_not_cell_tag _ _ _ _ _ _ _ Hs Hba ltac:(by []).
  apply: Repr.repr_clos Hb _ _ _ Hnb => //.
  constructor => //.
  apply: Repr.RBlock Hba _ _ Hnba; first by vm_compute.
  constructor => //; apply: Repr.RForeign.
  move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
  case: (rs_fw R key) => //= bp [bl [Hbl Ht]]; split; first by exists bl.
  by case: bl Hbl Ht => t fs /= Hbl Ht; exact: rsnap_not_cell_tag Hs Hbl Ht.
- apply: Sim.vr_accu => //; apply: Sim.ar_rel => // kn Ekn; subst key.
  (* a fresh variable's payload decodes as a [RelKey]: not a constant's *)
  exact: so_const_norel _ _ _ _ Hok _ _ _ Hp.
Qed.

(** ** Applying a closure to fresh variables *)

(** The code [code_of] reads from a word is the code pointer of the L2
    value it represents. *)
Lemma code_of_repr (R : rside) X h x f c :
  Repr.store_inv (rs_acc R) (rs_fw R) (sn_m X) h (sn_sto X) ->
  rrepr R X h x f -> (forall t fs, x = Values.Vblock t fs -> t <> Model.Closure_tag) ->
  code_of h f = Some c ->
  exists cp, Machine.code_val x = Some cp /\ Repr.repr_cp (rs_acc R) cp c.
Proof.
move=> Hsi; rw /rrepr; case=> [n|t|t fs b ws Hb Htg Hfs _|cp info env b c0 ws Hb Hc Hws _|k Hk
  |cp b c0 Hb Hc _|cp c0 Hc|cps env i b cs ws Hb Hcs Hws Hi _ _|cps b cs Hb Hcs _|l b Hl|xn
  |es d b ws wd Hb _ _ _|op b Hb _].
- by rw /code_of.
- by rw /code_of.
- move=> /(_ t fs erefl) Ht; rw /code_of Hb; case: ws Hb Hfs => [|w0 ws] Hb Hfs //.
  case: w0 Hb Hfs => // c' Hb Hfs.
  by rw stdpp.decidable.bool_decide_false.
- by move=> _; rw /code_of Hb stdpp.decidable.bool_decide_eq_true_2 // => -[<-]; exists cp.
- move=> _; rw /code_of; move: Hk; rw /Repr.fgn_ok.
  case: (rs_fw R k) => [n0|b|t0|c1|c1|b0 k0]; cbv beta iota => //.
  move=> [[bl [Hb Ht]] _]; case: bl Hb Ht => t fs Hb Ht; rw Hb; case: fs Hb Ht => [|w0 fs] Hb Ht //.
  case: w0 Hb Ht => // c1' Hb Ht.
  by move: Ht => /= Ht; rw (stdpp.decidable.bool_decide_false _ Ht).
- by move=> _; rw /code_of Hb.
- by rw /code_of.
- move=> _; have Hc : (i < length cs)%nat by rw -(Forall2_length Hcs).
  have [cp Hcp] : exists cp, nth_error cps i = Some cp.
    by case E: (nth_error cps i) => [cp|]; [exists cp|move/nth_error_None: E; lia].
  have Hrc : Repr.repr_cp (rs_acc R) cp (stdpp.base.lookup_total i cs).
    have [c1 [Hc1 Hr]] := Forall2_nth_error_Some _ _ Hcs Hcp.
    by rw (StdppLists.lookup_total_nth _ _ _ Hc1).
  have Hf := Model.rec_funs_code cs ws i Hc.
  rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => [E0|N0]; rw /code_of.
  + have Ei : i = 0%nat by lia.
    subst i; move: Hf; rw Hb => /=.
    case: (Model.rec_funs cs ++ ws) => [|w0 ws'] //= [->].
    by first [rw stdpp.decidable.bool_decide_eq_true_2 // => -[<-]; exists cp
             |move=> -[<-]; exists cp].
  + rw Hb stdpp.decidable.bool_decide_eq_true_2; last lia.
    have -> : Z.to_nat (3 * Z.of_nat i) = (3 * i)%nat by lia.
    rw Hf => -[<-]; by exists cp.
- by move=> _; rw /code_of Hb; case: cs Hb Hcs => [|c0 cs] Hb Hcs //=.
- (* a cell: the accumulator block of the store invariant *)
  move=> _; case: Hsi => _ Hcell; have [cl [wa [ws [_ [Hb _]]]]] := Hcell l b Hl.
  rw /code_of Hb stdpp.decidable.bool_decide_eq_true_2 // => -[<-].
  by exists Values.Caccumulate.
- by rw /code_of.
- by move=> _; rw /code_of Hb; case: wd Hb => //.
- by move=> _; rw /code_of Hb.
Qed.

(** The blocks of the L1–L2 relation are not closures. *)
Lemma vrel_block_tag (R : rside) sl W v t fs :
  rs_vrel ge R sl W v (Values.Vblock t fs) -> t <> Model.Closure_tag.
Proof.
move=> H; inversion H; subst.
match goal with E : block_val _ _ = _ |- _ => move: E; rw /block_val end.
by case: Nat.ltb_spec => Ht [<- _]; move: Ht;
  rw /Model.Closure_tag /last_non_constant_constructor_tag; lia.
Qed.

Lemma reentry_apply (R : rside) sl X h f vf k m h1 r w :
  side_ok ge D G R -> rreads ge R sl X h f vf -> rsnap ge G R sl X h ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> apply_sl sl vf (fresh k m) w ->
  rpost ge G R sl X h1 r w.
Proof.
move=> Hok [x [Hx Hvx]] Hs Haf Happ.
destruct Haf as [h0 ws c h1 r Hsub Hhp Hfr Hlen Hm Hcl [σ1 [Hrun [Hfin Eh]]]].
subst h1 m.
have Hs0 := rsnap_weaken _ _ _ _ _ Hsub Hs.
have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs0.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [xs [Hxs Hvs]] := fresh_repr _ sl X _ _ _ Hok Hs0 Hfr.
have Exs := Forall2_length Hxs.
have [cp [Ecp Hcp]] := code_of_repr R X h0 x f c Hsi Hx0
  (fun t fs E => vrel_block_tag R sl (sn_W X) vf t fs ltac:(by rw -E)) Hcl.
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
have [X' [w' [HW [Hs' [Hw' Hvw']]]]] := apply_reentry_sl_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) G
  (so_const_gd _ _ _ _ Hok) sl (rs_lam R) (rs_gdp R) X _ _ _ _ _ _ _ (apply_st (rs_side ge R) c f ws h0) _ _ Hs0 Happ Hvx Hvs
  (so_stop _ _ _ _ Hok) (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) Hload Hrun Hfin.
by exists X'; split => //; split => //; exists w'.
Qed.

(** ** The zipper of a stuck match *)

(** The zipper MAKESWITCHBLOCK builds for a match of the program. *)
Lemma arel_switch_shape (R : rside) sl W acc ci ρ pt brs xacc xz :
  rs_arel ge R sl W (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  exists typ swp an saved envv,
    xz = Values.Vblock Values.default_tag
           [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); value_of_annot an;
            Values.Vblock Values.default_tag saved; envv].
Proof.
move=> H.
inversion H as [| | | | |? ? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc _ _ _| |]; subst.
have [sc [an [branch [szb [_ [_ [_ [Ean _]]]]]]]] := Hsc.
by exists typ, p, an, saved, envv; rw Ean.
Qed.

(** The reloc table of the annotation of a stuck match is the one of its
    inductive type in [ge] (recorded by [Sim.switch_code]). *)
Lemma arel_switch_annot (R : rside) sl W acc ci ρ pt brs xacc xz :
  rs_arel ge R sl W (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  exists typ swp an saved envv,
    xz = Values.Vblock Values.default_tag
           [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); value_of_annot an;
            Values.Vblock Values.default_tag saved; envv] /\
    Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci).
Proof.
move=> H.
inversion H as [| | | | |? ? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc _ _ _| |]; subst.
have [sc [an [branch [szb [_ [_ [_ [Ean [_ [_ [_ [_ Hrt]]]]]]]]]]]] := Hsc.
by exists typ, p, an, saved, envv; rw Ean.
Qed.

(** The branches of a stuck match passed the compiler's checks on the
    code of a match ([SimCompile.wf_lam]): the arity of each constructor
    with arguments is a 32-bit operand of PUSHFIELDS, the numbers of
    entries fit SWITCH. *)
Lemma arel_switch_wf (R : rside) sl W acc ci ρ pt brs xa :
  rs_arel ge R sl W (Aswitch acc ci ρ pt brs) xa ->
  (Z.of_nat #|constant_branches brs| < 2 ^ 24)%Z /\
  (Z.of_nat (S #|nonconstant_branches brs| - last_non_constant_constructor_tag) < 2 ^ 24)%Z /\
  forall ids b, In (ids, b) (nonconstant_branches brs) -> (Z.of_nat (S #|ids|) < 2 ^ 31)%Z.
Proof.
move=> H.
inversion H as [| | | | |? ? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc _ _ _| |]; subst.
have [sc [an [branch [szb [Hwf _]]]]] := Hsc.
move: Hwf => /= /andP [/andP [/andP [/andP [/andP [/andP [_ /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] _] _] _]
  /forallb_forall Har].
do 2 (split => //); move=> ids b Hin.
by move: (Har _ Hin) => /= /Z.ltb_lt.
Qed.

(** The fields of a block, as [block_fields] reads them. *)
Lemma block_fields_repr (R : rside) X h t fs w ws :
  rrepr R X h (Values.Vblock t fs) w -> block_fields h w ws -> Forall2 (rrepr R X h) fs ws.
Proof.
move=> Hr Hbf; inversion Hr as [| |? ? b ws0 Hb Htg Hfs| | | | | | | | | | ]; subst.
- by inversion Hbf; subst; constructor.
- inversion Hbf as [|b' t' fs' Hb']; subst.
  by move: Hb'; rw Hb => -[_ <-].
Qed.

(** [read_switch] reads the fields of the zipper. *)
Lemma read_switch_repr (R : rside) X h zw sw3 typ swp annot saved envv :
  rrepr R X h (Values.Vblock Values.default_tag
               [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); annot;
                Values.Vblock Values.default_tag saved; envv]) zw ->
  read_switch h zw sw3 ->
  s3_type_code sw3 = typ /\ s3_code sw3 = swp /\ rrepr R X h annot (s3_annot sw3) /\
  Forall2 (rrepr R X h) saved (s3_stk sw3) /\ rrepr R X h envv (s3_env sw3).
Proof.
move=> Hr Hrs.
inversion Hrs as [bz wt wc tc c an sv env stk Hbz [bt [Ewt Hbt]] [bc [Ewc Hbc]] Hsv]; subst => /=.
inversion Hr as [| |t fs b ws Hb Htg Hfs| | | | | | | | | | ]; subst.
move: Hb; rw Hbz => -[Ews]; subst ws.
inversion_clear Hfs as [|? ? ? ? Ht Hfs1].
inversion_clear Hfs1 as [|? ? ? ? Hc Hfs2].
inversion_clear Hfs2 as [|? ? ? ? Ha Hfs3].
inversion_clear Hfs3 as [|? ? ? ? Hs Hfs4].
inversion_clear Hfs4 as [|? ? ? ? He _].
inversion Ht as [| | | | |? b1 c1 Hb1 Hc1| | | | | | | ]; subst.
inversion Hc as [| | | | |? b2 c2 Hb2 Hc2| | | | | | | ]; subst.
move: Hb1; rw Hbt => -[->]; move: Hb2; rw Hbc => -[->].
do 4 (split => //).
exact: block_fields_repr Hs Hsv.
Qed.

(** ** Annotations *)

Lemma pairs_repr (R : rside) X h (t : reloc_table) ws rt :
  Forall2 (rrepr R X h)
    (map (fun '(tag, ar) => Values.Vblock 0 [Values.Vint (PrimInt.int_of_nat tag); Values.Vint (PrimInt.int_of_nat ar)]) t)
    ws ->
  read_pairs h ws rt -> rt = rtbl_imm t.
Proof.
elim: t ws rt => [|[tag ar] t IH] ws rt /= Hf Hp.
- by inversion Hf; subst; inversion Hp.
- inversion Hf as [|? ? w ws' Hw Hf']; subst.
  inversion Hp as [|bp t' a ws'' ps Hbp Hp']; subst.
  inversion Hw as [| |? ? b ws1 Hb Htg Hfs| | | | | | | | | | ]; subst.
  move: Hb; rw Hbp => -[Ews]; subst ws1.
  inversion_clear Hfs as [|? ? ? ? H1 Hfs1].
  inversion_clear Hfs1 as [|? ? ? ? H2 _].
  inversion H1; inversion H2; subst.
  by rw (IH _ _ Hf' Hp').
Qed.

(** [read_annot] decodes the annotation [value_of_annot an]: its reloc
    table as the immediates that hold it. *)
Lemma annot_repr (R : rside) X h an wa rt tc :
  rrepr R X h (value_of_annot an) wa -> read_annot h wa rt tc ->
  rt = rtbl_imm (Bytecodes.rtbl an) /\ tc = tailcall an.
Proof.
move=> Hr Hra.
inversion Hra as [ba wr tcw mss ws rt' tc' Hba Hwr Hws Etcw]; subst.
inversion Hr as [| |? ? b ws0 Hb Htg Hfs| | | | | | | | | | ]; subst.
move: Hb; rw Hba => -[Ews]; subst ws0.
inversion_clear Hfs as [|? ? ? ? Hrt Hfs1].
inversion_clear Hfs1 as [|? ? ? ? Htc _].
split.
- exact: pairs_repr (block_fields_repr _ _ _ _ _ _ _ Hrt Hwr) Hws.
- by destruct tc; destruct (tailcall an); inversion Htc.
Qed.

(** ** The return type of a stuck match *)

Lemma reentry_type (R : rside) sl X h zw sw3 acc ci ρ pt brs xacc xz h1 r vt :
  side_ok ge D G R ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw -> read_switch h zw sw3 -> rsnap ge G R sl X h ->
  type_of_switch3 (rs_side ge R) h sw3 h1 r -> eval_sl sl ρ pt vt ->
  rpost ge G R sl X h1 r vt.
Proof.
move=> Hok Har Hz Hrs Hs [σ1 [Hrun [Hfin Eh]]] Hev; subst h1.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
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
have [X' [w' [HW [Hs' [Hw' Hvw']]]]] := type_reentry_sl_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) G
  (so_const_gd _ _ _ _ Hok) sl (rs_lam R) (rs_gdp R) X _ _ _ _ _ _ _ _ _ _ (type_st sw3 h) _ _ Hs Har erefl Hev
  (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) Hload Hrun Hfin.
by exists X'; split => //; split => //; exists w'.
Qed.

(** ** The reloc table of a stuck match *)

Lemma read_annot_rtbl (R : rside) sl X h zw sw3 acc ci ρ pt brs xacc xz rt tc :
  side_ok ge D G R ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rtbl_fits (ge_rtbl ge (ci_ind ci)) ->
  rt = rtbl_z (ge_rtbl ge (ci_ind ci)).
Proof.
move=> Hok Har Hz Hrs Hra Hfit.
have [typ [swp [an [saved [envv [Exz Ert]]]]]] := arel_switch_annot _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [_ [_ [Hann _]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [-> _] := annot_repr _ _ _ _ _ _ _ Hann Hra.
by rw Ert rtbl_imm_z.
Qed.

(** ** The branches of a stuck match *)

(** The argument [branch_arg3] builds represents [branch_arg]. *)
Lemma branch_arg_repr (R : rside) sl X h k tag ar ha a :
  side_ok ge D G R -> rsnap ge G R sl X h ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  (Z.of_nat tag < 2 ^ 62)%Z ->
  exists warg, stdpp.base.subseteq h ha /\ rrepr R X ha warg a /\
    rs_vrel ge R sl (sn_W X) (branch_arg k tag ar) warg.
Proof.
move=> Hok Hs Hba Htag.
inversion Hba as [Har|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb|h0 ws b Har Ht Hsub Hhp Hfr Hlen Hb]; subst.
- have -> : ar = 0 by lia.
  exists (Values.Vint (PrimInt.int_of_nat tag)); split; first by reflexivity.
  split; first by apply: Repr.repr_val_nat; lia.
  exact: Sim.vr_int.
- have Hs0 := rsnap_weaken _ _ _ _ _ Hsub Hs.
  have Hnc := Repr.store_inv_fresh _ _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs0) Hb.
  have [xs [Hxs Hvs]] := fresh_repr _ sl X _ _ _ Hok Hs0 Hfr.
  rw Hlen Nat2Z.id in Hvs.
  exists (Values.Vblock (Z.of_nat tag) xs); split.
    by transitivity h0 => //; apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
  split.
    apply: Repr.RBlock; [exact: stdpp.fin_maps.lookup_insert_eq|rw /Model.parray_tag; lia|..].
      apply: Repr.repr_vals_weaken Hxs.
      by apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
    exact: Hnc.
  have -> : branch_arg k tag ar = Vblock tag (fresh k ar).
    by rw /branch_arg; case: Nat.eqb_spec => //; lia.
  have Hfne : fresh k ar <> [] by case E: (ar) => [|ar'] //=; lia.
  have Ebv : block_val tag xs = Values.Vblock (Z.of_nat tag) xs.
    by rw /block_val; case: Nat.ltb_spec => //; rw /last_non_constant_constructor_tag; lia.
  by rw -Ebv; apply: Sim.vr_block.
- (* an extended tag: the block of tag 245 with the tag as field 0 *)
  have Hs0 := rsnap_weaken _ _ _ _ _ Hsub Hs.
  have Hnc := Repr.store_inv_fresh _ _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs0) Hb.
  have [xs [Hxs Hvs]] := fresh_repr _ sl X _ _ _ Hok Hs0 Hfr.
  rw Hlen Nat2Z.id in Hvs.
  exists (Values.Vblock 245 (Values.Vint (PrimInt.int_of_nat (tag - 245)) :: xs)); split.
    by transitivity h0 => //; apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
  split.
    apply: Repr.RBlock; [exact: stdpp.fin_maps.lookup_insert_eq|rw /Model.parray_tag; lia|..].
      have -> : (Z.of_nat tag - 245 = Z.of_nat (tag - 245))%Z by lia.
      constructor; first by apply: Repr.repr_val_nat; lia.
      apply: Repr.repr_vals_weaken Hxs.
      by apply: StdppLists.insert_fresh_subseteq Hb; reflexivity.
    exact: Hnc.
  have -> : branch_arg k tag ar = Vblock tag (fresh k ar).
    by rw /branch_arg; case: Nat.eqb_spec => //; lia.
  have Hfne : fresh k ar <> [] by case E: (ar) => [|ar'] //=; lia.
  have Ebv : block_val tag xs = Values.Vblock 245 (Values.Vint (PrimInt.int_of_nat (tag - 245)) :: xs).
    by rw /block_val; case: Nat.ltb_spec => //; rw /last_non_constant_constructor_tag; lia.
  by rw -Ebv; apply: Sim.vr_block.
Qed.

Lemma reentry_branch (R : rside) sl X h zw sw3 acc ci ρ pt brs xacc xz rt tc k tag ar ha a h1 r w :
  side_ok ge D G R ->
  rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [xacc; xz]) ->
  rrepr R X h xz zw -> read_switch h zw sw3 -> read_annot h (s3_annot sw3) rt tc ->
  rsnap ge G R sl X h ->
  branch_arg3 D (rs_side ge R) h k (Z.of_nat tag) (Z.of_nat ar) ha a ->
  apply_switch3 (rs_side ge R) ha sw3 tc a h1 r ->
  run_switch_sl sl ρ brs (branch_arg k tag ar) w ->
  (Z.of_nat tag < 2 ^ 62)%Z ->
  rpost ge G R sl X h1 r w.
Proof.
move=> Hok Har Hz Hrs Hra Hs Hba Has Hrun Htag.
have [typ [swp [an [saved [envv Exz]]]]] := arel_switch_shape _ _ _ _ _ _ _ _ _ _ Har; subst xz.
have [Etc [Ec [Hann [Hsv He]]]] := read_switch_repr _ _ _ _ _ _ _ _ _ _ Hz Hrs.
have [_ Etc'] := annot_repr _ _ _ _ _ _ _ Hann Hra.
have [warg [Hsub [Harg Hvarg]]] := branch_arg_repr _ sl X _ _ _ _ _ _ Hok Hs Hba Htag.
have Esz := Forall2_length Hsv.
have [ps [[σ1 [Hrun3 [Hfin Eh]]] Hps]] : exists ps,
    run3 (rs_side ge R) (branch_st (rs_side ge R) sw3 tc ps a ha) h1 r /\
    (tc = false -> popstop_at (rs_prog ge R) #|saved| ps).
  inversion Has as [h1' r' Etrue Hr3|ps h1' r' Efalse Hps Hr3]; subst.
    by exists 0%Z; split; [move: Hr3; rw -Etrue|move=> E; congruence].
  exists ps; split; first by move: Hr3; rw -Efalse.
  by move=> _; rw Esz; exact: so_popstop _ _ _ _ Hok _ _ Hps.
subst h1.
have Hsa := rsnap_weaken _ _ _ _ _ Hsub Hs.
have Hsv' := Repr.repr_vals_weaken Hsub Hsv.
have He' := Repr.repr_val_weaken Hsub He.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (branch_st (rs_side ge R) sw3 tc ps a ha)
    (branch_state (rs_stop R) (fun _ => ps)
       (mk_vswitch (Values.Cpos typ) (Values.Cpos swp) (value_of_annot an) saved envv) tc warg []
       (sn_sto X)).
{ rw /branch_st /branch_state; case: (tc); constructor => //=.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hsa.
  - constructor => //.
    do 2 (constructor; first (exact: Repr.RInt || done)).
    by rw app_nil_r; apply/Repr.repr_stack_vals.
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hsa. }
have Htc : Machine.is_tailrec_switch (value_of_annot an) = Some tc by rw Etc'; exact: tailrec_annot.
have Hsa' : rsnap ge G R sl X (Model.st_heap (branch_st (rs_side ge R) sw3 tc ps a ha)).
  by rw /branch_st; case: (tc).
have [X' [w' [HW [Hs' [Hw' Hvw']]]]] := branch_reentry_sl_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) G
  (so_const_gd _ _ _ _ Hok) sl (rs_lam R) (rs_gdp R) X acc ci ρ pt brs xacc _ _ tc (rs_stop R)
  (fun _ => ps) (branch_arg k tag ar) w warg [] _ σ1 r Hsa' Har erefl Htc (so_stop _ _ _ _ Hok) Hps
  Hrun Hvarg (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) Hload Hrun3 Hfin.
by exists X'; split => //; split => //; exists w'.
Qed.

End Reentry.

End PrimTable.
