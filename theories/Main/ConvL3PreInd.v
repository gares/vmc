(** * The precondition of the C loop along a whole comparison

    [conv3_pre_all]: by induction on [conv3] ([conv3_mut]), as
    [ConvL3Typed.conv3_refines_typed_all], every node of a comparison
    rebuilds as a node of [conv3_with run3_safe]. The readings of the
    compared words keep their foreign words inert ([rreads_fgn],
    [whd_reads_f], [zip_reads_f]: a field of a reading whose foreign words
    are inert has them inert, [fgn_inert_keys]), the heaps satisfy [rgood]
    and the words are [wok]; each run is a re-entry of ConvL3PreApply.v or
    ConvL3PreSwitch.v, whose result satisfies [rpost_good].

    Eta on a cofixpoint with all its arguments has no L1 value: the VM
    goes on with the accumulator applied to a fresh variable, a value
    [cofix_junk] that is not [vready]; the compared values are [rdy]
    ([vready] or [cofix_junk]). [conv3_pre_typed]: the statement for the
    hypotheses of [ConvL3Typed.conv3_refines_typed]. *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity Opcodes.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Main Require Import Slice Reentry ReentrySwitch ReentryFix ConvM ConvL3Read ConvL3Code
  ConvL3Whd ConvL3Reentry ConvL3Back ConvL3Fix ReadyDefs ReadyClos ReadySwitch ReadyFix ConvL3Typed
  ConvL3Pre ConvL3PreRun ConvL3PreApply ConvL3PreSwitch.
From VMC.Lambda Require Import Syntax Eval Conv Denote Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From stdpp Require list.
From VMC.Util Require StdppLists Lists.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

Section PrimTable.
Context `{PT : prim_table}.

(** ** Readings whose foreign words are inert *)

Section Fgn.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.

Definition zip_reads_f (R : rside) sl X h (z3 : zip3) (z : zipper) : Prop :=
  match z3, z with
  | Z3app ws, Zapp vs => Forall2 (rreadsU_fgn ge R sl X h) ws vs
  | Z3fix f ws, Zfix ρ defs i vs =>
      rreads_fgn ge R sl X h f (Vfix ρ defs i []) /\ Forall2 (rreads_fgn ge R sl X h) ws vs
  | Z3proj n3, Zproj n => n3 = Z.of_nat n
  | Z3switch zw, Zswitch ci ρ pt brs =>
      exists acc xacc xz, rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs)
                            (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
        rrepr R X h xz zw /\ fgn_inert (rs_fw R) h (Values.Vblock Values.atom_switch_tag [xacc; xz])
  | _, _ => False
  end.

Definition whd_reads_f (R : rside) sl X h (d : whd3) (v : value) : Prop :=
  match d with
  | W3const n => exists i, v = Vint i /\ n = PrimInt.imm_of_int i
  | W3prod dw cw =>
      exists vd vc, v = Vblock 0 [vd; vc] /\ rreads_fgn ge R sl X h dw vd /\ rreads_fgn ge R sl X h cw vc
  | W3block t fs =>
      exists tag vs, v = Vblock tag vs /\ 0 < tag /\ (Z.of_nat tag < 2 ^ 62)%Z /\
        t = Z.of_nat (Nat.min tag last_non_constant_constructor_tag) /\
        Forall2 (rreads_fgn ge R sl X h) fs (nest_fields tag vs)
  | W3fun f => rreads_fgn ge R sl X h f v /\ exists ρ n b, v = Vclos ρ n b
  | W3accu w a stk =>
      rreads_fgn ge R sl X h w v /\ exists la args lh lstk, v = Vaccu la args /\
        whd_accu la args [] = (lh, lstk) /\
        (atom_inst_ok h a -> atom_reads ge R h a lh /\ Forall2 (zip_reads_f R sl X h) stk lstk)
  | W3fix w f o =>
      rreads_fgn ge R sl X h w v /\ exists ρ defs i args, v = Vfix ρ defs i args /\
        rreads_fgn ge R sl X h f (Vfix ρ defs i []) /\
        match o with None => args = [] | Some ws => Forall2 (rreads_fgn ge R sl X h) ws args end
  | W3cofix w cf o =>
      rreads_fgn ge R sl X h w v /\ exists ρ defs i args, v = Vcofix ρ defs i args /\
        match o with None => args = [] | Some ws => Forall2 (rreads_fgn ge R sl X h) ws args end
  | W3array ws wd =>
      exists vs vd, v = Varr vs vd /\ Forall2 (rreads_fgn ge R sl X h) ws vs /\ rreads_fgn ge R sl X h wd vd
  end.

Lemma rreads_fgn_r (R : rside) sl X h w v : rreads_fgn ge R sl X h w v -> rreads ge R sl X h w v.
Proof. by move=> [x [Hx [Hv _]]]; exists x. Qed.

Lemma Forall2_rreads_fgn_r (R : rside) sl X h ws vs :
  Forall2 (rreads_fgn ge R sl X h) ws vs -> Forall2 (rreads ge R sl X h) ws vs.
Proof. by apply: List.Forall2_impl => w v; exact: rreads_fgn_r. Qed.

Lemma rreadsU_fgn_r (R : rside) sl X h w v : rreadsU_fgn ge R sl X h w v -> rreadsU ge R sl X h w v.
Proof. by move=> [x [Hx [Hv _]]]; exists x. Qed.

Lemma rreads_fgn_U (R : rside) sl X h w v : rreads_fgn ge R sl X h w v -> rreadsU_fgn ge R sl X h w v.
Proof. by move=> [x [Hx [Hv Hf]]]; exists x; split => //; split => //; left. Qed.

Lemma Forall2_rreads_fgn_U (R : rside) sl X h ws vs :
  Forall2 (rreads_fgn ge R sl X h) ws vs -> Forall2 (rreadsU_fgn ge R sl X h) ws vs.
Proof. by apply: List.Forall2_impl => w v; exact: rreads_fgn_U. Qed.

Lemma zip_reads_f_r (R : rside) sl X h z3 z : zip_reads_f R sl X h z3 z -> zip_reads ge R sl X h z3 z.
Proof.
case: z3; case: z => //=.
- by move=> vs ws; apply: List.Forall2_impl => w v; exact: rreadsU_fgn_r.
- by move=> ci ρ pt brs zw [acc [xacc [xz [Ha [Hz _]]]]]; exists acc, xacc, xz.
- by move=> ρ defs i vs f ws [/rreads_fgn_r Hf /Forall2_rreads_fgn_r Hws].
Qed.

Lemma Forall2_zip_reads_f_r (R : rside) sl X h s ls :
  Forall2 (zip_reads_f R sl X h) s ls -> Forall2 (zip_reads ge R sl X h) s ls.
Proof. by apply: List.Forall2_impl => z3 z; exact: zip_reads_f_r. Qed.

Lemma whd_reads_f_r (R : rside) sl X h d v : whd_reads_f R sl X h d v -> whd_reads ge R sl X h d v.
Proof.
case: d => /=.
- by move=> dw cw [vd [vc [-> [/rreads_fgn_r ? /rreads_fgn_r ?]]]]; exists vd, vc.
- by move=> f [/rreads_fgn_r ? ?].
- by [].
- move=> t fs [tag [vs [-> [? [? [? /Forall2_rreads_fgn_r ?]]]]]]; by exists tag, vs.
- move=> w a stk [/rreads_fgn_r ? [la [args [lh [lstk [? [? H]]]]]]]; split => //.
  exists la, args, lh, lstk; do 2 (split => //).
  by move=> /H [? /Forall2_zip_reads_f_r ?].
- move=> w f o [/rreads_fgn_r ? [ρ [defs [i [args [? [/rreads_fgn_r ? Ho]]]]]]]; split => //.
  exists ρ, defs, i, args; do 2 (split => //).
  by case: o Ho => // ws /Forall2_rreads_fgn_r.
- move=> w cf o [/rreads_fgn_r ? [ρ [defs [i [args [? Ho]]]]]]; split => //.
  exists ρ, defs, i, args; split => //.
  by case: o Ho => // ws /Forall2_rreads_fgn_r.
- by move=> ws wd [vs [vd [-> [/Forall2_rreads_fgn_r ? /rreads_fgn_r ?]]]]; exists vs, vd.
Qed.

Lemma fgn_fields_in (fw : nat -> Model.word) h fs y :
  (forall k, In k (flat_map fkeys fs) -> inert h (fw k)) -> In y fs -> fgn_inert fw h y.
Proof. by move=> H Hy k Hk; apply: H; apply/in_flat_map; exists y. Qed.

Lemma fgn_block_fields (fw : nat -> Model.word) h t fs :
  fgn_inert fw h (Values.Vblock t fs) -> forall y, In y fs -> fgn_inert fw h y.
Proof. by move=> H y Hy; apply: (fgn_fields_in fw h fs y _ Hy). Qed.

Lemma fgn_clos_fields (fw : nat -> Model.word) h cp info fs :
  fgn_inert fw h (Values.Vclos cp info fs) -> forall y, In y fs -> fgn_inert fw h y.
Proof. by move=> H y Hy; apply: (fgn_fields_in fw h fs y _ Hy). Qed.

Lemma fgn_infix_fields (fw : nat -> Model.word) h cps fs i :
  fgn_inert fw h (Values.Vinfix cps fs i) -> forall y, In y fs -> fgn_inert fw h y.
Proof. by move=> H y Hy; apply: (fgn_fields_in fw h fs y _ Hy). Qed.

Lemma reads_of_f (R : rside) sl X h vs xs ws :
  Forall2 (rs_vrel ge R sl (sn_W X)) vs xs -> Forall2 (rrepr R X h) xs ws ->
  (forall y, In y xs -> fgn_inert (rs_fw R) h y) -> Forall2 (rreads_fgn ge R sl X h) ws vs.
Proof.
move=> H; elim: H ws => [|v x vs' xs' Hvx _ IH] ws Hw Hf; inversion Hw; subst; constructor.
- by exists x; do 2 (split => //); apply: Hf; left.
- by apply: IH => // z Hz; apply: Hf; right.
Qed.

Lemma reads_ofU_f (R : rside) sl X h vs xs ws :
  Forall2 (fun v x => rs_vrel ge R sl (sn_W X) v x \/ uinst_rel ge v x) vs xs ->
  Forall2 (rrepr R X h) xs ws ->
  (forall y, In y xs -> fgn_inert (rs_fw R) h y) -> Forall2 (rreadsU_fgn ge R sl X h) ws vs.
Proof.
move=> H; elim: H ws => [|v x vs' xs' Hvx _ IH] ws Hw Hf; inversion Hw; subst; constructor.
- by exists x; do 2 (split => //); apply: Hf; left.
- by apply: IH => // z Hz; apply: Hf; right.
Qed.

Lemma accu_fields_f (R : rside) sl X h x b la args f0 f1 ba args3 :
  rrepr R X h x (Model.WPtr b) -> rs_vrel ge R sl (sn_W X) (Vaccu la args) x ->
  (forall cps env j, x <> Values.Vinfix cps env j) -> fgn_inert (rs_fw R) h x ->
  base.lookup b h = Some (Model.Block Model.Closure_tag (f0 :: f1 :: Model.WPtr ba :: args3)) ->
  exists wa, rs_arel ge R sl (sn_W X) la wa /\ rrepr R X h wa (Model.WPtr ba) /\
    fgn_inert (rs_fw R) h wa /\ Forall2 (rreadsU_fgn ge R sl X h) args3 args.
Proof.
rw /rs_vrel => Hx Hv Hni Hf Hb; inversion Hv as [| | | | a' args' wa ws Ha Hargs| | | | | | | |]; subst;
  last by case: (Hni _ _ _ erefl).
move: Hx Hf; rw /rrepr /Values.accu_of => Hx /fgn_clos_fields Hf.
inversion Hx as [| | |cp info env b' c ws' Hb' Hc Hws| | | | | | | | | ]; subst.
move: Hb'; rw Hb => -[*]; subst.
inversion Hws as [|? ? ? ? Hwa Hrest]; subst.
exists wa; split => //; split => //; split; first by apply: Hf; left.
by apply: reads_ofU_f Hargs Hrest _ => z Hz; apply: Hf; right.
Qed.

(** The atoms whose block holds readings of the accumulator. *)
Definition atom_shape_f (R : rside) sl X h (la : atom) (fs : list Model.word) : Prop :=
  match la with
  | Aswitch acc ci ρ pt brs => exists wacc xz a' z, fs = [a'; z] /\
      rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a' /\ rrepr R X h xz z /\
      rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; xz]) /\
      fgn_inert (rs_fw R) h (Values.Vblock Values.atom_switch_tag [wacc; xz])
  | Afix acc ρ defs i args => exists wacc a' bf c0 inf wf fargs,
      fs = [a'; Model.WPtr bf] /\ rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a' /\
      fgn_inert (rs_fw R) h wacc /\
      base.lookup bf h =
        Some (Model.Block Model.Closure_tag (Model.WCode c0 :: Model.WInt inf :: wf :: fargs)) /\
      rreads_fgn ge R sl X h wf (Vfix ρ defs i []) /\ Forall2 (rreads_fgn ge R sl X h) fargs args
  | Aproj n acc => exists wacc a', fs = [Model.WInt (Z.of_nat n); a'] /\
      rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a' /\ fgn_inert (rs_fw R) h wacc
  | _ => True
  end.

Lemma atom_shape_f_of (R : rside) sl X h la wa ba T fs :
  rs_arel ge R sl (sn_W X) la wa -> rrepr R X h wa (Model.WPtr ba) ->
  base.lookup ba h = Some (Model.Block T fs) -> fgn_inert (rs_fw R) h wa -> atom_shape_f R sl X h la fs.
Proof.
move=> Ha Hr Hb Hf; inversion Ha; subst => //=.
all: move/rrepr_block: Hr => [ws0 [Hb' Hws]]; move: Hb'; rw Hb => -[_ E]; subst ws0.
- inversion Hws as [|? ? ? ? Hacc Hnil]; subst. inversion Hnil as [|? ? ? ? Hz Hnil']; subst.
  inversion Hnil'; subst.
  by exists wacc, (Values.Vblock Values.default_tag [Values.Vcode (Values.Cpos typ);
    Values.Vcode (Values.Cpos sw); annot; Values.Vblock Values.default_tag saved; envv]), y, y0.
- have Hf' := fgn_block_fields _ _ _ _ Hf.
  inversion Hws as [|? a' ? ? Hacc Hnil]; subst. inversion Hnil as [|? z ? ? Hz Hnil']; subst.
  inversion Hnil'; subst.
  inversion Hz as [| | |cp info env bf c0 ws1 Hbf Hc0 Hws1| | | | | | | | | ]; subst.
  inversion Hws1 as [|? wf ? fargs Hwf Hfargs]; subst.
  have Hfc : forall y, In y (fixv (prog_lpos ge (rs_lam R)) lbls fvs tcs i :: ws) ->
      fgn_inert (rs_fw R) h y.
    by apply: fgn_clos_fields; apply: Hf'; right; left.
  exists wacc, a', bf, c0, Values.closure_info, wf, fargs; split => //.
  split; first by match goal with H : vrelW _ _ _ _ _ _ _ acc wacc |- _ => exact: H end.
  split => //; split; first by apply: Hf'; left.
  split => //; split.
  + eexists; split; first exact: Hwf.
    split; last by apply: Hfc; left.
    match goal with Hfc : fix_code _ _ _ _ _ _ _ _ _, Hmo : mode_ok _ _,
                    Hwl : is_true (wf_lamM _ _ (Lfix _ _)), Huf : univ_fv _ _ _ _ |- _ =>
      by apply: Sim.vr_fix (Hfc) (Hmo) (Hwl) _ (Huf) end.
  + match goal with Ha : Forall2 _ args ws |- _ =>
      by apply: (reads_of_f R sl X h _ _ _ Ha Hfargs) => y Hy; apply: Hfc; right end.
- inversion Hws as [|? wn ? ? Hn Hnil]; subst. inversion Hnil as [|? a' ? ? Hacc Hnil']; subst.
  inversion Hnil'; subst. inversion Hn; subst.
  rw PrimInt.imm_of_int_nat; last lia.
  exists wacc, a'; do 3 (split => //).
  by apply: (fgn_block_fields _ _ _ _ Hf); right; left.
Qed.

Lemma push_reads_f (R : rside) sl X h args3 args stk3 stk :
  Forall2 (rreadsU_fgn ge R sl X h) args3 args -> Forall2 (zip_reads_f R sl X h) stk3 stk ->
  Forall2 (zip_reads_f R sl X h) (ConvL3.push_args args3 stk3) (Conv.push_args args stk).
Proof. by case=> [|w v ws vs Hwv Hwsvs] Hs //=; constructor => //=; constructor. Qed.

Lemma whd_accu3_reads_f (R : rside) sl X h w stk3 a3 stk3' :
  rsnap ge G R sl X h ->
  whd_accu3 h w stk3 a3 stk3' ->
  forall la args x stk, rrepr R X h x w -> rs_vrel ge R sl (sn_W X) (Vaccu la args) x ->
  fgn_inert (rs_fw R) h x ->
  (forall cps env j, x <> Values.Vinfix cps env j) -> scrut_ok sl la ->
  Forall2 (zip_reads_f R sl X h) stk3 stk ->
  atom_inst_ok h a3 ->
  atom_reads ge R h a3 (whd_accu la args stk).1 /\
  Forall2 (zip_reads_f R sl X h) stk3' (whd_accu la args stk).2.
Proof.
move=> Hsn; elim=> [b f0 f1 ba args3 s3 p Hb Hba|b f0 f1 ba args3 s3 p Hb Hba
       |b f0 f1 ba args3 s3 p Hb Hba Hnil|b f0 f1 ba args3 s3 p wi Hb Hba Hst
       |b f0 f1 ba args3 s3 a' z a0 s3' Hb Hba _ IH
       |b f0 f1 ba args3 s3 a' bf fc fi f fargs a0 s3' Hb Hba Hbf _ IH
       |b f0 f1 ba args3 s3 np a' a0 s3' Hb Hba _ IH]
  la args x stk Hx Hv Hf Hni Hsc Hs Hok;
  have [wa [Ha [Hwa [Hfa Hargs]]]] := accu_fields_f R sl X h x b la args f0 f1 ba args3 Hx Hv Hni Hf Hb;
  have := atom_shape_f_of R sl X h la wa ba _ _ Ha Hwa Hba Hfa;
  have := atom_shape_of ge R sl X h la wa ba _ _ Ha Hwa Hba;
  have Hp := push_reads_f R sl X h args3 args s3 stk Hargs Hs;
  case: la Hsc Ha {Hv} => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs'|n' acc|kn] Hsc Ha //=
    [Ht Hsh] Hsf //.
- case: Hsh => [[key [[->] [Hk Hc]]]|[bk [[->] Hbk]]];
    (split; [by [left; exists key|right; exists bk] | exact: Hp]).
- case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. rw Hnil in Hp.
  move: Hp; rw /push_args; case: (match args with [] => stk | _ :: _ => Zapp args :: stk end) => [|? ?] Hp;
    last by inversion Hp.
  by split => //; exact: Hp.
- case: Hsh => ->. rw Hst in Hp. case: Hok => -[q ws] Hiw.
  move: Hp; rw /push_args; case: (match args with [] => stk | _ :: _ => Zapp args :: stk end) => [|z st] Hp;
    first by inversion Hp.
  inversion Hp as [|? ? ? ? Hz Hn]; subst; inversion Hn; subst; clear Hp Hn.
  case: z Hz => //= vs Hz; inversion Hz as [|? va ? ? Hva Hn']; inversion Hn'; subst.
  have [u [-> Hl]] := rreads_inst ge G R sl X h _ _ _ _ Hsn (rreadsU_fgn_r _ _ _ _ _ _ Hva) Hiw.
  split => //=; exists s, u, q, ws; do 3 (split => //).
  by elim: Hl => [|l wl ? ? H _ IH]; constructor => //; exists (sn_m X).
- move: Hsf => [wacc [xz [a1 [z1 [Ez [Hacc [Hwacc [Hxz [Hsw Hfz]]]]]]]]].
  case: Ez => ? ?; subst a1 z1.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + by apply: (fgn_block_fields _ _ _ _ Hfz); left.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + constructor => //=. by exists (Vaccu a'' args''), wacc, xz.
- move: Hsf => [wacc [a1 [bf' [c0 [inf [wf [fa [Efs [Hacc [Hwacc [Hfw [Hbf' [Hwf Hfa']]]]]]]]]]]]].
  case: Efs => ? ?; subst a1 bf'.
  move: Hbf; rw Hbf' => H; injection H => *; subst.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
- move: Hsf => [wacc [a1 [Efs [Hacc [Hwacc Hfw]]]]].
  case: Efs => En ?; subst a1 np.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
Qed.

Lemma whd_val3_reads_f_arr (R : rside) sl X h w es e d :
  side_ok ge D G R -> rsnap ge G R sl X h -> fgn_store (rs_fw R) (sn_m X) h (sn_sto X) ->
  rreads_fgn ge R sl X h w (Varr es e) ->
  whd_val3 (rs_side ge R) h w d -> whd_reads_f R sl X h d (Varr es e).
Proof using ge D G.
move=> Hok Hs _ Hrd Hw.
have := whd_val3_reads_arr ge D G R sl X h w es e d Hok Hs (rreads_fgn_r _ _ _ _ _ _ Hrd) Hw.
case: d Hw => //=; try by move=> *; repeat match goal with
  H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end; discriminate.
move=> l wd Hw _; inversion Hw as [| | | | | | | | | |b d1 l1 Hb]; subst.
have [x [Hx [Hv Hf]]] := Hrd.
have [vs [vd [xs [xd [Ev [Ex [Hxs [Hxd [Hvs Hvd]]]]]]]]] := rrepr_handle ge G R sl X h x _ b wd l Hs Hx Hv Hb.
subst x; exists vs, vd; split => //; split.
- apply: reads_of_f Hvs Hxs _ => y Hy k Hk; apply: Hf; rw /= in_app_iff; left.
  by apply/in_flat_map; exists y.
- exists xd; do 2 (split => //); move=> k Hk; apply: Hf; rw /= in_app_iff; by right.
Qed.

Lemma whd_val3_reads_f (R : rside) sl X h w v d :
  side_ok ge D G R -> rsnap ge G R sl X h -> fgn_store (rs_fw R) (sn_m X) h (sn_sto X) ->
  rreads_fgn ge R sl X h w v ->
  (forall la args, v = Vaccu la args -> scrut_ok sl la) -> (forall u, v <> Vuinst u) ->
  whd_val3 (rs_side ge R) h w d -> whd_reads_f R sl X h d v.
Proof.
move=> Hok Hs Hfs Hrd Hsc Hni Hw.
have [[l0 [d0 Ed]]|Nd] : (exists l0 d0, d = W3array l0 d0) \/ (forall l0 d0, d <> W3array l0 d0)
  by case: (d) => *; [right..|left; do 2 eexists].
{ (* an array handle *)
  subst d; inversion Hw as [| | | | | | | | | |b1 d1 l1 Hb1]; subst.
  have [x [Hx [Hv Hfx]]] := Hrd.
  have [vs [vd [Ev _]]] := rreads_handle ge G R sl X h _ _ _ _ _ Hs (rreads_fgn_r _ _ _ _ _ _ Hrd) erefl Hb1.
  subst v; exact: whd_val3_reads_f_arr Hok Hs Hfs Hrd Hw. }
have [x [Hx [Hv Hfx]]] := Hrd.
have [Kacc Aacc] := fetch_kind_acc _ _ (so_acc _ _ _ _ Hok).
case: v Hv Hsc Hrd Hni => [ρ n b|n|t vs|la args|ρ defs i args|ρ defs i args|?|? ?] Hv Hsc Hrd Hni.
- (* a closure *)
  have [p [info [env Ex]]] := vrel_clos_shape ge R sl X ρ n b x Hv. subst x.
  have [ρ' [n' [b' [Ev [Hn [Hacc [Hk _]]]]]]] := vrel_clos_pos ge R sl X h _ p info env w Hv Hx
    ltac:(by move=> ????).
  move: (Hx); rw /rrepr => Hx'.
  inversion Hx' as [| | |cp info' env' b0 c ws Hb Hc Hws Hncb| | | | | | | | | ]; subst.
  move: Hc => /= ?; subst c.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
  + by move: Hb1; rw Hb => H; inversion H.
  + by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
  + move: Hb1; rw Hb => H; injection H => *; subst; split; first exact: Hrd.
    by exists ρ, n, b.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Hacc.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Hk.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Hk.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Hk.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Hacc.
- (* an integer *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv; subst. inversion Hx; subst.
  inversion Hw; subst => //.
  by eexists.
- (* a block *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  have Hbnd := Sim.vrel_block_bound _ _ _ _ _ _ _ _ _ _ Hv.
  have [ws [Ex [Hne Hvs]]] := Sim.vrel_block_inv _ _ _ _ _ _ _ _ _ _ Hv; subst x.
  move: Hx Hfx; rw /block_val; case: Nat.ltb_spec; rw /last_non_constant_constructor_tag => Ht Hx Hfx.
  { inversion Hx as [|t0|t0 fs b0 ws' Hb Htg Hws Hncb| | | | | | | | | | ]; subst.
  + by inversion Hvs; subst.
  + have Hrd' := reads_of_f R sl X h _ _ _ Hvs Hws (fgn_block_fields _ _ _ _ Hfx).
    have Htc : Z.of_nat t <> Model.Closure_tag by rw /Model.Closure_tag; lia.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl));
      subst; try (move: Hb1; rw Hb => -[*]; subst).
    * have -> : t = 0 by lia.
      inversion Hrd' as [|? vd ? vs1 Hd Hrd1]; subst.
      inversion Hrd1 as [|? vc ? vs2 Hc Hrd2]; subst. inversion Hrd2; subst.
      by exists vd, vc.
    * exists t, vs; split => //; split; first by case: Hpt => ? _; lia.
      split => //; split; first by rw /last_non_constant_constructor_tag Nat.min_l //; lia.
      by rw /nest_fields /last_non_constant_constructor_tag (proj2 (Nat.ltb_lt _ _) Ht).
    * by case: Htc.
    * by case: Htc.
    * move: Hc1; rw /code_of Hb; case: (ws') => [|w0 ws1] //; case: w0 => //= c2.
      by rw (stdpp.decidable.bool_decide_false _ Htc).
    * by case: Htc.
    * move: Hc1; rw /code_of Hb; case: (ws') => [|w0 ws1] //; case: w0 => //= c2.
      by rw (stdpp.decidable.bool_decide_false _ Htc).
    * by case: Htc. }
  (* a nested block: tag 245, the tag in field 0 *)
  inversion Hx as [|t0|t0 fs b0 ws' Hb Htg Hws Hncb| | | | | | | | | | ]; subst.
  inversion Hws as [|? w0 ? ws'' Hw0 Hws']; subst.
  inversion Hw0; subst.
  have Hrd' := reads_of_f R sl X h _ _ _ Hvs Hws'
    (fun y Hy => fgn_block_fields _ _ _ _ Hfx y (or_intror Hy)).
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl));
    subst; try (by move: Hb1; rw Hb).
  + move: Hb1; rw Hb => -[*]; subst.
    exists t, vs; split => //; split; first lia.
    split => //; split; first by rw /last_non_constant_constructor_tag Nat.min_r //; lia.
    rw /nest_fields /last_non_constant_constructor_tag (proj2 (Nat.ltb_ge _ _) Ht).
    constructor => //.
    exists (Values.Vint (PrimInt.int_of_nat (t - 245))); split; first exact: Repr.RInt.
    by split; [exact: Sim.vr_int | move=> ? []].
  + by move: Hc1; rw /code_of Hb.
  + by move: Hc1; rw /code_of Hb.
- (* an accumulator *)
  have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | |a' args' wa ws Ha Hargs| | | |n0 cps env j p q Hsn Hb31 Hj Hdec| | | |]; subst.
  + move: Hx; rw /Values.accu_of => Hx.
    inversion Hx as [| | |cp info env b0 c ws' Hb Hc Hws Hncb| | | | | | | | | ]; subst.
    move: Hc => /= ?; subst c.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by move: Hb1; rw Hb => H; inversion H.
    * by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Aacc.
    * have H12 := whd_accu3_reads_f R sl X h _ _ _ _ Hs Hwa la args _ [] Hx0 Hv Hfx
        ltac:(by move=> ????) (Hsc _ _ erefl) (Forall2_nil _).
      split; first exact: Hrd.
      exists la, args, (whd_accu la args []).1, (whd_accu la args []).2.
      by rw -surjective_pairing; split.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kacc.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
    * (* the atom of an accumulator of the relation is not a cofixpoint atom *)
      move: Hb1; rw Hb => H; injection H => *; subst.
      have [wa' [Ha' [Hwa' _]]] := accu_fields ge R sl X h _ _ la args _ _ _ _ Hx0 Hv
        ltac:(by move=> ????) Hb.
      have := atom_shape_of ge R sl X h la wa' ba1 _ _ Ha' Hwa' Hba1.
      by case: (la) => /= [?|? ? ? ? ?|?|?|? ? ? ? ?|? ?|?] [ET _]; subst t1;
        case: Ht1; rw /Model.Atom_cofix_tag /Model.Atom_cofixevaluated_tag.
  + (* a function slot: its code is MAKEACCU, read as [Aid (RelKey n)] *)
    have [Hf Hfc] := decode_makeaccu _ _ _ _ Hdec.
    have [Km Am] := fetch_kind_makeaccu _ _ Hf.
    have Hop := fetch_count_operand _ _ _ Hfc.
    have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
    have Hcode : forall c, code_of h w = Some c -> c = p.
      move=> c Hc; have [cp [Ecp Hcp]] := code_of_repr R X h _ _ _ Hsi Hx0
        ltac:(by move=> ? ? E; discriminate E) Hc.
      move: Ecp; rw /= Hj => -[Ecp]; subst cp; by rw /Repr.repr_cp in Hcp.
    have Hptr : exists b2 k2, w = Model.ptr_word b2 k2.
      by move: Hx0; rw /rrepr => Hx1; inversion Hx1; do 2 eexists.
    have Htag : forall b1 t fs, w = Model.WPtr b1 -> base.lookup b1 h = Some (Model.Block t fs) ->
        t = Model.Closure_tag.
      move=> b1 t fs Ew Hb1; move: Hx0; rw Ew /rrepr => Hx1.
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | | | | ]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) -> c = p.
      move=> b0 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by move: (Htag _ _ _ erefl Hb1); rw /Model.Closure_tag.
    * by have Et := Htag _ _ _ erefl Hb1; subst t1; case: Hpt => _ [Hc0 _].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Km.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Am.
    * by move: Hk1; rw /rs_side /= (Hcode _ Hc1) Km.
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Km.
    * move: Hn1; rw /rs_side /= (Hcode _ Hc1) Hop => -[<-].
      split; first exact: Hrd.
      by exists (Arel n0), [], (Arel n0), [].
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Am.
- (* a fixpoint *)
  have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
  inversion Hv as [| | | | |? ? ? ? lbls FVT fvs tcs Hfc Hmo Hwf HFV Huf
                   |? ? ? ? ? lbls FVT fvs tcs ws dd l Hfc Hmo Hwf HFV Huf Hd Hl Hne Hle Hws| | | | | |]; subst.
  + (* the function [i] of a block: its code is GRABREC *)
    have [d0 [l0 [Hd0 Hl0]]] : exists d l, nth_error defs i = Some d /\ nth_error lbls i = Some l.
      by apply: fix_code_lbl Hfc (wf_fix_init _ _ _ Hwf).
    have [_ [_ [Hall _]]] := Hfc.
    have [ids [b0 [l' [st [body [st' [mx [_ [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd0.
    rw Hl0 in Hl'; case: Hl' => ?; subst l'.
    have [Hg _] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
    have [Kf Af] := fetch_kind_fix _ _ Hg.
    have Hcode : forall c, code_of h w = Some c -> c = prog_lpos ge (rs_lam R) l0.
      move=> c Hc; have [cp [Ecp Hcp]] := code_of_repr R X h _ _ _ Hsi Hx0
        ltac:(by move=> ? ? E; discriminate E) Hc.
      move: Ecp; rw /fixv /= !nth_error_map Hl0 => -[Ecp]; subst cp; by rw /Repr.repr_cp in Hcp.
    have Hptr : exists b2 k2, w = Model.ptr_word b2 k2.
      by move: Hx0; rw /rrepr => Hx1; inversion Hx1; do 2 eexists.
    have Htag : forall b1 t fs, w = Model.WPtr b1 -> base.lookup b1 h = Some (Model.Block t fs) ->
        t = Model.Closure_tag.
      move=> b1 t fs Ew Hb1; move: Hx0; rw Ew /rrepr => Hx1.
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | | | | ]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) ->
        c = prog_lpos ge (rs_lam R) l0.
      move=> b1 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by move: (Htag _ _ _ erefl Hb1); rw /Model.Closure_tag.
    * by have Et := Htag _ _ _ erefl Hb1; subst t1; case: Hpt => _ [Hc0 _].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Kf.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Af.
    * split => //; by exists ρ, defs, i, [].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Kf.
    * by move: Hk1; rw /rs_side /= (Hcode _ Hc1) Kf.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Af.
  + (* a partial application: the closure of the RESTART before the code *)
    move: Hx; rw /rrepr => Hx.
    inversion Hx as [| | |cp info env b c0 ws0 Hb Hc Hws0 Hncb| | | | | | | | | ]; subst.
    rw /= in Hc; subst c0.
    have [_ [_ [Hall _]]] := Hfc.
    have [ids [b0 [l' [st [body [st' [mx [Hdec [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd.
    rw Hl in Hl'; case: Hl' => ?; subst l'.
    have [Hg Hr] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
    have Hr' : Machine.fetch (rs_prog ge R) (prog_lpos ge (rs_lam R) l - 1) = Some (op RESTART).
      apply: Hr; apply/negP => /andP [/Nat.eqb_eq E1 /Nat.ltb_lt E2].
      have : 0 < #|args| by case: (args) Hne => [|? ?] //= _; lia.
      lia.
    have [Kp Ap] := fetch_kind_partial _ _ Hr' Hg.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by move: Hb1; rw Hb => H; inversion H.
    * by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kp.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Ap.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kp.
    * move: Hb1; rw Hb => H; injection H => *; subst.
      inversion Hws0 as [|? wf ? wargs Hwf0 Hwargs]; subst.
      have Hff := fgn_clos_fields _ _ _ _ _ Hfx.
      split; first exact: Hrd.
      exists ρ, defs, i, args; split => //; split.
      -- eexists; split; first exact: Hwf0.
         by split; [apply: vr_fix Hfc Hmo Hwf _ Huf | apply: Hff; left].
      -- by apply: (reads_of_f R sl X h _ _ _ Hws Hwargs) => y Hy; apply: Hff; right.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kp.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Ap.
- (* a cofixpoint: the block of its cell ([Repr.store_inv]), read by [wv_cofix] whether it is
     forced or not *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl| |]; subst.
  inversion Hx as [| | | | | | | | |l' b Hlb| | | ]; subst.
  have [cl0 [wa [ws [Hcl0 [Hb [Hwat Hws]]]]]] :=
    Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
  have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [Hargs [_ [_ [_ [_ [_ [_ [_ Hat]]]]]]]]]]]]]]]]] :=
    cell_cofix ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl G
      (sn_W X) (sn_sto X) l ρ defs i args (si_sto _ _ _ _ _ _ _ _ _ _ Hs) Hl.
  rw Hcl in Hcl0; case: Hcl0 => ?; subst cl0.
  have [bat [tat [wsat [Ewa [Hbat Etat]]]]] : exists bat tat wsat, wa = Model.WPtr bat /\
      base.lookup bat h = Some (Model.Block tat wsat) /\ (tat = 6 \/ tat = 7)%Z.
  { case: Hat => [E|[r [w0 [E _]]]]; rw E in Hwat;
      inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 Htg _ _| | | | | | | | | | ]; subst.
    - by exists b0, Values.atom_cofix_tag, ws0; split => //; split => //; left.
    - by exists b0, Values.atom_cofixevaluated_tag, ws0; split => //; split => //; right. }
  subst wa.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
  + by move: Hb1; rw Hb => H; inversion H.
  + by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Aacc.
  + (* [whd_accu] reads no cofixpoint atom *)
    exfalso.
    inversion Hwa as [b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2|b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2
       |b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2 _|b2 f0 f2 ba2 args2 stk2 p2 wi2 Hb2 Hba2 _
       |b2 f0 f2 ba2 args2 stk2 a2 z2 a3 stk3 Hb2 Hba2 _
       |b2 f0 f2 ba2 args2 stk2 a2 bf fc fi f2' fargs a3 stk3 Hb2 Hba2 _ _
       |b2 f0 f2 ba2 args2 stk2 n2 a2 a3 stk3 Hb2 Hba2 _]; subst;
      move: Hb2; rw Hb => -[*]; subst; move: Hba2; rw Hbat => -[Et' _]; subst; lia.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kacc.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
  + move: Hb1; rw Hb => H; injection H => *; subst.
    split; first exact: Hrd.
    exists ρ, defs, i, args; split => //.
    have [_ Hfa] := Hfs l cl (ex_intro _ _ Hlb) Hcl.
    have Hra := reads_of_f R sl X h _ _ _ Hargs Hws
      (fun y Hy => Hfa y (proj2 (stdpp.base.list_elem_of_In _ _) Hy)).
    by case: (args1) Hra => [|w0 ws0] Hra /=; [inversion Hra|].
- by case: (Hni _ erefl).
- exact: whd_val3_reads_f_arr Hok Hs Hfs Hrd Hw.
Qed.

End Fgn.

Section Cofix.
Context {cf : checker_flags} (Σ : global_env_ext) {UB : univs_bounded Σ}.
Variables (ge : glob_env) (D : odec).
Context {GG : ge_global ge}.

Definition whd_cofix_ok_f (R : rside) sl X h (d : whd3) (v : value) : Prop :=
  match d with
  | W3cofix _ cf _ =>
      forall ρ defs i args, v = Vcofix ρ defs i args -> cofix_cf_reads_fgn ge R sl X h cf ρ defs i
  | _ => True
  end.

Lemma whd_val3_cofix_ok_f (R : rside) sl X h w v d :
  rsnap ge (ccode Σ) R sl X h -> fgn_store (rs_fw R) (sn_m X) h (sn_sto X) ->
  rreads_fgn ge R sl X h w v ->
  whd_val3 (rs_side ge R) h w d -> whd_cofix_ok_f R sl X h d v.
Proof.
move=> Hs Hfs [x [Hx [Hv _]]] Hw; case: d Hw => // w0 cf0 o Hw ρ defs i args Ev; subst v.
inversion Hw as [| | | | | | | | |b c f1 ba args3 t cf' fa Hb Hia Hba Ht|]; subst.
move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl| |]; subst.
inversion Hx as [| | | | | | | | |l' b' Hlb| | | ]; subst.
have [cl0 [wa [ws [Hcl0 [Hb' [Hwat Hws]]]]]] :=
  Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [_ [Hcc [Hmo [Hwf [HFV [Huf [HW0 [Hlb' [Hat Hblk]]]]]]]]]]]]]]]]]] :=
  cell_cofix_block ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl
    (ccode Σ) (sn_W X) (sn_sto X) l ρ defs i args (si_sto _ _ _ _ _ _ _ _ _ _ Hs) Hl.
rw Hcl in Hcl0; case: Hcl0 => ?; subst cl0.
move: Hb'; rw Hb => -[*]; subst.
have [Hfat _] := Hfs l cl (ex_intro _ _ Hlb) Hcl.
exists md, lbls, tcs, FVT, fvs, l0, lb; do 7 (split => //).
case: Hat => [E|[r [w1 [E _]]]]; rw E in Hwat Hfat;
  inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 Htg Hfs0 _| | | | | | | | | | ]; subst;
  move: Hb0; rw Hba => -[_ Efs]; subst; inversion Hfs0; subst;
  (split; [done | split; [done | by apply: (fgn_block_fields _ _ _ _ Hfat); left]]).
Qed.

End Cofix.

Section Ind.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge1 D (ccode Σ) R1) (HR2 : side_ok ge2 D (ccode Σ) R2)
  (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
  (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci).
Hypothesis (Hpay : pay_inert D).
Variables (na1 na2 : nat).
Hypotheses (Hpre1 : pre_ok ge1 R1 na1) (Hpre2 : pre_ok ge2 R2 na2).

(** A saturated cofixpoint applied to fresh variables by eta: L1 has no
    value for it, the comparison goes on with the accumulator. *)
Definition cofix_junk sl k v : Prop :=
  exists ρ defs i args xs, v = Vcofix ρ defs i (args ++ xs) /\ xs <> [] /\
    vready Σ sl k (Vcofix ρ defs i args) /\ cofix_sat (Vcofix ρ defs i args) /\
    (forall x, In x xs -> exists j, x = fresh_var j).

Definition rdy sl k v : Prop := vready Σ sl k v \/ cofix_junk sl k v.

#[local] Abbreviation S1 := (rs_side ge1 R1).
#[local] Abbreviation S2 := (rs_side ge2 R2).
#[local] Abbreviation B1 := (rs_B ge1 R1).
#[local] Abbreviation B2 := (rs_B ge2 R2).
#[local] Abbreviation C3 := (conv3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CW3 := (conv_whd3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CF3 := (conv_fun3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CA3 := (conv_atom3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CS3 := (conv_stack3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CB3 := (conv_branches3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CG3 := (conv_args3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CX3 := (conv_fix3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CC3 := (conv_cofix3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CT3 := (conv_tys3_with run3_safe (compare_sort Σ) D S1 S2).
#[local] Abbreviation CFS3 := (conv_funs3_with run3_safe (compare_sort Σ) D S1 S2).

Definition sw_reads_f (ge : glob_env) (R : rside) sl X h ci ρ pt brs zw sw3 rt tc : Prop :=
  exists acc xacc xz, rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs)
       (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
     rrepr R X h xz zw /\ read_switch h zw sw3 /\ read_annot h (s3_annot sw3) rt tc /\
     fgn_inert (rs_fw R) h (Values.Vblock Values.atom_switch_tag [xacc; xz]).

Definition body_ok_f (ge : glob_env) (R : rside) sl X h K w v : Prop :=
  (rreads_fgn ge R sl X h w v /\ vready Σ sl K v /\ exists ρ n b, v = Vclos ρ n b) \/
  closure_arity3 (rs_side ge R) h w = Some 0%Z.

(** ** The motives *)

Definition M_conv pb k h1 w1 h2 w2 : Prop :=
  forall sl X1 X2 v1 v2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    rreads_fgn ge1 R1 sl X1 h1 w1 v1 -> rreads_fgn ge2 R2 sl X2 h2 w2 v2 ->
    rdy sl k v1 -> rdy sl k v2 -> rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    wok B1 (sn_m X1) h1 w1 -> wok B2 (sn_m X2) h2 w2 ->
    C3 pb k h1 w1 h2 w2.

Definition M_whd pb k h1 d1 h2 d2 : Prop :=
  forall sl X1 X2 v1 v2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    whd_reads_f ge1 R1 sl X1 h1 d1 v1 -> whd_reads_f ge2 R2 sl X2 h2 d2 v2 ->
    whd_cofix_ok_f ge1 R1 sl X1 h1 d1 v1 -> whd_cofix_ok_f ge2 R2 sl X2 h2 d2 v2 ->
    rdy sl k v1 -> rdy sl k v2 -> rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    whd_wok B1 (sn_m X1) h1 d1 -> whd_wok B2 (sn_m X2) h2 d2 ->
    CW3 pb k h1 d1 h2 d2.

Definition M_fun pb k h1 f1 h2 f2 : Prop :=
  forall sl X1 X2 v1 v2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    rreads_fgn ge1 R1 sl X1 h1 f1 v1 -> rreads_fgn ge2 R2 sl X2 h2 f2 v2 ->
    vready Σ sl k v1 -> vready Σ sl k v2 -> rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    wok B1 (sn_m X1) h1 f1 -> wok B2 (sn_m X2) h2 f2 ->
    CF3 pb k h1 f1 h2 f2.

Definition M_atom pb k h1 a1 s1 h2 a2 s2 : Prop :=
  forall sl X1 X2 la1 ls1 la2 ls2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    atom_reads ge1 R1 h1 a1 la1 -> Forall2 (zip_reads_f ge1 R1 sl X1 h1) s1 ls1 ->
    atom_reads ge2 R2 h2 a2 la2 -> Forall2 (zip_reads_f ge2 R2 sl X2 h2) s2 ls2 ->
    Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    atom_wok B1 (sn_m X1) h1 a1 -> atom_wok B2 (sn_m X2) h2 a2 ->
    (forall z, stdpp.base.elem_of z s1 -> zip_wok B1 (sn_m X1) h1 z) ->
    (forall z, stdpp.base.elem_of z s2 -> zip_wok B2 (sn_m X2) h2 z) ->
    CA3 pb k h1 a1 s1 h2 a2 s2.

Definition M_stack k h1 s1 h2 s2 : Prop :=
  forall sl X1 X2 ls1 ls2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    Forall2 (zip_reads_f ge1 R1 sl X1 h1) s1 ls1 -> Forall2 (zip_reads_f ge2 R2 sl X2 h2) s2 ls2 ->
    Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    (forall z, stdpp.base.elem_of z s1 -> zip_wok B1 (sn_m X1) h1 z) ->
    (forall z, stdpp.base.elem_of z s2 -> zip_wok B2 (sn_m X2) h2 z) ->
    CS3 k h1 s1 h2 s2.

Definition M_branches k h1 sw1 tc1 h2 sw2 tc2 rt : Prop :=
  forall sl X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    rt = rtbl_z lrt -> incl lrt (Conv.rtbl Σ ci1) -> Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 ->
    sw_reads_f ge1 R1 sl X1 h1 ci1 ρ1 pt1 brs1 zw1 sw1 rt1 tc1 ->
    sw_reads_f ge2 R2 sl X2 h2 ci2 ρ2 pt2 brs2 zw2 sw2 rt2 tc2 ->
    sw_typed Σ sl k ci1 ρ1 pt1 brs1 -> sw_typed Σ sl k ci2 ρ2 pt2 brs2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    wok B1 (sn_m X1) h1 zw1 -> wok B2 (sn_m X2) h2 zw2 ->
    CB3 k h1 sw1 tc1 h2 sw2 tc2 rt.

Definition M_args k h1 ws1 h2 ws2 : Prop :=
  forall sl X1 X2 vs1 vs2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    Forall2 (rreadsU_fgn ge1 R1 sl X1 h1) ws1 vs1 -> Forall2 (rreadsU_fgn ge2 R2 sl X2 h2) ws2 vs2 ->
    (forall v, In v vs1 -> vready Σ sl k v) -> (forall v, In v vs2 -> vready Σ sl k v) ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    (forall w, stdpp.base.elem_of w ws1 -> wok B1 (sn_m X1) h1 w) ->
    (forall w, stdpp.base.elem_of w ws2 -> wok B2 (sn_m X2) h2 w) ->
    CG3 k h1 ws1 h2 ws2.

Definition M_fix k h1 f1 h2 f2 : Prop :=
  forall sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    rreads_fgn ge1 R1 sl X1 h1 f1 (Vfix ρ1 defs1 i1 []) ->
    rreads_fgn ge2 R2 sl X2 h2 f2 (Vfix ρ2 defs2 i2 []) ->
    fix_typed Σ sl k ρ1 defs1 i1 args1 -> fix_typed Σ sl k ρ2 defs2 i2 args2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    wok B1 (sn_m X1) h1 f1 -> wok B2 (sn_m X2) h2 f2 ->
    CX3 k h1 f1 h2 f2.

Definition M_cofix k h1 cf1 h2 cf2 : Prop :=
  forall sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    cofix_cf_reads_fgn ge1 R1 sl X1 h1 cf1 ρ1 defs1 i1 ->
    cofix_cf_reads_fgn ge2 R2 sl X2 h2 cf2 ρ2 defs2 i2 ->
    cofix_typed Σ sl k ρ1 defs1 i1 args1 -> cofix_typed Σ sl k ρ2 defs2 i2 args2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    wok B1 (sn_m X1) h1 cf1 -> wok B2 (sn_m X2) h2 cf2 ->
    CC3 k h1 cf1 h2 cf2.

Definition ty_ok (ge : glob_env) (R : rside) na sl k (hr : heap * Model.word) (vt : value) : Prop :=
  exists X, rsnap ge (ccode Σ) R sl X hr.1 /\ rreads_fgn ge R sl X hr.1 hr.2 vt /\
    vready Σ sl k vt /\ rgood ge R na X hr.1 /\ wok (rs_B ge R) (sn_m X) hr.1 hr.2.

Definition M_tys k tys1 tys2 : Prop :=
  forall sl vts1 vts2,
    Forall2 (ty_ok ge1 R1 na1 sl k) tys1 vts1 -> Forall2 (ty_ok ge2 R2 na2 sl k) tys2 vts2 ->
    CT3 k tys1 tys2.

Definition M_funs k h1 bs1 h2 bs2 : Prop :=
  forall sl X1 X2 vs1 vs2,
    rsnap ge1 (ccode Σ) R1 sl X1 h1 -> rsnap ge2 (ccode Σ) R2 sl X2 h2 ->
    Forall2 (body_ok_f ge1 R1 sl X1 h1 k) bs1 vs1 -> Forall2 (body_ok_f ge2 R2 sl X2 h2 k) bs2 vs2 ->
    rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
    (forall w, stdpp.base.elem_of w bs1 -> wok B1 (sn_m X1) h1 w) ->
    (forall w, stdpp.base.elem_of w bs2 -> wok B2 (sn_m X2) h2 w) ->
    CFS3 k h1 bs1 h2 bs2.

(** ** One side *)

Lemma rdy_scrut sl k v : rdy sl k v -> forall la args, v = Vaccu la args -> scrut_ok sl la.
Proof.
case=> [Hy|[ρ [defs [i [args [xs [-> _]]]]]]] la args' E //.
by subst v; apply: aready_scrut; exact: (vready_accu_inv Σ sl _ _ _ Hy).1.
Qed.

Lemma rdy_vready sl k v : rdy sl k v -> (forall ρ defs i args, v <> Vcofix ρ defs i args) ->
  vready Σ sl k v.
Proof. by case=> // [[ρ [defs [i [args [xs [E _]]]]]]] N; case: (N _ _ _ _ E). Qed.

Lemma side_whd (ge : glob_env) {GG : ge_global ge} (R : rside) na sl X h w v d k :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R sl X h -> rreads_fgn ge R sl X h w v ->
  rdy sl k v -> rgood ge R na X h -> wok (rs_B ge R) (sn_m X) h w ->
  whd_val3 (rs_side ge R) h w d ->
  whd_reads_f ge R sl X h d v /\ whd_cofix_ok_f ge R sl X h d v /\ whd_wok (rs_B ge R) (sn_m X) h d.
Proof.
move=> Hok Hs Hr Hy [Hco [_ [Hfs _]]] Hw Hd.
split; first apply: (whd_val3_reads_f ge D (ccode Σ) R sl X h w v d Hok Hs Hfs Hr (rdy_scrut _ _ _ Hy)
  (rreads_not_uinst ge _ _ _ _ _ _ (rreads_fgn_r _ _ _ _ _ _ _ Hr)) Hd).
split; first exact: (whd_val3_cofix_ok_f Σ ge R sl X h w v d Hs Hfs Hr Hd).
exact: whd_val_wok Hco Hw Hd.
Qed.

Lemma case_whd pb k h1 w1 h2 w2 d1 d2 :
  whd_val3 S1 h1 w1 d1 -> whd_val3 S2 h2 w2 d2 ->
  M_whd pb k h1 d1 h2 d2 -> M_conv pb k h1 w1 h2 w2.
Proof.
move=> Hd1 Hd2 IH sl X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 Hy1 Hy2 Hg1 Hg2 Hw1 Hw2.
have [Hf1 [Hc1 Hk1]] := side_whd ge1 R1 na1 sl X1 h1 w1 v1 d1 k HR1 Hs1 Hr1 Hy1 Hg1 Hw1 Hd1.
have [Hf2 [Hc2 Hk2]] := side_whd ge2 R2 na2 sl X2 h2 w2 v2 d2 k HR2 Hs2 Hr2 Hy2 Hg2 Hw2 Hd2.
apply: c3_whd Hd1 Hd2 _.
exact: (IH sl X1 X2 v1 v2).
Qed.

Lemma case_prod pb k h1 d1 c1 h2 d2 c2 :
  M_conv Conv k h1 d1 h2 d2 -> M_fun pb k h1 c1 h2 c2 -> M_whd pb k h1 (W3prod d1 c1) h2 (W3prod d2 c2).
Proof.
move=> IHd IHc sl X1 X2 v1 v2 Hs1 Hs2 [vd1 [vc1 [-> [Hd1 Hc1]]]] [vd2 [vc2 [-> [Hd2 Hc2]]]] _ _
  Hy1 Hy2 Hg1 Hg2 [Hwd1 Hwc1] [Hwd2 Hwc2].
have R1y := vready_block Σ _ _ _ _ (rdy_vready _ _ _ Hy1 ltac:(by [])).
have R2y := vready_block Σ _ _ _ _ (rdy_vready _ _ _ Hy2 ltac:(by [])).
apply: cw3_prod.
- by apply: (IHd sl X1 X2 vd1 vd2) => //; left; [apply: R1y|apply: R2y]; left.
- by apply: (IHc sl X1 X2 vc1 vc2) => //; [apply: R1y|apply: R2y]; right; left.
Qed.

Lemma case_fun pb k h1 f1 h2 f2 :
  M_fun Conv k h1 f1 h2 f2 -> M_whd pb k h1 (W3fun f1) h2 (W3fun f2).
Proof.
move=> IH sl X1 X2 v1 v2 Hs1 Hs2 [Hr1 [ρ1 [n1 [b1 E1]]]] [Hr2 [ρ2 [n2 [b2 E2]]]] _ _ Hy1 Hy2 Hg1 Hg2
  Hw1 Hw2.
subst v1 v2; apply: cw3_fun.
apply: (IH sl X1 X2 _ _ Hs1 Hs2 Hr1 Hr2) => //.
- exact: (rdy_vready _ _ _ Hy1 ltac:(by [])).
- exact: (rdy_vready _ _ _ Hy2 ltac:(by [])).
Qed.

Lemma case_const pb k h1 h2 n : M_whd pb k h1 (W3const n) h2 (W3const n).
Proof. by move=> *; apply: cw3_const. Qed.

Lemma case_block pb k h1 h2 tag fs1 fs2 :
  M_args k h1 fs1 h2 fs2 -> M_whd pb k h1 (W3block tag fs1) h2 (W3block tag fs2).
Proof.
move=> IH sl X1 X2 v1 v2 Hs1 Hs2 [t1 [vs1 [-> [_ [_ [_ /Forall2_rreads_fgn_U Hf1]]]]]]
  [t2 [vs2 [-> [_ [_ [_ /Forall2_rreads_fgn_U Hf2]]]]]] _ _ Hy1 Hy2 Hg1 Hg2 Hw1 Hw2.
have {}Hy1 := vready_block Σ _ _ _ _ (rdy_vready _ _ _ Hy1 ltac:(by [])).
have {}Hy2 := vready_block Σ _ _ _ _ (rdy_vready _ _ _ Hy2 ltac:(by [])).
apply: cw3_block; apply: (IH sl X1 X2 _ _ Hs1 Hs2 Hf1 Hf2) => //; rw /nest_fields.
- case: Nat.ltb => /=; first exact: Hy1.
  by move=> v [<-|Hv]; [exact: rd_int|exact: Hy1].
- case: Nat.ltb => /=; first exact: Hy2.
  by move=> v [<-|Hv]; [exact: rd_int|exact: Hy2].
Qed.

Lemma case_accu pb k h1 w1 a1 s1 h2 w2 a2 s2 :
  conv_atom3 (compare_sort Σ) D S1 S2 pb k h1 a1 s1 h2 a2 s2 ->
  M_atom pb k h1 a1 s1 h2 a2 s2 -> M_whd pb k h1 (W3accu w1 a1 s1) h2 (W3accu w2 a2 s2).
Proof.
move=> Hca IH sl X1 X2 v1 v2 Hs1 Hs2 [_ [la1 [args1 [lh1 [ls1 [E1 [Ew1 Hr1]]]]]]]
  [_ [la2 [args2 [lh2 [ls2 [E2 [Ew2 Hr2]]]]]]] _ _ Hy1 Hy2 Hg1 Hg2 [_ [Ha1 Hz1]] [_ [Ha2 Hz2]].
subst v1 v2.
have [/Hr1 [Hb1 Hl1] /Hr2 [Hb2 Hl2]] := conv_atom3_inst_ok D _ _ _ _ _ _ _ _ _ _ _ Hca.
have Hy1' := accu_vready Σ sl _ _ _ _ _ (rdy_vready _ _ _ Hy1 ltac:(by [])) Ew1.
have Hy2' := accu_vready Σ sl _ _ _ _ _ (rdy_vready _ _ _ Hy2 ltac:(by [])) Ew2.
apply: cw3_accu.
exact: (IH sl X1 X2 lh1 ls1 lh2 ls2).
Qed.

Lemma case_fix pb k h1 w1 f1 h2 w2 f2 :
  M_fix k h1 f1 h2 f2 -> M_whd pb k h1 (W3fix w1 f1 None) h2 (W3fix w2 f2 None).
Proof.
move=> IH sl X1 X2 v1 v2 Hs1 Hs2 [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]]
  [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]] _ _ Hy1 Hy2 Hg1 Hg2 [_ [Hw1 _]] [_ [Hw2 _]].
subst v1 v2 args1 args2.
have := rdy_vready _ _ _ Hy1 ltac:(by []); have := rdy_vready _ _ _ Hy2 ltac:(by []).
move=> Hy2' Hy1'.
inversion Hy1' as [| | | |? ? ? ? Hft1 _| | |]; inversion Hy2' as [| | | |? ? ? ? Hft2 _| | |]; subst.
apply: cw3_fix.
exact: (IH sl X1 X2 ρ1 defs1 i1 [] ρ2 defs2 i2 []).
Qed.

Lemma case_fix_app pb k h1 w1 f1 a1 h2 w2 f2 a2 :
  length a1 = length a2 -> M_fix k h1 f1 h2 f2 -> M_args k h1 a1 h2 a2 ->
  M_whd pb k h1 (W3fix w1 f1 (Some a1)) h2 (W3fix w2 f2 (Some a2)).
Proof.
move=> Hl IHf IHa sl X1 X2 v1 v2 Hs1 Hs2 [_ [ρ1 [defs1 [i1 [args1 [E1 [Hf1 Ea1]]]]]]]
  [_ [ρ2 [defs2 [i2 [args2 [E2 [Hf2 Ea2]]]]]]] _ _ Hy1 Hy2 Hg1 Hg2 [_ [Hw1 Ha1]] [_ [Hw2 Ha2]].
subst v1 v2.
have := rdy_vready _ _ _ Hy1 ltac:(by []); have := rdy_vready _ _ _ Hy2 ltac:(by []).
move=> Hy2' Hy1'.
inversion Hy1' as [| | | |? ? ? ? Hft1 Hya1| | |]; inversion Hy2' as [| | | |? ? ? ? Hft2 Hya2| | |]; subst.
apply: cw3_fix_app => //.
- exact: (IHf sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2).
- exact: (IHa sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ea1)
    (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ea2) Hya1 Hya2 Hg1 Hg2 (Ha1 _ erefl) (Ha2 _ erefl)).
Qed.

(** The cofixpoint of a ready or junk value, and its arguments. *)
Lemma rdy_cofix sl k ρ defs i args :
  rdy sl k (Vcofix ρ defs i args) ->
  exists args0, cofix_typed Σ sl k ρ defs i args0 /\ (forall v, In v args -> vready Σ sl k v) /\
    (args = [] -> args0 = []).
Proof.
case=> [Hy|[ρ' [defs' [i' [args0 [xs [E [Hxs [Hy [_ Hf]]]]]]]]]].
- inversion Hy as [| | | | |? ? ? ? Hct Hya| |]; subst.
  by exists args; split.
- case: E => ? ? ? Ea; subst.
  inversion Hy as [| | | | |? ? ? ? Hct Hya| |]; subst.
  exists args0; split => //; split.
  + move=> v; rw in_app_iff => -[Hv|Hv]; first exact: Hya.
    by have [j ->] := Hf _ Hv; exact: vready_fresh.
  + by move=> /app_eq_nil [].
Qed.

Lemma case_cofix pb k h1 w1 cf1 h2 w2 cf2 :
  M_cofix k h1 cf1 h2 cf2 -> M_whd pb k h1 (W3cofix w1 cf1 None) h2 (W3cofix w2 cf2 None).
Proof.
move=> IH sl X1 X2 v1 v2 Hs1 Hs2 [_ [ρ1 [defs1 [i1 [args1 [E1 Ea1]]]]]]
  [_ [ρ2 [defs2 [i2 [args2 [E2 Ea2]]]]]] Hc1 Hc2 Hy1 Hy2 Hg1 Hg2 [_ [Hw1 _]] [_ [Hw2 _]].
subst v1 v2 args1 args2.
have [a1 [Hct1 _]] := rdy_cofix _ _ _ _ _ _ Hy1.
have [a2 [Hct2 _]] := rdy_cofix _ _ _ _ _ _ Hy2.
apply: cw3_cofix.
exact: (IH sl X1 X2 ρ1 defs1 i1 a1 ρ2 defs2 i2 a2 Hs1 Hs2 (Hc1 _ _ _ _ erefl) (Hc2 _ _ _ _ erefl)).
Qed.

Lemma case_cofix_app pb k h1 w1 cf1 a1 h2 w2 cf2 a2 :
  length a1 = length a2 -> M_cofix k h1 cf1 h2 cf2 -> M_args k h1 a1 h2 a2 ->
  M_whd pb k h1 (W3cofix w1 cf1 (Some a1)) h2 (W3cofix w2 cf2 (Some a2)).
Proof.
move=> Hl IHc IHa sl X1 X2 v1 v2 Hs1 Hs2 [_ [ρ1 [defs1 [i1 [args1 [E1 Ea1]]]]]]
  [_ [ρ2 [defs2 [i2 [args2 [E2 Ea2]]]]]] Hc1 Hc2 Hy1 Hy2 Hg1 Hg2 [_ [Hw1 Ha1]] [_ [Hw2 Ha2]].
subst v1 v2.
have [b1 [Hct1 [Hya1 _]]] := rdy_cofix _ _ _ _ _ _ Hy1.
have [b2 [Hct2 [Hya2 _]]] := rdy_cofix _ _ _ _ _ _ Hy2.
apply: cw3_cofix_app => //.
- exact: (IHc sl X1 X2 ρ1 defs1 i1 b1 ρ2 defs2 i2 b2 Hs1 Hs2 (Hc1 _ _ _ _ erefl) (Hc2 _ _ _ _ erefl)).
- exact: (IHa sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ea1)
    (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ea2) Hya1 Hya2 Hg1 Hg2 (Ha1 _ erefl) (Ha2 _ erefl)).
Qed.

Lemma case_array pb k h1 es1 d1 h2 es2 d2 :
  length es1 = length es2 -> M_args k h1 es1 h2 es2 -> M_conv Conv k h1 d1 h2 d2 ->
  M_whd pb k h1 (W3array es1 d1) h2 (W3array es2 d2).
Proof.
move=> Hl IHa IHd sl X1 X2 v1 v2 Hs1 Hs2 [vs1 [vd1 [-> [He1 Hd1]]]] [vs2 [vd2 [-> [He2 Hd2]]]] _ _
  Hy1 Hy2 Hg1 Hg2 [Hwe1 Hwd1] [Hwe2 Hwd2].
have := rdy_vready _ _ _ Hy1 ltac:(by []); have := rdy_vready _ _ _ Hy2 ltac:(by []).
move=> Hr2 Hr1; inversion Hr1 as [| | | | | | |? ? Hye1 Hyd1]; inversion Hr2 as [| | | | | | |? ? Hye2 Hyd2];
  subst.
apply: cw3_array => //.
- exact: (IHa sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_fgn_U _ _ _ _ _ _ _ He1)
    (Forall2_rreads_fgn_U _ _ _ _ _ _ _ He2) Hye1 Hye2 Hg1 Hg2 Hwe1 Hwe2).
- by apply: (IHd sl X1 X2 vd1 vd2) => //; left.
Qed.

Lemma whd_head_f (ge : glob_env) (R : rside) sl X h d v :
  whd_reads_f ge R sl X h d v -> forall w, whd_head d = Some w -> rreads_fgn ge R sl X h w v.
Proof.
case: d => //=.
- by move=> f [Hf _] w [<-].
- by move=> w0 a stk [Hw _] w [<-].
- by move=> w0 f o [Hw _] w [<-].
- by move=> w0 cw o [Hw _] w [<-].
Qed.

Lemma whd_reads_f_cofix (ge : glob_env) (R : rside) sl X h d ρ defs i args :
  whd_reads_f ge R sl X h d (Vcofix ρ defs i args) ->
  exists w cw o, d = W3cofix w cw o /\ rreads_fgn ge R sl X h w (Vcofix ρ defs i args).
Proof.
case: d => /=.
- by move=> ? ? [? [? [E _]]].
- by move=> ? [_ [? [? [? E]]]].
- by move=> n [? [E _]].
- by move=> ? ? [? [? [E _]]].
- by move=> ? ? ? [_ [? [? [? [? [E _]]]]]].
- by move=> ? ? ? [_ [? [? [? [? [E _]]]]]].
- by move=> w cw o [Hw _]; exists w, cw, o.
- by move=> ? ? [? [? [E _]]].
Qed.


(** One side of [cw3_eta]. *)
Lemma side_eta (ge : glob_env) {GG : ge_global ge} (R : rside) na sl X h k d h' r v :
  side_ok ge D (ccode Σ) R -> pre_ok ge R na -> rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h ->
  whd_wok (rs_B ge R) (sn_m X) h d -> rdy sl k v -> whd_reads_f ge R sl X h d v ->
  apply_whd3 D (rs_side ge R) h k d h' r ->
  apply_whd3_with run3_safe D (rs_side ge R) h k d h' r /\
  exists X' w, rsnap ge (ccode Σ) R sl X' h' /\ rreads_fgn ge R sl X' h' r w /\ rdy sl (S k) w /\
    rgood ge R na X' h' /\ wok (rs_B ge R) (sn_m X') h' r.
Proof.
move=> Hok Hp Hs Hg Hwd Hy Hd Ha.
have Hgd := so_const_gd _ _ _ _ Hok.
have Hjunk : forall ρ defs i args0 xs, v = Vcofix ρ defs i (args0 ++ xs) ->
    vready Σ sl k (Vcofix ρ defs i args0) -> cofix_sat (Vcofix ρ defs i args0) ->
    (forall x, In x xs -> exists j, x = fresh_var j) ->
    apply_whd3_with run3_safe D (rs_side ge R) h k d h' r /\
    exists X' w, rsnap ge (ccode Σ) R sl X' h' /\ rreads_fgn ge R sl X' h' r w /\ rdy sl (S k) w /\
      rgood ge R na X' h' /\ wok (rs_B ge R) (sn_m X') h' r.
{ move=> ρ defs i args0 xs Ev Hy0 Hsat Hxs; subst v.
  have [w [cw [o [Ed Hr]]]] := whd_reads_f_cofix _ _ _ _ _ _ _ _ _ _ Hd; subst d.
  have [Ha' Hpost] := cofix_app_pre ge D (ccode Σ) R na Hok Hp Hpay sl X h k w cw o h' r ρ defs i
    (args0 ++ xs) Hr Hs Hg (proj1 Hwd) Ha.
  split => //.
  have [X' [_ [Hs' [Hr' [Hg' Hw']]]]] := Hpost.
  exists X', (Vcofix ρ defs i (args0 ++ xs ++ [fresh_var k])); rw -app_assoc in Hr'.
  do 2 (split => //); split => //.
  right; exists ρ, defs, i, args0, (xs ++ [fresh_var k]); split => //; split; first by case: (xs).
  split; first by rw -Nat.add_1_r; exact: vready_weaken.
  split => // x; rw in_app_iff => -[Hx|[<-|//]]; [exact: Hxs|by exists k]. }
case: Hy => [Hy|[ρ [defs [i [args0 [xs [Ev [_ [Hy0 [Hsat Hxs]]]]]]]]]]; last exact: Hjunk Ev Hy0 Hsat Hxs.
case: (eta_ok_or_sat v) => [He|[ρ [defs [i [args [Ev Hsat]]]]]].
- have [Ha' [w [_ [Hpost [Hy' _]]]]] := eta_side_pre Σ wfΣ Hmk HPT ge ge D Hgd Hpay R na Hok Hp sl X h k d
    h' r v Hs Hg Hwd Hy (whd_reads_f_r _ _ _ _ _ _ _ Hd) (whd_head_f _ _ _ _ _ _ _ Hd) He Ha.
  split => //.
  have [X' [_ [Hs' [Hr' [Hg' Hw']]]]] := Hpost.
  by exists X', w; do 2 (split => //); split => //; left.
- apply: (Hjunk ρ defs i args []); first by rw app_nil_r.
  + by rw -Ev.
  + by exists ρ, defs, i, args.
  + by [].
Qed.

Lemma case_eta pb k h1 d1 h2 d2 h1' r1 h2' r2 :
  xorb (is_fun3 d1) (is_fun3 d2) = true ->
  apply_whd3 D S1 h1 k d1 h1' r1 -> apply_whd3 D S2 h2 k d2 h2' r2 ->
  M_conv Conv (S k) h1' r1 h2' r2 -> M_whd pb k h1 d1 h2 d2.
Proof.
move=> Hx Ha1 Ha2 IH sl X1 X2 v1 v2 Hs1 Hs2 Hd1 Hd2 _ _ Hy1 Hy2 Hg1 Hg2 Hw1 Hw2.
have [HA1 [X1' [w1 [Hs1' [Hr1 [Hy1' [Hg1' Hw1']]]]]]] :=
  side_eta ge1 R1 na1 sl X1 h1 k d1 h1' r1 v1 HR1 Hpre1 Hs1 Hg1 Hw1 Hy1 Hd1 Ha1.
have [HA2 [X2' [w2 [Hs2' [Hr2 [Hy2' [Hg2' Hw2']]]]]]] :=
  side_eta ge2 R2 na2 sl X2 h2 k d2 h2' r2 v2 HR2 Hpre2 Hs2 Hg2 Hw2 Hy2 Hd2 Ha2.
apply: (cw3_eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx HA1 HA2).
exact: (IH sl X1' X2' w1 w2).
Qed.

Lemma case_cf3 pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 :
  whd_val3 S1 h1 f1 (W3fun f1) -> whd_val3 S2 h2 f2 (W3fun f2) ->
  closure_arity3 S1 h1 f1 = Some a1 -> closure_arity3 S2 h2 f2 = Some a2 ->
  (0 < Z.min a1 a2)%Z ->
  apply_fresh3 D S1 h1 f1 k (Z.to_nat (Z.min a1 a2)) h1' r1 ->
  apply_fresh3 D S2 h2 f2 k (Z.to_nat (Z.min a1 a2)) h2' r2 ->
  M_conv pb (k + Z.to_nat (Z.min a1 a2)) h1' r1 h2' r2 -> M_fun pb k h1 f1 h2 f2.
Proof.
move=> Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 IH sl X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
have [[_ [ρ1 [n1 [b1 E1]]]] _] := side_whd ge1 R1 na1 sl X1 h1 f1 v1 _ k HR1 Hs1 Hr1 (or_introl Hy1) Hg1 Hk1 Hw1.
have [[_ [ρ2 [n2 [b2 E2]]]] _] := side_whd ge2 R2 na2 sl X2 h2 f2 v2 _ k HR2 Hs2 Hr2 (or_introl Hy2) Hg2 Hk2 Hw2.
subst v1 v2.
have [Ea1 Hn1] := clos_arity_reads Σ ge1 D R1 sl X1 h1 f1 ρ1 n1 b1 a1 HR1 (rreads_fgn_r _ _ _ _ _ _ _ Hr1) Ha1.
have [Ea2 Hn2] := clos_arity_reads Σ ge2 D R2 sl X2 h2 f2 ρ2 n2 b2 a2 HR2 (rreads_fgn_r _ _ _ _ _ _ _ Hr2) Ha2.
have Em : Z.to_nat (Z.min a1 a2) = Nat.min n1 n2 by subst; lia.
have Hgd1 := so_const_gd _ _ _ _ HR1; have Hgd2 := so_const_gd _ _ _ _ HR2.
move: (Hap1) (Hap2); rw Em => Hap1' Hap2'.
have [HA1 [w1 [_ [[X1' [_ [Hs1' [Hr1' [Hg1' Hw1']]]]] Hy1']]]] :=
  fun_side_pre Σ wfΣ Hmk HPT ge1 ge1 D Hgd1 Hpay R1 na1 HR1 Hpre1 sl X1 h1 k f1 ρ1 n1 b1 (Nat.min n1 n2)
    h1' r1 Hs1 Hg1 Hk1 Hy1 Hr1 ltac:(lia) ltac:(lia) Hap1'.
have [HA2 [w2 [_ [[X2' [_ [Hs2' [Hr2' [Hg2' Hw2']]]]] Hy2']]]] :=
  fun_side_pre Σ wfΣ Hmk HPT ge2 ge2 D Hgd2 Hpay R2 na2 HR2 Hpre2 sl X2 h2 k f2 ρ2 n2 b2 (Nat.min n1 n2)
    h2' r2 Hs2 Hg2 Hk2 Hy2 Hr2 ltac:(lia) ltac:(lia) Hap2'.
rw -Em in HA1 HA2 Hy1' Hy2'.
apply: (cf3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw1 Hw2 Ha1 Ha2 Hm HA1 HA2).
exact: (IH sl X1' X2' w1 w2 Hs1' Hs2' Hr1' Hr2' (or_introl Hy1') (or_introl Hy2')).
Qed.

Lemma elem_of_tail {A} (x y : A) l : stdpp.base.elem_of x l -> stdpp.base.elem_of x (y :: l).
Proof. exact: stdpp.base.list_elem_of_further. Qed.

Lemma elem_of_head {A} (x : A) l : stdpp.base.elem_of x (x :: l).
Proof. exact: stdpp.base.list_elem_of_here. Qed.

Lemma case_atom_ind pb k h1 p1 s1 h2 p2 s2 ind :
  dec_ind D p1 = Some ind -> dec_ind D p2 = Some ind -> compare_stack3 s1 s2 = true ->
  M_stack k h1 s1 h2 s2 -> M_atom pb k h1 (A3ind p1) s1 h2 (A3ind p2) s2.
Proof.
move=> Hp1 Hp2 Hc IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 _ Hz1 _ Hz2 Hy1 Hy2 Hg1 Hg2 _ _ Hk1 Hk2.
by apply: ca3_ind Hp1 Hp2 Hc _; exact: (IH sl X1 X2 ls1 ls2).
Qed.

Lemma case_atom_rel pb k h1 a1 s1 h2 a2 s2 n :
  id_level3 D h1 a1 n -> id_level3 D h2 a2 n -> compare_stack3 s1 s2 = true ->
  M_stack k h1 s1 h2 s2 -> M_atom pb k h1 a1 s1 h2 a2 s2.
Proof.
move=> Hp1 Hp2 Hc IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 _ Hz1 _ Hz2 Hy1 Hy2 Hg1 Hg2 _ _ Hk1 Hk2.
by apply: ca3_rel Hp1 Hp2 Hc _; exact: (IH sl X1 X2 ls1 ls2).
Qed.

Lemma case_atom_const pb k h1 p1 s1 h2 p2 s2 kn :
  dec_const D h1 p1 = Some kn -> dec_const D h2 p2 = Some kn -> compare_stack3 s1 s2 = true ->
  M_stack k h1 s1 h2 s2 -> M_atom pb k h1 (A3id p1) s1 h2 (A3id p2) s2.
Proof.
move=> Hp1 Hp2 Hc IH sl X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 _ Hz1 _ Hz2 Hy1 Hy2 Hg1 Hg2 _ _ Hk1 Hk2.
by apply: ca3_const Hp1 Hp2 Hc _; exact: (IH sl X1 X2 ls1 ls2).
Qed.

Lemma case_atom_sort pb k h1 p1 s1 h2 p2 s2 so1 so2 :
  dec_sort D p1 = Some so1 -> dec_sort D p2 = Some so2 -> compare_sort Σ pb so1 so2 ->
  M_atom pb k h1 (A3sort p1) s1 h2 (A3sort p2) s2.
Proof. by move=> Hp1 Hp2 Hso ? *; apply: ca3_sort Hp1 Hp2 Hso. Qed.

Lemma case_atom_sort_inst pb k h1 a1 s1 h2 a2 s2 so1 so2 :
  sort3 D h1 a1 so1 -> sort3 D h2 a2 so2 -> compare_sort Σ pb so1 so2 ->
  M_atom pb k h1 a1 s1 h2 a2 s2.
Proof. by move=> Hp1 Hp2 Hso ? *; apply: ca3_sort_inst Hp1 Hp2 Hso. Qed.

(** The stack and the arguments after the instance of a polymorphic
    constant or inductive. *)
Lemma inst_stack_args (ge : glob_env) (R : rside) sl X h k m a args s lz :
  Forall2 (zip_reads_f ge R sl X h) (Z3app (a :: args) :: s) lz ->
  Forall (zip_vready Σ sl k) lz ->
  (forall z, stdpp.base.elem_of z (Z3app (a :: args) :: s) -> zip_wok (rs_B ge R) m h z) ->
  exists lz' vargs, Forall2 (zip_reads_f ge R sl X h) s lz' /\ Forall (zip_vready Σ sl k) lz' /\
    (forall z, stdpp.base.elem_of z s -> zip_wok (rs_B ge R) m h z) /\
    Forall2 (rreadsU_fgn ge R sl X h) args vargs /\ (forall v, In v vargs -> vready Σ sl k v) /\
    (forall w, stdpp.base.elem_of w args -> wok (rs_B ge R) m h w).
Proof.
move=> Hz Hy Hk.
inversion Hz as [|? z ? lz' Hza Hzs]; subst; clear Hz.
inversion Hy as [|? ? Hya Hys]; subst; clear Hy.
case: z Hza Hya => //= vs Hv Hya.
inversion Hv as [|? v ? vargs Hr Hrs]; subst.
exists lz', vargs; split => //; split => //; split; first by move=> z Hz'; apply: Hk; apply: elem_of_tail.
split => //; split; first by move=> v' Hv'; apply: Hya; right.
by move=> w Hw; apply: (Hk _ (elem_of_head _ _)); apply: elem_of_tail.
Qed.

Lemma case_atom_const_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 :
  dec_const D h1 p1 = Some kn -> dec_const D h2 p2 = Some kn ->
  compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true ->
  dec_inst (dec_level D) h1 a1 = Some ls1 -> dec_inst (dec_level D) h2 a2 = Some ls2 ->
  inst_conv3 (compare_sort Σ) ls1 ls2 ->
  M_stack k h1 s1 h2 s2 -> M_args k h1 args1 h2 args2 ->
  M_atom pb k h1 (A3id p1) (Z3app (a1 :: args1) :: s1) h2 (A3id p2) (Z3app (a2 :: args2) :: s2).
Proof.
move=> Hp1 Hp2 Hc Hi1 Hi2 Hic IHs IHa sl X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 _ Hz1 _ Hz2 Hy1 Hy2 Hg1 Hg2
  _ _ Hk1 Hk2.
have [lz1' [vargs1 [Hz1' [Hy1' [Hk1' [Hr1 [Hya1 Hwa1]]]]]]] := inst_stack_args _ _ _ _ _ _ _ _ _ _ _ Hz1 Hy1 Hk1.
have [lz2' [vargs2 [Hz2' [Hy2' [Hk2' [Hr2 [Hya2 Hwa2]]]]]]] := inst_stack_args _ _ _ _ _ _ _ _ _ _ _ Hz2 Hy2 Hk2.
apply: ca3_const_inst Hp1 Hp2 Hc Hi1 Hi2 Hic _ _.
- exact: (IHs sl X1 X2 lz1' lz2').
- exact: (IHa sl X1 X2 vargs1 vargs2).
Qed.

Lemma case_atom_ind_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 :
  dec_ind D p1 = Some ind -> dec_ind D p2 = Some ind ->
  compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true ->
  dec_inst (dec_level D) h1 a1 = Some ls1 -> dec_inst (dec_level D) h2 a2 = Some ls2 ->
  inst_conv3 (compare_sort Σ) ls1 ls2 ->
  M_stack k h1 s1 h2 s2 -> M_args k h1 args1 h2 args2 ->
  M_atom pb k h1 (A3ind p1) (Z3app (a1 :: args1) :: s1) h2 (A3ind p2) (Z3app (a2 :: args2) :: s2).
Proof.
move=> Hp1 Hp2 Hc Hi1 Hi2 Hic IHs IHa sl X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 _ Hz1 _ Hz2 Hy1 Hy2 Hg1 Hg2
  _ _ Hk1 Hk2.
have [lz1' [vargs1 [Hz1' [Hy1' [Hk1' [Hr1 [Hya1 Hwa1]]]]]]] := inst_stack_args _ _ _ _ _ _ _ _ _ _ _ Hz1 Hy1 Hk1.
have [lz2' [vargs2 [Hz2' [Hy2' [Hk2' [Hr2 [Hya2 Hwa2]]]]]]] := inst_stack_args _ _ _ _ _ _ _ _ _ _ _ Hz2 Hy2 Hk2.
apply: ca3_ind_inst Hp1 Hp2 Hc Hi1 Hi2 Hic _ _.
- exact: (IHs sl X1 X2 lz1' lz2').
- exact: (IHa sl X1 X2 vargs1 vargs2).
Qed.

Lemma case_stack_nil k h1 h2 : M_stack k h1 [] h2 [].
Proof. by move=> *; apply: cs3_nil. Qed.

(** The head and the tail of a stack. *)
Lemma stack_cons (ge : glob_env) (R : rside) sl X h k m z s lz :
  Forall2 (zip_reads_f ge R sl X h) (z :: s) lz -> Forall (zip_vready Σ sl k) lz ->
  (forall z', stdpp.base.elem_of z' (z :: s) -> zip_wok (rs_B ge R) m h z') ->
  exists l lz', lz = l :: lz' /\ zip_reads_f ge R sl X h z l /\ zip_vready Σ sl k l /\
    zip_wok (rs_B ge R) m h z /\
    Forall2 (zip_reads_f ge R sl X h) s lz' /\ Forall (zip_vready Σ sl k) lz' /\
    (forall z', stdpp.base.elem_of z' s -> zip_wok (rs_B ge R) m h z').
Proof.
move=> Hz Hy Hk.
inversion Hz as [|? l ? lz' Hza Hzs]; subst; clear Hz.
inversion Hy as [|? ? Hya Hys]; subst.
exists l, lz'; do 3 (split => //); split; first exact: (Hk _ (elem_of_head _ _)).
do 2 (split => //).
by move=> z' Hz'; apply: Hk; apply: elem_of_tail.
Qed.

Lemma case_stack_app k h1 a1 s1 h2 a2 s2 :
  M_args k h1 a1 h2 a2 -> M_stack k h1 s1 h2 s2 ->
  M_stack k h1 (Z3app a1 :: s1) h2 (Z3app a2 :: s2).
Proof.
move=> IHa IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
have [l1 [ls1' [E1 [Hz1 [Hl1 [Hw1 [H1' [Hy1' Hk1']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H1 Hy1 Hk1.
have [l2 [ls2' [E2 [Hz2 [Hl2 [Hw2 [H2' [Hy2' Hk2']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H2 Hy2 Hk2.
subst; clear H1 H2 Hy1 Hy2.
case: l1 Hz1 Hl1 => // vs1 /= Hz1 Hl1; case: l2 Hz2 Hl2 => // vs2 /= Hz2 Hl2.
apply: cs3_app.
- exact: (IHa sl X1 X2 vs1 vs2).
- exact: (IHs sl X1 X2 ls1' ls2').
Qed.

Lemma case_stack_fix k h1 f1 a1 s1 h2 f2 a2 s2 :
  M_fix k h1 f1 h2 f2 -> M_args k h1 a1 h2 a2 -> M_stack k h1 s1 h2 s2 ->
  M_stack k h1 (Z3fix f1 a1 :: s1) h2 (Z3fix f2 a2 :: s2).
Proof.
move=> IHf IHa IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
have [l1 [ls1' [E1 [Hz1 [Hl1 [Hw1 [H1' [Hy1' Hk1']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H1 Hy1 Hk1.
have [l2 [ls2' [E2 [Hz2 [Hl2 [Hw2 [H2' [Hy2' Hk2']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H2 Hy2 Hk2.
subst; clear H1 H2 Hy1 Hy2.
case: l1 Hz1 Hl1 => [?|ρ1 defs1 i1 args1|? ? ? ?|?] //= [Hf1 Ha1] [Hft1 Hya1].
case: l2 Hz2 Hl2 => [?|ρ2 defs2 i2 args2|? ? ? ?|?] //= [Hf2 Ha2] [Hft2 Hya2].
case: Hw1 => Hwf1 Hwa1; case: Hw2 => Hwf2 Hwa2.
apply: cs3_fix.
- exact: (IHf sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2).
- exact: (IHa sl X1 X2 _ _ Hs1 Hs2 (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ha1)
    (Forall2_rreads_fgn_U _ _ _ _ _ _ _ Ha2)).
- exact: (IHs sl X1 X2 ls1' ls2').
Qed.

Lemma case_stack_proj k h1 n s1 h2 s2 :
  M_stack k h1 s1 h2 s2 -> M_stack k h1 (Z3proj n :: s1) h2 (Z3proj n :: s2).
Proof.
move=> IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
have [l1 [ls1' [E1 [_ [_ [_ [H1' [Hy1' Hk1']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H1 Hy1 Hk1.
have [l2 [ls2' [E2 [_ [_ [_ [H2' [Hy2' Hk2']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H2 Hy2 Hk2.
apply: cs3_proj.
exact: (IHs sl X1 X2 ls1' ls2').
Qed.

#[local] Abbreviation UBc := (ccode_univs_bounded Σ UB).

Lemma case_stack_switch k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 :
  read_switch h1 z1 sw1 -> read_switch h2 z2 sw2 ->
  read_annot h1 (s3_annot sw1) rt1 tc1 -> read_annot h2 (s3_annot sw2) rt2 tc2 ->
  rt1 = rt2 ->
  type_of_switch3 S1 h1 sw1 h1' vt1 -> type_of_switch3 S2 h2 sw2 h2' vt2 ->
  M_conv Conv k h1' vt1 h2' vt2 -> M_branches k h1 sw1 tc1 h2 sw2 tc2 rt1 -> M_stack k h1 s1 h2 s2 ->
  M_stack k h1 (Z3switch z1 :: s1) h2 (Z3switch z2 :: s2).
Proof.
move=> Hsw1 Hsw2 Han1 Han2 Ert Ht1 Ht2 IHt IHb IHs sl X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
subst rt2.
have [l1 [ls1' [E1 [Hz1 [Hl1 [Hw1 [H1' [Hy1' Hk1']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H1 Hy1 Hk1.
have [l2 [ls2' [E2 [Hz2 [Hl2 [Hw2 [H2' [Hy2' Hk2']]]]]]]] := stack_cons _ _ _ _ _ _ _ _ _ _ H2 Hy2 Hk2.
subst; clear H1 H2 Hy1 Hy2.
case: l1 Hz1 Hl1 => // ci1 ρ1 pt1 brs1 /= [acc1 [xacc1 [xz1 [Har1 [Hrz1 Hfz1]]]]] Hsr1.
case: l2 Hz2 Hl2 => // ci2 ρ2 pt2 brs2 /= [acc2 [xacc2 [xz2 [Har2 [Hrz2 Hfz2]]]]] Hsr2.
have Hf1 := arel_rtbl_fits_typed Σ ge1 _ _ _ _ _ _ _ _ _ _ _ Har1 Hsr1.
have Hf2 := arel_rtbl_fits_typed Σ ge2 _ _ _ _ _ _ _ _ _ _ _ Har2 Hsr2.
have Er1 := read_annot_rtbl ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Han1
  ltac:(by rw Hrtbl1).
have Er2 := read_annot_rtbl ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Han2
  ltac:(by rw Hrtbl2).
rw Hrtbl1 in Er1; rw Hrtbl2 in Er2.
have Ec : Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 by apply: rtbl_z_inj; rw -Er1 -Er2.
have [Hnw1 Hvt1] := sw_type_reentry Σ wfΣ Hmk HPT sl k ci1 ρ1 pt1 brs1 Hsr1.
have [Hnw2 Hvt2] := sw_type_reentry Σ wfΣ Hmk HPT sl k ci2 ρ2 pt2 brs2 Hsr2.
have [vt1' Hev1] := back_type3 ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hs1
  Ht1 Hnw1.
have [vt2' Hev2] := back_type3 ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hs2
  Ht2 Hnw2.
have [HT1 [X1' [_ [Hs1' [Hr1 [Hg1' Hw1']]]]]] := @type_pre ge1 D (ccode Σ) UBc GG1 R1 na1 sl X1 h1 z1 sw1
  acc1 ci1 ρ1 pt1 brs1 xacc1 xz1 h1' vt1 vt1' HR1 Hpre1 Har1 Hrz1 Hfz1 Hsw1 Hs1 Hg1 Hw1 Hev1 Ht1.
have [HT2 [X2' [_ [Hs2' [Hr2 [Hg2' Hw2']]]]]] := @type_pre ge2 D (ccode Σ) UBc GG2 R2 na2 sl X2 h2 z2 sw2
  acc2 ci2 ρ2 pt2 brs2 xacc2 xz2 h2' vt2 vt2' HR2 Hpre2 Har2 Hrz2 Hfz2 Hsw2 Hs2 Hg2 Hw2 Hev2 Ht2.
have Hev1' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev1; have Hev2' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev2.
apply: cs3_switch (Hsw1) (Hsw2) (Han1) (Han2) erefl HT1 HT2 _ _ _.
- apply: (IHt sl X1' X2' vt1' vt2') => //; left; apply: (vready_of_typed Σ wfΣ HPT).
  + by case: (Hvt1 _ Hev1') => [H|[n [b H]]]; [left|right; exists ρ1, n, b].
  + by case: (Hvt2 _ Hev2') => [H|[n [b H]]]; [left|right; exists ρ2, n, b].
- apply: (IHb sl X1 X2 (Conv.rtbl Σ ci1) ci1 ρ1 pt1 brs1 z1 rt1 ci2 ρ2 pt2 brs2 z2 rt1 Hs1 Hs2 Er1
    (incl_refl _) Ec _ _ Hsr1 Hsr2) => //.
  + by exists acc1, xacc1, xz1; repeat split.
  + by exists acc2, xacc2, xz2; repeat split.
- exact: (IHs sl X1 X2 ls1' ls2').
Qed.

Lemma case_branches_nil k h1 sw1 tc1 h2 sw2 tc2 : M_branches k h1 sw1 tc1 h2 sw2 tc2 [].
Proof. by move=> *; apply: cb3_nil. Qed.

Lemma case_branches_cons k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 :
  branch_arg3 D S1 h1 k tag ar h1a a1 -> branch_arg3 D S2 h2 k tag ar h2a a2 ->
  apply_switch3 S1 h1a sw1 tc1 a1 h1' r1 -> apply_switch3 S2 h2a sw2 tc2 a2 h2' r2 ->
  M_conv Conv (k + Z.to_nat ar) h1' r1 h2' r2 -> M_branches k h1 sw1 tc1 h2 sw2 tc2 rt ->
  M_branches k h1 sw1 tc1 h2 sw2 tc2 ((tag, ar) :: rt).
Proof.
move=> Hb1 Hb2 Has1 Has2 IHc IHb sl X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2
  Elrt Hin Ec [acc1 [xacc1 [xz1 [Har1 [Hrz1 [Hsw1 [Han1 Hfz1]]]]]]]
  [acc2 [xacc2 [xz2 [Har2 [Hrz2 [Hsw2 [Han2 Hfz2]]]]]]] Hsr1 Hsr2 Hg1 Hg2 Hw1 Hw2.
have [lt [la [lrt' [E [Et [Ea Ert]]]]]] := rtbl_z_cons _ _ _ _ Elrt; subst lrt tag ar.
have Hin1 : In (lt, la) (Conv.rtbl Σ ci1) by apply: Hin; left.
have Hin2 : In (lt, la) (Conv.rtbl Σ ci2) by rw -Ec.
have Htg1 := rtbl_fits_tag _ _ _ (arel_rtbl_fits_typed Σ ge1 _ _ _ _ _ _ _ _ _ _ _ Har1 Hsr1) Hin1.
have Htg2 := rtbl_fits_tag _ _ _ (arel_rtbl_fits_typed Σ ge2 _ _ _ _ _ _ _ _ _ _ _ Har2 Hsr2) Hin2.
have [Hsafe1 [Htb1 Hres1]] := sw_branch_reentry Σ wfΣ Hmk HPT sl k ci1 ρ1 pt1 brs1 lt la Hsr1 Hin1.
have [Hsafe2 [Htb2 Hres2]] := sw_branch_reentry Σ wfΣ Hmk HPT sl k ci2 ρ2 pt2 brs2 lt la Hsr2 Hin2.
have [w1 Hw1r] := back_branch3 ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1
  Hrz1 Hsw1 Han1 Hs1 Hb1 Has1 Hsafe1 Htg1.
have [w2 Hw2r] := back_branch3 ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2
  Hrz2 Hsw2 Han2 Hs2 Hb2 Has2 Hsafe2 Htg2.
have [HA1 [X1' [_ [Hs1' [Hr1 [Hg1' Hw1']]]]]] := @branch_pre ge1 D (ccode Σ) UBc GG1 Hpay R1 na1 sl X1 h1
  zw1 sw1 acc1 ci1 ρ1 pt1 brs1 xacc1 xz1 rt1 tc1 k lt la h1a a1 h1' r1 w1 HR1 Hpre1 Har1 Hrz1 Hfz1 Hsw1
  Han1 Hs1 Hg1 Hw1 Hb1 Has1 Hw1r Htg1.
have [HA2 [X2' [_ [Hs2' [Hr2 [Hg2' Hw2']]]]]] := @branch_pre ge2 D (ccode Σ) UBc GG2 Hpay R2 na2 sl X2 h2
  zw2 sw2 acc2 ci2 ρ2 pt2 brs2 xacc2 xz2 rt2 tc2 k lt la h2a a2 h2' r2 w2 HR2 Hpre2 Har2 Hrz2 Hfz2 Hsw2
  Han2 Hs2 Hg2 Hw2 Hb2 Has2 Hw2r Htg2.
have Hq1 := run_switch_sl_ok _ _ _ _ _ _ Hw1r; have Hq2 := run_switch_sl_ok _ _ _ _ _ _ Hw2r.
apply: (cb3_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb1 Hb2 HA1 HA2).
- rw Nat2Z.id in IHc *; apply: (IHc sl X1' X2' w1 w2) => //; left; apply: (vready_of_typed Σ wfΣ HPT); left;
    [exact: Hres1 Hq1|exact: Hres2 Hq2].
- apply: (IHb sl X1 X2 lrt' ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2 Ert
    (fun x Hx => Hin x (or_intror Hx)) Ec _ _ Hsr1 Hsr2) => //.
  + by exists acc1, xacc1, xz1; repeat split.
  + by exists acc2, xacc2, xz2; repeat split.
Qed.

Lemma conv3_fgn_l pb k h1 w1 h2 w2 sl X v :
  rreadsU_fgn ge1 R1 sl X h1 w1 v -> conv3 (compare_sort Σ) D S1 S2 pb k h1 w1 h2 w2 ->
  rreads_fgn ge1 R1 sl X h1 w1 v.
Proof.
move=> Hr Hc; have [x [Hx [[Hv|Hu] Hf]]] := Hr; first by exists x.
have Hr' := conv3_reads_l ge1 D _ _ _ _ _ R1 _ _ _ _ _ _ _ (rreadsU_fgn_r _ _ _ _ _ _ _ Hr) Hc.
by case: Hu => u [Ev _]; case: (rreads_not_uinst ge1 _ _ _ _ _ _ Hr' u).
Qed.

Lemma conv3_fgn_r pb k h1 w1 h2 w2 sl X v :
  rreadsU_fgn ge2 R2 sl X h2 w2 v -> conv3 (compare_sort Σ) D S1 S2 pb k h1 w1 h2 w2 ->
  rreads_fgn ge2 R2 sl X h2 w2 v.
Proof.
move=> Hr Hc; have [x [Hx [[Hv|Hu] Hf]]] := Hr; first by exists x.
have Hr' := conv3_reads_r ge2 D _ _ _ _ _ R2 _ _ _ _ _ _ _ (rreadsU_fgn_r _ _ _ _ _ _ _ Hr) Hc.
by case: Hu => u [Ev _]; case: (rreads_not_uinst ge2 _ _ _ _ _ _ Hr' u).
Qed.

Lemma case_args_nil k h1 h2 : M_args k h1 [] h2 [].
Proof. by move=> *; apply: ca3_nil. Qed.

Lemma case_args_cons k h1 w1 ws1 h2 w2 ws2 :
  conv3 (compare_sort Σ) D S1 S2 Conv k h1 w1 h2 w2 ->
  M_conv Conv k h1 w1 h2 w2 -> M_args k h1 ws1 h2 ws2 -> M_args k h1 (w1 :: ws1) h2 (w2 :: ws2).
Proof.
move=> Hc IHw IHws sl X1 X2 vs1 vs2 Hs1 Hs2 H1 H2 Hy1 Hy2 Hg1 Hg2 Hk1 Hk2.
inversion H1 as [|? v1 ? vs1' Hr1 H1']; subst; clear H1.
inversion H2 as [|? v2 ? vs2' Hr2 H2']; subst; clear H2.
apply: ca3_cons.
- apply: (IHw sl X1 X2 v1 v2 Hs1 Hs2 (conv3_fgn_l _ _ _ _ _ _ _ _ _ Hr1 Hc)
    (conv3_fgn_r _ _ _ _ _ _ _ _ _ Hr2 Hc)) => //.
  + by left; apply: Hy1; left.
  + by left; apply: Hy2; left.
  + exact: (Hk1 _ (elem_of_head _ _)).
  + exact: (Hk2 _ (elem_of_head _ _)).
- apply: (IHws sl X1 X2 vs1' vs2') => //.
  + by move=> v Hv; apply: Hy1; right.
  + by move=> v Hv; apply: Hy2; right.
  + by move=> w Hw; apply: Hk1; apply: elem_of_tail.
  + by move=> w Hw; apply: Hk2; apply: elem_of_tail.
Qed.

Lemma case_tys_nil k : M_tys k [] [].
Proof. by move=> *; apply: ct3_nil. Qed.

Lemma case_tys_cons k h1 w1 t1 h2 w2 t2 :
  M_conv Conv k h1 w1 h2 w2 -> M_tys k t1 t2 -> M_tys k ((h1, w1) :: t1) ((h2, w2) :: t2).
Proof.
move=> IHc IHt sl vts1 vts2 H1 H2.
inversion H1 as [|? vt1 ? vts1' [X1 [Hs1 [Hr1 [Hy1 [Hg1 Hw1]]]]] H1']; subst.
inversion H2 as [|? vt2 ? vts2' [X2 [Hs2 [Hr2 [Hy2 [Hg2 Hw2]]]]] H2']; subst.
apply: ct3_cons.
- exact: (IHc sl X1 X2 vt1 vt2 Hs1 Hs2 Hr1 Hr2 (or_introl Hy1) (or_introl Hy2)).
- exact: (IHt sl _ _ H1' H2').
Qed.

Lemma case_funs_nil k h1 h2 : M_funs k h1 [] h2 [].
Proof. by move=> *; apply: cfs3_nil. Qed.

Lemma case_funs_cons k h1 f1 fs1 h2 f2 fs2 :
  conv_fun3 (compare_sort Σ) D S1 S2 Conv k h1 f1 h2 f2 ->
  M_fun Conv k h1 f1 h2 f2 -> M_funs k h1 fs1 h2 fs2 -> M_funs k h1 (f1 :: fs1) h2 (f2 :: fs2).
Proof.
move=> Hcf IHcf IHfs sl X1 X2 vs1 vs2 Hs1 Hs2 H1 H2 Hg1 Hg2 Hk1 Hk2.
inversion H1 as [|? v1 ? vs1' Hb1 H1']; subst.
inversion H2 as [|? v2 ? vs2' Hb2 H2']; subst.
case: Hb1 => [[Hr1 [Hy1 _]]|Hz1]; last first.
  by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha1; rw Hz1 => -[?]; lia.
case: Hb2 => [[Hr2 [Hy2 _]]|Hz2]; last first.
  by inversion Hcf as [? ? ? ? ? ? a1 a2 ? ? ? ? _ _ Ha1 Ha2 Hm]; subst; move: Ha2; rw Hz2 => -[?]; lia.
apply: cfs3_cons.
- apply: (IHcf sl X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 Hy1 Hy2 Hg1 Hg2).
  + exact: (Hk1 _ (elem_of_head _ _)).
  + exact: (Hk2 _ (elem_of_head _ _)).
- apply: (IHfs sl X1 X2 vs1' vs2' Hs1 Hs2 H1' H2' Hg1 Hg2).
  + by move=> w Hw; apply: Hk1; apply: elem_of_tail.
  + by move=> w Hw; apply: Hk2; apply: elem_of_tail.
Qed.

(** The types of a block of fixpoints on one side. *)
Lemma side_fix_types (ge : glob_env) {GG : ge_global ge} (R : rside) na sl X h k f ρ defs i0 args b i fs
    cs tcs inf tys :
  side_ok ge D (ccode Σ) R -> pre_ok ge R na ->
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok (rs_B ge R) (sn_m X) h f ->
  rreads_fgn ge R sl X h f (Vfix ρ defs i0 []) -> read_fix h f b i fs cs tcs inf ->
  fix_typed Σ sl k ρ defs i0 args ->
  Forall2 (fun tc hr => run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2)
    tcs tys ->
  Forall2 (fun tc hr =>
    run3_safe (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2) tcs tys /\
  exists vts, Forall2 (ty_ok ge R na sl k) tys vts.
Proof.
move=> Hok Hp Hs Hg Hw Hr Hrf Hft Hty.
have [Hsafe [vts [_ Hvts]]] := fix_types_pre Σ wfΣ Hmk HPT ge ge D (so_const_gd _ _ _ _ Hok) R na Hok Hp
  sl X h k f ρ defs i0 args b i fs cs tcs inf tys Hs Hg Hw Hr Hrf Hft Hty.
split => //; exists vts.
move: Hvts; apply: List.Forall2_impl => hr vt [[X' [_ [Hs' [Hr' [Hg' Hw']]]]] Hy].
by exists X'.
Qed.

(** The bodies of a block of fixpoints on one side. *)
Lemma side_fix_bodies (ge : glob_env) {GG : ge_global ge} (R : rside) na sl X h k f ρ defs i0 args b i fs
    cs tcs inf h' bs :
  side_ok ge D (ccode Σ) R -> pre_ok ge R na ->
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok (rs_B ge R) (sn_m X) h f ->
  rreads_fgn ge R sl X h f (Vfix ρ defs i0 []) -> read_fix h f b i fs cs tcs inf ->
  fix_typed Σ sl k ρ defs i0 args ->
  mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
  rsnap ge (ccode Σ) R (slots_fix sl k #|defs|) X h' /\ rgood ge R na X h' /\
  (forall w, stdpp.base.elem_of w bs -> wok (rs_B ge R) (sn_m X) h' w) /\
  Forall2 (body_ok_f ge R (slots_fix sl k #|defs|) X h' (k + #|defs|)) bs (fix_bodies k ρ defs).
Proof.
move=> Hok Hp Hs Hg Hw Hr Hrf Hft Hmb.
have [Hs' [Hlb Hbd]] := fix_bodies_read_fgn ge D (ccode Σ) R sl X h f ρ defs i0 b i fs cs tcs inf k h' bs
  (so_fw_code _ _ _ _ Hok) Hok Hr Hs Hrf Hmb.
have [Hg' Hwb] := fix_bodies_good ge D (ccode Σ) R na Hok Hp sl X h f ρ defs i0 b i fs cs tcs inf k h' bs
  Hr Hg Hw Hrf Hmb.
split; first by apply: rsnap_slots_fix.
do 2 (split => //).
apply: VMC.Util.Lists.Forall2_of_nth; first by rw /fix_bodies length_map Hlb.
move=> j w v Ew; rw /fix_bodies nth_error_map.
case Ed: (nth_error defs j) => [d|] //= [<-].
case Edc: (decompose_Llam (lf_body d)) => [ids b0].
have [H0 Hpos] := Hbd j d ids b0 w Ed Edc Ew.
case: (Nat.eq_dec #|ids| 0) => Hz; first by right; exact: H0 Hz.
left; split; first exact: Hpos ltac:(lia).
rw /fix_body_val Edc; split; last by do 3 eexists.
exact: (fix_body_ready Σ wfΣ HPT (MB := MB) (SR := SR) sl k ρ defs i0 args j d ids b0 Hft Ed Edc ltac:(lia)).
Qed.

Lemma case_cfix k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2 :
  read_fix h1 f1 b1 i fs1 cs1 tcs1 inf1 -> read_fix h2 f2 b2 i fs2 cs2 tcs2 inf2 ->
  length tcs1 = length tcs2 ->
  Forall2 (fun c1 c2 => exists r, Model.operand (rs_prog ge1 R1) (c1 + 1) = Some r /\
                         Model.operand (rs_prog ge2 R2) (c2 + 1) = Some r) cs1 cs2 ->
  Forall2 (fun tc hr => run3 S1 (fixtype_st tc (Model.ptr_word b1 (inf1 - 2)) h1) hr.1 hr.2) tcs1 tys1 ->
  Forall2 (fun tc hr => run3 S2 (fixtype_st tc (Model.ptr_word b2 (inf2 - 2)) h2) hr.1 hr.2) tcs2 tys2 ->
  mk_fix_body3 S1 h1 k fs1 cs1 inf1 h1' bs1 -> mk_fix_body3 S2 h2 k fs2 cs2 inf2 h2' bs2 ->
  M_tys k tys1 tys2 -> M_funs (k + length tcs1) h1' bs1 h2' bs2 ->
  M_fix k h1 f1 h2 f2.
Proof.
move=> Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 IHt IHf
  sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hr1 Hr2 Hft1 Hft2 Hg1 Hg2 Hw1 Hw2.
have [_ [Hl1 _]] := read_fix_reads ge1 R1 sl X1 h1 f1 ρ1 defs1 i1 b1 i fs1 cs1 tcs1 inf1
  (so_fw_code _ _ _ _ HR1) (rreads_fgn_r _ _ _ _ _ _ _ Hr1) Hrf1.
have [_ [Hl2 _]] := read_fix_reads ge2 R2 sl X2 h2 f2 ρ2 defs2 i2 b2 i fs2 cs2 tcs2 inf2
  (so_fw_code _ _ _ _ HR2) (rreads_fgn_r _ _ _ _ _ _ _ Hr2) Hrf2.
have Hnd : #|defs1| = #|defs2| by rw -Hl1 -Hl2.
have [Hsafe1 [vts1 Hvt1]] := side_fix_types ge1 R1 na1 sl X1 h1 k f1 ρ1 defs1 i1 args1 b1 i fs1 cs1 tcs1
  inf1 tys1 HR1 Hpre1 Hs1 Hg1 Hw1 Hr1 Hrf1 Hft1 Hty1.
have [Hsafe2 [vts2 Hvt2]] := side_fix_types ge2 R2 na2 sl X2 h2 k f2 ρ2 defs2 i2 args2 b2 i fs2 cs2 tcs2
  inf2 tys2 HR2 Hpre2 Hs2 Hg2 Hw2 Hr2 Hrf2 Hft2 Hty2.
have [Hs1' [Hg1' [Hwb1 Hb1]]] := side_fix_bodies ge1 R1 na1 sl X1 h1 k f1 ρ1 defs1 i1 args1 b1 i fs1 cs1
  tcs1 inf1 h1' bs1 HR1 Hpre1 Hs1 Hg1 Hw1 Hr1 Hrf1 Hft1 Hmb1.
have [Hs2' [Hg2' [Hwb2 Hb2]]] := side_fix_bodies ge2 R2 na2 sl X2 h2 k f2 ρ2 defs2 i2 args2 b2 i fs2 cs2
  tcs2 inf2 h2' bs2 HR2 Hpre2 Hs2 Hg2 Hw2 Hr2 Hrf2 Hft2 Hmb2.
rw -Hnd in Hs2' Hb2.
apply: (cfix3 _ _ _ _ k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2)
  => //.
- exact: (IHt sl _ _ Hvt1 Hvt2).
- rw Hl1 in IHf *; exact: (IHf _ _ _ _ _ Hs1' Hs2' Hb1 Hb2 Hg1' Hg2' Hwb1 Hwb2).
Qed.

Lemma case_ccofix k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 :
  read_cofix S1 h1 cf1 fs1 tcs1 cfs1 -> read_cofix S2 h2 cf2 fs2 tcs2 cfs2 ->
  current_cofix3 cf1 cfs1 i -> current_cofix3 cf2 cfs2 i ->
  length tcs1 = length tcs2 ->
  Forall2 (fun tc hr => run3 S1 (fixtype_st tc cf1 h1) hr.1 hr.2) tcs1 tys1 ->
  Forall2 (fun tc hr => run3 S2 (fixtype_st tc cf2 h2) hr.1 hr.2) tcs2 tys2 ->
  Forall2 (fun cfj hr => exists c, code_of h1 cfj = Some c /\
             mk_cofix_body3 D S1 h1 k fs1 (length tcs1) c hr.1 hr.2) cfs1 bds1 ->
  Forall2 (fun cfj hr => exists c, code_of h2 cfj = Some c /\
             mk_cofix_body3 D S2 h2 k fs2 (length tcs2) c hr.1 hr.2) cfs2 bds2 ->
  M_tys k tys1 tys2 -> M_tys (k + length tcs1) bds1 bds2 ->
  M_cofix k h1 cf1 h2 cf2.
Proof.
move=> Hrc1 Hrc2 Hcur1 Hcur2 Hn Hty1 Hty2 Hbd1 Hbd2 IHt IHb
  sl X1 X2 ρ1 defs1 i1 args1 ρ2 defs2 i2 args2 Hs1 Hs2 Hr1 Hr2 Hct1 Hct2 Hg1 Hg2 Hw1 Hw2.
have [Hl1 [_ [Hsafe1 [Hbs1 [[vts1 [_ Hrd1]] [vbs1 [_ Hbr1]]]]]]] :=
  cofix_side_pre Σ wfΣ Hmk HPT ge1 ge1 D (so_const_gd _ _ _ _ HR1) Hpay R1 na1 sl X1 h1 cf1 ρ1 defs1 i1
    args1 k fs1 tcs1 cfs1 i tys1 bds1 HR1 Hpre1 Hs1 Hg1 Hw1 Hr1 Hct1 Hrc1 Hcur1 Hty1 Hbd1.
have [Hl2 [_ [Hsafe2 [Hbs2 [[vts2 [_ Hrd2]] [vbs2 [_ Hbr2]]]]]]] :=
  cofix_side_pre Σ wfΣ Hmk HPT ge2 ge2 D (so_const_gd _ _ _ _ HR2) Hpay R2 na2 sl X2 h2 cf2 ρ2 defs2 i2
    args2 k fs2 tcs2 cfs2 i tys2 bds2 HR2 Hpre2 Hs2 Hg2 Hw2 Hr2 Hct2 Hrc2 Hcur2 Hty2 Hbd2.
have Hnd : #|defs1| = #|defs2| by rw -Hl1 -Hl2.
apply: (ccofix3 _ _ _ _ k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2) => //.
- exact: (IHt sl _ _ Hrd1 Hrd2).
- rw Hl1 in IHb *; rw -Hnd in Hbr2; exact: (IHb sl _ _ Hbr1 Hbr2).
Qed.

(** ** The induction *)

Theorem conv3_pre_all pb k h1 w1 h2 w2 :
  conv3 (compare_sort Σ) D S1 S2 pb k h1 w1 h2 w2 -> M_conv pb k h1 w1 h2 w2.
Proof.
move=> H.
apply: (conv3_mut (compare_sort Σ) D S1 S2
  (fun pb k h1 w1 h2 w2 _ => M_conv pb k h1 w1 h2 w2)
  (fun pb k h1 d1 h2 d2 _ => M_whd pb k h1 d1 h2 d2)
  (fun pb k h1 f1 h2 f2 _ => M_fun pb k h1 f1 h2 f2)
  (fun pb k h1 a1 s1 h2 a2 s2 _ => M_atom pb k h1 a1 s1 h2 a2 s2)
  (fun k h1 s1 h2 s2 _ => M_stack k h1 s1 h2 s2)
  (fun k h1 sw1 tc1 h2 sw2 tc2 rt _ => M_branches k h1 sw1 tc1 h2 sw2 tc2 rt)
  (fun k h1 ws1 h2 ws2 _ => M_args k h1 ws1 h2 ws2)
  (fun k h1 f1 h2 f2 _ => M_fix k h1 f1 h2 f2)
  (fun k h1 cf1 h2 cf2 _ => M_cofix k h1 cf1 h2 cf2)
  (fun k tys1 tys2 _ => M_tys k tys1 tys2)
  (fun k h1 bs1 h2 bs2 _ => M_funs k h1 bs1 h2 bs2)) H.
- by move=> pb' k' h1' w1' h2' w2' d1 d2 Hd1 Hd2 _ IH; exact: case_whd Hd1 Hd2 IH.
- by move=> pb' k' h1' d1 c1 h2' d2 c2 _ IHd _ IHc; exact: case_prod IHd IHc.
- by move=> pb' k' h1' f1 h2' f2 _ IH; exact: case_fun IH.
- by move=> *; exact: case_const.
- by move=> pb' k' h1' h2' tag fs1 fs2 _ IH; exact: case_block IH.
- by move=> pb' k' h1' w1' a1 s1 h2' w2' a2 s2 Hca IH; exact: case_accu Hca IH.
- by move=> pb' k' h1' d1 h2' d2 h1'' r1 h2'' r2 Hx Ha1 Ha2 _ IH; exact: case_eta Hx Ha1 Ha2 IH.
- by move=> pb' k' h1' w1' f1 h2' w2' f2 _ IH; exact: case_fix IH.
- by move=> pb' k' h1' w1' f1 a1 h2' w2' f2 a2 Hl _ IHf _ IHa; exact: case_fix_app Hl IHf IHa.
- by move=> pb' k' h1' w1' cf1 h2' w2' cf2 _ IH; exact: case_cofix IH.
- by move=> pb' k' h1' w1' cf1 a1 h2' w2' cf2 a2 Hl _ IHc _ IHa; exact: case_cofix_app Hl IHc IHa.
- by move=> pb' k' h1' es1 d1 h2' es2 d2 Hl _ IHa _ IHd; exact: case_array Hl IHa IHd.
- move=> pb' k' h1' f1 h2' f2 a1 a2 h1'' r1 h2'' r2 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 _ IH.
  exact: case_cf3 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 IH.
- by move=> pb' k' h1' p1 s1 h2' p2 s2 ind Hp1 Hp2 Hc _ IH; exact: case_atom_ind Hp1 Hp2 Hc IH.
- by move=> pb' k' h1' a1 s1 h2' a2 s2 n Hp1 Hp2 Hc _ IH; exact: case_atom_rel Hp1 Hp2 Hc IH.
- by move=> pb' k' h1' p1 s1 h2' p2 s2 kn Hp1 Hp2 Hc _ IH; exact: case_atom_const Hp1 Hp2 Hc IH.
- by move=> pb' k' h1' p1 s1 h2' p2 s2 so1 so2 Hp1 Hp2 Hso; exact: case_atom_sort Hp1 Hp2 Hso.
- by move=> pb' k' h1' a1 s1 h2' a2 s2 so1 so2 Hp1 Hp2 Hso; exact: case_atom_sort_inst Hp1 Hp2 Hso.
- move=> pb' k' h1' p1 a1 args1 s1 h2' p2 a2 args2 s2 kn ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa.
  exact: case_atom_const_inst Hp1 Hp2 Hc Hi1 Hi2 Hic IHs IHa.
- move=> pb' k' h1' p1 a1 args1 s1 h2' p2 a2 args2 s2 ind ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa.
  exact: case_atom_ind_inst Hp1 Hp2 Hc Hi1 Hi2 Hic IHs IHa.
- by move=> *; exact: case_stack_nil.
- by move=> k' h1' a1 s1 h2' a2 s2 _ IHa _ IHs; exact: case_stack_app IHa IHs.
- move=> k' h1' z1 s1 h2' z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1'' vt1 h2'' vt2 Hsw1 Hsw2 Han1 Han2 Ert
    Ht1 Ht2 _ IHt _ IHb _ IHs.
  exact: case_stack_switch Hsw1 Hsw2 Han1 Han2 Ert Ht1 Ht2 IHt IHb IHs.
- by move=> k' h1' f1 a1 s1 h2' f2 a2 s2 _ IHf _ IHa _ IHs; exact: case_stack_fix IHf IHa IHs.
- by move=> k' h1' n s1 h2' s2 _ IHs; exact: case_stack_proj IHs.
- by move=> *; exact: case_branches_nil.
- move=> k' h1' sw1 tc1 h2' sw2 tc2 tag ar rt h1a a1 h1'' r1 h2a a2 h2'' r2 Hb1 Hb2 Has1 Has2 _ IHc _ IHb.
  exact: case_branches_cons Hb1 Hb2 Has1 Has2 IHc IHb.
- by move=> *; exact: case_args_nil.
- by move=> k' h1' w1' ws1 h2' w2' ws2 Hc IHw _ IHws; exact: case_args_cons Hc IHw IHws.
- move=> k' h1' f1 h2' f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1'' bs1 h2'' bs2
    Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 _ IHt _ IHf.
  exact: case_cfix Hrf1 Hrf2 Hn Hra Hty1 Hty2 Hmb1 Hmb2 IHt IHf.
- move=> k' h1' cf1 h2' cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 Hrc1 Hrc2 Hcur1 Hcur2 Hn
    Hty1 Hty2 Hbd1 Hbd2 _ IHt _ IHb.
  exact: case_ccofix Hrc1 Hrc2 Hcur1 Hcur2 Hn Hty1 Hty2 Hbd1 Hbd2 IHt IHb.
- by move=> *; exact: case_tys_nil.
- by move=> k' h1' w1' t1 h2' w2' t2 _ IHc _ IHt; exact: case_tys_cons IHc IHt.
- by move=> *; exact: case_funs_nil.
- by move=> k' h1' f1 fs1 h2' f2 fs2 Hcf IHcf _ IHfs; exact: case_funs_cons Hcf IHcf IHfs.
Qed.

(** The comparison of [ConvL3Typed.conv3_refines_typed]: its runs satisfy [run3_pre]. *)
Theorem conv3_pre_typed pb k h1 w1 h2 w2 X1 X2 v1 v2 :
  conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
  rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
  rreads_fgn ge1 R1 noslot X1 h1 w1 v1 -> rreads_fgn ge2 R2 noslot X2 h2 w2 v2 ->
  vready Σ noslot k v1 -> vready Σ noslot k v2 ->
  rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
  wok (rs_B ge1 R1) (sn_m X1) h1 w1 -> wok (rs_B ge2 R2) (sn_m X2) h2 w2 ->
  conv3_with run3_safe (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2.
Proof.
move=> H Hs1 Hs2 Hr1 Hr2 Hy1 Hy2.
exact: (conv3_pre_all pb k h1 w1 h2 w2 H noslot X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 (or_introl Hy1) (or_introl Hy2)).
Qed.

End Ind.

End PrimTable.
