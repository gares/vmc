(** * The precondition of the C loop along a whole comparison

    [conv3_pre_all]: by induction on [conv3] ([conv3_mut]), as
    [ConvL3Typed.conv3_refines_typed_all], every node of a comparison
    rebuilds as a node of [conv3_with run3_safe]. The readings of the
    compared words keep their foreign words inert ([rreads_fgn],
    [whd_reads_f], [zip_reads_f]: a field of a reading whose foreign words
    are inert has them inert, [fgn_inert_keys]), the heaps satisfy [rgood]
    and the words are [wok]; each run is a re-entry of ConvL3PreApply.v or
    ConvL3PreSwitch.v, whose result satisfies [rpost_good]. *)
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
From VMC.Util Require StdppLists.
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
rw /rs_vrel => Hx Hv Hni Hf Hb; inversion Hv as [| | | | a' args' wa ws Ha Hargs| | | | | | |]; subst;
  last by case: (Hni _ _ _ erefl).
move: Hx Hf; rw /rrepr /Values.accu_of => Hx /fgn_clos_fields Hf.
inversion Hx as [| | |cp info env b' c ws' Hb' Hc Hws| | | | | | |]; subst.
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
  inversion Hz as [| | |cp info env bf c0 ws1 Hbf Hc0 Hws1| | | | | | |]; subst.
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
  destruct acc as [| | |a'' args''| | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + by apply: (fgn_block_fields _ _ _ _ Hfz); left.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + constructor => //=. by exists (Vaccu a'' args''), wacc, xz.
- move: Hsf => [wacc [a1 [bf' [c0 [inf [wf [fa [Efs [Hacc [Hwacc [Hfw [Hbf' [Hwf Hfa']]]]]]]]]]]]].
  case: Efs => ? ?; subst a1 bf'.
  move: Hbf; rw Hbf' => H; injection H => *; subst.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
- move: Hsf => [wacc [a1 [Efs [Hacc [Hwacc Hfw]]]]].
  case: Efs => En ?; subst a1 np.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
Qed.

Lemma whd_val3_reads_f (R : rside) sl X h w v d :
  side_ok ge D G R -> rsnap ge G R sl X h -> fgn_store (rs_fw R) (sn_m X) h (sn_sto X) ->
  rreads_fgn ge R sl X h w v ->
  (forall la args, v = Vaccu la args -> scrut_ok sl la) -> (forall u, v <> Vuinst u) ->
  whd_val3 (rs_side ge R) h w d -> whd_reads_f R sl X h d v.
Proof.
move=> Hok Hs Hfs Hrd Hsc Hni Hw; have [x [Hx [Hv Hfx]]] := Hrd.
have [Kacc Aacc] := fetch_kind_acc _ _ (so_acc _ _ _ _ Hok).
case: v Hv Hsc Hrd Hni => [ρ n b|n|t vs|la args|ρ defs i args|ρ defs i args|?] Hv Hsc Hrd Hni.
- (* a closure *)
  have [p [info [env Ex]]] := vrel_clos_shape ge R sl X ρ n b x Hv. subst x.
  have [ρ' [n' [b' [Ev [Hn [Hacc [Hk _]]]]]]] := vrel_clos_pos ge R sl X h _ p info env w Hv Hx
    ltac:(by move=> ????).
  move: (Hx); rw /rrepr => Hx'.
  inversion Hx' as [| | |cp info' env' b0 c ws Hb Hc Hws Hncb| | | | | | |]; subst.
  move: Hc => /= ?; subst c.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
  { inversion Hx as [|t0|t0 fs b0 ws' Hb Hws Hncb| | | | | | | |]; subst.
  + by inversion Hvs; subst.
  + have Hrd' := reads_of_f R sl X h _ _ _ Hvs Hws (fgn_block_fields _ _ _ _ Hfx).
    have Htc : Z.of_nat t <> Model.Closure_tag by rw /Model.Closure_tag; lia.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1];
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
  inversion Hx as [|t0|t0 fs b0 ws' Hb Hws Hncb| | | | | | | |]; subst.
  inversion Hws as [|? w0 ? ws'' Hw0 Hws']; subst.
  inversion Hw0; subst.
  have Hrd' := reads_of_f R sl X h _ _ _ Hvs Hws'
    (fun y Hy => fgn_block_fields _ _ _ _ Hfx y (or_intror Hy)).
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1];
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
  inversion Hv as [| | | |a' args' wa ws Ha Hargs| | | |n0 cps env j p q Hsn Hb31 Hj Hdec| | |]; subst.
  + move: Hx; rw /Values.accu_of => Hx.
    inversion Hx as [| | |cp info env b0 c ws' Hb Hc Hws Hncb| | | | | | |]; subst.
    move: Hc => /= ?; subst c.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | |]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) -> c = p.
      move=> b0 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
                   |? ? ? ? ? lbls FVT fvs tcs ws dd l Hfc Hmo Hwf HFV Huf Hd Hl Hne Hle Hws| | | | |]; subst.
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
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | |]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) ->
        c = prog_lpos ge (rs_lam R) l0.
      move=> b1 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
    inversion Hx as [| | |cp info env b c0 ws0 Hb Hc Hws0 Hncb| | | | | | |]; subst.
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
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
  inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl|]; subst.
  inversion Hx as [| | | | | | | | |l' b Hlb|]; subst.
  have [cl0 [wa [ws [Hcl0 [Hb [Hwat Hws]]]]]] :=
    Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
  have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [Hargs [_ [_ [_ [_ [_ [_ [_ Hat]]]]]]]]]]]]]]]]] :=
    cell_cofix ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl G
      (sn_W X) (sn_sto X) l ρ defs i args (si_sto _ _ _ _ _ _ _ _ _ _ Hs) Hl.
  rw Hcl in Hcl0; case: Hcl0 => ?; subst cl0.
  have [bat [tat [wsat [Ewa [Hbat Etat]]]]] : exists bat tat wsat, wa = Model.WPtr bat /\
      base.lookup bat h = Some (Model.Block tat wsat) /\ (tat = 6 \/ tat = 7)%Z.
  { case: Hat => [E|[r [w0 [E _]]]]; rw E in Hwat;
      inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 _ _| | | | | | | |]; subst.
    - by exists b0, Values.atom_cofix_tag, ws0; split => //; split => //; left.
    - by exists b0, Values.atom_cofixevaluated_tag, ws0; split => //; split => //; right. }
  subst wa.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1]; subst.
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
inversion Hw as [| | | | | | | | |b c f1 ba args3 t cf' fa Hb Hia Hba Ht]; subst.
move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl|]; subst.
inversion Hx as [| | | | | | | | |l' b' Hlb|]; subst.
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
  inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 Hfs0 _| | | | | | | |]; subst;
  move: Hb0; rw Hba => -[_ Efs]; subst; inversion Hfs0; subst;
  (split; [done | split; [done | by apply: (fgn_block_fields _ _ _ _ Hfat); left]]).
Qed.

End Cofix.

End PrimTable.
