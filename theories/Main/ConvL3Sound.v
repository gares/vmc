(** * The L3 conversion test refines [conv_val_m]

    [conv3_refines]: if the L3 model of [vconv.ml] (Refine/ConvL3.v)
    accepts two words, each in the heap of its side, and the words read
    as L1 values ready for the comparison ([conv_ready], Main/ConvL3Read.v),
    then [ConvM.conv_val_m] accepts these values: the L1 comparison whose
    re-entries are [_ok] runs backed by C runs. Hence [conv_val]
    ([ConvM.conv_m_conv]).

    The proof is by induction on the L3 derivation. Each node reads its
    words as L1 values ([whd_val3_reads], [accu_ready], Main/ConvL3Whd.v);
    each re-entry of the model is an L3 run from a state that represents
    the L2 state of the corresponding re-entry of vm.ml, so its result
    reads as the L1 result of the re-entry, which exists by [conv_ready]
    (Main/ConvL3Reentry.v); the arity [rocq_closure_arity] reads is the L1
    arity ([clos_arity_reads]); the reloc table of an annotation is the
    one of the side's compiler environment, which is [Conv.rtbl Σ]
    ([Hrtbl1], [Hrtbl2]).

    The two sides have their own compiler environments, [ge1] and [ge2],
    which need not be related: they meet only in the L1 values.

    Hypotheses: [side_ok] on each side (Main/ConvL3Read.v), [Hrtbl1]
    and [Hrtbl2] (the reloc tables of each compiler environment are those
    of [Σ]'s inductive types), and [conv_ready] of the two values. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine PrimInt.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvM ConvL3Read ConvL3Code ConvL3Whd
  ConvL3Reentry ConvL3Fix.
From VMC.Lambda  Require Import Syntax Eval ConvLift Conv OtrInst OptimizeCorrect Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section Side.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
(** The side runs in the environment [ge] of its program. The facts
    [machine_apply], [machine_type], ... of the relation are about any
    program compiled in [gem], which need not be [ge]. *)
Variables (ge gem : glob_env) (D : odec).
Context {GG : ge_global ge} {GGm : ge_global gem}.
Hypothesis (Hgem : const_gd_ok gem).

#[local] Abbreviation apply_ok := (apply_ok (ccode Σ)).
#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply gem Σ f vs v).

(** ** Lemmas on one side *)

Lemma ready_block k t vs : conv_ready Σ k (Vblock t vs) -> forall v, In v vs -> conv_ready Σ k v.
Proof. by move=> H; inversion H. Qed.

Lemma ready_args k a args :
  conv_ready Σ k (Vaccu a args) -> forall v, In v (accu_vargs a args) -> conv_ready Σ k v.
Proof. by move=> H; inversion H. Qed.

(** The scrutinees of the stuck matches of a ready accumulator are
    accumulators (and there is no slot). *)
Lemma ready_scrut_all :
  (forall v k a args, v = Vaccu a args -> conv_ready Σ k v -> scrut_ok noslot a) /\
  (forall a k args, conv_ready Σ k (Vaccu a args) -> scrut_ok noslot a).
Proof.
apply: value_atom_ind.
- by move=> ρ n b _ k a args.
- by move=> t k a args.
- by move=> t vs _ k a args.
- by move=> a args IHa _ k a' args' [Ea Eargs]; subst; apply: IHa.
- by move=> ρ defs i args _ _ k a args'.
- by move=> ρ defs i args _ _ k a args'.
- by move=> u k a args.
- by move=> es d _ _ k a args.
- by [].
- move=> acc ci ρ pt brs IHacc _ k args Hr.
  inversion Hr as [| | |? ? ? Ha _ _|]; subst.
  inversion Ha as [| | | |k0 a'' args'' ci0 ρ0 pt0 brs0 Hr' _ _ _ _|]; subst.
  split; first by move=> [? [_ []]].
  exact: IHacc _ _ _ erefl Hr'.
- by [].
- by [].
- move=> acc ρ defs i fargs _ _ _ k args Hr.
  inversion Hr as [| | |? ? ? Ha _ _|]; subst.
  by inversion Ha.
- move=> n acc IHacc k args Hr.
  inversion Hr as [| | |? ? ? Ha _ _|]; subst.
  inversion Ha as [| | | | |k0 a'' args'' n0 Hr']; subst.
  split; first by move=> [? [_ []]].
  exact: IHacc _ _ _ erefl Hr'.
- by [].
Qed.

Lemma ready_scrut k a args : conv_ready Σ k (Vaccu a args) -> scrut_ok noslot a.
Proof. exact: ready_scrut_all.2. Qed.

Lemma whd_val3_reads (R : rside) X h w v k d :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R noslot X h -> rreads ge R noslot X h w v ->
  conv_ready Σ k v ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R noslot X h d v.
Proof.
move=> Hok Hs Hr Hy Hd; apply: (whd_val3_reads_gen ge D (ccode Σ) R noslot X h w v d Hok Hs Hr _ _ Hd).
- by move=> la args Ev; subst v; exact: ready_scrut Hy.
- by move=> u Ev; subst v; inversion Hy.
Qed.

(** [apply_whd3]: one fresh variable, the eta case. *)
Lemma eta_side (R : rside) X h k d h' r v :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R noslot X h -> conv_ready Σ k v ->
  whd_reads ge R noslot X h d v -> apply_whd3 D (rs_side ge R) h k d h' r ->
  exists w, Am v [fresh_var k] w /\ rpost ge (ccode Σ) R noslot X h' r w /\
    conv_ready Σ (S k) w /\ is_fun3 d = is_clos v.
Proof.
move=> Hok Hs Hy Hd Ha.
have [f [Hf [Haf [E Hw]]]] : exists f, rreads ge R noslot X h f v /\
    apply_fresh3 D (rs_side ge R) h f k 1 h' r /\
    is_fun3 d = is_clos v /\ exists w, apply_ok v [fresh_var k] w /\ conv_ready Σ (S k) w.
{ case: Ha Hd => [f h1 r1 Haf|w0 a stk h1 r1 Haf|w0 f0 o h1 r1 Haf|w0 cf0 o h1 r1 Haf] /=.
  - move=> [Hr [ρ [n [b Ev]]]]; subst v; exists f; do 3 (split => //).
    have [x [Hx Hv]] := Hr.
    have [p [info [env Ex]]] := vrel_clos_shape ge R noslot X ρ n b x Hv; subst x.
    have [ρ' [n' [b' [E' [Hn _]]]]] := vrel_clos_pos ge R noslot X h _ _ _ _ _ Hv Hx
      ltac:(by move=> ????).
    case: E' => ? ? ?; subst ρ' n' b'.
    inversion Hy as [| |k' ρ' n' b' Hex Hall E1 E2| |]; subst.
    have [w Hw] := Hex 1 ltac:(lia) ltac:(lia).
    by exists w; split => //; rw -(Nat.add_1_r k); apply: Hall Hw; lia.
  - move=> [Hr [la [args [lh [lstk [Ev _]]]]]]; subst v; exists w0; do 3 (split => //).
    exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: ok_apply_accu.
    inversion Hy as [| | |k' a' args' _ _ Hall E1 E2|]; subst.
    by apply: Hall; apply: ok_apply_accu.
  - (* no fixpoint is ready *)
    by move=> [_ [ρ [defs [i [args [Ev _]]]]]]; move: Hy; rw Ev => Hy; inversion Hy.
  - (* no cofixpoint is ready *)
    by move=> [_ [ρ [defs [i [args [Ev _]]]]]]; move: Hy; rw Ev => Hy; inversion Hy. }
have [w [Hok1 Hy']] := Hw.
have Hp := reentry_apply (UB := ccode_univs_bounded Σ UB) (GG := GG) ge D (ccode Σ) R noslot X h f v k 1 h' r w Hok Hf Hs Haf
  ((proj2 (proj2 (eval_ok_sl (ccode Σ)))) _ _ _ Hok1).
by exists w; split; first by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
Qed.

(** [decompose_vfun2] on one side: [m] fresh variables. *)
Lemma fun_side (R : rside) X h k f ρ n b m h' r :
  side_ok ge D (ccode Σ) R -> rsnap ge (ccode Σ) R noslot X h -> conv_ready Σ k (Vclos ρ n b) ->
  rreads ge R noslot X h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rpost ge (ccode Σ) R noslot X h' r w /\
    conv_ready Σ (k + m) w.
Proof.
move=> Hok Hs Hy Hf Hm Hmn Haf.
inversion Hy as [| |k' ρ' n' b' Hex Hall E1 E2| |]; subst.
have [w Hw] := Hex m Hm Hmn.
have Hp := reentry_apply (UB := ccode_univs_bounded Σ UB) (GG := GG) ge D (ccode Σ) R noslot X h f _ k m h' r w Hok Hf Hs Haf
  ((proj2 (proj2 (eval_ok_sl (ccode Σ)))) _ _ _ Hw).
exists w; split; first by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
by split => //; apply: Hall Hw.
Qed.

(** The shape of two stacks, from the shape of the words. *)
Lemma compare_zip_reads (ge1 ge2 : glob_env) (R1 R2 : rside) sl X1 X2 h1 h2 z1 z2 l1 l2 :
  compare_zip3 z1 z2 = true -> zip_reads ge1 R1 sl X1 h1 z1 l1 -> zip_reads ge2 R2 sl X2 h2 z2 l2 ->
  compare_zipper l1 l2 = true.
Proof.
case: z1 => [a1|s1|f1 a1|n1]; case: z2 => [a2|s2|f2 a2|n2] //=;
  case: l1 => [vs1|? ? ? ?|? ? ? vs1|m1];
  case: l2 => [vs2|? ? ? ?|? ? ? vs2|m2] //=; try by move=> _ [].
- move=> /Nat.eqb_eq E H1 H2; apply/Nat.eqb_eq.
  by rw -(Forall2_length H1) -(Forall2_length H2).
- move=> /Nat.eqb_eq E [_ H1] [_ H2]; apply/Nat.eqb_eq.
  by rw -(Forall2_length H1) -(Forall2_length H2).
Qed.

Lemma compare_stack_reads (ge1 ge2 : glob_env) (R1 R2 : rside) sl X1 X2 h1 h2 s1 s2 l1 l2 :
  compare_stack3 s1 s2 = true ->
  Forall2 (zip_reads ge1 R1 sl X1 h1) s1 l1 -> Forall2 (zip_reads ge2 R2 sl X2 h2) s2 l2 ->
  compare_stack l1 l2 = true.
Proof.
move=> + H1; elim: H1 s2 l2 => [|z1 lz1 s1' l1' Hz1 _ IH] s2 l2 Hc H2.
- by case: H2 Hc.
- case: H2 Hc => [//|z2 lz2 s2' l2' Hz2 H2'] /= /andP [Hz Hc].
  apply/andP; split; last exact: IH Hc H2'.
  exact: compare_zip_reads Hz Hz1 Hz2.
Qed.

(** The reloc table of a ready stuck match fits the VM's immediates: its
    branches are those of the table ([switch_ready]), which the compiler's
    checks on the code of the match bound ([ConvL3Reentry.arel_switch_wf]). *)
Lemma arel_rtbl_fits (R : rside) sl W k acc ci ρ pt brs xa :
  rs_arel ge R sl W (Aswitch acc ci ρ pt brs) xa -> switch_ready Σ k ci ρ pt brs ->
  rtbl_fits (Conv.rtbl Σ ci).
Proof.
move=> Har [_ [_ [_ [_ Hrb]]]]; have [Hnc [Hnb Har']] := arel_switch_wf ge _ _ _ _ _ _ _ _ _ Har.
exact: rtbl_fits_brs Hrb Hnc Hnb Har'.
Qed.

End Side.

(** ** The refinement *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
(** Each side has its own compiler environment, [ge1] and [ge2]. The
    [machine_*] facts of the relation are stated with [ge1] for both sides:
    they hold of any environment whose constants satisfy [const_gd_ok]. *)
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.

#[local] Abbreviation apply_ok := (apply_ok (ccode Σ)).
#[local] Abbreviation eval_ok := (eval_ok (ccode Σ)).
#[local] Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).
#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply ge1 Σ f vs v).
#[local] Abbreviation Em := (fun ρ t v => eval_ok ρ t v /\ machine_type ge1 Σ ρ t v).
#[local] Abbreviation Bm :=
  (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ge1 Σ ρ brs a v).
#[local] Abbreviation Tm := (fun ρ t v => eval_ok ρ t v /\ machine_fixtype ge1 Σ ρ t v).
#[local] Abbreviation TCm := (fun ρ t v => eval_ok ρ t v /\ machine_cofixtype ge1 Σ ρ t v).
#[local] Abbreviation CBm := (fun ρ d v => cofix_body_ok Σ ρ d v /\ machine_cofix_body ge1 Σ ρ d v).

Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge1 D (ccode Σ) R1) (HR2 : side_ok ge2 D (ccode Σ) R2)
  (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
  (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci).
Let Hgd1 : const_gd_ok ge1 := so_const_gd _ _ _ _ HR1.

#[local] Abbreviation sw_reads ge R X h ci ρ pt brs zw sw3 rt tc :=
  (exists acc xacc xz, rs_arel ge R noslot (sn_W X) (Aswitch acc ci ρ pt brs)
       (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
     rrepr R X h xz zw /\ read_switch h zw sw3 /\ read_annot h (s3_annot sw3) rt tc).

(** The stacks of two constants compared without instances hold no
    instance: [conv3] never compares an instance word. *)
Lemma stack_ready_const k h1 s1 h2 s2 X1 X2 a ls1 ls2 :
  conv_stack3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) k h1 s1 h2 s2 ->
  Forall2 (zip_reads ge1 R1 noslot X1 h1) s1 ls1 -> Forall2 (zip_reads ge2 R2 noslot X2 h2) s2 ls2 ->
  stack_ready Σ k a ls1 -> stack_ready Σ k a ls2 ->
  Forall (zip_ready Σ k) ls1 /\ Forall (zip_ready Σ k) ls2.
Proof.
move=> Hc H1 H2.
have Hp : forall ls, (forall u vs ls', ls <> Zapp (Vuinst u :: vs) :: ls') ->
    stack_ready Σ k a ls -> Forall (zip_ready Σ k) ls.
  move=> ls N H; case: ls N H => [|[[|v vs]|? ? ? ?|? ? ? ?|?] ls] N H; try by case: a H.
  case: v N H => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u|? ?] N H; try by case: a H.
  by case: (N u vs ls).
move=> Hy1 Hy2; split; [apply: Hp Hy1|apply: Hp Hy2]; move=> u vs ls' E; subst.
- inversion H1 as [|z ? s1' ? Hz H1']; subst; clear H1.
  case: z Hz Hc => //= ws Hws Hc; inversion Hws as [|w ? ws' ? Hw Hws']; subst.
  inversion Hc as [|? ? a1 ? ? a2 ? Ha Hs| | |]; subst.
  inversion Ha as [|? ? ? ? ? w2 ? Hw3 ?]; subst.
  inversion Hw3 as [? ? ? ? ? ? d1 d2 Hd1 Hd2 Hcw]; subst.
  exact: conv_whd3_not_uinst_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hd1 Hcw u erefl.
- inversion H2 as [|z ? s2' ? Hz H2']; subst; clear H2.
  case: z Hz Hc => //= ws Hws Hc; inversion Hws as [|w ? ws' ? Hw Hws']; subst.
  inversion Hc as [|? ? a1 ? ? a2 ? Ha Hs| | |]; subst.
  inversion Ha as [|? ? w1 ? ? ? ? Hw3 ?]; subst.
  inversion Hw3 as [? ? ? ? ? ? d1 d2 Hd1 Hd2 Hcw]; subst.
  exact: conv_whd3_not_uinst_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hd2 Hcw u erefl.
Qed.

Theorem conv3_refines_all :
  (forall pb k h1 w1 h2 w2, conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
   forall X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     rreads ge1 R1 noslot X1 h1 w1 v1 -> rreads ge2 R2 noslot X2 h2 w2 v2 ->
     conv_ready Σ k v1 -> conv_ready Σ k v2 -> conv_val_m ge1 Σ pb k v1 v2).
Proof.
apply: (conv3_mut (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2)
  (fun pb k h1 w1 h2 w2 _ => forall X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     rreads ge1 R1 noslot X1 h1 w1 v1 -> rreads ge2 R2 noslot X2 h2 w2 v2 ->
     conv_ready Σ k v1 -> conv_ready Σ k v2 ->
     conv_val_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 d1 h2 d2 _ => forall X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     whd_reads ge1 R1 noslot X1 h1 d1 v1 -> whd_reads ge2 R2 noslot X2 h2 d2 v2 ->
     conv_ready Σ k v1 -> conv_ready Σ k v2 ->
     conv_whd_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 f1 h2 f2 _ => forall X1 X2 v1 v2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     rreads ge1 R1 noslot X1 h1 f1 v1 -> rreads ge2 R2 noslot X2 h2 f2 v2 ->
     conv_ready Σ k v1 -> conv_ready Σ k v2 ->
     conv_fun_with Σ Am Em Bm Tm TCm CBm pb k v1 v2)
  (fun pb k h1 a1 s1 h2 a2 s2 _ => forall X1 X2 la1 ls1 la2 ls2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     atom_reads ge1 R1 h1 a1 la1 -> Forall2 (zip_reads ge1 R1 noslot X1 h1) s1 ls1 ->
     atom_reads ge2 R2 h2 a2 la2 -> Forall2 (zip_reads ge2 R2 noslot X2 h2) s2 ls2 ->
     stack_ready Σ k la1 ls1 -> stack_ready Σ k la2 ls2 ->
     conv_atom_with Σ Am Em Bm Tm TCm CBm pb k la1 ls1 la2 ls2)
  (fun k h1 s1 h2 s2 _ => forall X1 X2 ls1 ls2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     Forall2 (zip_reads ge1 R1 noslot X1 h1) s1 ls1 -> Forall2 (zip_reads ge2 R2 noslot X2 h2) s2 ls2 ->
     Forall (zip_ready Σ k) ls1 -> Forall (zip_ready Σ k) ls2 ->
     conv_stack_with Σ Am Em Bm Tm TCm CBm k ls1 ls2)
  (fun k h1 sw1 tc1 h2 sw2 tc2 rt _ => forall X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     rt = rtbl_z lrt -> incl lrt (Conv.rtbl Σ ci1) -> Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 ->
     sw_reads ge1 R1 X1 h1 ci1 ρ1 pt1 brs1 zw1 sw1 rt1 tc1 ->
     sw_reads ge2 R2 X2 h2 ci2 ρ2 pt2 brs2 zw2 sw2 rt2 tc2 ->
     switch_ready Σ k ci1 ρ1 pt1 brs1 -> switch_ready Σ k ci2 ρ2 pt2 brs2 ->
     conv_branches_with Σ Am Em Bm Tm TCm CBm k ρ1 brs1 ρ2 brs2 lrt)
  (fun k h1 ws1 h2 ws2 _ => forall X1 X2 vs1 vs2,
     rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
     Forall2 (rreadsU ge1 R1 noslot X1 h1) ws1 vs1 -> Forall2 (rreadsU ge2 R2 noslot X2 h2) ws2 vs2 ->
     (forall v, In v vs1 -> conv_ready Σ k v) -> (forall v, In v vs2 -> conv_ready Σ k v) ->
     conv_args_with Σ Am Em Bm Tm TCm CBm k vs1 vs2)
  (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) (fun _ _ _ _ => True)
  (fun _ _ _ _ _ _ => True)).
- (* c3_whd *)
  move=> pb k h1 w1 h2 w2 d1 d2 Hd1 Hd2 _ IH X1 X2 v1 v2 Hs1 Hs2 Hr1 Hr2 Hy1 Hy2.
  apply: cvw_whd; apply: (IH X1 X2) => //.
  + exact: whd_val3_reads Σ ge1 D R1 X1 h1 w1 v1 k d1 HR1 Hs1 Hr1 Hy1 Hd1.
  + exact: whd_val3_reads Σ ge2 D R2 X2 h2 w2 v2 k d2 HR2 Hs2 Hr2 Hy2 Hd2.
- (* cw3_prod *)
  move=> pb k h1 d1 c1 h2 d2 c2 _ IHd _ IHc X1 X2 v1 v2 Hs1 Hs2 [vd1 [vc1 [-> [Hd1 Hc1]]]]
    [vd2 [vc2 [-> [Hd2 Hc2]]]] Hy1 Hy2.
  have R1y := ready_block Σ _ _ _ Hy1; have R2y := ready_block Σ _ _ _ Hy2.
  apply: cww_prod.
  + by apply: (IHd X1 X2) => //; [apply: R1y|apply: R2y]; left.
  + by apply: (IHc X1 X2) => //; [apply: R1y|apply: R2y]; right; left.
- (* cw3_fun *)
  move=> pb k h1 f1 h2 f2 _ IH X1 X2 v1 v2 Hs1 Hs2 [Hr1 [ρ1 [n1 [b1 E1]]]] [Hr2 [ρ2 [n2 [b2 E2]]]] Hy1 Hy2.
  subst v1 v2; apply: cww_fun; exact: (IH X1 X2).
- (* cw3_const *)
  move=> pb k h1 h2 n X1 X2 v1 v2 _ _ [i1 [-> E1]] [i2 [-> E2]] *.
  have -> : i2 = i1 by rw -(PrimInt.int_of_immK i1) -(PrimInt.int_of_immK i2) -E1 -E2.
  exact: cww_int.
- (* cw3_block *)
  move=> pb k h1 h2 tag fs1 fs2 _ IH X1 X2 v1 v2 Hs1 Hs2 [t1 [vs1 [-> [Ht [Hb1 [Et1 /Forall2_rreads_U Hf1]]]]]]
    [t2 [vs2 [-> [_ [Hb2 [Et2 /Forall2_rreads_U Hf2]]]]]] Hy1 Hy2.
  apply: conv_whd_with_nest => //; first by apply: Nat2Z.inj; rw -Et1.
  apply: (IH X1 X2) => //; rw /nest_fields.
  + case: Nat.ltb => /=; first exact: (ready_block Σ _ _ _ Hy1).
    by move=> v [<-|Hv]; [exact: cr_int|exact: (ready_block Σ _ _ _ Hy1 v Hv)].
  + case: Nat.ltb => /=; first exact: (ready_block Σ _ _ _ Hy2).
    by move=> v [<-|Hv]; [exact: cr_int|exact: (ready_block Σ _ _ _ Hy2 v Hv)].
- (* cw3_accu *)
  move=> pb k h1 w1 a1 s1 h2 w2 a2 s2 Hca IH X1 X2 v1 v2 Hs1 Hs2
    [_ [la1 [args1 [lh1 [ls1 [E1 [Ew1 Hr1]]]]]]]
    [_ [la2 [args2 [lh2 [ls2 [E2 [Ew2 Hr2]]]]]]] Hy1 Hy2.
  subst v1 v2.
  have [/Hr1 [Ha1 Hz1] /Hr2 [Ha2 Hz2]] := conv_atom3_inst_ok D _ _ _ _ _ _ _ _ _ _ _ Hca.
  have Hs1' := accu_ready Σ _ _ _ _ _ Hy1 Ew1; have Hs2' := accu_ready Σ _ _ _ _ _ Hy2 Ew2.
  apply: cww_accu Ew1 Ew2 _.
  exact: (IH X1 X2).
- (* cw3_eta *)
  move=> pb k h1 d1 h2 d2 h1' r1 h2' r2 Hx Ha1 Ha2 _ IH X1 X2 v1 v2 Hs1 Hs2 Hd1 Hd2 Hy1 Hy2.
  have [w1 [HA1 [[X1' [_ [Hs1' Hr1]]] [Hy1' E1]]]] :=
    eta_side Σ ge1 ge1 D Hgd1 R1 X1 h1 k d1 h1' r1 v1 HR1 Hs1 Hy1 Hd1 Ha1.
  have [w2 [HA2 [[X2' [_ [Hs2' Hr2]]] [Hy2' E2]]]] :=
    eta_side Σ ge2 ge1 D Hgd1 R2 X2 h2 k d2 h2' r2 v2 HR2 Hs2 Hy2 Hd2 Ha2.
  have Hx' : xorb (is_clos v1) (is_clos v2) by move: Hx; rw E1 E2.
  exact: (cww_eta _ _ _ _ _ _ _ _ _ _ _ w1 w2 Hx' HA1 HA2
    (IH X1' X2' _ _ Hs1' Hs2' Hr1 Hr2 Hy1' Hy2')).
- (* cw3_fix: no fixpoint is ready *)
  move=> pb k h1 w1 f1 h2 w2 f2 _ _ X1 X2 v1 v2 _ _ [_ [ρ [defs [i [args [E _]]]]]] _ Hy1 _.
  by subst v1; inversion Hy1.
- (* cw3_fix_app *)
  move=> pb k h1 w1 f1 a1 h2 w2 f2 a2 _ _ _ _ _ X1 X2 v1 v2 _ _ [_ [ρ [defs [i [args [E _]]]]]] _ Hy1 _.
  by subst v1; inversion Hy1.
- (* cw3_cofix: no cofixpoint is ready *)
  move=> pb k h1 w1 cf1 h2 w2 cf2 _ _ X1 X2 v1 v2 _ _ [_ [ρ [defs [i [args [E _]]]]]] _ Hy1 _.
  by subst v1; inversion Hy1.
- (* cw3_cofix_app *)
  move=> pb k h1 w1 cf1 a1 h2 w2 cf2 a2 _ _ _ _ _ X1 X2 v1 v2 _ _ [_ [ρ [defs [i [args [E _]]]]]] _ Hy1 _.
  by subst v1; inversion Hy1.
- (* cw3_array *)
  move=> pb k h1 es1 d1 h2 es2 d2 _ _ IHa _ IHd X1 X2 v1 v2 Hs1 Hs2 [vs1 [vd1 [-> [He1 Hd1]]]]
    [vs2 [vd2 [-> [He2 Hd2]]]] Hy1 Hy2.
  inversion Hy1 as [| | | |? ? ? Hye1 Hyd1]; inversion Hy2 as [| | | |? ? ? Hye2 Hyd2]; subst.
  apply: cww_array; last exact: (IHd X1 X2).
  by apply: (IHa X1 X2) => //; apply: Forall2_rreads_U.
- (* cf3 *)
  move=> pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 _ IH X1 X2 v1 v2 Hs1 Hs2
    Hr1 Hr2 Hy1 Hy2.
  have [_ [ρ1 [n1 [b1 E1]]]] := whd_val3_reads Σ ge1 D R1 X1 h1 f1 v1 k _ HR1 Hs1 Hr1 Hy1 Hw1.
  have [_ [ρ2 [n2 [b2 E2]]]] := whd_val3_reads Σ ge2 D R2 X2 h2 f2 v2 k _ HR2 Hs2 Hr2 Hy2 Hw2.
  subst v1 v2.
  have [Ea1 Hn1] := clos_arity_reads Σ ge1 D R1 noslot X1 h1 f1 ρ1 n1 b1 a1 HR1 Hr1 Ha1.
  have [Ea2 Hn2] := clos_arity_reads Σ ge2 D R2 noslot X2 h2 f2 ρ2 n2 b2 a2 HR2 Hr2 Ha2.
  have Em : Z.to_nat (Z.min a1 a2) = Nat.min n1 n2 by subst; lia.
  rw Em in Hap1 Hap2 IH.
  have [w1 [HA1 [[X1' [_ [Hs1' Hr1']]] Hy1']]] :=
    fun_side Σ ge1 ge1 D Hgd1 R1 X1 h1 k f1 ρ1 n1 b1 (Nat.min n1 n2) h1' r1 HR1
      Hs1 Hy1 Hr1 ltac:(lia) ltac:(lia) Hap1.
  have [w2 [HA2 [[X2' [_ [Hs2' Hr2']]] Hy2']]] :=
    fun_side Σ ge2 ge1 D Hgd1 R2 X2 h2 k f2 ρ2 n2 b2 (Nat.min n1 n2) h2' r2 HR2
      Hs2 Hy2 Hr2 ltac:(lia) ltac:(lia) Hap2.
  apply: (cfw_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2) HA1 HA2 _.
  exact: (IH X1' X2').
- (* ca3_ind *)
  move=> pb k h1 p1 s1 h2 p2 s2 ind Hp1 Hp2 Hc Hcs IH X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  case: la1 Ha1 Hy1 => // ind1 + Hy1 => /= E1; case: la2 Ha2 Hy2 => // ind2 + Hy2 => /= E2.
  subst p1 p2.
  have <- := so_ind ge1 D _ R1 HR1 _ _ Hp1; have <- := so_ind ge2 D _ R2 HR2 _ _ Hp2.
  have [{}Hy1 {}Hy2] := stack_ready_const _ _ _ _ _ _ _ _ _ _ Hcs Hz1 Hz2 Hy1 Hy2.
  apply: caw_ind; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH X1 X2).
- (* ca3_rel *)
  move=> pb k h1 p1 s1 h2 p2 s2 n Hp1 Hp2 Hc _ IH X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  case: la1 Ha1 Hy1 => [l1|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn1] Ha1 Hy1.
  2-6: by case: Hp1 Ha1 => [? ? _|?] [].
  (* a constant's payload does not decode as a [RelKey] *)
  2: case: Hp1 Ha1 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR1 _ _ _ Hd).
  case: la2 Ha2 Hy2 => [l2|? ? ? ? ?|?|?|? ? ? ? ?|? ?|kn2] Ha2 Hy2.
  2-6: by case: Hp2 Ha2 => [? ? _|?] [].
  2: case: Hp2 Ha2 => [p0 n0 Hd /= Ep|? []];
       by rw Ep in Hd; case: (so_const_norel _ _ _ _ HR2 _ _ _ Hd).
  have E1 := atom_reads_rel ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_rel ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2; subst l1 l2.
  apply: caw_rel; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH X1 X2).
- (* ca3_const *)
  move=> pb k h1 p1 s1 h2 p2 s2 kn Hp1 Hp2 Hc Hcs IH X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  (* a payload that decodes as a constant reads as that constant *)
  have E1 := atom_reads_const ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_const ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2; subst la1 la2.
  have [{}Hy1 {}Hy2] := stack_ready_const _ _ _ _ _ _ _ _ _ _ Hcs Hz1 Hz2 Hy1 Hy2.
  apply: caw_const; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH X1 X2).
- (* ca3_sort *)
  move=> pb k h1 p1 s1 h2 p2 s2 so1 so2 Hp1 Hp2 Hso X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    _ _.
  case: la1 Ha1 => // s1' /= E1; case: la2 Ha2 => // s2' /= E2; subst p1 p2.
  have E1 := so_sort ge1 D _ R1 HR1 _ _ Hp1; have E2 := so_sort ge2 D _ R2 HR2 _ _ Hp2; subst.
  exact: caw_sort.
- (* ca3_sort_inst *)
  move=> pb k h1 a1 s1 h2 a2 s2 so1 so2 Hp1 Hp2 Hso X1 X2 la1 ls1 la2 ls2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2
    Hy1 Hy2.
  rw (atom_reads_sort ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1).
  rw (atom_reads_sort ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2).
  exact: caw_sort.
- (* ca3_const_inst *)
  move=> pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa
    X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2 Hy1 Hy2.
  have E1 := atom_reads_const ge1 D (ccode Σ) R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_const ge2 D (ccode Σ) R2 _ _ _ _ HR2 Ha2 Hp2; subst la1 la2.
  have Hc' : compare_stack lz1 lz2 by exact: compare_stack_reads Hc Hz1 Hz2.
  inversion Hz1 as [|? z1 ? lz1' Hza1 Hzs1]; subst; clear Hz1.
  inversion Hz2 as [|? z2 ? lz2' Hza2 Hzs2]; subst; clear Hz2.
  case: z1 Hza1 Hc' Hy1 => //= vs1 Hv1 Hc' Hy1; case: z2 Hza2 Hc' Hy2 => //= vs2 Hv2 Hc' Hy2.
  inversion Hv1 as [|? v1 ? vargs1 Hr1 Hrs1]; subst; clear Hv1.
  inversion Hv2 as [|? v2 ? vargs2 Hr2 Hrs2]; subst; clear Hv2.
  have E1 := rreads_dec_inst ge1 D (ccode Σ) R1 noslot X1 h1 _ _ _ HR1 Hs1 Hr1 Hi1.
  have E2 := rreads_dec_inst ge2 D (ccode Σ) R2 noslot X2 h2 _ _ _ HR2 Hs2 Hr2 Hi2; subst.
  move: Hy1 Hy2 => /= Hy1 Hy2.
  inversion Hy1 as [|? ? Hya1 Hys1]; inversion Hy2 as [|? ? Hya2 Hys2]; subst.
  apply: caw_const_inst => //; first exact: inst_conv3_cmp.
  + exact: (IHs X1 X2).
  + exact: (IHa X1 X2).
- (* ca3_ind_inst *)
  move=> pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 Hp1 Hp2 Hc Hi1 Hi2 Hic _ IHs _ IHa
    X1 X2 la1 lz1 la2 lz2 Hs1 Hs2 Ha1 Hz1 Ha2 Hz2 Hy1 Hy2.
  case: la1 Ha1 Hy1 => // ind1 /= E1 Hy1; case: la2 Ha2 Hy2 => // ind2 /= E2 Hy2.
  subst p1 p2.
  have <- := so_ind ge1 D _ R1 HR1 _ _ Hp1; have <- := so_ind ge2 D _ R2 HR2 _ _ Hp2.
  have Hc' : compare_stack lz1 lz2 by exact: compare_stack_reads Hc Hz1 Hz2.
  inversion Hz1 as [|? z1 ? lz1' Hza1 Hzs1]; subst; clear Hz1.
  inversion Hz2 as [|? z2 ? lz2' Hza2 Hzs2]; subst; clear Hz2.
  case: z1 Hza1 Hc' Hy1 => //= vs1 Hv1 Hc' Hy1; case: z2 Hza2 Hc' Hy2 => //= vs2 Hv2 Hc' Hy2.
  inversion Hv1 as [|? v1 ? vargs1 Hr1 Hrs1]; subst; clear Hv1.
  inversion Hv2 as [|? v2 ? vargs2 Hr2 Hrs2]; subst; clear Hv2.
  have E1 := rreads_dec_inst ge1 D (ccode Σ) R1 noslot X1 h1 _ _ _ HR1 Hs1 Hr1 Hi1.
  have E2 := rreads_dec_inst ge2 D (ccode Σ) R2 noslot X2 h2 _ _ _ HR2 Hs2 Hr2 Hi2; subst.
  move: Hy1 Hy2 => /= Hy1 Hy2.
  inversion Hy1 as [|? ? Hya1 Hys1]; inversion Hy2 as [|? ? Hya2 Hys2]; subst.
  apply: caw_ind_inst => //; first exact: inst_conv3_cmp.
  + exact: (IHs X1 X2).
  + exact: (IHa X1 X2).
- (* cs3_nil *)
  by move=> k h1 h2 X1 X2 ls1 ls2 _ _ H1 H2; inversion H1; inversion H2; subst => *; apply: csw_nil.
- (* cs3_app *)
  move=> k h1 a1 s1 h2 a2 s2 _ IHa _ IHs X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // vs1 /= Hz1 /Forall_cons_iff [Hr1 Hy1].
  case: l2 Hz2 Hy2 => // vs2 /= Hz2 /Forall_cons_iff [Hr2 Hy2].
  by apply: csw_app; [apply: (IHa X1 X2)|apply: (IHs X1 X2)].
- (* cs3_switch *)
  move=> k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 Hsw1 Hsw2 Han1 Han2 Ert
    Ht1 Ht2 _ IHt _ IHb _ IHs X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  subst rt2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // ci1 ρ1 pt1 brs1 /= [acc1 [xacc1 [xz1 [Har1 Hrz1]]]] /Forall_cons_iff [Hsr1 Hy1].
  case: l2 Hz2 Hy2 => // ci2 ρ2 pt2 brs2 /= [acc2 [xacc2 [xz2 [Har2 Hrz2]]]] /Forall_cons_iff [Hsr2 Hy2].
  have Hf1 := arel_rtbl_fits Σ ge1 _ _ _ _ _ _ _ _ _ _ Har1 Hsr1.
  have Hf2 := arel_rtbl_fits Σ ge2 _ _ _ _ _ _ _ _ _ _ Har2 Hsr2.
  have Er1 := read_annot_rtbl ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Han1
    ltac:(by rw Hrtbl1).
  have Er2 := read_annot_rtbl ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Han2
    ltac:(by rw Hrtbl2).
  rw Hrtbl1 in Er1; rw Hrtbl2 in Er2.
  have Ec : Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 by apply: rtbl_z_inj; rw -Er1 -Er2.
  have [[vt1' Hev1] [Hvt1 _]] := Hsr1; have [[vt2' Hev2] [Hvt2 _]] := Hsr2.
  have [X1' [_ [Hs1' Hrt1]]] := reentry_type ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1
    Hrz1 Hsw1 Hs1 Ht1 ((eval_ok_sl (ccode Σ)).1 _ _ _ Hev1).
  have [X2' [_ [Hs2' Hrt2]]] := reentry_type ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2
    Hrz2 Hsw2 Hs2 Ht2 ((eval_ok_sl (ccode Σ)).1 _ _ _ Hev2).
  apply: (csw_switch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vt1' vt2') => //.
  + by split => //; apply: (machine_type_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + by split => //; apply: (machine_type_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + by apply: (IHt X1' X2') => //; [apply: Hvt1|apply: Hvt2].
  + apply: (IHb X1 X2 (Conv.rtbl Σ ci1) ci1 ρ1 pt1 brs1 z1 rt1 ci2 ρ2 pt2 brs2 z2 rt1 Hs1 Hs2 Er1
      (incl_refl _) Ec _ _ Hsr1 Hsr2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
  + exact: (IHs X1 X2).
- (* cs3_fix: no fixpoint is ready *)
  move=> k h1 f1 a1 s1 h2 f2 a2 s2 _ _ _ _ _ _ X1 X2 ls1 ls2 _ _ H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  case: l1 Hz1 Hy1 => [?|? ? ? ?|? ? ? ?|?] /= Hz1 Hy1; try by case: Hz1.
  by move/Forall_cons_iff: Hy1 => [[] _].
- (* cs3_proj: the same index *)
  move=> k h1 n s1 h2 s2 _ IHs X1 X2 ls1 ls2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // m1 /= E1 /Forall_cons_iff [_ Hy1].
  case: l2 Hz2 Hy2 => // m2 /= E2 /Forall_cons_iff [_ Hy2].
  have Em : m1 = m2 by lia.
  by subst; apply: csw_proj; apply: (IHs X1 X2).
- (* cb3_nil *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 X1 X2 [|[? ?] ?] // *; apply: cbw_nil.
- (* cb3_cons *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 Hb1 Hb2 Has1 Has2 _ IHc _ IHb
    X1 X2 lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2 Elrt Hin Ec
    [acc1 [xacc1 [xz1 [Har1 [Hrz1 [Hsw1 Han1]]]]]] [acc2 [xacc2 [xz2 [Har2 [Hrz2 [Hsw2 Han2]]]]]]
    Hsr1 Hsr2.
  have [lt [la [lrt' [E [Et [Ea Ert]]]]]] := rtbl_z_cons _ _ _ _ Elrt; subst lrt tag ar.
  have Hin1 : In (lt, la) (Conv.rtbl Σ ci1) by apply: Hin; left.
  have Hin2 : In (lt, la) (Conv.rtbl Σ ci2) by rw -Ec.
  have [_ [_ [Hex1 [Hall1 _]]]] := Hsr1; have [_ [_ [Hex2 [Hall2 _]]]] := Hsr2.
  have Htg1 := rtbl_fits_tag _ _ _ (arel_rtbl_fits Σ ge1 _ _ _ _ _ _ _ _ _ _ Har1 Hsr1) Hin1.
  have Htg2 := rtbl_fits_tag _ _ _ (arel_rtbl_fits Σ ge2 _ _ _ _ _ _ _ _ _ _ Har2 Hsr2) Hin2.
  have [w1 Hw1] := Hex1 _ _ Hin1; have [w2 Hw2] := Hex2 _ _ Hin2.
  have [X1' [_ [Hs1' Hr1]]] := reentry_branch ge1 D (ccode Σ) R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    HR1 Har1 Hrz1 Hsw1 Han1 Hs1 Hb1 Has1 (run_switch_ok_sl _ _ _ _ _ Hw1) Htg1.
  have [X2' [_ [Hs2' Hr2]]] := reentry_branch ge2 D (ccode Σ) R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    HR2 Har2 Hrz2 Hsw2 Han2 Hs2 Hb2 Has2 (run_switch_ok_sl _ _ _ _ _ Hw2) Htg2.
  apply: (cbw_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2).
  + by split => //; apply: (machine_branch_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + by split => //; apply: (machine_branch_of_ok ge1 Σ Hgd1 (UB := UB) (GG := GG1)).
  + rw Nat2Z.id in IHc; apply: (IHc X1' X2') => //; [exact: Hall1 Hin1 Hw1|exact: Hall2 Hin2 Hw2].
  + apply: (IHb X1 X2 lrt' ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Hs1 Hs2 Ert
      (fun x Hx => Hin x (or_intror Hx)) Ec _ _ Hsr1 Hsr2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
- (* ca3_nil *)
  by move=> k h1 h2 X1 X2 vs1 vs2 _ _ H1 H2; inversion H1; inversion H2; subst => *; apply: cargsw_nil.
- (* ca3_cons *)
  move=> k h1 w1 ws1 h2 w2 ws2 Hc IHw _ IHws X1 X2 vs1 vs2 Hs1 Hs2 H1 H2 Hy1 Hy2.
  inversion H1 as [|? v1 ? vs1' Hr1 H1']; subst; clear H1.
  inversion H2 as [|? v2 ? vs2' Hr2 H2']; subst; clear H2.
  apply: cargsw_cons.
  + by apply: (IHw X1 X2 _ _ Hs1 Hs2 (conv3_reads_l ge1 D _ _ _ _ _ R1 _ _ _ _ _ _ _ Hr1 Hc)
             (conv3_reads_r ge2 D _ _ _ _ _ R2 _ _ _ _ _ _ _ Hr2 Hc)); [apply: Hy1|apply: Hy2]; left.
  + by apply: (IHws X1 X2) => // v Hv; [apply: Hy1|apply: Hy2]; right.
- (* the fixpoints and cofixpoints: none is ready *)
  by [].
- by [].
- by [].
- by [].
- by [].
- by [].
Qed.

Theorem conv3_refines pb k h1 w1 h2 w2 X1 X2 v1 v2 :
  conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
  rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
  rreads ge1 R1 noslot X1 h1 w1 v1 -> rreads ge2 R2 noslot X2 h2 w2 v2 ->
  conv_ready Σ k v1 -> conv_ready Σ k v2 -> conv_val_m ge1 Σ pb k v1 v2.
Proof. move=> H; exact: (conv3_refines_all pb k h1 w1 h2 w2 H). Qed.

End Sound.

End PrimTable.
