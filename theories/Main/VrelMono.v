(** * The L1–L2 relation is monotone in the function slots

    [vrelW] is parameterised by the levels [sl] of the function slots
    ([vr_slot], [vr_fix_body], [ar_relkey]). A relation that holds with
    the slots [sl] holds with more slots: the conversion test adds the
    functions of a block of fixpoints to the slots when it compares the
    bodies ([Vm.reduce_fix]), and the values it already holds keep their
    reading. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import ListsStd.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim.
From VMC.Lambda Require Eval.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.

Module L := VMC.Lambda.Eval.

Section Mono.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
Variables (sl sl' : nat -> Prop) (Hsl : forall n, sl n -> sl' n).
(** The world: the relation is monotone in the slots in every world. *)
Variable (W : world).

Lemma slots_code_mono k n cps : slots_code c sl k n cps -> slots_code c sl' k n cps.
Proof.
move=> [Hl H]; split => // j Hj; have [p [q [Hp [Hd [Hs Hb]]]]] := H j Hj.
by exists p, q; do 2 (split => //); split => //; apply: Hsl.
Qed.

Fixpoint vrel_mono v w (H : vrelW ge c gd lpos ak sl W v w) {struct H} : vrelW ge c gd lpos ak sl' W v w
with arel_mono a w (H : arelW ge c gd lpos ak sl W a w) {struct H} : arelW ge c gd lpos ak sl' W a w.
Proof.
- case: H.
  + by move=> t; apply: vr_int.
  + move=> t vs ws Ht Hne Hvs; apply: vr_block Ht Hne (F2map _ _ vrel_mono _ _ Hvs).
  + move=> md ρ n b lbl FVT fvs Hfc Hmo Hwf HFV Huf; apply: vr_clos Hfc Hmo Hwf _ Huf.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> md ρ n b vs lbl FVT fvs ws Hfc Hmo Hwf Hn Hne HFV Huf Hvs.
    apply: vr_partial Hfc Hmo Hwf Hn Hne _ Huf (pargs_map _ _ _ vrel_mono _ _ _ _ Hvs).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> a args wa ws Ha Hargs.
    exact: vr_accu (arel_mono _ _ Ha) (F2map _ _ (fun v w (H : vrelU ge c gd lpos ak sl W v w) => match H with or_introl H => or_introl (vrel_mono _ _ H) | or_intror H => or_intror H end) _ _ Hargs).
  + move=> md ρ defs i lbls FVT fvs tcs Hfc Hmo Hwf HFV Huf; apply: vr_fix Hfc Hmo Hwf _ Huf.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> md ρ defs i args lbls FVT fvs tcs ws d l Hfc Hmo Hwf HFV Huf Hd Hl Hne Hle Hws.
    apply: vr_fix_partial Hfc Hmo Hwf _ Huf Hd Hl Hne Hle (F2map _ _ vrel_mono _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws Hfc Hmo Hwf HFV Huf Hd Hb Hl Hn Hn0 Hne Hws.
    apply: vr_fix_grab Hfc Hmo Hwf _ Huf Hd Hb Hl Hn Hn0 Hne (F2map _ _ vrel_mono _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> n cps env j p q Hn Hb Hj Hd; exact: vr_slot (Hsl _ Hn) Hb Hj Hd.
  + move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws k cps Hfc Hmo Hwf HFV Huf Hd Hb Hl Hn Hn0 Hws Hs.
    apply: vr_fix_body Hfc Hmo Hwf _ Huf Hd Hb Hl Hn Hn0 (F2map _ _ vrel_mono _ _ Hws)
      (slots_code_mono _ _ _ Hs).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + by move=> l ρ defs i args Hl; exact: vr_cofix.
  + move=> md ρ defs i lbls FVT fvs tcs ty bd ids b lb n vs ws us rels ls Hcc Hmo Hwf HFV Huf Hd Hb Hl Hn Hn0
      Hws Hus Hrels Hls.
    apply: vr_cofix_body Hcc Hmo Hwf _ Huf Hd Hb Hl Hn Hn0 (F2map _ _ vrel_mono _ _ Hws) Hus
      (F2map _ _ vrel_mono _ _ Hrels) Hls.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> vs d ws w0 Hvs Hd.
    exact: vr_array (F2map _ _ vrel_mono _ _ Hvs) (vrel_mono _ _ Hd).
- case: H.
  + by move=> n k Hk Hc; apply: ar_rel.
  + by move=> s; apply: ar_sort.
  + by move=> ind; apply: ar_ind.
  + by move=> kn; apply: ar_const.
  + by move=> n Hn Hb; apply: ar_relkey Hb; apply: Hsl.
  + move=> md acc ci ρ pt brs wacc typ sw annot saved envv r sz FV lc lb rest Hacc Hsz Hst Hrec Hfv
      Hpl Hlc Hlb Hsz' Hsc Hmo Hu1 Hu2.
    apply: ar_switch (vrel_mono _ _ Hacc) Hsz _ _ _ Hpl Hlc Hlb Hsz' Hsc Hmo Hu1 Hu2.
    * exact (fun i Hi => match Hst i Hi with
        | ex_intro pos (ex_intro v0 (ex_intro w0 (conj A (conj B (conj C D))))) =>
            ex_intro _ pos (ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (conj C (vrel_mono _ _ D))))))
        end).
    * exact (fun j Hj => match Hrec j Hj with
        | ex_intro v0 (ex_intro w0 (conj B (conj C D))) =>
            ex_intro _ v0 (ex_intro _ w0 (conj B (conj (vrel_mono _ _ C) D)))
        end).
    * exact (fun q j E => match Hfv q j E with
        | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
            ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> md acc wacc ρ defs i args lbls FVT fvs tcs d l ws Hacc Hfc Hmo Hwf HFV Huf Hd Hl Hlen Hws.
    apply: ar_fix (vrel_mono _ _ Hacc) Hfc Hmo Hwf _ Huf Hd Hl Hlen (F2map _ _ vrel_mono _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrel_mono _ _ C)))) end).
  + move=> n acc wacc Hb Hacc; exact: ar_proj Hb (vrel_mono _ _ Hacc).
Qed.

(** The linking hypothesis ([const_slots]) is monotone too. *)
Lemma const_slots_mono G :
  const_slotsW ge c gd lpos ak sl G W -> const_slotsW ge c gd lpos ak sl' G W.
Proof.
move=> H kn; have [H1 H2] := H kn; split => // m b Hg.
by have [v [Hv Hw]] := H1 m b Hg; exists v; split => //; apply: vrel_mono.
Qed.

(** The store invariant is monotone too: its relations are, and the
    memoised value of a forced cofixpoint is described by an evaluation
    that does not depend on the slots ([Sim.cofix_unfold], on
    [eval_ok]). *)
Lemma store_inv_mono G σ :
  store_invW ge c gd lpos ak sl G W σ -> store_invW ge c gd lpos ak sl' G W σ.
Proof.
move=> H0.
suff F : forall (l : world) σ', Forall2 (cell_okW ge c gd lpos ak sl G W σ) l σ' ->
    Forall2 (cell_okW ge c gd lpos ak sl' G W σ) l σ'.
  exact: (F _ _ H0).
move=> l σ'; elim=> [|v cl W0 σ0 Hc _ IH]; constructor; last exact: IH.
case: Hc => [Hc|Hc]; last by right.
left.
move: Hc => [md [ρ [defs [i [args [lbls [FVT [fvs [tcs [l0 [lb
  [Ev [Hargs [Hcc [Hmo [Hwf [HFV [Huf [HW0 [Hlb [Hat Hbl]]]]]]]]]]]]]]]]]]]]].
exists md, ρ, defs, i, args, lbls, FVT, fvs, tcs, l0, lb; split => //.
split; first exact: (F2map _ _ vrel_mono _ _ Hargs).
do 3 (split => //).
split; first by move=> q j /HFV [v0 [w0 [A [B C]]]]; exists v0, w0; do 2 (split=> //); exact: vrel_mono.
do 3 (split => //).
split; last exact: Hbl.
case: Hat => [Hat|[r [w [Hat [Hu Hr]]]]]; [by left|right].
by exists r, w; split; [|split; [|exact: vrel_mono]].
Qed.

End Mono.
