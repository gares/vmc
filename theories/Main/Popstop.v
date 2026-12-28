(** * The code fragments of vm.ml in the code image

    The conversion test runs the branches of a stuck match through a frame
    that returns to [popstop_code n], with [n] the size of the stack the
    match saved ([Vm.apply_switch], vm.ml:115-122; Reentry.v,
    [branch_state]), and the other re-entries through a frame that returns
    to [stop = popstop_code 0]. [side_ok] (ConvL3Read.v) asks for these
    fragments in the code image ([so_stop], [so_popstop]).
    [Emit.compile_program] puts them there, and this file proves it:

    - [stop_pos_at], [popstop_pos_at]: the positions [stop_pos P] and
      [popstop_pos P n] hold the fragments: they are [so_stop] and
      [so_popstop] for a side with [rs_stop := stop_pos P] and
      [rs_popstop := popstop_pos P];
    - [popstop_pos_complete]: [popstop_pos P n] is defined for the size
      [n] of every MAKESWITCHBLOCK of the image;
    - [switch_accu_popstop]: so it is defined for every stuck match that
      an instruction of the image builds.

    To compare two fixpoints at level [k], the conversion test runs the
    body of the function [j] of a copy of their blocks whose code pointers
    are the fragments [MAKEACCU (k + j)] ([Vmvalues.mk_fix_body];
    [ConvL3.mk_fix_body3], which asks for their positions,
    [ConvL3.makeaccu_at]). The image has [ge_makeaccu ge] of them:

    - [makeaccu_pos_Some]: [makeaccu_pos P n] is defined exactly for the
      levels [n < ge_makeaccu ge];
    - [makeaccu_pos_at]: it is then the position of a fragment
      [MAKEACCU n]. *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile SimProgram StaticSyn Static.
From VMC.Refine Require Sim.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Reentry ConvL3Read.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

Section Fragments.
Variables (ge : glob_env) (lam : lambda).
Let P : program := compile_program ge lam.

(** The code image is some code [c0], then [static_code]; [stop_pos] is the
    end of [c0]. *)
Lemma image_static : exists c0,
  pg_code P = mkCode (c0 ++ static_code (pg_popstop P) (pg_makeaccu P)) (pg_lit P) /\ stop_pos P = Z.of_nat #|c0|.
Proof.
rw /stop_pos /accumulate_pos /P /compile_program.
case: to_memory => code relocs; cbn [pg_code pg_popstop pg_makeaccu]; exists code; split => //.
by rw length_app Nat2Z.inj_add static_code_length /popstop_ofs; lia.
Qed.

(** The fragment [stop]. *)
Theorem stop_pos_at : stop_at (pg_code P) (stop_pos P).
Proof. by have [c0 [-> ->]] := image_static; eexists; exact: decode_stop. Qed.

(** The fragment [popstop_code n]. *)
Theorem popstop_pos_at n p : popstop_pos P n = Some p -> popstop_at (pg_code P) n p.
Proof.
rw /popstop_pos; case: Nat.leb_spec => // Hn [<-].
case: n Hn => [|n] Hn; first by rw Z.add_0_r; exact: stop_pos_at.
have [c0 [-> ->]] := image_static.
have [H1 H2] := decode_popstop c0 (pg_popstop P) (pg_makeaccu P) (pg_lit P) (S n) ltac:(lia).
by do 2 eexists; split; [exact: H1|exact: H2].
Qed.

Lemma popstop_pos_0 : popstop_pos P 0 = Some (stop_pos P).
Proof. by rw /popstop_pos /= Z.add_0_r. Qed.

Lemma popstop_pos_Some n : n <= pg_popstop P <-> exists p, popstop_pos P n = Some p.
Proof.
rw /popstop_pos; case: Nat.leb_spec => Hn; split => //; try by move=> [].
- by move=> _; eexists.
- by lia.
Qed.

(** The premises are those of [Static.compiled_lcheck], true of the
    programs of the main theorems. *)
Variable (n : nat).
Hypotheses (Hwf : wf_lam n lam) (Hwb : wf_branches lam) (Hlk : link_wf ge).

(** The fragment of every MAKESWITCHBLOCK of the image, [sz] being the
    number of stack words it saves, is in the image. *)
Theorem popstop_pos_complete q typ sw annot sz p :
  bset ge lam q ->
  decode (pg_code P) (Cpos q) = Some (Imakeswitchblock typ sw annot sz, p) ->
  exists ps, popstop_pos P sz = Some ps /\ popstop_at (pg_code P) sz ps.
Proof.
move=> Hq Hd; have Hle := compiled_msb_saved ge lam n Hwf Hwb Hlk _ _ _ _ _ _ Hq Hd.
have /popstop_pos_Some [ps Hps] : sz <= pg_popstop P by [].
by exists ps; split => //; exact: popstop_pos_at.
Qed.

(** The stack that a blocked match saves has the size the instruction
    gives. *)
Lemma saved_stack_size annot sp sz saved :
  saved_stack annot sp sz = Some saved -> exists stk, saved = Vblock default_tag stk /\ #|stk| = sz.
Proof.
case: sz => [|sz] /=; first by case=> <-; exists [].
case: is_tailrec_switch => [tail|] //; case Hs: slice => [ws|] // [<-].
by exists (map item_value ws); split => //; rw length_map; exact: slice_length Hs.
Qed.

(** When an instruction of the image builds the accumulator of a stuck
    match, the image has the fragment that [branch_state] returns to when
    the conversion test runs its branches. *)
Theorem switch_accu_popstop gd q typ sw annot sz p sp accu env extra σ atom t a saved :
  bset ge lam q ->
  decode (pg_code P) (Cpos q) = Some (Imakeswitchblock typ sw annot sz, p) ->
  sfield σ accu 2 = Some atom -> tag_of atom = Some t ->
  t <> atom_cofix_tag -> t <> atom_cofixevaluated_tag ->
  nth_error gd annot = Some a -> saved_stack a sp sz = Some saved ->
  step_rel (pg_code P) gd (mkState (Cpos q) sp accu env extra σ)
    (Continue (mkState (Cpos p) sp (switch_accu accu typ sw a saved env) env extra σ)) /\
  exists z s ps,
    switch_accu accu typ sw a saved env = accu_of (Vblock atom_switch_tag [accu; z]) [] /\
    vswitch_of z = Some s /\
    popstop_pos P #|sw_stk s| = Some ps /\ popstop_at (pg_code P) #|sw_stk s| ps.
Proof.
move=> Hq Hd Hat Ht Ht6 Ht7 Ha Hs; split; first by apply: SR_makeswitchblock; eauto.
have [ps Hps] := popstop_pos_complete _ _ _ _ _ _ Hq Hd.
have [stk [-> Hlen]] := saved_stack_size _ _ _ _ Hs.
do 3 eexists; split; first reflexivity.
by split; [reflexivity|rw /= Hlen; exact: Hps].
Qed.

End Fragments.

(** ** The fragments [MAKEACCU n] *)

Lemma makeaccu_pos_Some ge lam n :
  n < ge_makeaccu ge <-> exists p, makeaccu_pos (compile_program ge lam) n = Some p.
Proof.
rw /makeaccu_pos /compile_program; case: to_memory => code relocs; cbn [pg_makeaccu].
case: Nat.ltb_spec => Hn; split => //; try by move=> [].
- by move=> _; eexists.
- by lia.
Qed.

Theorem makeaccu_pos_at ge (R : rside) n p :
  makeaccu_pos (rs_P ge R) n = Some p -> makeaccu_at (rs_side ge R) p n.
Proof.
rw /makeaccu_at /is_op /= /rs_prog /rs_P /makeaccu_pos; case: Nat.ltb_spec => // Hn [<-].
have [c0 [Ec Es]] := image_static ge (rs_lam R).
move: Hn Ec Es; set P := compile_program ge (rs_lam R) => Hn Ec Es.
have [H1 H2] := fetch_makeaccu c0 (pg_popstop P) (pg_makeaccu P) (pg_lit P) n Hn.
rw -!VMC.Refine.Sim.fetch_operand Ec.
have -> : (accumulate_pos P - 2 * Z.of_nat (pg_makeaccu P) + 2 * Z.of_nat n)%Z =
    (Z.of_nat #|c0| + popstop_ofs (S (pg_popstop P)) + 2 * Z.of_nat n)%Z.
{ by rw -Es /stop_pos /popstop_ofs; lia. }
by split=> //; split; [rw H1; exact: stdpp.decidable.bool_decide_eq_true_2 | exact: H2].
Qed.
