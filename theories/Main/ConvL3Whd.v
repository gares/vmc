(** * Head normal forms of words read as L1 values

    [whd_val3] (Refine/ConvL3.v, [Vmvalues.whd_val]) on a word that
    represents an L1 value ready for the comparison ([conv_ready]) reads
    as that value ([whd_reads]); the stack of an accumulator is ready;
    the arity [rocq_closure_arity] reads from a closure is its L1 arity. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read ConvL3Code.
From VMC.Lambda Require Import Syntax Eval Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Variables (ge : glob_env) (D : odec).

(** The stack [whd_accu] builds on a ready stack is ready (by recursion
    on the atom: [ar_switch] gives the readiness of the scrutinee and the
    clauses of [switch_ready]; there is no fixpoint atom). *)
Lemma accu_ready_gen k : forall a args stk,
  conv_ready Σ k (Vaccu a args) -> Forall (zip_ready Σ k) stk ->
  Forall (zip_ready Σ k) (whd_accu a args stk).2.
Proof.
fix IH 1 => a args stk Hr Hs.
have Hs' : Forall (zip_ready Σ k) (match args with [] => stk | _ :: _ => Zapp args :: stk end).
  case: args Hr => [|v args] Hr //. constructor => //=.
  inversion Hr; subst. assumption.
inversion Hr as [| | |k' a' args' Ha Hargs Happ]; subst; clear Happ Hargs.
clear Hr; case: a Ha Hs' => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs] Ha Hs' /=; try by [].
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''] Ha //=.
  all: inversion Ha; subst.
  apply: IH => //. constructor => //.
- by inversion Ha.
Qed.

Lemma accu_ready k a args lh lstk :
  conv_ready Σ k (Vaccu a args) -> whd_accu a args [] = (lh, lstk) ->
  Forall (zip_ready Σ k) lstk.
Proof.
move=> Hr Hw. have := accu_ready_gen k a args [] Hr (Forall_nil _).
by rw Hw.
Qed.

(** An L1 closure is related to an L2 closure with a code position. *)
Lemma vrel_clos_shape (R : rside) sl ρ n b x :
  rs_vrel ge R sl (Vclos ρ n b) x ->
  exists p info env, x = Values.Vclos (Values.Cpos p) info env.
Proof. rw /rs_vrel => H; inversion H; subst; by do 3 eexists. Qed.

(** The closure block a closure value is represented by. *)
Lemma rrepr_clos (R : rside) h p info env w :
  rrepr R h (Values.Vclos (Values.Cpos p) info env) w ->
  closure_of h w = Some (p, 2 + length env).
Proof.
move=> H; inversion H as [| | |cp info' env' b c ws Hb Hc Hws| | | | |]; subst.
rw /closure_of Hb stdpp.decidable.bool_decide_eq_true_2 //=.
move: Hc => /= ->. by have -> := Forall2_length Hws.
Qed.

Lemma clos_arity_reads (R : rside) sl h f ρ n b a :
  side_ok ge D R -> rreads ge R sl h f (Vclos ρ n b) ->
  closure_arity3 (rs_side ge R) h f = Some a -> a = Z.of_nat n /\ 0 < n.
Proof.
move=> Hok [x [Hx Hv]].
have [p [info [env Ex]]] := vrel_clos_shape R sl ρ n b x Hv. subst x.
have [ρ' [n' [b' [[_ <- _] [Hn [_ [_ Har]]]]]]] := vrel_clos_pos ge R sl h _ p info env f Hv Hx ltac:(by move=> ????).
rw /closure_arity3 (rrepr_clos R h p info env f Hx) /= /rs_side /= Har.
by move=> [<-].
Qed.

(** ** Reading accumulators *)

Lemma noslot_not' v : ~ slot noslot v.
Proof. by move=> [? [_ []]]. Qed.

(** Inversions of the representation of a block and of a payload. *)
Lemma rrepr_block (R : rside) h t vs b :
  rrepr R h (Values.Vblock t vs) (Model.WPtr b) ->
  exists ws, base.lookup b h = Some (Model.Block t ws) /\ Forall2 (rrepr R h) vs ws.
Proof. rw /rrepr => H; inversion H; subst; by eauto. Qed.

Lemma rrepr_foreign (R : rside) h key w :
  rrepr R h (Values.Vforeign key) w -> w = rs_fw R key.
Proof. rw /rrepr => H; by inversion H. Qed.

(** Fields related in L2 and represented in L3 read as the L1 fields. *)
Lemma reads_of (R : rside) sl h vs xs ws :
  Forall2 (rs_vrel ge R sl) vs xs -> Forall2 (rrepr R h) xs ws -> Forall2 (rreads ge R sl h) ws vs.
Proof.
move=> H; elim: H ws => [|v x vs' xs' Hvx _ IH] ws Hw; inversion Hw; subst; constructor.
- by exists x.
- exact: IH.
Qed.

(** The atom and the arguments of an accumulator block. *)
(** An accumulator that is not a bare slot is not a function of a block. *)
Lemma vrel_accu_not_infix (R : rside) sl la args x :
  rs_vrel ge R sl (Vaccu la args) x -> ~ slot sl (Vaccu la args) ->
  forall cps env j, x <> Values.Vinfix cps env j.
Proof.
move=> Hv Hns cps env j Ex; subst x; inversion Hv; subst.
by apply: Hns; eexists; split.
Qed.

Lemma accu_fields (R : rside) sl h x b la args f0 f1 ba args3 :
  rrepr R h x (Model.WPtr b) -> rs_vrel ge R sl (Vaccu la args) x ->
  (forall cps env j, x <> Values.Vinfix cps env j) ->
  base.lookup b h = Some (Model.Block Model.Closure_tag (f0 :: f1 :: Model.WPtr ba :: args3)) ->
  exists wa, rs_arel ge R sl la wa /\ rrepr R h wa (Model.WPtr ba) /\
    Forall2 (rreads ge R sl h) args3 args.
Proof.
rw /rs_vrel => Hx Hv Hni Hb; inversion Hv as [| | | | a' args' wa ws Ha Hargs| | | | |]; subst;
  last by case: (Hni _ _ _ erefl).
move: Hx; rw /rrepr /Values.accu_of => Hx.
inversion Hx as [| | |cp info env b' c ws' Hb' Hc Hws| | | | |]; subst.
move: Hb'; rw Hb => -[*]; subst.
inversion Hws as [|? ? ? ? Hwa Hrest]; subst.
exists wa; split => //; split => //. exact: reads_of Hargs Hrest.
Qed.

(** What the block of an atom holds. *)
Definition atom_shape (R : rside) sl (h : heap) (la : atom) (T : Z) (fs : list Model.word) : Prop :=
  match la with
  | Arel n => T = 0%Z /\ ((exists key, fs = [rs_fw R key] /\ rs_ak R key = n) \/
      exists bk, fs = [Model.WPtr bk] /\
        base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt (Z.of_nat n)]))
  | Asort s => T = 2%Z /\ fs = [rs_fw R (ge_sort_key ge s)]
  | Aind ind => T = 1%Z /\ fs = [rs_fw R (ge_ind_key ge ind)]
  | Aswitch acc ci ρ pt brs => T = 5%Z /\ exists wacc xz a' z, fs = [a'; z] /\
      rs_vrel ge R sl acc wacc /\ rrepr R h wacc a' /\ rrepr R h xz z /\
      rs_arel ge R sl (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; xz])
  | Afix _ _ _ _ _ => T = 4%Z
  end.

Lemma atom_shape_of (R : rside) sl h la wa ba T fs :
  rs_arel ge R sl la wa -> rrepr R h wa (Model.WPtr ba) ->
  base.lookup ba h = Some (Model.Block T fs) -> atom_shape R sl h la T fs.
Proof.
move=> Ha Hr Hb; inversion Ha; subst;
  move/rrepr_block: Hr => [ws0 [Hb' Hws]]; move: Hb'; rw Hb => -[-> ->] /=.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  move/rrepr_foreign: Hf => ->. split => //. by left; exists k.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- (* [Aid (RelKey n)] of the atom table: the payload is a block of tag 2 *)
  inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  split => //; right.
  inversion Hf as [| |? ? bk ws1 Hbk Hfs| | | | | |]; subst.
  inversion Hfs as [|? ? ? ? Hi Hnil1]; subst. inversion Hnil1; subst. inversion Hi; subst.
  by exists bk.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil as [|? ? ? ? Hz Hnil']; subst.
  inversion Hnil'; subst. split => //. by do 4 eexists; eauto.
- done.
Qed.

(** The arguments of an accumulator pushed on a stack. *)
Lemma push_reads (R : rside) sl h args3 args stk3 stk :
  Forall2 (rreads ge R sl h) args3 args -> Forall2 (zip_reads ge R sl h) stk3 stk ->
  Forall2 (zip_reads ge R sl h) (ConvL3.push_args args3 stk3) (Conv.push_args args stk).
Proof. by case=> [|w v ws vs Hwv Hwsvs] Hs //=; constructor => //=; constructor. Qed.

(** [whd_accu3] reads as [whd_accu], generalised over the stack. *)
Lemma whd_accu3_reads (R : rside) h w stk3 a3 stk3' :
  whd_accu3 h w stk3 a3 stk3' ->
  forall k la args x stk, rrepr R h x w -> rs_vrel ge R noslot (Vaccu la args) x ->
  conv_ready Σ k (Vaccu la args) -> Forall2 (zip_reads ge R noslot h) stk3 stk ->
  atom_reads ge R h a3 (whd_accu la args stk).1 /\
  Forall2 (zip_reads ge R noslot h) stk3' (whd_accu la args stk).2.
Proof.
elim=> [b f0 f1 ba args3 s3 p Hb Hba|b f0 f1 ba args3 s3 p Hb Hba
       |b f0 f1 ba args3 s3 p Hb Hba Hnil|b f0 f1 ba args3 s3 a' z a0 s3' Hb Hba _ IH]
  k la args x stk Hx Hv Hr Hs;
  have [wa [Ha [Hwa Hargs]]] := accu_fields R noslot h x b la args f0 f1 ba args3 Hx Hv
    (vrel_accu_not_infix R noslot la args x Hv (noslot_not' _)) Hb;
  have := atom_shape_of R noslot h la wa ba _ _ Ha Hwa Hba;
  have Hp := push_reads R noslot h args3 args s3 stk Hargs Hs;
  case: la Hr Ha {Hv} => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs] Hr Ha //= [Ht Hsh] //.
- case: Hsh => [[key [[->] Hk]]|[bk [[->] Hbk]]];
    (split; [by [left; exists key|right; exists bk] | exact: Hp]).
- case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. rw Hnil in Hp. by split => //; exact: Hp.
- move: Hsh => [wacc [xz [a1 [z1 [Ez [Hacc [Hwacc [Hxz Hsw]]]]]]]].
  case: Ez => ? ?; subst a1 z1.
  inversion Hr as [| | |? ? ? Har _ _]; subst.
  inversion Har as [| | |k0 a'' args'' ci0 ρ0 pt0 brs0 Hr' _ _ _ _ _]; subst.
  apply: (IH k a'' args'' wacc) => //. constructor => //=.
  by exists (Vaccu a'' args''), wacc, xz.
Qed.

Lemma whd_val3_reads (R : rside) h w v k d :
  side_ok ge D R -> rreads ge R noslot h w v -> conv_ready Σ k v ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R noslot h d v.
Proof.
move=> Hok [x [Hx Hv]] Hr Hw.
case: v Hv Hr => [ρ n b|n|t vs|la args|ρ defs i args] Hv Hr.
- have [p [info [env Ex]]] := vrel_clos_shape R noslot ρ n b x Hv. subst x.
  have [ρ' [n' [b' [Ev [Hn [Hacc [Hk _]]]]]]] := vrel_clos_pos ge R noslot h _ p info env w Hv Hx ltac:(by move=> ????).
  move: (Hx); rw /rrepr => Hx'.
  inversion Hx' as [| | |cp info' env' b0 c ws Hb Hc Hws| | | | |]; subst.
  move: Hc => /= ?; subst c. rw /Model.Closure_tag in Hb.
  inversion Hw as [n0|t0 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
    subst; rw Hb in Hb1; case: Hb1 => *; subst; try done.
  + by exfalso; case: Hpt => _ [H _]; apply: H.
  + split; first by eexists; split; eassumption.
    by exists ρ, n, b.
  + by move: Hia; rw /rs_side /= Hacc.
- move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv; subst. inversion Hx; subst. inversion Hw; subst.
  rw /= Nat2Z.id. split => //. lia.
- move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [|t' vs' ws Ht Hne Hvs| | | | | | | |]; subst.
  rw /last_non_constant_constructor_tag in Ht.
  inversion Hx as [|t0|t0 fs b0 ws' Hb Hws| | | | | |]; subst.
  + (* an atom: [vr_block] has fields *)
    by inversion Hvs; subst.
  + have Hrd := reads_of R noslot h _ _ _ Hvs Hws.
    inversion Hw as [n0|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
      subst; rw Hb in Hb1; case: Hb1 => *; subst.
    * have -> : t = 0 by lia.
      inversion Hrd as [|? vd ? vs1 Hd Hrd1]; subst.
      inversion Hrd1 as [|? vc ? vs2 Hc Hrd2]; subst. inversion Hrd2; subst.
      by exists vd, vc.
    * exists vs. rw Nat2Z.id. split => //. split => //. case: Hpt => ? _. lia.
    * unfold Model.Closure_tag in *. lia.
    * unfold Model.Closure_tag in *. lia.
- have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | |a' args' wa ws Ha Hargs| | | | |]; subst;
    last by match goal with H : noslot _ |- _ => case: H end.
  move: Hx; rw /Values.accu_of => Hx.
  inversion Hx as [| | |cp info env b0 c ws' Hb Hc Hws| | | | |]; subst.
  move: Hc => /= ?; subst c. rw /Model.Closure_tag in Hb.
  inversion Hw as [n0|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
    subst; rw Hb in Hb1; case: Hb1 => *; subst; try done.
  + by exfalso; case: Hpt => _ [H _]; apply: H.
  + move: Hia. rw /rs_side /= /is_accumulate /is_op stdpp.decidable.bool_decide_eq_true_2 //.
    exact: (so_acc _ _ _ Hok).
  + have [H1 H2] := whd_accu3_reads R h _ _ _ _ Hwa k la args _ [] Hx0 Hv Hr (Forall2_nil _).
    split; first by eexists; split; eassumption.
    exists la, args, (whd_accu la args []).1, (whd_accu la args []).2.
    by rw -surjective_pairing.
- by inversion Hr.
Qed.

End Whd.
