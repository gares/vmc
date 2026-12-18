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
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World0.
Import ListNotations.

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Variables (ge : glob_env) (D : odec).

(** The stack [whd_accu] builds on a ready stack is ready (by recursion
    on the atom: [ar_switch] gives the readiness of the scrutinee and the
    clauses of [switch_ready]; there is no fixpoint atom; a projection
    atom only adds its index). *)
Lemma accu_ready_gen k : forall a args stk,
  conv_ready Σ k (Vaccu a args) -> Forall (zip_ready Σ k) stk ->
  Forall (zip_ready Σ k) (whd_accu a args stk).2.
Proof.
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
fix IH 1 => a args stk Hr Hs.
have Hs' : Forall (zip_ready Σ k) (match args with [] => stk | _ :: _ => Zapp args :: stk end).
  case: args Hr => [|v args] Hr //. constructor => //=.
  inversion Hr; subst. assumption.
inversion Hr as [| | |k' a' args' Ha Hargs Happ]; subst; clear Happ Hargs.
clear Hr; case: a Ha Hs' => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs|n acc|kn] Ha Hs' /=; try by [].
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''] Ha //=.
  all: inversion Ha; subst.
  apply: IH => //. constructor => //.
- by inversion Ha.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''] Ha //=.
  all: inversion Ha; subst.
  by apply: IH => //; constructor.
Qed.
*)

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
(* TODO cofix L3: to be redone at the empty location map [Repr.no_cells] (old proof below) *)
Admitted.
(* OLD PROOF:
move=> H; inversion H as [| | |cp info' env' b c ws Hb Hc Hws| | | | |]; subst.
rw /closure_of Hb stdpp.decidable.bool_decide_eq_true_2 //=.
move: Hc => /= ->. by have -> := Forall2_length Hws.
Qed.
*)

Lemma clos_arity_reads (R : rside) sl h f ρ n b a :
  side_ok ge D (ccode Σ) R -> rreads ge R sl h f (Vclos ρ n b) ->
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
(* TODO cofix: expected to hold unchanged: to be redone on the store and the world (old proof below) *)
Admitted.
(* OLD PROOF:
rw /rs_vrel => Hx Hv Hni Hb; inversion Hv as [| | | | a' args' wa ws Ha Hargs| | | | |]; subst;
  last by case: (Hni _ _ _ erefl).
move: Hx; rw /rrepr /Values.accu_of => Hx.
inversion Hx as [| | |cp info env b' c ws' Hb' Hc Hws| | | | |]; subst.
move: Hb'; rw Hb => -[*]; subst.
inversion Hws as [|? ? ? ? Hwa Hrest]; subst.
exists wa; split => //; split => //. exact: reads_of Hargs Hrest.
Qed.
*)

(** What the block of an atom holds. *)
Definition atom_shape (R : rside) sl (h : heap) (la : atom) (T : Z) (fs : list Model.word) : Prop :=
  match la with
  | Arel n => T = 0%Z /\ ((exists key, fs = [rs_fw R key] /\ rs_ak R key = n /\
        forall kn, key <> ge_const_key ge kn) \/
      exists bk, fs = [Model.WPtr bk] /\
        base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt (Z.of_nat n)]))
  | Asort s => T = 2%Z /\ fs = [rs_fw R (ge_sort_key ge s)]
  | Aind ind => T = 1%Z /\ fs = [rs_fw R (ge_ind_key ge ind)]
  | Aconst kn => T = 0%Z /\ fs = [rs_fw R (ge_const_key ge kn)]
  | Aswitch acc ci ρ pt brs => T = 5%Z /\ exists wacc xz a' z, fs = [a'; z] /\
      rs_vrel ge R sl acc wacc /\ rrepr R h wacc a' /\ rrepr R h xz z /\
      rs_arel ge R sl (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; xz])
  | Afix acc ρ defs i args => T = 4%Z /\ exists wacc a' bf c0 inf wf fargs,
      fs = [a'; Model.WPtr bf] /\ rs_vrel ge R sl acc wacc /\ rrepr R h wacc a' /\
      base.lookup bf h =
        Some (Model.Block Model.Closure_tag (Model.WCode c0 :: Model.WInt inf :: wf :: fargs)) /\
      rreads ge R sl h wf (Vfix ρ defs i []) /\ Forall2 (rreads ge R sl h) fargs args
  | Aproj n acc => T = 3%Z /\ exists wacc a',
      fs = [Model.WInt (Z.of_nat n); a'] /\ rs_vrel ge R sl acc wacc /\ rrepr R h wacc a'
  end.

Lemma atom_shape_of (R : rside) sl h la wa ba T fs :
  rs_arel ge R sl la wa -> rrepr R h wa (Model.WPtr ba) ->
  base.lookup ba h = Some (Model.Block T fs) -> atom_shape R sl h la T fs.
Proof.
(* TODO cofix L3: to be redone at the empty location map [Repr.no_cells] (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Ha Hr Hb; inversion Ha; subst;
  move/rrepr_block: Hr => [ws0 [Hb' Hws]]; move: Hb'; rw Hb => -[-> ->] /=.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  move/rrepr_foreign: Hf => ->. split => //. by left; exists k.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- (* [Aid (ConstKey kn)]: the payload is the foreign word of the constant's key *)
  inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- (* [Aid (RelKey n)] of the atom table: the payload is a block of tag 2 *)
  inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  split => //; right.
  inversion Hf as [| |? ? bk ws1 Hbk Hfs| | | | | |]; subst.
  inversion Hfs as [|? ? ? ? Hi Hnil1]; subst. inversion Hnil1; subst. inversion Hi; subst.
  by exists bk.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil as [|? ? ? ? Hz Hnil']; subst.
  inversion Hnil'; subst. split => //. by do 4 eexists; eauto.
- (* a fixpoint stuck on its recursive argument: GRABREC's [ATOM_FIX_TAG] block *)
  inversion Hws as [|? a' ? ? Hacc Hnil]; subst. inversion Hnil as [|? z ? ? Hz Hnil']; subst.
  inversion Hnil'; subst. split => //.
  inversion Hz as [| | |cp info env bf c0 ws1 Hbf Hc0 Hws1| | | | |]; subst.
  inversion Hws1 as [|? wf ? fargs Hwf Hfargs]; subst.
  exists wacc, a', bf, c0, Values.closure_info, wf, fargs; split => //.
  split; first by match goal with H : vrel _ _ _ _ _ _ acc wacc |- _ => exact: H end.
  do 2 (split => //); split.
  + eexists; split; first exact: Hwf.
    match goal with Hfc : fix_code _ _ _ _ _ _ _ _, Hwl : is_true (wf_lam _ (Lfix _ _)) |- _ =>
      by apply: Sim.vr_fix Hfc Hwl _ end.
  + match goal with Ha : Forall2 _ args ws |- _ => exact: reads_of R sl h _ _ _ Ha Hfargs end.
- (* a projection stuck on an accumulator: PROJ's [ATOM_PROJ_TAG] block *)
  inversion Hws as [|? wn ? ? Hn Hnil]; subst. inversion Hnil as [|? a' ? ? Hacc Hnil']; subst.
  inversion Hnil'; subst. inversion Hn; subst. split => //.
  by exists wacc, a'.
Qed.
*)

(** The arguments of an accumulator pushed on a stack. *)
Lemma push_reads (R : rside) sl h args3 args stk3 stk :
  Forall2 (rreads ge R sl h) args3 args -> Forall2 (zip_reads ge R sl h) stk3 stk ->
  Forall2 (zip_reads ge R sl h) (ConvL3.push_args args3 stk3) (Conv.push_args args stk).
Proof. by case=> [|w v ws vs Hwv Hwsvs] Hs //=; constructor => //=; constructor. Qed.

End Whd.
